/-
The action of the mapping class group on the filling systems.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.FamilyArcs
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Teichmuller

/-!
# The action on the filling systems

The mapping class group of a surface with open boundaries acts on the classes of arcs and on the
poset of the filling systems.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.Fillings`: the filling systems of a surface.
* `StatementNotions.OpenModuli.SurfaceFamily.arcsHom`: the permutations of the classes of arcs.
-/

open ChainFactorization Set Function Topology Manifold StableMappingClass.EarleEells
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

/-- Diffeomorphisms isotopic to the identity do not change the classes of arcs. -/
theorem mapArcs_eq_self {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {K : Set S} {φ : Equiv.Perm S} (hφ : φ ∈ isotopyGroup (𝓡∂ 2) K)
    (h : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ) (A : ArcClass ((𝓡∂ 2).boundary S)) :
    mapArcs h A = A := by
  obtain ⟨F, h0, h1, -⟩ := hφ
  have hF : Continuous fun q : I × S => F.toFun (q.1, q.2) :=
    F.contMDiff_toFun.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hb : ∀ t : I, ∀ x ∈ (𝓡∂ 2).boundary S, F.toFun (t, x) ∈ (𝓡∂ 2).boundary S := fun t x hx =>
    ((member F t).isLocalDiffeomorph.preimage_boundary (by simp)).ge hx
  have h2 := ArcClass.map_eq_map_of_homotopy (f := .id S) (g := ⟨φ, h.contMDiff.continuous⟩)
    (hf := mapsTo_id _) (hg := (h.preimage_boundary (by simp)).ge) ⟨_, hF⟩ h0 h1 hb A
  rw [ArcClass.map_id] at h2
  exact h2.symm

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- Filling systems are pushed along smooth isomorphisms. -/
theorem IsSmoothIso.isFilling {X Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsSmoothIso X Y φ)
    {A : Set (ArcClass ((𝓡∂ 2).boundary X.carrier))} (hA : X.IsFilling A) :
    Y.IsFilling (h.isEmbeddingFamily.arcs '' A) :=
  hA.image h.isEmbeddingFamily h.surjective (.refl _) (.refl _)
    (fun k b z => (h.incoming k b z).symm) fun k b z => (h.outgoing k b z).symm

/-- The filling systems of a surface. -/
abbrev Fillings (Y : SurfaceFamily α β n) : Type :=
  {A : Set (ArcClass ((𝓡∂ 2).boundary Y.carrier)) // Y.IsFilling A}

variable {Y : SurfaceFamily α β 0}

/-- The action of the diffeomorphisms on the classes of arcs. -/
instance : MulAction Y.diffeomorphisms (ArcClass ((𝓡∂ 2).boundary Y.carrier)) where
  smul γ := (IsSmoothIso.isEmbeddingFamily γ.2).arcs
  one_smul := IsEmbeddingFamily.arcs_eq_self _ fun _ _ => rfl
  mul_smul _ _ := IsEmbeddingFamily.arcs_comp _ _ _ fun _ _ => rfl

/-- Isotopies do not change the classes of arcs. -/
theorem smul_arc_eq_self {γ : Y.diffeomorphisms} (hγ : γ ∈ Y.isotopies)
    (A : ArcClass ((𝓡∂ 2).boundary Y.carrier)) : γ • A = A :=
  mapArcs_eq_self hγ ((IsSmoothIso.isEmbeddingFamily γ.2).isLocalDiffeomorph_apply default) A

/-- The mapping classes permute the classes of arcs. -/
def arcsHom (Y : SurfaceFamily α β 0) :
    Y.MappingClassGroup →* Equiv.Perm (ArcClass ((𝓡∂ 2).boundary Y.carrier)) :=
  QuotientGroup.lift Y.isotopies (MulAction.toPermHom _ _) fun _ hγ =>
    Equiv.ext (smul_arc_eq_self hγ)

/-- The action of the mapping class group on the filling systems. -/
instance : MulAction Y.MappingClassGroup Y.Fillings where
  smul g A := ⟨Y.arcsHom g '' A.1, by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
    exact IsSmoothIso.isFilling γ.2 A.2⟩
  one_smul A := Subtype.ext (by
    show Y.arcsHom 1 '' A.1 = A.1
    rw [map_one]
    exact image_id _)
  mul_smul g g' A := Subtype.ext (by
    show Y.arcsHom (g * g') '' A.1 = Y.arcsHom g '' (Y.arcsHom g' '' A.1)
    rw [map_mul, image_image]
    rfl)

theorem monotone_smul (g : Y.MappingClassGroup) : Monotone fun A : Y.Fillings => g • A :=
  fun _ _ h => image_mono h

end SurfaceFamily

end StatementNotions.OpenModuli
