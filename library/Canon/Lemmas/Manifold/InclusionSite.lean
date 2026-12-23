import Canon.Geometry.Manifold.WithInclusions
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Sets.Opens

/-!
# The site of `d`-manifolds and inclusions: covering sieves and stacks of maps

Lemmas on the site `ManifoldWithInclusions d` of `d`-manifolds, their open smooth embeddings and
the open-cover topology.

* `CategoryTheory.Pseudofunctor.isStack_typeToCat_of_isSheaf`: on any site, the discrete categories
  on the sections of a sheaf of types form a stack.
* `ManifoldWithInclusions.ofOpens`, `ManifoldWithInclusions.ofOpensHom`: an open subset of a
  `d`-manifold and its inclusion.
* `ManifoldWithInclusions.exists_comp_eq_comp`: inclusions have local pullbacks.
* `ManifoldWithInclusions.mem_grothendieckTopology_iff`: a sieve is covering exactly when the
  images of its inclusions cover.
* `ManifoldWithInclusions.continuousMaps`, `ManifoldWithInclusions.isSheaf_continuousMaps`,
  `ManifoldWithInclusions.isStack_continuousMaps`: the continuous maps to a fixed space form a
  sheaf, and their discrete categories a stack.
-/

universe w v u

open CategoryTheory Opposite Bicategory TopologicalSpace Topology
open scoped Manifold ContDiff

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] {P : Cᵒᵖ ⥤ Type w} {J : GrothendieckTopology C}

/-- Two parallel morphisms of a fibre of the pseudofunctor of discrete categories on the sections
of a presheaf of types are equal. -/
theorem typeToCat_hom_eq {X : LocallyDiscrete Cᵒᵖ}
    {a b : (P ⋙ typeToCat.{w}).toPseudofunctor'.obj X} (f g : a ⟶ b) : f = g := by
  obtain ⟨X⟩ := X
  rcases f with ⟨⟨_⟩⟩
  rcases g with ⟨⟨_⟩⟩
  rfl

/-- The discrete categories on the sections of a sheaf of types form a stack: descent data are
compatible families of sections, and they glue. -/
theorem isStack_typeToCat_of_isSheaf (hP : Presieve.IsSheaf J P) :
    (P ⋙ typeToCat.{w}).toPseudofunctor'.IsStack J :=
  IsStack.of_isStackFor fun S R hR ↦ by
    rw [isStackFor_iff]
    have hfull : ((P ⋙ typeToCat.{w}).toPseudofunctor'.toDescentData
        (fun (f : R.arrows.category) ↦ f.obj.hom)).Full := by
      refine ⟨fun {a b} ψ ↦ ?_⟩
      have hab : a.as = b.as := by
        refine (hP R hR).isSeparatedFor.ext fun Y f hf ↦ ?_
        exact Discrete.eq_of_hom (ψ.hom ⟨Over.mk f, hf⟩)
      exact ⟨eqToHom (Discrete.ext hab), DescentData.hom_ext fun _ ↦ typeToCat_hom_eq _ _⟩
    have hfaithful : ((P ⋙ typeToCat.{w}).toPseudofunctor'.toDescentData
        (fun (f : R.arrows.category) ↦ f.obj.hom)).Faithful :=
      ⟨fun {_ _} {_ _} _ ↦ typeToCat_hom_eq _ _⟩
    have hess : ((P ⋙ typeToCat.{w}).toPseudofunctor'.toDescentData
        (fun (f : R.arrows.category) ↦ f.obj.hom)).EssSurj := by
      refine ⟨fun D ↦ ?_⟩
      let x : Presieve.FamilyOfElements P R.arrows := fun Y f hf ↦ (D.obj ⟨Over.mk f, hf⟩).as
      have hx : x.Compatible := by
        rw [Presieve.compatible_iff_sieveCompatible]
        intro Y Z f g hf
        have h : P.map g.op (x f hf) = P.map (𝟙 Z).op (x (g ≫ f) (R.downward_closed hf g)) :=
          Discrete.eq_of_hom (D.hom (g ≫ f) (i₁ := ⟨Over.mk f, hf⟩)
            (i₂ := ⟨Over.mk (g ≫ f), R.downward_closed hf g⟩) g (𝟙 Z) rfl (by simp))
        rw [h]
        simp
      obtain ⟨t, ht, -⟩ := hP R hR x hx
      exact ⟨⟨t⟩, ⟨DescentData.isoMk (fun i ↦ eqToIso (Discrete.ext (ht i.obj.hom i.property)))
        (fun _ _ _ _ _ _ _ _ ↦ typeToCat_hom_eq _ _)⟩⟩
    exact { }

end CategoryTheory.Pseudofunctor

noncomputable section

namespace ManifoldWithInclusions

variable {d : ℕ}

/-- An open subset of a `d`-manifold, as a `d`-manifold. -/
def ofOpens (M : ManifoldWithInclusions.{u} d) (V : Opens M) : ManifoldWithInclusions.{u} d :=
  ⟨V⟩

/-- The inclusion of an open subset of a `d`-manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorph_subtypeVal (M : ManifoldWithInclusions.{u} d) (V : Opens M) :
    IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ (Subtype.val : V → M) := fun v ↦
  ⟨{ toPartialEquiv := (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).toPartialEquiv
     open_source := (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).open_source
     open_target := (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).open_target
     contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
     contMDiffOn_invFun := fun y hy ↦ by
       refine ContMDiffAt.contMDiffWithinAt ?_
       rw [← ContMDiffAt.subtypeVal_comp_iff]
       refine contMDiffAt_id.congr_of_eventuallyEq ?_
       filter_upwards [(V.openPartialHomeomorphSubtypeCoe ⟨v⟩).open_target.mem_nhds hy] with z hz
       exact (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).right_inv hz },
    by simp, fun _ _ ↦ rfl⟩

/-- The inclusion of an open subset of a `d`-manifold, as a morphism of `d`-manifolds. -/
def ofOpensHom (M : ManifoldWithInclusions.{u} d) (V : Opens M) : ofOpens M V ⟶ M where
  toFun := Subtype.val
  isOpenEmbedding := V.isOpen.isOpenEmbedding_subtypeVal
  isLocalDiffeomorph := isLocalDiffeomorph_subtypeVal M V

/-- Two inclusions into a `d`-manifold whose images meet at a point factor, near that point,
through a common `d`-manifold: inclusions have local pullbacks. -/
theorem exists_comp_eq_comp {U N M : ManifoldWithInclusions.{u} d} (f : U ⟶ M) (g : N ⟶ M)
    (y : N) (hy : Hom.toFun g y ∈ Set.range (Hom.toFun f)) :
    ∃ (V : ManifoldWithInclusions.{u} d) (h : V ⟶ N) (k : V ⟶ U),
      h ≫ g = k ≫ f ∧ y ∈ Set.range (Hom.toFun h) := by
  obtain ⟨u, hu⟩ := hy
  obtain ⟨Φ, hΦu, hΦ⟩ := Hom.isLocalDiffeomorph f u
  let V : Opens N := ⟨Hom.toFun g ⁻¹' Φ.target,
    (Hom.isOpenEmbedding g).continuous.isOpen_preimage _ Φ.open_target⟩
  let k : V → U := fun v ↦ Φ.toPartialEquiv.symm (Hom.toFun g v.1)
  have hfk : ∀ v : V, Hom.toFun f (k v) = Hom.toFun g v.1 := fun v ↦
    (hΦ (Φ.toPartialEquiv.map_target v.2)).trans (Φ.toPartialEquiv.right_inv v.2)
  have hk : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ k := fun v ↦
    IsLocalDiffeomorphAt.comp
      (hf := IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_subtypeVal N V v)
        (hg := Hom.isLocalDiffeomorph g v.1))
      (hg := PartialDiffeomorph.isLocalDiffeomorphAt (φ := Φ.symm) (hx := v.2))
  refine ⟨ofOpens N V, ofOpensHom N V,
    ⟨k, .of_continuous_injective_isOpenMap hk.contMDiff.continuous (fun v w hvw ↦ ?_) hk.isOpenMap,
      hk⟩, ?_, ⟨⟨y, ?_⟩, rfl⟩⟩
  · have h := congrArg (Hom.toFun f) hvw
    exact Subtype.ext ((Hom.isOpenEmbedding g).injective ((hfk v).symm.trans (h.trans (hfk w))))
  · exact Hom.ext (funext fun v ↦ (hfk v).symm)
  · change Hom.toFun g y ∈ Φ.target
    rw [← hu, hΦ hΦu]
    exact Φ.map_source hΦu

/-- A sieve on a `d`-manifold is covering for the open-cover topology exactly when the images of
its inclusions cover the manifold. -/
theorem mem_grothendieckTopology_iff {M : ManifoldWithInclusions.{u} d} (S : Sieve M) :
    S ∈ grothendieckTopology d M ↔
      ∀ x : M, ∃ (N : ManifoldWithInclusions.{u} d) (g : N ⟶ M),
        S g ∧ x ∈ Set.range (Hom.toFun g) := by
  constructor
  · intro hS
    induction hS with
    | of X R hR =>
      intro x
      obtain ⟨N, g, hg, hx⟩ := hR x
      exact ⟨N, g, Sieve.le_generate R N g hg, hx⟩
    | top X => exact fun x ↦ ⟨X, 𝟙 X, trivial, x, rfl⟩
    | pullback X S _ Y f ih =>
      intro y
      obtain ⟨N, g, hg, hx⟩ := ih (Hom.toFun f y)
      obtain ⟨V, h, k, hhk, hy⟩ := exists_comp_eq_comp g f y hx
      refine ⟨V, h, ?_, hy⟩
      change S (h ≫ f)
      rw [hhk]
      exact S.downward_closed hg k
    | transitive X S R _ _ ih₁ ih₂ =>
      intro x
      obtain ⟨N, g, hg, u, rfl⟩ := ih₁ x
      obtain ⟨N', g', hg', u', rfl⟩ := ih₂ hg u
      exact ⟨N', g' ≫ g, hg', u', rfl⟩
  · intro hS
    rw [← Sieve.generate_sieve S]
    exact Precoverage.generate_mem_toGrothendieck hS

/-- The presheaf of continuous maps to a space `X` on the `d`-manifolds: a manifold `M` goes to
the continuous maps `M → X`, an inclusion to the restriction along it. -/
abbrev continuousMaps (d : ℕ) (X : Type u) [TopologicalSpace X] :
    (ManifoldWithInclusions.{u} d)ᵒᵖ ⥤ Type u where
  obj M := C(M.unop, X)
  map g := TypeCat.ofHom fun s ↦
    s.comp ⟨Hom.toFun g.unop, (Hom.isOpenEmbedding g.unop).continuous⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Continuous maps to a space glue along open covers of `d`-manifolds: they form a sheaf for the
open-cover topology. -/
theorem isSheaf_continuousMaps (X : Type u) [TopologicalSpace X] :
    Presieve.IsSheaf (grothendieckTopology d) (continuousMaps d X) := by
  intro M S hS x hx
  rw [mem_grothendieckTopology_iff] at hS
  choose N g hg p hp using hS
  have key : ∀ (U : ManifoldWithInclusions.{u} d) (f : U ⟶ M) (hf : S f) (u : U),
      (x (g (Hom.toFun f u)) (hg _) : C(_, X)) (p (Hom.toFun f u)) = (x f hf : C(U, X)) u := by
    intro U f hf u
    obtain ⟨V, h, k, hhk, v, rfl⟩ := exists_comp_eq_comp (g (Hom.toFun f u)) f u ⟨_, hp _⟩
    have h₁ : (x f hf : C(U, X)) (Hom.toFun h v) =
        (x (g _) (hg _) : C(_, X)) (Hom.toFun k v) :=
      congrArg (fun s : C(V, X) ↦ s v) (hx h k hf (hg _) hhk)
    have h₂ : Hom.toFun k v = p (Hom.toFun f (Hom.toFun h v)) :=
      (Hom.isOpenEmbedding (g _)).injective
        ((congrArg (fun e ↦ Hom.toFun e v) hhk).symm.trans (hp _).symm)
    rw [h₂] at h₁
    exact h₁.symm
  let t : M → X := fun m ↦ (x (g m) (hg m) : C(_, X)) (p m)
  have ht : Continuous t := continuous_iff_continuousAt.2 fun m ↦ by
    rw [← hp m, ← (Hom.isOpenEmbedding (g m)).continuousAt_iff]
    have : t ∘ Hom.toFun (g m) = (x (g m) (hg m) : C(_, X)) := funext fun u ↦ key _ _ (hg m) u
    rw [this]
    exact (x (g m) (hg m) : C(_, X)).continuous.continuousAt
  refine ⟨⟨t, ht⟩, fun U f hf ↦ ContinuousMap.ext fun u ↦ key U f hf u, fun t' ht' ↦ ?_⟩
  refine ContinuousMap.ext fun m ↦ ?_
  have h : t' (Hom.toFun (g m) (p m)) = (x (g m) (hg m) : C(_, X)) (p m) :=
    congrArg (fun s : C(_, X) ↦ s (p m)) (ht' (g m) (hg m))
  rw [hp] at h
  exact h

/-- The `d`-manifolds with a continuous map to a space `X`: the discrete categories on the sets of
continuous maps to `X` form a stack for the open-cover topology. -/
instance isStack_continuousMaps (X : Type u) [TopologicalSpace X] :
    (continuousMaps d X ⋙ typeToCat.{u}).toPseudofunctor'.IsStack (grothendieckTopology d) :=
  Pseudofunctor.isStack_typeToCat_of_isSheaf (isSheaf_continuousMaps X)

end ManifoldWithInclusions
