/-
Families of complex structures up to isotopy, with the action of the mapping class group.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Structures
import Mathlib.CategoryTheory.Action.Basic

/-!
# The Teichmüller space of a surface with open boundaries

The families of complex structures on a surface with open boundaries, up to isomorphisms that are
isotopic to the identity relative to the collars, are a simplicial set. The mapping class group of
the surface acts on it.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.teichmuller`: the simplicial set.
* `StatementNotions.OpenModuli.SurfaceFamily.MappingClassGroup`: the group.
* `StatementNotions.OpenModuli.SurfaceFamily.teichmullerAction`: the action.
-/

open ChainFactorization Set Function Topology Manifold CategoryTheory Opposite Simplicial
open StableMappingClass.EarleEells
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

attribute [local instance] inhabitedExtendedSimplex

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ}

/-- The diffeomorphisms of a surface that respect orientations, labels and collars. -/
def diffeomorphisms (Y : SurfaceFamily α β 0) : Subgroup (Equiv.Perm Y.carrier) where
  carrier := {γ | IsSmoothIso Y Y fun _ => γ}
  one_mem' := .refl Y
  mul_mem' h h' := h'.trans h
  inv_mem' {γ} h := h.symm fun _ => γ.symm_apply_apply

variable {Y : SurfaceFamily α β 0}

/-- The diffeomorphisms fix the collars. -/
theorem apply_eq_of_mem_collars {γ : Equiv.Perm Y.carrier} (hγ : γ ∈ Y.diffeomorphisms)
    {x : Y.carrier} (hx : x ∈ Y.collars) : γ x = x := by
  rcases hx with hx | hx
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
    exact IsSmoothIso.incoming hγ i default z
  · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hx
    exact IsSmoothIso.outgoing hγ j default z

/-- The diffeomorphisms as constant families. -/
theorem isSmoothIso_of_mem {γ : Equiv.Perm Y.carrier} (hγ : γ ∈ Y.diffeomorphisms)
    (J J' : Y.Structures n) : IsSmoothIso (family J) (family J') fun _ => γ :=
  IsSmoothIso.const hγ J J'

/-- The diffeomorphisms that are isotopic to the identity relative to the collars. -/
abbrev isotopies (Y : SurfaceFamily α β 0) : Subgroup Y.diffeomorphisms :=
  (isotopyGroup (𝓡∂ 2) Y.collars).subgroupOf Y.diffeomorphisms

/-- Families of diffeomorphisms are conjugated. -/
theorem exists_conj (γ : Y.diffeomorphisms) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : Move (𝓡∂ 2) P Y.carrier) : ∃ G : Move (𝓡∂ 2) P Y.carrier,
      ∀ p x, G.toFun (p, x) = γ.1 (F.toFun (p, γ.1.symm x)) := by
  obtain ⟨G, hG, -⟩ := F.exists_implant (I := 𝓡∂ 2) γ.1.injective
    (IsEmbeddingFamily.isLocalDiffeomorph_apply γ.2.isEmbeddingFamily default)
  exact ⟨G, fun p x => by rw [← hG, γ.1.apply_symm_apply]⟩

theorem conj_mem_isotopyGroup (γ : Y.diffeomorphisms) {φ : Equiv.Perm Y.carrier}
    (hφ : φ ∈ isotopyGroup (𝓡∂ 2) Y.collars) :
    γ.1 * φ * γ.1⁻¹ ∈ isotopyGroup (𝓡∂ 2) Y.collars := by
  obtain ⟨F, h0, h1, hK⟩ := hφ
  obtain ⟨G, hG⟩ := exists_conj γ F
  refine ⟨G, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · rw [hG, h0, γ.1.apply_symm_apply]
  · rw [hG, h1]
    rfl
  · have e : γ.1.symm x = x := γ.1.symm_apply_eq.2 (apply_eq_of_mem_collars γ.2 hx).symm
    rw [hG, e, hK t x hx, apply_eq_of_mem_collars γ.2 hx]

instance (Y : SurfaceFamily α β 0) : Y.isotopies.Normal :=
  ⟨fun _ hφ γ => conj_mem_isotopyGroup γ hφ⟩

/-- The mapping class group of a surface. -/
abbrev MappingClassGroup (Y : SurfaceFamily α β 0) : Type := Y.diffeomorphisms ⧸ Y.isotopies

/-- Two families of complex structures are equivalent if a family of diffeomorphisms isotopic to the
identity relative to the collars is an isomorphism of the families of surfaces. -/
def teichmullerSetoid (Y : SurfaceFamily α β 0) (n : ℕ) : Setoid (Y.Structures n) where
  r J J' := ∃ φ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) Y.collars,
    (smoothIsotopyGroup (𝓡∂ 2) Y.collars).IsSimplex φ ∧
      IsIso (family J) (family J') fun b x => (φ b).1 x
  iseqv :=
    { refl := fun J => ⟨1, (smoothIsotopyGroup (𝓡∂ 2) Y.collars).one, .refl _⟩
      symm := fun {J J'} ⟨φ, hφ, h⟩ => by
        obtain ⟨ψ, hψ, h1, -⟩ := h.exists_symm
        refine ⟨φ⁻¹, hφ.inv, ?_⟩
        have e : ψ = fun b x => ((φ⁻¹) b).1 x := funext fun b => funext fun x => by
          obtain ⟨x, rfl⟩ := (φ b).1.surjective x
          exact (h1 b x).trans ((φ b).1.symm_apply_apply x).symm
        exact e ▸ hψ
      trans := fun ⟨φ, hφ, h⟩ ⟨ψ, hψ, h'⟩ => ⟨ψ * φ, hψ.mul hφ, h.trans h'⟩ }

/-- The pullback of a family of complex structures. -/
def Structures.comap (θ : Fin (m + 1) → Fin (n + 1)) (J : Y.Structures n) : Y.Structures m :=
  ⟨_, J.2.comap θ⟩

/-- The families of complex structures on a surface with open boundaries, up to isomorphisms that
are isotopic to the identity relative to the collars. -/
def teichmuller (Y : SurfaceFamily α β 0) : SSet.{0} where
  obj d := Quotient (Y.teichmullerSetoid d.unop.len)
  map θ := ↾(Quotient.map (Structures.comap θ.unop.toOrderHom) fun J J' ⟨φ, hφ, h⟩ =>
    ⟨fun b => φ (ExtendedSimplex.map θ.unop.toOrderHom b), by
      rw [← extSimplexMap_eq]
      exact hφ.map _, h.comap θ.unop.toOrderHom⟩)
  map_id d := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (Subtype.ext (funext fun b =>
        congrArg x.1 (simplexMap_id b)))
  map_comp θ θ' := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (Subtype.ext (funext fun b =>
        congrArg x.1 (simplexMap_comp (⇑θ.unop.toOrderHom) (⇑θ'.unop.toOrderHom) b)))

/-- The action of a diffeomorphism on families of complex structures. -/
def Structures.map (γ : Y.diffeomorphisms) (J : Y.Structures n) : Y.Structures n :=
  pullStructures (isSmoothIso_of_mem (γ⁻¹).2 default J)

theorem isIso_map (γ : Y.diffeomorphisms) (J : Y.Structures n) :
    IsIso (family J) (family (J.map γ)) fun _ x => γ.1 x := by
  obtain ⟨ψ, hψ, h, -⟩ := (isIso_pullStructures (isSmoothIso_of_mem (γ⁻¹).2 default J)).exists_symm
  have e : ψ = fun _ x => γ.1 x := funext fun b => funext fun x => by
    have h1 := h b (γ.1 x)
    rwa [show (γ⁻¹).1 (γ.1 x) = x from γ.1.symm_apply_apply x] at h1
  exact e ▸ hψ

/-- An element of the group is a constant family. -/
theorem isSimplex_const {K : Set Y.carrier} (φ : isotopyGroup (𝓡∂ 2) K) :
    (smoothIsotopyGroup (𝓡∂ 2) K).IsSimplex fun _ : ExtendedSimplex n => φ := by
  obtain ⟨F, -, h1, -⟩ := φ.2
  exact ⟨F.comap (fun _ => 1) contDiff_const, fun _ => h1⟩

/-- Families of complex structures are equivalent if a diffeomorphism isotopic to the identity
carries one to the other. -/
theorem teichmullerSetoid_of_isIso {J J' : Y.Structures n} {φ : Equiv.Perm Y.carrier}
    (hφ : φ ∈ isotopyGroup (𝓡∂ 2) Y.collars) (h : IsIso (family J) (family J') fun _ x => φ x) :
    Y.teichmullerSetoid n J J' := ⟨fun _ => ⟨φ, hφ⟩, isSimplex_const _, h⟩

theorem teichmullerSetoid_map (γ : Y.diffeomorphisms) {J J' : Y.Structures n}
    (h : Y.teichmullerSetoid n J J') : Y.teichmullerSetoid n (J.map γ) (J'.map γ) := by
  obtain ⟨φ, ⟨F, hF⟩, h⟩ := h
  obtain ⟨G, hG⟩ := exists_conj γ F
  refine ⟨fun b => ⟨_, conj_mem_isotopyGroup γ (φ b).2⟩, ⟨G, fun v x => ?_⟩, ?_⟩
  · rw [hG, hF]
    rfl
  · exact (((isIso_map γ J).symm fun _ => γ.1.symm_apply_apply).trans h).trans (isIso_map γ J')

/-- The action of a diffeomorphism on the Teichmüller space. -/
def teichmullerMap (γ : Y.diffeomorphisms) : Y.teichmuller ⟶ Y.teichmuller where
  app d := ↾(Quotient.map (Structures.map γ) fun _ _ => teichmullerSetoid_map γ)
  naturality d d' θ := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => rfl

/-- The action of the mapping class group on the Teichmüller space. -/
def teichmullerAction (Y : SurfaceFamily α β 0) : Action SSet.{0} Y.MappingClassGroup where
  V := Y.teichmuller
  ρ := QuotientGroup.lift Y.isotopies
    { toFun := teichmullerMap
      map_one' := by
        refine SSet.hom_ext fun d => ?_
        ext x
        induction x using Quotient.inductionOn with
        | h x => exact (Quotient.sound (s := Y.teichmullerSetoid _)
            (teichmullerSetoid_of_isIso (one_mem _) (isIso_map 1 x))).symm
      map_mul' γ γ' := by
        refine SSet.hom_ext fun d => ?_
        ext x
        induction x using Quotient.inductionOn with
        | h x =>
          refine Quotient.sound (s := Y.teichmullerSetoid _)
            (teichmullerSetoid_of_isIso (one_mem _) ?_)
          have h := (((isIso_map (γ * γ') x).symm fun _ => (γ * γ').1.symm_apply_apply).trans
            (isIso_map γ' x)).trans (isIso_map γ (x.map γ'))
          have e : ∀ y, γ.1 (γ'.1 ((γ * γ').1.symm y)) = y := fun y => (γ * γ').1.apply_symm_apply y
          simp only [Function.comp_def, e] at h
          exact h } fun γ hγ => by
        refine SSet.hom_ext fun d => ?_
        ext x
        induction x using Quotient.inductionOn with
        | h x => exact (Quotient.sound (s := Y.teichmullerSetoid _)
            (teichmullerSetoid_of_isIso hγ (isIso_map γ x))).symm

end StatementNotions.OpenModuli.SurfaceFamily

end
