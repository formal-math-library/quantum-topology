/-
Duals of filtered modules over a Hopf algebra.
-/
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Tilting.Filtration
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Duals of filtered modules over a Hopf algebra

Let `A` be a Hopf algebra over a commutative ring `k` with antipode `S`.  The dual of an
`A`-module `V` is an `A`-module by `(a • φ) v = φ (S a • v)`.  When `k` is a field and `V` has a
filtration whose successive quotients are members of a family `W i`, the dual of `V` has a
filtration whose successive quotients are the duals of members of the family, in the reverse
order: the step `N ≤ N'` of `V` gives the step `N'^⊥ ≤ N^⊥` between the spaces of functionals
vanishing on `N'` and on `N`, and `N^⊥ / N'^⊥` is the dual of `N' / N`.

## Main definitions

* `Tilting.dualModule k A V`: the `A`-module structure of the dual space of `V`.
* `Tilting.dualAnnihilator k A N`: the submodule of functionals vanishing on a submodule `N`.

## Main results

* `Tilting.HasFiltration.dual`: the dual of a filtered module is filtered by the duals.
-/

namespace Tilting

open Hopf HopfAlgebra

section CommRing

variable (k : Type*) [CommRing k] (A : Type*) [Ring A] [HopfAlgebra k A]
  (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- The dual of a module `V` over a Hopf algebra `A` over `k`: the `k`-linear functionals on
`V`, on which `a` sends a functional `φ` to `v ↦ φ (S a • v)`, for the antipode `S`. -/
@[reducible] noncomputable def dualModule : Module A (Module.Dual k V) :=
  Module.compHom _ (dualRep (Algebra.lsmul k k V)).toRingHom

attribute [local instance] dualModule

variable {V}

/-- In the dual module, `(a • φ) v = φ (S a • v)`. -/
theorem dualModule_smul_apply (a : A) (φ : Module.Dual k V) (v : V) :
    (a • φ) v = φ (antipode k a • v) := rfl

/-- The functionals on `V` that vanish on a submodule `N` form a submodule of the dual
module. -/
def dualAnnihilator (N : Submodule A V) : Submodule A (Module.Dual k V) where
  carrier := {φ | ∀ v ∈ N, φ v = 0}
  add_mem' := fun {φ ψ} hφ hψ v hv => by
    rw [LinearMap.add_apply, hφ v hv, hψ v hv, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a φ hφ v hv => by
    rw [dualModule_smul_apply]
    exact hφ _ (N.smul_mem _ hv)

variable {k A}

theorem mem_dualAnnihilator {N : Submodule A V} {φ : Module.Dual k V} :
    φ ∈ dualAnnihilator k A N ↔ ∀ v ∈ N, φ v = 0 := Iff.rfl

/-- Only the zero functional vanishes on the whole module. -/
theorem dualAnnihilator_top : dualAnnihilator k A (⊤ : Submodule A V) = ⊥ := by
  ext φ
  rw [mem_dualAnnihilator, Submodule.mem_bot]
  exact ⟨fun h => LinearMap.ext fun v => h v Submodule.mem_top, fun h v _ => by rw [h]; rfl⟩

/-- Every functional vanishes on the zero submodule. -/
theorem dualAnnihilator_bot : dualAnnihilator k A (⊥ : Submodule A V) = ⊤ := by
  ext φ
  rw [mem_dualAnnihilator]
  refine ⟨fun _ => Submodule.mem_top, fun _ v hv => ?_⟩
  rw [(Submodule.mem_bot A).1 hv, map_zero]

/-- A larger submodule has a smaller annihilator. -/
theorem dualAnnihilator_anti {N N' : Submodule A V} (h : N ≤ N') :
    dualAnnihilator k A N' ≤ dualAnnihilator k A N :=
  fun _ hφ v hv => hφ v (h hv)

end CommRing

section Field

variable {k : Type*} [Field k] {A : Type*} [Ring A] [HopfAlgebra k A]
  {V : Type*} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  [∀ i, Module A (W i)] [∀ i, IsScalarTower k A (W i)]

attribute [local instance] dualModule

/-- A filtration step `N ≤ N'` of `V` with quotient `W i` gives the filtration step
`N'^⊥ ≤ N^⊥` of the dual of `V`, with quotient the dual of `W i`. -/
theorem IsFiltrationStep.dual {N N' : Submodule A V} (h : IsFiltrationStep W N N') :
    IsFiltrationStep (fun i => Module.Dual k (W i)) (dualAnnihilator k A N')
      (dualAnnihilator k A N) := by
  obtain ⟨hle, i, ⟨e⟩⟩ := h
  refine ⟨dualAnnihilator_anti hle, i, ?_⟩
  -- the projection of `N'` onto `W i`, with kernel `N`
  let π : N' →ₗ[A] W i := e.toLinearMap ∘ₗ (N.submoduleOf N').mkQ
  have hπ : Function.Surjective π := e.surjective.comp (Submodule.mkQ_surjective _)
  have hker : ∀ x : N', π x = 0 ↔ (x : V) ∈ N := fun x => by
    change e ((N.submoduleOf N').mkQ x) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  -- a `k`-linear section of the projection and a `k`-linear retraction onto `N'`
  obtain ⟨s, hs⟩ := (π.restrictScalars k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hπ)
  have hs' : ∀ w, π (s w) = w := fun w => LinearMap.congr_fun hs w
  obtain ⟨r, hr⟩ := (N'.subtype.restrictScalars k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 N'.injective_subtype)
  have hr' : ∀ x : N', r (x : V) = x := fun x => LinearMap.congr_fun hr x
  have key : ∀ φ ∈ dualAnnihilator k A N, ∀ x : N', φ (x : V) = φ (s (π x) : V) := by
    intro φ hφ x
    have h0 : ((x - s (π x) : N') : V) ∈ N := by
      rw [← hker, map_sub, hs', sub_self]
    have := hφ _ h0
    rwa [Submodule.coe_sub, map_sub, sub_eq_zero] at this
  -- restriction of functionals, read on `W i` through the section
  let g : dualAnnihilator k A N →ₗ[A] Module.Dual k (W i) :=
    { toFun := fun φ => φ.1 ∘ₗ (N'.subtype.restrictScalars k) ∘ₗ s
      map_add' := fun φ ψ => rfl
      map_smul' := fun a φ => by
        refine LinearMap.ext fun w => ?_
        change φ.1 (antipode k a • (s w : V)) = φ.1 ((s (antipode k a • w) : N') : V)
        have h1 := key φ.1 φ.2 (antipode k a • s w)
        rw [map_smul, hs'] at h1
        exact h1 }
  have hg : ∀ (φ : dualAnnihilator k A N) (w : W i), g φ w = φ.1 (s w : V) := fun _ _ => rfl
  have hsurj : Function.Surjective g := by
    intro ψ
    have hmem : ψ ∘ₗ π.restrictScalars k ∘ₗ r ∈ dualAnnihilator k A N := by
      intro v hv
      change ψ (π (r v)) = 0
      have : r v = ⟨v, hle hv⟩ := hr' ⟨v, hle hv⟩
      rw [this, (hker _).2 hv, map_zero]
    refine ⟨⟨_, hmem⟩, LinearMap.ext fun w => ?_⟩
    rw [hg]
    change ψ (π (r (s w : V))) = ψ w
    rw [hr', hs']
  have hkerg : LinearMap.ker g =
      (dualAnnihilator k A N').submoduleOf (dualAnnihilator k A N) := by
    ext φ
    rw [LinearMap.mem_ker]
    change g φ = 0 ↔ φ.1 ∈ dualAnnihilator k A N'
    rw [mem_dualAnnihilator]
    constructor
    · intro h0 v hv
      rw [show φ.1 v = φ.1 ((⟨v, hv⟩ : N') : V) from rfl, key φ.1 φ.2, ← hg, h0]
      rfl
    · intro h0
      refine LinearMap.ext fun w => ?_
      rw [hg]
      exact h0 _ (s w).2
  exact ⟨(Submodule.quotEquivOfEq _ _ hkerg.symm).trans (g.quotKerEquivOfSurjective hsurj)⟩

/-- The dual of a module with a filtration with subquotients in a family `W` has a filtration
with subquotients in the family of the duals of the `W i`. -/
theorem HasFiltration.dual (h : HasFiltration A W V) :
    HasFiltration A (fun i => Module.Dual k (W i)) (Module.Dual k V) := by
  rw [hasFiltration_iff_reflTransGen] at h ⊢
  have h1 : Relation.ReflTransGen
      (Function.swap (IsFiltrationStep (fun i => Module.Dual k (W i))))
      (dualAnnihilator k A (⊥ : Submodule A V)) (dualAnnihilator k A (⊤ : Submodule A V)) :=
    Relation.ReflTransGen.lift
      (p := Function.swap (IsFiltrationStep (fun i => Module.Dual k (W i))))
      (dualAnnihilator k A) (fun _ _ h' => IsFiltrationStep.dual h') _ _ h
  rw [Relation.reflTransGen_swap, dualAnnihilator_top, dualAnnihilator_bot] at h1
  exact h1

end Field

end Tilting
