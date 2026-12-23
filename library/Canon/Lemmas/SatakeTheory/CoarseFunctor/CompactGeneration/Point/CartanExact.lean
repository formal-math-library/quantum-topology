import Canon.ClassicalLanglands.LieRinehartDeRham
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.SlotOperators
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exactness of the Chevalley–Eilenberg complex by Cartan's formula

The Lie derivative along an element `ξ` of a Lie–Rinehart ring is homotopic to zero on the forms
with values in a flat connection.  So if it is bijective on a family of subgroups of forms that
contraction with `ξ` respects, closed forms in the family are differentials of forms in it.

## Main results

* `SatakeTheory.CoarseFunctor.Point.lieDeriv_apply`: the Lie derivative as a formula on tuples.
* `SatakeTheory.CoarseFunctor.Point.exists_diff_eq`: closed forms are exact.
-/

universe u v w

open ClassicalLanglands ClassicalLanglands.DeRhamForm

namespace SatakeTheory.CoarseFunctor.Point

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N]

/-- The Lie derivative of a form, on a tuple. -/
theorem lieDeriv_apply (ξ : L) : ∀ (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N) (x : Fin p → L),
    lieDeriv p ξ θ x = ⁅ξ, θ x⁆ - ∑ i, θ (Function.update x i ⁅ξ, x i⁆)
  | 0, θ, x => by
    rw [Subsingleton.elim x ![], lieDeriv_zero_apply, Finset.univ_eq_empty, Finset.sum_empty,
      sub_zero]
  | p + 1, θ, x => by
    rw [← Fin.cons_self_tail x]
    have h := DFunLike.congr_fun (curryLeft_lieDeriv p ξ (x 0) θ) (Fin.tail x)
    refine h.trans ?_
    rw [AlternatingMap.sub_apply, lieDeriv_apply ξ p, Fin.sum_univ_succ, Fin.update_cons_zero,
      Fin.cons_zero]
    simp only [Fin.cons_succ, ← Fin.cons_update]
    change _ - (∑ i, θ (Matrix.vecCons (x 0) (Function.update (Fin.tail x) i ⁅ξ, Fin.tail x i⁆))) -
      θ (Matrix.vecCons ⁅ξ, x 0⁆ (Fin.tail x)) = _
    rw [sub_sub, add_comm (θ _)]
    rfl

/-- The forms of degree `p` with values in a submodule. -/
def formsInto (p : ℕ) (N' : Submodule A N) : AddSubgroup (L [⋀^Fin p]→ₗ[A] N) where
  carrier := {θ | ∀ x, θ x ∈ N'}
  zero_mem' _ := N'.zero_mem
  add_mem' h h' x := N'.add_mem (h x) (h' x)
  neg_mem' h x := N'.neg_mem (h x)

/-- **A closed form is exact** when the Lie derivative along some `ξ` is injective on forms and
carries the forms with values in a submodule onto themselves.  A primitive takes values in the
submodule too. -/
theorem exists_diff_eq {ξ : L} {N' : Submodule A N}
    (hinj : ∀ p, Function.Injective (lieDeriv (A := A) (N := N) p ξ))
    (hsurj : ∀ p, ∀ θ ∈ formsInto (L := L) p N', ∃ θ' ∈ formsInto p N', lieDeriv p ξ θ' = θ)
    {p : ℕ} {θ : L [⋀^Fin (p + 1)]→ₗ[A] N} (hθ : θ ∈ formsInto (p + 1) N')
    (hd : diff (p + 1) θ = 0) : ∃ θ' ∈ formsInto p N', diff p θ' = θ := by
  obtain ⟨η, hη, rfl⟩ := hsurj _ θ hθ
  have hdη : diff (p + 1) η = 0 := hinj (p + 1 + 1) (by rw [lieDeriv_diff, hd, map_zero])
  refine ⟨η.curryLeft ξ, fun x => hη _, ?_⟩
  have h := curryLeft_diff p ξ η
  rw [hdη, AlternatingMap.curryLeft_zero, LinearMap.zero_apply] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- **A closed form of degree zero vanishes** when the Lie derivative along some `ξ` is
injective. -/
theorem eq_zero_of_diff_eq_zero {ξ : L}
    (hinj : Function.Injective (lieDeriv (A := A) (N := N) 0 ξ)) {θ : L [⋀^Fin 0]→ₗ[A] N}
    (hd : diff 0 θ = 0) : θ = 0 := by
  refine hinj ?_
  rw [map_zero, ← curryLeft_diff_zero, hd, AlternatingMap.curryLeft_zero, LinearMap.zero_apply]

end SatakeTheory.CoarseFunctor.Point
