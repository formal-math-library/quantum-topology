/-
Complexes with a discrete gradient field that has one critical cell.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.WellFounded

/-!
# Gradient fields with one critical cell

Let `D` be a differential on the free module on a set of cells. The pairs `a` of a gradient field
match a cell `up a` with a cell `low a` that has an invertible coefficient in `D (up a)`, and all
cells but one, `t`, are matched. If the rank decreases from `a` to the other pairs whose lower cell
occurs in `D (up a)`, every cycle is a boundary plus a multiple of `t`.

## Main results

* `StatementNotions.OpenModuli.exists_eq_add_of_gradient`.
-/

namespace StatementNotions.OpenModuli

open Finsupp

variable {K X A W : Type*} [CommRing K] [PartialOrder W] {D : (X →₀ K) →ₗ[K] X →₀ K}
  {low up : A → X} {r : A → W}

/-- Modulo boundaries every chain vanishes on the lower cells. -/
theorem exists_eq_add_of_rank [WellFoundedLT W] (hu : ∀ a, IsUnit (D (single (up a) 1) (low a)))
    (hr : ∀ a a', a' ≠ a → D (single (up a) 1) (low a') ≠ 0 → r a' < r a) (z : X →₀ K) :
    ∃ v w, (∀ a, v (low a) = 0) ∧ z = v + D w := by
  let V : Submodule K (X →₀ K) :=
    { carrier := {v | ∀ a, v (low a) = 0}
      add_mem' := fun hv hw a => by rw [add_apply, hv a, hw a, add_zero]
      zero_mem' := fun _ => rfl
      smul_mem' := fun c v hv a => by rw [smul_apply, hv a, smul_zero] }
  have hV : ∀ x, (∀ a, low a ≠ x) → single x (1 : K) ∈ V := fun x hx a => single_eq_of_ne (hx a)
  have key : ∀ n : W, ∀ a, r a = n → single (low a) (1 : K) ∈ V ⊔ LinearMap.range D := by
    intro n
    induction n using WellFoundedLT.induction with
    | _ n ih =>
      rintro a rfl
      obtain ⟨c, hc⟩ := hu a
      set g := D (single (up a) 1) with hg
      have h1 : g - single (low a) (g (low a)) ∈ V ⊔ LinearMap.range D := by
        rw [← sum_single (g - single (low a) (g (low a)))]
        refine Submodule.sum_mem _ fun x hx => ?_
        rw [← mul_one ((g - single (low a) (g (low a))) x), ← smul_eq_mul, ← smul_single]
        refine Submodule.smul_mem _ _ ?_
        have hxa : x ≠ low a := by
          rintro rfl
          simp at hx
        by_cases hxL : ∃ a', low a' = x
        · obtain ⟨a', rfl⟩ := hxL
          refine ih (r a') (hr a a' (by rintro rfl; exact hxa rfl) ?_) a' rfl
          rw [← hg]
          simpa [single_apply, hxa.symm] using hx
        · exact Submodule.mem_sup_left (hV x fun a' ha' => hxL ⟨a', ha'⟩)
      have h2 : single (low a) (g (low a)) ∈ V ⊔ LinearMap.range D := by
        rw [← sub_sub_cancel g (single (low a) (g (low a)))]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨_, rfl⟩) h1
      have := Submodule.smul_mem _ ((c⁻¹ : Kˣ) : K) h2
      rwa [smul_single, ← hc, smul_eq_mul, Units.inv_mul] at this
  have : z ∈ V ⊔ LinearMap.range D := by
    rw [← sum_single z]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← mul_one (z x), ← smul_eq_mul, ← smul_single]
    refine Submodule.smul_mem _ _ ?_
    by_cases hx : ∃ a, low a = x
    · obtain ⟨a, rfl⟩ := hx
      exact key _ a rfl
    · exact Submodule.mem_sup_left (hV x fun a ha => hx ⟨a, ha⟩)
  obtain ⟨v, hv, _, ⟨w, rfl⟩, h⟩ := Submodule.mem_sup.1 this
  exact ⟨v, w, hv, h.symm⟩

/-- A complex with a gradient field that has one critical cell has no other cycles than boundaries
and multiples of the critical cell. -/
theorem exists_eq_add_of_gradient [WellFoundedLT W] (hD : ∀ w, D (D w) = 0) {t : X}
    (ht : D (single t 1) = 0) (hu : ∀ a, IsUnit (D (single (up a) 1) (low a)))
    (hr : ∀ a a', a' ≠ a → D (single (up a) 1) (low a') ≠ 0 → r a' < r a)
    (hL : ∀ x, x ≠ t → (∃ a, low a = x) ∨ ∃ a, up a = x) {z : X →₀ K} (hz : D z = 0) :
    ∃ w c, z = D w + single t c := by
  classical
  obtain ⟨v, w, hv, rfl⟩ := exists_eq_add_of_rank hu hr z
  rw [map_add, hD, add_zero] at hz
  suffices h : v = single t (v t) from ⟨w, v t, by rw [add_comm, ← h]⟩
  ext x
  rw [single_apply]
  split_ifs with hx
  · rw [hx]
  by_contra hvx
  have hne : ∀ x ∈ v.support.erase t, ∃ a, up a = x := fun x hx =>
    (hL x (Finset.ne_of_mem_erase hx)).resolve_left fun ⟨a, ha⟩ =>
      mem_support_iff.1 (Finset.mem_of_mem_erase hx) (ha ▸ hv a)
  have hmem : x ∈ v.support.erase t :=
    Finset.mem_erase.2 ⟨fun e => hx e.symm, mem_support_iff.2 hvx⟩
  obtain ⟨a₀, -⟩ := hne x hmem
  have : Nonempty A := ⟨a₀⟩
  choose! a haμ using hne
  obtain ⟨y, hy, hmax⟩ := (v.support.erase t).exists_maximalFor (fun x => r (a x)) ⟨x, hmem⟩
  have hsum : D v (low (a y)) = ∑ x ∈ v.support, v x * D (single x 1) (low (a y)) := by
    conv_lhs => rw [← sum_single v]
    rw [Finsupp.sum, map_sum, finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_one (v x), ← smul_eq_mul, ← smul_single, map_smul, smul_apply, smul_eq_mul,
      smul_eq_mul, mul_one]
  rw [hz, Finset.sum_eq_single y] at hsum
  · have hu' := hu (a y)
    rw [haμ y hy] at hu'
    exact mem_support_iff.1 (Finset.mem_of_mem_erase hy)
      ((hu'.mul_left_eq_zero (a := v y)).1 hsum.symm)
  · intro x hx hxy
    by_cases hxt : x = t
    · rw [hxt, ht, coe_zero, Pi.zero_apply, mul_zero]
    have hx' := Finset.mem_erase.2 ⟨hxt, hx⟩
    by_contra h0
    have h1 := hr (a x) (a y) (by
      intro e
      rw [← haμ x hx', ← haμ y hy, e] at hxy
      exact hxy rfl) (by
      rw [haμ x hx']
      exact right_ne_zero_of_mul h0)
    exact h1.not_ge (hmax hx' h1.le)
  · exact fun h => (h (Finset.mem_of_mem_erase hy)).elim

end StatementNotions.OpenModuli
