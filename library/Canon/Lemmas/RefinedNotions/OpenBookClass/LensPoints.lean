/-
The multiplicities of a lens at the points between the turns of the returning longitude.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.LensDisc

/-!
# The lens at the points between the turns

The lens of a radius in the first turn covers the point before which the returning longitude has `m`
turns and a half left exactly `m` times.

## Main results

* `RefinedNotions.OpenBookClass.lensMultiplicity_bumpPoint`: the multiplicities.
-/

open Set FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open scoped Manifold Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {F : WindingFrame S d} {n m : ℕ} {v : ℝ}

/-- **The multiplicities of a lens** at the points between the turns. -/
theorem lensMultiplicity_bumpPoint (hv : v ∈ Ioo (0 : ℝ) 1) (hm : m < n) :
    lensMultiplicity F n (F.s₀ - 2 * π * v) (F.bumpPoint n m) = m := by
  obtain ⟨ht, htm⟩ := bumpPoint_height hm
  have hπ := Real.two_pi_pos
  have ht1 : |returnHeight n (m + 1 / 2)| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hinj : Function.Injective fun j : ℕ =>
      (F.s₀ - (j + 1) * (2 * π), returnHeight n (m + 1 / 2)) := fun j j' h => by
    have h1 := (Prod.ext_iff.1 h).1
    simp only at h1
    have h2 : ((j : ℝ) - j') * (2 * π) = 0 := by linarith
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hπ.ne')
  have h : {q ∈ lensRegion F n (F.s₀ - 2 * π * v) | F.band F.μ q = F.bumpPoint n m} =
      (fun j : ℕ => (F.s₀ - (j + 1) * (2 * π), returnHeight n (m + 1 / 2))) ''
        (Finset.range m : Set ℕ) := by
    refine subset_antisymm ?_ ?_
    · rintro ⟨s, t⟩ ⟨⟨h1, h2, h3⟩, h4⟩
      obtain ⟨h5, k, h6⟩ := (F.isBand F.μ).injective _ _ h1 ht1 h4
      simp only at h1 h2 h3 h5 h6
      subst h5
      rw [bumpShift, htm] at h2
      have h7 : (k : ℝ) < 0 := by nlinarith [hv.1]
      have h8 : (-(m : ℝ) - 1 / 2) < k := by nlinarith
      have h9 : k < 0 := by exact_mod_cast h7
      have h10 : -(m : ℤ) - 1 < k := by
        have : ((-(m : ℤ) - 1 : ℤ) : ℝ) < k := by push_cast; linarith
        exact_mod_cast this
      refine ⟨(-k - 1).toNat, ?_, ?_⟩
      · rw [Finset.coe_range, mem_Iio]
        omega
      · have : (((-k - 1).toNat : ℕ) : ℝ) = -k - 1 := by
          have : (((-k - 1).toNat : ℕ) : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        simp only [this, Prod.mk.injEq, and_true]
        linarith
    · rintro _ ⟨j, hj, rfl⟩
      rw [Finset.coe_range, mem_Iio] at hj
      have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      refine ⟨⟨ht1, ?_, ?_⟩, ?_⟩
      · simp only [bumpShift, htm]
        nlinarith
      · simp only
        nlinarith [hv.2, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      · have hp : Function.Periodic (fun s => F.band F.μ (s, returnHeight n (m + 1 / 2))) (2 * π) :=
          fun s => (F.isBand F.μ).periodic s _
        have := hp.sub_nat_mul_eq (x := F.s₀) (j + 1)
        push_cast at this
        exact this
  rw [lensMultiplicity, h, ncard_image_of_injective _ hinj, ncard_coe_finset, Finset.card_range]

end RefinedNotions.OpenBookClass

end
