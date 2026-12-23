/-
Wedge values of nearby factors are nearby.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue

/-!
# Differences of wedge values

If two lists of factors of the same degrees are bounded on a set of vectors and differ there by at
most `η`, their products differ there by at most a multiple of `η`.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_wedgeValue_sub_bound`

This file contains lemmas and auxiliary definitions only.
-/

open Equiv BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Products of nearby bounded factors are nearby.** -/
theorem exists_wedgeValue_sub_bound {J : Type*} (L : List J) (q : J → ℕ) (R : ℝ) (hR : 0 ≤ R)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Set V) (a b : ∀ i, V [⋀^Fin (q i)]→L[ℝ] ℝ) (η : ℝ), 0 ≤ η →
      (∀ i ∈ L, ∀ u : Fin (q i) → V, (∀ j, u j ∈ S) →
        |a i u| ≤ R ∧ |b i u| ≤ R ∧ |a i u - b i u| ≤ η) →
      ∀ w : Fin N → V, (∀ j, w j ∈ S) →
        |wedgeValue (L.map fun i => (⟨q i, a i⟩ : HomForm V)) w -
          wedgeValue (L.map fun i => (⟨q i, b i⟩ : HomForm V)) w| ≤ C * η := by
  induction L generalizing N with
  | nil => exact ⟨0, le_rfl, fun S a b η _ _ w _ => by simp⟩
  | cons i L ih =>
    obtain ⟨C, hC0, hC⟩ := ih (L.map q).sum
    obtain ⟨B, hB0, hB⟩ := exists_wedgeValue_bound (V := V) L q R hR (L.map q).sum
    refine ⟨(((q i).factorial : ℝ) * ((L.map q).sum).factorial)⁻¹ *
      ∑ _σ : Perm (Fin (q i + (L.map q).sum)), (B + R * C),
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
      fun S a b η hη h w hw => ?_⟩
    rw [List.map_cons, List.map_cons]
    by_cases hN : q i + (L.map q).sum = N
    · rw [wedgeValue_cons _ _ (degreeSum_map L q a) hN,
        wedgeValue_cons _ _ (degreeSum_map L q b) hN, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (by positivity), mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun σ _ => ?_)) (by positivity)
      have hσ : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
      rw [← mul_sub, abs_mul, hσ, one_mul]
      set u := w ∘ Fin.cast hN ∘ σ ∘ Fin.castAdd (L.map q).sum
      set u' := w ∘ Fin.cast hN ∘ σ ∘ Fin.natAdd (q i)
      set x := wedgeValue (L.map fun j => (⟨q j, a j⟩ : HomForm V)) u'
      set y := wedgeValue (L.map fun j => (⟨q j, b j⟩ : HomForm V)) u'
      obtain ⟨-, hb, hab⟩ := h i (List.mem_cons_self ..) u fun j => hw _
      have hx : |x| ≤ B := hB S a (fun j hj u hu => (h j (List.mem_cons_of_mem i hj) u hu).1) _
        fun j => hw _
      have hxy : |x - y| ≤ C * η := hC S a b η hη (fun j hj => h j (List.mem_cons_of_mem i hj)) _
        fun j => hw _
      calc |a i u * x - b i u * y| = |(a i u - b i u) * x + b i u * (x - y)| := by ring_nf
        _ ≤ η * B + R * (C * η) := (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul hab hx (abs_nonneg _) hη)
              (mul_le_mul hb hxy (abs_nonneg _) hR))
        _ = (B + R * C) * η := by ring
    · rw [wedgeValue_of_degree_ne _ (by rw [degreeSum, degreeSum_map]; exact hN),
        wedgeValue_of_degree_ne _ (by rw [degreeSum, degreeSum_map]; exact hN), sub_zero, abs_zero]
      positivity

end QuantisationTheory.BVBFV.ClusterLimit
