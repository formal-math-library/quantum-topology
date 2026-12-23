/-
Products of powers over the levels of a function into an ordered group.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Pi

/-!
# Level sets in an ordered group

For exponents of total sum zero whose sum over every upper level set of `a` is not positive, the
product `∏ a i ^ θ i` is at most one, and less than one if the sums over the proper level sets
are negative and `a` is not constant.  This is the numerical criterion of stability.

## Main results

* `ShortProofs.QuiverStability.prod_zpow_le_one`, `prod_zpow_lt_one`.
-/

namespace ShortProofs.QuiverStability

variable {ι Γ : Type*} [Fintype ι] [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]

omit [Fintype ι] [LinearOrder Γ] [IsOrderedMonoid Γ] in
/-- A product of powers of one element is its power by the sum of the exponents. -/
theorem prod_zpow_eq_zpow_sum (s : Finset ι) (g : Γ) (θ : ι → ℤ) :
    ∏ i ∈ s, g ^ θ i = g ^ ∑ i ∈ s, θ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-- The two estimates together, by induction on the number of levels. -/
theorem prod_zpow_levels (θ : ι → ℤ) (h0 : ∑ i, θ i = 0) (a : ι → Γ)
    (h : ∀ γ, ∑ i with γ ≤ a i, θ i ≤ 0) :
    ∏ i, a i ^ θ i ≤ 1 ∧
      ((∀ γ, (∃ i, γ ≤ a i) → (∃ i, a i < γ) → ∑ i with γ ≤ a i, θ i < 0) →
        (∃ i j, a i < a j) → ∏ i, a i ^ θ i < 1) := by
  classical
  induction hn : (Finset.univ.image a).card using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hne : ∃ i j, a i < a j
    swap
    · push Not at hne
      have hle : ∏ i, a i ^ θ i ≤ 1 := by
        rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
        · simp
        · have : ∀ i, a i = a i₀ := fun i => le_antisymm (hne i₀ i) (hne i i₀)
          rw [Finset.prod_congr rfl fun i _ => by rw [this i], prod_zpow_eq_zpow_sum,
            h0, zpow_zero]
      exact ⟨hle, fun _ ⟨i, j, hij⟩ => absurd hij (not_lt.2 (hne i j))⟩
    obtain ⟨i₀, j₀, hij₀⟩ := hne
    obtain ⟨top, -, htop⟩ := Finset.exists_max_image Finset.univ a ⟨i₀, Finset.mem_univ _⟩
    replace htop : ∀ i, a i ≤ a top := fun i => htop i (Finset.mem_univ _)
    obtain ⟨next, hnext, hnextmax⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun i => a i < a top) a
        ⟨i₀, by simp [lt_of_lt_of_le hij₀ (htop j₀)]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnext hnextmax
    let a' : ι → Γ := fun i => min (a i) (a next)
    have ha' : ∀ i, a i < a top → a' i = a i := fun i hi => min_eq_left (hnextmax i hi)
    have hlev : ∀ γ, γ ≤ a next → ∀ i, (γ ≤ a' i ↔ γ ≤ a i) := fun γ hγ i => by
      simp [a', hγ]
    have h' : ∀ γ, ∑ i with γ ≤ a' i, θ i ≤ 0 := by
      intro γ
      rcases le_or_gt γ (a next) with hγ | hγ
      · simpa only [hlev γ hγ] using h γ
      · rw [Finset.filter_false_of_mem fun i _ => not_le.2 (lt_of_le_of_lt (min_le_right _ _) hγ)]
        simp
    have hcard : (Finset.univ.image a').card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        rcases min_choice (a i) (a next) with e | e <;> simp [a', e]
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem a (Finset.mem_univ top)))
        exact absurd hnext (not_lt.2 (hi ▸ min_le_right _ _))
    have hmul : ∏ i, a i ^ θ i =
        (∏ i, a' i ^ θ i) * (a top / a next) ^ ∑ i with a top ≤ a i, θ i := by
      rw [← prod_zpow_eq_zpow_sum, Finset.prod_filter, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases lt_or_ge (a i) (a top) with hi | hi
      · rw [ha' i hi, if_neg (not_le.2 hi), mul_one]
      · rw [if_pos hi, le_antisymm (htop i) hi, ← mul_zpow,
          show a' i = a next from by simp [a', le_antisymm (htop i) hi, hnext.le],
          mul_div_cancel]
    have hq : 1 < a top / a next := one_lt_div'.2 hnext
    obtain ⟨hle, -⟩ := ih _ hcard a' h' rfl
    rw [hmul]
    refine ⟨mul_le_one' hle ?_, fun hs _ => ?_⟩
    · exact (zpow_le_zpow_right hq.le (h (a top))).trans_eq (zpow_zero _)
    · refine mul_lt_one_of_le_of_lt hle ?_
      exact (zpow_lt_zpow_right hq (hs (a top) ⟨top, le_rfl⟩ ⟨next, hnext⟩)).trans_eq (zpow_zero _)

/-- The product is at most one when the sum over every upper level set is not positive. -/
theorem prod_zpow_le_one (θ : ι → ℤ) (h0 : ∑ i, θ i = 0) (a : ι → Γ)
    (h : ∀ γ, ∑ i with γ ≤ a i, θ i ≤ 0) : ∏ i, a i ^ θ i ≤ 1 :=
  (prod_zpow_levels θ h0 a h).1

/-- The product is less than one when the sums over the proper level sets are negative and there
are at least two levels. -/
theorem prod_zpow_lt_one (θ : ι → ℤ) (h0 : ∑ i, θ i = 0) (a : ι → Γ)
    (h : ∀ γ, (∃ i, γ ≤ a i) → (∃ i, a i < γ) → ∑ i with γ ≤ a i, θ i < 0)
    (hne : ∃ i j, a i < a j) : ∏ i, a i ^ θ i < 1 := by
  refine (prod_zpow_levels θ h0 a fun γ => ?_).2 h hne
  classical
  by_cases h₁ : ∃ i, γ ≤ a i
  · by_cases h₂ : ∃ i, a i < γ
    · exact (h γ h₁ h₂).le
    · push Not at h₂
      rw [Finset.filter_true_of_mem fun i _ => h₂ i, h0]
  · push Not at h₁
    rw [Finset.filter_false_of_mem fun i _ => not_le.2 (h₁ i)]
    simp

end ShortProofs.QuiverStability
