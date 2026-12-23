/-
A slow coordinate on the line for a relation that respects the end at minus infinity.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Slow radial coordinates

Let a relation between real numbers carry the ends `-∞` to each other.  There is then an
increasing homeomorphism of the line in which related numbers near `-∞` differ by as little as
one likes: count the steps of a sequence that descends faster than the relation can, and take a
square root of the count.

## Main result

* `SkeinStructure.exists_slow_homeomorph`: the slow coordinate.
-/

open Set Filter

namespace SkeinStructure

/-- The number of the levels `t k` lying above `u`, interpolated on unit intervals. -/
private noncomputable def levelCount (t : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ᶠ k, max 0 (min 1 (t k - u))

/-- The count of levels is a finite sum once a level lies at or below `u`. -/
private theorem levelCount_eq_sum {t : ℕ → ℝ} (ht : Antitone t) {n : ℕ} {u : ℝ} (h : t n ≤ u) :
    levelCount t u = ∑ k ∈ Finset.range n, max 0 (min 1 (t k - u)) := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  rw [Finset.coe_range, mem_Iio]
  by_contra hkn
  have h₁ : t k - u ≤ 0 := by linarith [ht (not_lt.1 hkn)]
  exact hk (max_eq_left ((min_le_right _ _).trans h₁))

/-- Levels that drop by at least one drop by at least `j` in `j` steps. -/
private theorem le_sub_nat {t : ℕ → ℝ} (ht : ∀ k, t (k + 1) ≤ t k - 1) (k j : ℕ) :
    t (k + j) ≤ t k - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := ht (k + j)
    rw [← add_assoc]
    push_cast
    linarith

/-- At most `j` levels are counted above a value over `t j`. -/
private theorem levelCount_le {t : ℕ → ℝ} (ht : Antitone t) {j : ℕ} {u : ℝ} (h : t j < u) :
    levelCount t u ≤ j := by
  rw [levelCount_eq_sum ht h.le]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun k _ => ?_).trans (by simp)
  exact max_le zero_le_one (min_le_left _ _)

/-- At least `j` levels are counted above a value at most `t j`. -/
private theorem le_levelCount {t : ℕ → ℝ} (ht : ∀ k, t (k + 1) ≤ t k - 1) (ha : Antitone t)
    {j n : ℕ} {u : ℝ} (h : u ≤ t j) (hn : t n ≤ u) (hjn : j ≤ n) : (j : ℝ) ≤ levelCount t u := by
  rw [levelCount_eq_sum ha hn]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 hjn) fun k _ _ => le_max_left _ _)
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun k hk => ?_]
  · simp
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 hk)
    have h₁ := le_sub_nat ht k (i + 1)
    rw [← add_assoc, show k + i + 1 = k + 1 + i by omega] at h₁
    push_cast at h₁
    have h₂ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h₃ : 1 ≤ t k - u := by simp only [Nat.succ_eq_add_one] at h; linarith
    rw [min_eq_left h₃, max_eq_right zero_le_one]

/-- The identity on `[0, ∞)` and minus a square root on `(-∞, 0]`. -/
private noncomputable def slowDown (z : ℝ) : ℝ := 1 - Real.sqrt (1 + max (-z) 0) + max z 0

/-- The slowed map on the negative half line is minus a square root. -/
private theorem slowDown_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    slowDown z = 1 - Real.sqrt (1 - z) := by
  simp [slowDown, max_eq_left (neg_nonneg.2 hz), max_eq_right hz, sub_eq_add_neg]

/-- The slowed map fixes the positive half line. -/
private theorem slowDown_of_nonneg {z : ℝ} (hz : 0 ≤ z) : slowDown z = z := by
  simp [slowDown, max_eq_right (neg_nonpos.2 hz), max_eq_left hz]

/-- The slowed map is strictly increasing. -/
private theorem strictMono_slowDown : StrictMono slowDown := by
  intro z w h
  rcases le_total w 0 with hw | hw
  · rw [slowDown_of_nonpos (h.le.trans hw), slowDown_of_nonpos hw]
    have := Real.sqrt_lt_sqrt (by linarith : (0 : ℝ) ≤ 1 - w) (by linarith : 1 - w < 1 - z)
    linarith
  · rcases le_total z 0 with hz | hz
    · rw [slowDown_of_nonpos hz, slowDown_of_nonneg hw]
      have h₁ : Real.sqrt 1 ≤ Real.sqrt (1 - z) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_one] at h₁
      rcases hw.lt_or_eq with hw' | rfl
      · linarith
      · have := Real.sqrt_lt_sqrt zero_le_one (by linarith : (1 : ℝ) < 1 - z)
        rw [Real.sqrt_one] at this
        linarith
    · rwa [slowDown_of_nonneg hz, slowDown_of_nonneg (hz.trans h.le)]

/-- The slowed map is onto the line. -/
private theorem surjective_slowDown : Function.Surjective slowDown := by
  intro y
  rcases le_total 0 y with hy | hy
  · exact ⟨y, slowDown_of_nonneg hy⟩
  · refine ⟨1 - (1 - y) ^ 2, ?_⟩
    rw [slowDown_of_nonpos (by nlinarith), sub_sub_cancel, Real.sqrt_sq (by linarith)]
    ring

/-- Far on the negative half line the slowed map contracts. -/
private theorem abs_slowDown_sub_le {z w T : ℝ} (hT : 0 ≤ T) (hz : z ≤ -T) (hw : w ≤ -T) :
    |slowDown w - slowDown z| * (2 * Real.sqrt T) ≤ |w - z| := by
  rw [slowDown_of_nonpos (by linarith), slowDown_of_nonpos (by linarith)]
  have h₁ : Real.sqrt T ≤ Real.sqrt (1 - z) := Real.sqrt_le_sqrt (by linarith)
  have h₂ : Real.sqrt T ≤ Real.sqrt (1 - w) := Real.sqrt_le_sqrt (by linarith)
  have h₃ : (Real.sqrt (1 - z) - Real.sqrt (1 - w)) *
      (Real.sqrt (1 - z) + Real.sqrt (1 - w)) = w - z := by
    linear_combination Real.mul_self_sqrt (show 0 ≤ 1 - z by linarith) -
      Real.mul_self_sqrt (show 0 ≤ 1 - w by linarith)
  rw [show (1 - Real.sqrt (1 - w)) - (1 - Real.sqrt (1 - z)) =
      Real.sqrt (1 - z) - Real.sqrt (1 - w) by ring, ← h₃, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  linarith

/-- If the relation `R` carries every end `(-∞, M]` into a given one, in both directions, then
there is an increasing homeomorphism `V` of the line such that, when `R u u'` and `u` is close
enough to `-∞`, the numbers `V u` and `V u'` differ by less than any given `ε`. -/
theorem exists_slow_homeomorph (R : ℝ → ℝ → Prop)
    (h₁ : ∀ M, ∃ M', ∀ u u', R u u' → u ≤ M' → u' ≤ M)
    (h₂ : ∀ M, ∃ M', ∀ u u', R u u' → u' ≤ M' → u ≤ M) :
    ∃ V : ℝ ≃ₜ ℝ, StrictMono V ∧
      ∀ ε > 0, ∃ M, ∀ u u', R u u' → u < M → |V u' - V u| < ε := by
  choose M₁ hM₁ using h₁
  choose M₂ hM₂ using h₂
  obtain ⟨t, ht₀, htS⟩ : ∃ t : ℕ → ℝ,
      t 0 = 0 ∧ ∀ k, t (k + 1) = min (t k - 1) (min (M₁ (t k)) (M₂ (t k))) :=
    ⟨fun k => Nat.rec 0 (fun _ s => min (s - 1) (min (M₁ s) (M₂ s))) k, rfl, fun _ => rfl⟩
  have ht : ∀ k, t (k + 1) ≤ t k - 1 := fun k => (htS k).trans_le (min_le_left _ _)
  have ha : Antitone t := antitone_nat_of_succ_le fun k => by linarith [ht k]
  have hlow : ∀ u : ℝ, ∃ n, t n < u := fun u => by
    obtain ⟨n, hn⟩ := exists_nat_gt (-u)
    have := le_sub_nat ht 0 n
    rw [zero_add] at this
    exact ⟨n, by linarith⟩
  have hto : ∀ k u u', R u u' → u ≤ t (k + 1) → u' ≤ t k := fun k u u' hR hu =>
    hM₁ _ u u' hR (hu.trans ((htS k).trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hfrom : ∀ k u u', R u u' → u' ≤ t (k + 1) → u ≤ t k := fun k u u' hR hu =>
    hM₂ _ u u' hR (hu.trans ((htS k).trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hge : ∀ (j : ℕ) (u : ℝ), u ≤ t j → (j : ℝ) ≤ levelCount t u := fun j u hu => by
    obtain ⟨n, hn⟩ := hlow u
    exact le_levelCount ht ha hu hn.le (not_lt.1 fun h => (hn.trans_le hu).not_ge (ha h.le))
  have hcount : Continuous (levelCount t) := by
    refine continuous_finsum (fun k => by fun_prop) fun u => ?_
    obtain ⟨n, hn⟩ := hlow u
    refine ⟨Ioi (t n), Ioi_mem_nhds hn, (finite_lt_nat n).subset ?_⟩
    rintro k ⟨v, hv, hv'⟩
    by_contra hk
    exact hv (max_eq_left ((min_le_right _ _).trans
      (by linarith [ha (not_lt.1 hk), mem_Ioi.1 hv'])))
  have hanti : Antitone (levelCount t) := fun u v huv => by
    obtain ⟨n, hn⟩ := hlow u
    rw [levelCount_eq_sum ha hn.le, levelCount_eq_sum ha (hn.le.trans huv)]
    exact Finset.sum_le_sum fun k _ => max_le_max_left _ (min_le_min_left _ (by linarith))
  let τ : ℝ → ℝ := fun u => Real.arctan u + max u 0 - levelCount t u
  have hτ : StrictMono τ := fun u v huv => by
    have := Real.arctan_strictMono huv
    have := max_le_max_right 0 huv.le
    have := hanti huv.le
    simp only [τ]
    linarith
  have hτc : Continuous τ := by fun_prop
  have hτsurj : Function.Surjective τ := by
    refine hτc.surjective (tendsto_atTop_mono' _ ?_
      (tendsto_atTop_add_const_left _ (-4) tendsto_id))
      (tendsto_atBot.2 fun b => ?_)
    · filter_upwards [eventually_gt_atTop 0] with u hu
      have h₀ : levelCount t u ≤ (0 : ℕ) := levelCount_le ha (j := 0) (by rwa [ht₀])
      simp only [τ, id, Nat.cast_zero] at h₀ ⊢
      linarith [Real.neg_pi_div_two_lt_arctan u, Real.pi_le_four, le_max_left u 0]
    · obtain ⟨j, hj⟩ := exists_nat_gt (4 - b)
      filter_upwards [eventually_le_atBot (t j)] with u hu
      have hu₀ : u ≤ 0 := ht₀ ▸ hu.trans (ha (Nat.zero_le j))
      have := hge j u hu
      simp only [τ, max_eq_right hu₀]
      linarith [Real.arctan_lt_pi_div_two u, Real.pi_le_four]
  let o := StrictMono.orderIsoOfSurjective (fun u => slowDown (τ u))
    (strictMono_slowDown.comp hτ) (surjective_slowDown.comp hτsurj)
  refine ⟨o.toHomeomorph, o.strictMono, fun ε hε => ?_⟩
  set T : ℝ := (6 / ε) ^ 2 with hT
  have hT0 : 0 ≤ T := sq_nonneg _
  obtain ⟨J, hJ⟩ := exists_nat_gt (T + 8)
  refine ⟨t J, fun u u' hR hu => ?_⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n, t n < u ∧ ∀ m < n, ¬t m < u := by
    obtain ⟨n, hn, h⟩ := wellFounded_lt.has_min {n : ℕ | t n < u} (hlow u)
    exact ⟨n, hn, fun m hm hm' => h m hm' hm⟩
  have hJn : J < n := by
    by_contra h
    exact (hn.trans hu).not_ge (ha (not_lt.1 h))
  have hJ8 : (8 : ℝ) < J := by linarith
  obtain ⟨i, hi⟩ : ∃ i, n = i + 2 := ⟨n - 2, by have : 8 < J := (by exact_mod_cast hJ8); omega⟩
  rw [hi] at hn
  have hun : u ≤ t (i + 1) :=
    not_lt.1 (hmin (i + 1) (by omega))
  have hu' : u' ≤ t i := hto i u u' hR hun
  have hnu' : t (i + 3) < u' :=
    not_le.1 fun h => hn.not_ge (hfrom (i + 2) u u' hR h)
  have hJi : (J : ℝ) ≤ i + 1 := by exact_mod_cast Nat.lt_succ_iff.1 (hi ▸ hJn)
  have h₁ := hge (i + 1) u hun
  have h₂ := levelCount_le ha (j := i + 2) (u := u) hn
  have h₃ := hge i u' hu'
  have h₄ := levelCount_le ha (j := i + 3) (u := u') hnu'
  have hu₀ : u ≤ 0 := ht₀ ▸ hun.trans (ha (Nat.zero_le _))
  have hu₀' : u' ≤ 0 := ht₀ ▸ hu'.trans (ha (Nat.zero_le _))
  push_cast at h₁ h₂ h₃ h₄
  have hpi := Real.pi_le_four
  have ha₁ := Real.arctan_lt_pi_div_two u
  have ha₂ := Real.neg_pi_div_two_lt_arctan u
  have ha₃ := Real.arctan_lt_pi_div_two u'
  have ha₄ := Real.neg_pi_div_two_lt_arctan u'
  have hdiff : |τ u' - τ u| ≤ 7 := by
    simp only [τ, max_eq_right hu₀, max_eq_right hu₀']
    rw [abs_le]
    constructor <;> linarith
  have hz : τ u ≤ -T := by simp only [τ, max_eq_right hu₀]; linarith
  have hw : τ u' ≤ -T := by simp only [τ, max_eq_right hu₀']; linarith
  have h := (abs_slowDown_sub_le hT0 hz hw).trans hdiff
  have hs : Real.sqrt T = 6 / ε := Real.sqrt_sq (by positivity)
  rw [hs, ← le_div_iff₀ (by positivity)] at h
  refine lt_of_le_of_lt h ?_
  rw [div_lt_iff₀ (by positivity)]
  field_simp
  norm_num

end SkeinStructure
