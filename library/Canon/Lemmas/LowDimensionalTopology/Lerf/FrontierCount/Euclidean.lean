/-
The boundary of a convex set near a boundary point: the Euclidean estimate.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The boundary of a convex set near one of its boundary points

Let `K` be a convex subset of the unit ball of Euclidean 3-space with `0` in `K` but not in its
interior, and let `F` meet every segment of the ball that leaves `K`. If `K` contains two points
of norm `1/2` which are not nearly collinear with `0`, then the part of `F` in the ball of radius
`3/4` has two-dimensional Hausdorff measure at least a universal constant.

The proof casts a square shadow: either every short normal segment through the middle of the
triangle leaves `K`, or `K` contains a small ball next to `0`, and then the segments that pass
beside `0` in the direction of that ball leave `K`.

## Main results

* `LowDimensionalTopology.le_hausdorffMeasure_of_shadow`: a set with a square shadow has positive area.
* `LowDimensionalTopology.le_hausdorffMeasure_of_triangle`: the estimate at a boundary point.
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

/-- The pair of inner products with two vectors. -/
def shadow (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) : Fin 2 → ℝ :=
  ![⟪e₁, p⟫, ⟪e₂, p⟫]

/-- The pair of inner products with two vectors of norm at most 1 does not increase distances. -/
theorem lipschitzWith_shadow {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (h₁ : ‖e₁‖ ≤ 1) (h₂ : ‖e₂‖ ≤ 1) :
    LipschitzWith 1 (shadow e₁ e₂) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have key : ∀ e : EuclideanSpace ℝ (Fin 3), ‖e‖ ≤ 1 → dist ⟪e, p⟫ ⟪e, q⟫ ≤ dist p q :=
      fun e he => by
    rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm p q]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) he
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg, Fin.forall_fin_two]
  exact ⟨by simpa [shadow] using key e₁ h₁, by simpa [shadow] using key e₂ h₂⟩

/-- A set whose image under two inner products with short vectors contains a square of side `2 r`
has area at least `(2 r)²`. -/
theorem le_hausdorffMeasure_of_shadow [MeasurableSpace (EuclideanSpace ℝ (Fin 3))]
    [BorelSpace (EuclideanSpace ℝ (Fin 3))] {e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (h₁ : ‖e₁‖ ≤ 1)
    (h₂ : ‖e₂‖ ≤ 1)
    {F : Set (EuclideanSpace ℝ (Fin 3))} {c : Fin 2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : closedBall c r ⊆ shadow e₁ e₂ '' F) :
    ENNReal.ofReal ((2 * r) ^ 2) ≤ μH[2] F := by
  have hv : ENNReal.ofReal ((2 * r) ^ 2) = μH[2] (closedBall c r) := by
    have hd : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
      have := hausdorffMeasure_pi_real (ι := Fin 2)
      simpa using this
    rw [hd, Real.volume_pi_closedBall c hr, Fintype.card_fin]
  rw [hv]
  refine (measure_mono h).trans ?_
  have := (lipschitzWith_shadow h₁ h₂).hausdorffMeasure_image_le (d := 2) (by norm_num) F
  simpa using this

/-- Two vectors of Euclidean 3-space have a common unit normal. -/
theorem exists_norm_eq_one_inner_eq_zero (y z : EuclideanSpace ℝ (Fin 3)) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ⟪y, u⟫ = 0 ∧ ⟪z, u⟫ = 0 := by
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (Submodule.span ℝ ({y, z} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ,
      w ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
    have h1 := Submodule.finrank_add_finrank_orthogonal
        (Submodule.span ℝ ({y, z} : Set (EuclideanSpace ℝ (Fin 3))))
    have h2 : Module.finrank ℝ
        (Submodule.span ℝ ({y, z} : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2 := by
      classical
      have h3 := finrank_span_finset_le_card (R := ℝ) ({y, z} : Finset (EuclideanSpace ℝ (Fin 3)))
      rw [Set.finrank, Finset.coe_insert, Finset.coe_singleton] at h3
      exact h3.trans Finset.card_le_two
    rw [h, finrank_bot, finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  rw [Submodule.mem_orthogonal] at hw
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw0, ?_, ?_⟩
  · rw [real_inner_smul_right, hw y (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_right, hw z (Submodule.subset_span (by simp)), mul_zero]

/-- The coefficients of two vectors of norm `1/2` that are not nearly collinear are bounded by
twenty times the inner products. -/
theorem exists_coefficients {y z : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ = 1 / 2) (hz : ‖z‖ = 1 / 2)
    (hyz : |⟪y, z⟫| ≤ 1 / 5) {α β m : ℝ} (hα : |α| ≤ m) (hβ : |β| ≤ m) :
    ∃ s t : ℝ, |s| ≤ 20 * m ∧ |t| ≤ 20 * m ∧
      ⟪y, s • y + t • z⟫ = α ∧ ⟪z, s • y + t • z⟫ = β := by
  have hy' : ⟪y, y⟫ = 1 / 4 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hz' : ⟪z, z⟫ = 1 / 4 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  set g := ⟪y, z⟫ with hg
  have hD : 0 < (1 / 4 : ℝ) ^ 2 - g ^ 2 := by nlinarith [sq_abs g, abs_nonneg g]
  have hm : 0 ≤ m := (abs_nonneg _).trans hα
  have key : ∀ {α β : ℝ}, |α| ≤ m → |β| ≤ m →
      |(α * (1 / 4) - β * g) / ((1 / 4) ^ 2 - g ^ 2)| ≤ 20 * m := by
    intro α β hα hβ
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have h1 : |α * (1 / 4) - β * g| ≤ m * (1 / 4) + m * |g| := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        exact mul_le_mul_of_nonneg_right hα (by norm_num)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hβ (abs_nonneg _)
    nlinarith [sq_abs g, abs_nonneg g, mul_nonneg hm (abs_nonneg g)]
  refine ⟨(α * (1 / 4) - β * g) / ((1 / 4) ^ 2 - g ^ 2),
    (β * (1 / 4) - α * g) / ((1 / 4) ^ 2 - g ^ 2), key hα hβ, key hβ hα, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hy', ← hg,
      div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD.ne']
    ring
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hz', real_inner_comm y z,
      ← hg, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD.ne']
    ring

/-- Two vectors of norm `1/2` that are not nearly collinear and a common unit normal span the
space. -/
theorem eq_smul_add_smul_add_smul {y z u v : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ = 1 / 2)
    (hz : ‖z‖ = 1 / 2)
    (hyz : |⟪y, z⟫| ≤ 1 / 5) (hu : ‖u‖ = 1) (hyu : ⟪y, u⟫ = 0) (hzu : ⟪z, u⟫ = 0) :
    ∃ α β : ℝ, |α| ≤ 10 * ‖v‖ ∧ |β| ≤ 10 * ‖v‖ ∧ v = α • y + β • z + ⟪u, v⟫ • u := by
  have hb : ∀ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 / 2 → |⟪e, v⟫| ≤ ‖v‖ / 2 := fun e he => by
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [he]; ring
  obtain ⟨α, β, hα, hβ, e1, e2⟩ := exists_coefficients hy hz hyz (hb y hy) (hb z hz)
  refine ⟨α, β, by linarith, by linarith, ?_⟩
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  set r := v - (α • y + β • z + ⟪u, v⟫ • u) with hr
  have ry : ⟪y, r⟫ = 0 := by
    rw [hr, inner_sub_right, inner_add_right, e1, real_inner_smul_right, hyu]; ring
  have rz : ⟪z, r⟫ = 0 := by
    rw [hr, inner_sub_right, inner_add_right, e2, real_inner_smul_right, hzu]; ring
  have ru : ⟪u, r⟫ = 0 := by
    rw [hr, inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm y u, hyu,
      real_inner_comm z u, hzu, huu]
    ring
  have hli : LinearIndependent ℝ ![y, z, u] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have hy' : ⟪y, y⟫ = 1 / 4 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
    have hz' : ⟪z, z⟫ = 1 / 4 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
    have i1 := congrArg (fun x => ⟪y, x⟫) hc
    have i2 := congrArg (fun x => ⟪z, x⟫) hc
    have i3 := congrArg (fun x => ⟪u, x⟫) hc
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at i1 i2 i3
    rw [hy', hyu] at i1
    rw [hz', hzu, real_inner_comm y z] at i2
    rw [real_inner_comm y u, hyu, real_inner_comm z u, hzu, huu] at i3
    have hD : 0 < (1 / 4 : ℝ) ^ 2 - ⟪y, z⟫ ^ 2 := by
      nlinarith [sq_abs ⟪y, z⟫, abs_nonneg ⟪y, z⟫]
    have h0 : c 0 * ((1 / 4) ^ 2 - ⟪y, z⟫ ^ 2) = 0 := by
      linear_combination (1 / 4 : ℝ) * i1 - ⟪y, z⟫ * i2
    have h1 : c 1 * ((1 / 4) ^ 2 - ⟪y, z⟫ ^ 2) = 0 := by
      linear_combination (1 / 4 : ℝ) * i2 - ⟪y, z⟫ * i1
    intro i
    fin_cases i
    · exact (mul_eq_zero.1 h0).resolve_right hD.ne'
    · exact (mul_eq_zero.1 h1).resolve_right hD.ne'
    · simpa using i3
  have hall : ∀ w : EuclideanSpace ℝ (Fin 3), ⟪w, r⟫ = 0 := by
    intro w
    have hw : w ∈ Submodule.span ℝ (range ![y, z, u]) := by
      rw [hli.span_eq_top_of_card_eq_finrank (by simp)]; trivial
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
    rw [sum_inner, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, real_inner_smul_left,
      ry, rz, ru, mul_zero, add_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (hall r))

/-- If a convex set contains a triangle on `0` with sides `y` and `z` and a point at height
`1/10` over the middle part of the triangle on both sides, then it contains a ball of radius
`1/100` about the centre of gravity. -/
theorem ball_subset_of_bipyramid {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K)
    {y z u : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ∈ K)
    (hyK : y ∈ K) (hzK : z ∈ K) (hy : ‖y‖ = 1 / 2) (hz : ‖z‖ = 1 / 2)
    (hyz : |⟪y, z⟫| ≤ 1 / 5) (hu : ‖u‖ = 1) (hyu : ⟪y, u⟫ = 0) (hzu : ⟪z, u⟫ = 0)
    {s t : ℝ} (hs : |s| ≤ 1 / 12) (ht : |t| ≤ 1 / 12)
    (hp : (1 / 3 + s) • y + (1 / 3 + t) • z + (1 / 10 : ℝ) • u ∈ K)
    (hm : (1 / 3 + s) • y + (1 / 3 + t) • z - (1 / 10 : ℝ) • u ∈ K) :
    ball ((1 / 3 : ℝ) • y + (1 / 3 : ℝ) • z) (1 / 100) ⊆ K := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  set v := x - ((1 / 3 : ℝ) • y + (1 / 3 : ℝ) • z) with hv
  obtain ⟨α, β, hα, hβ, hdec⟩ := eq_smul_add_smul_add_smul (v := v) hy hz hyz hu hyu hzu
  set γ := ⟪u, v⟫ with hγ
  have hγv : |γ| ≤ ‖v‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hu, one_mul]
  obtain ⟨σ, hσK, hσ⟩ : ∃ σ : ℝ,
      (1 / 3 + s) • y + (1 / 3 + t) • z + (σ / 10) • u ∈ K ∧ |γ| * σ = γ := by
    rcases le_total 0 γ with h | h
    · exact ⟨1, by simpa using hp, by rw [abs_of_nonneg h, mul_one]⟩
    · refine ⟨-1, ?_, by rw [abs_of_nonpos h]; ring⟩
      rwa [show ((-1 : ℝ) / 10) = -(1 / 10) by norm_num, neg_smul, ← sub_eq_add_neg]
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  obtain ⟨hα1, hα2⟩ := abs_le.1 hα
  obtain ⟨hβ1, hβ2⟩ := abs_le.1 hβ
  set l := 10 * |γ| with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 10 * ‖v‖ := by rw [hl]; linarith
  have e1 : l * (1 / 3 + s) ≤ 10 * ‖v‖ * (5 / 12) :=
    mul_le_mul hl1 (by linarith) (by linarith) (by positivity)
  have e2 : l * (1 / 3 + t) ≤ 10 * ‖v‖ * (5 / 12) :=
    mul_le_mul hl1 (by linarith) (by linarith) (by positivity)
  let w : Fin 4 → ℝ :=
    ![l, 1 / 3 + α - l * (1 / 3 + s), 1 / 3 + β - l * (1 / 3 + t),
      1 - l - (1 / 3 + α - l * (1 / 3 + s)) - (1 / 3 + β - l * (1 / 3 + t))]
  let p : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![(1 / 3 + s) • y + (1 / 3 + t) • z + (σ / 10) • u, y, z, 0]
  have hw0 : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact hl0
    · show 0 ≤ 1 / 3 + α - l * (1 / 3 + s)
      linarith
    · show 0 ≤ 1 / 3 + β - l * (1 / 3 + t)
      linarith
    · show 0 ≤ 1 - l - (1 / 3 + α - l * (1 / 3 + s)) - (1 / 3 + β - l * (1 / 3 + t))
      nlinarith
  have hwp : ∀ i ∈ Finset.univ, p i ∈ K := by
    intro i _
    fin_cases i
    exacts [hσK, hyK, hzK, h0]
  have hsum : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_four]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  convert hK.sum_mem hw0 hsum hwp using 1
  have hxv : x = (1 / 3 : ℝ) • y + (1 / 3 : ℝ) • z + (α • y + β • z + γ • u) := by
    rw [← hdec, hv]; abel
  rw [Fin.sum_univ_four, hxv]
  simp only [w, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_zero,
    add_zero]
  have hls : l * (σ / 10) = γ := by rw [hl]; linear_combination hσ
  match_scalars
  · ring
  · ring
  · simpa using hls.symm

/-- **The area of the boundary near a boundary point with a fat angle.** -/
theorem le_hausdorffMeasure_of_triangle [MeasurableSpace (EuclideanSpace ℝ (Fin 3))]
    [BorelSpace (EuclideanSpace ℝ (Fin 3))] {K F : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K)
    (hF : ∀ p ∈ K, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, w ∉ K → ∃ f ∈ F, f ∈ segment ℝ p w)
    (h0 : 0 ∈ K) (hout : (0 : EuclideanSpace ℝ (Fin 3)) ∉ interior K)
    {y z : EuclideanSpace ℝ (Fin 3)} (hyK : y ∈ K) (hzK : z ∈ K)
    (hy : ‖y‖ = 1 / 2) (hz : ‖z‖ = 1 / 2) (hyz : |⟪y, z⟫| ≤ 1 / 5) :
    ENNReal.ofReal (1 / 40000) ≤ μH[2] (F ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) := by
  obtain ⟨u, hu, hyu, hzu⟩ := exists_norm_eq_one_inner_eq_zero y z
  have hsmul : ∀ (c : ℝ) {e : EuclideanSpace ℝ (Fin 3)} {n : ℝ}, ‖e‖ = n → ‖c • e‖ = |c| * n :=
      fun c e n he => by
    rw [norm_smul, Real.norm_eq_abs, he]
  have hpmin : ∀ {s t : ℝ}, |s| ≤ 1 / 12 → |t| ≤ 1 / 12 →
      (1 / 3 + s) • y + (1 / 3 + t) • z ∈ K := by
    intro s t hs ht
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have := hK.sum_mem (t := Finset.univ) (z := ![y, z, (0 : EuclideanSpace ℝ (Fin 3))])
      (w := ![1 / 3 + s, 1 / 3 + t, 1 / 3 - s - t])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring)
      (fun i _ => by fin_cases i <;> simpa)
    simpa [Fin.sum_univ_three] using this
  by_cases hA : ∀ s t : ℝ, |s| ≤ 1 / 12 → |t| ≤ 1 / 12 →
      (1 / 3 + s) • y + (1 / 3 + t) • z + (1 / 10 : ℝ) • u ∈ K →
      (1 / 3 + s) • y + (1 / 3 + t) • z - (1 / 10 : ℝ) • u ∉ K
  · -- every short normal segment leaves `K`
    set c := shadow y z ((1 / 3 : ℝ) • y + (1 / 3 : ℝ) • z) with hc
    have hsub : closedBall c (1 / 240) ⊆ shadow y z ''
        (F ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) := by
      intro p hp
      rw [mem_closedBall, dist_pi_le_iff (by norm_num), Fin.forall_fin_two, Real.dist_eq,
        Real.dist_eq] at hp
      obtain ⟨s, t, hs, ht, e1, e2⟩ := exists_coefficients hy hz hyz hp.1 hp.2
      norm_num at hs ht
      set q := (1 / 3 + s) • y + (1 / 3 + t) • z with hq
      have hqK : q ∈ K := hpmin hs ht
      obtain ⟨σ, hσ, hout'⟩ : ∃ σ : ℝ, |σ| ≤ 1 / 10 ∧ q + σ • u ∉ K := by
        by_cases h : q + (1 / 10 : ℝ) • u ∈ K
        · refine ⟨-(1 / 10), by norm_num, ?_⟩
          rw [neg_smul, ← sub_eq_add_neg]
          exact hA s t hs ht h
        · exact ⟨1 / 10, by norm_num, h⟩
      have hnorm : ∀ θ ∈ Icc (0 : ℝ) 1, ‖q + θ • (σ • u)‖ ≤ 3 / 4 := by
        intro θ hθ
        refine (norm_add_le _ _).trans ?_
        have hq' : ‖q‖ ≤ |1 / 3 + s| * (1 / 2) + |1 / 3 + t| * (1 / 2) :=
          (norm_add_le _ _).trans (by rw [hsmul _ hy, hsmul _ hz])
        have a1 : |1 / 3 + s| ≤ 5 / 12 :=
            abs_le.2 ⟨by linarith [abs_le.1 hs], by linarith [abs_le.1 hs]⟩
        have a2 : |1 / 3 + t| ≤ 5 / 12 :=
            abs_le.2 ⟨by linarith [abs_le.1 ht], by linarith [abs_le.1 ht]⟩
        rw [smul_smul, hsmul _ hu, mul_one, abs_mul, abs_of_nonneg hθ.1]
        have : θ * |σ| ≤ 1 * (1 / 10) := mul_le_mul hθ.2 hσ (abs_nonneg _) zero_le_one
        linarith
      obtain ⟨f, hfF, hf⟩ := hF q hqK (q + σ • u) (by
        rw [mem_ball_zero_iff]
        have := hnorm 1 ⟨zero_le_one, le_rfl⟩
        rw [one_smul] at this
        linarith) hout'
      rw [segment_eq_image'] at hf
      obtain ⟨θ, hθ, rfl⟩ := hf
      refine ⟨_, ⟨hfF, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff]
        simpa using hnorm θ hθ
      · ext i
        have hyu' : ⟪y, θ • (σ • u)⟫ = 0 := by simp [real_inner_smul_right, hyu]
        have hzu' : ⟪z, θ • (σ • u)⟫ = 0 := by simp [real_inner_smul_right, hzu]
        simp only [hc, shadow, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
        fin_cases i
        · simp only [shadow, Fin.zero_eta, Matrix.cons_val_zero, add_sub_cancel_left,
            inner_add_right, hyu', hq, real_inner_smul_right]
          simp only [inner_add_right, real_inner_smul_right] at e1
          linarith
        · simp only [shadow, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            add_sub_cancel_left, inner_add_right, hzu', hq, real_inner_smul_right]
          simp only [inner_add_right, real_inner_smul_right] at e2
          linarith
    refine le_trans ?_
      (le_hausdorffMeasure_of_shadow (by rw [hy]; norm_num) (by rw [hz]; norm_num)
        (by norm_num) hsub)
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · -- `K` contains a ball next to `0`
    push Not at hA
    obtain ⟨s, t, hs, ht, hp, hm⟩ := hA
    set q := (1 / 3 : ℝ) • y + (1 / 3 : ℝ) • z with hq
    have hball : ball q (1 / 100) ⊆ K :=
      ball_subset_of_bipyramid hK h0 hyK hzK hy hz hyz hu hyu hzu hs ht hp hm
    have hqn : ‖q‖ ≤ 1 / 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [hsmul _ hy, hsmul _ hz]
      norm_num
    have huq : ⟪u, q⟫ = 0 := by
      rw [hq, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm y u,
        hyu, real_inner_comm z u, hzu]
      ring
    obtain ⟨e, he, hqe, hue⟩ := exists_norm_eq_one_inner_eq_zero q u
    have hsub : closedBall (0 : Fin 2 → ℝ) (1 / 400) ⊆
        shadow u e '' (F ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) := by
      intro p hp
      rw [mem_closedBall, dist_pi_le_iff (by norm_num), Fin.forall_fin_two] at hp
      simp only [Pi.zero_apply, Real.dist_eq, sub_zero] at hp
      set v := p 0 • u + p 1 • e with hv
      have hvn : ‖v‖ ≤ 1 / 200 := by
        refine (norm_add_le _ _).trans ?_
        rw [hsmul _ hu, hsmul _ he]
        linarith
      have hw : -q + v ∉ K := by
        intro hw
        have hin : q - v ∈ interior K := interior_maximal hball isOpen_ball (by
          rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
          linarith)
        have hcomb := hK.combo_self_interior_mem_interior hw hin
          (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
        refine hout ?_
        rw [← smul_add, show -q + v + (q - v) = 0 by abel, smul_zero] at hcomb
        exact hcomb
      have hpK : q + v ∈ K := hball (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        linarith)
      obtain ⟨f, hfF, hf⟩ := hF _ hpK _ (by
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_lt (norm_add_le _ _) (by rw [norm_neg]; linarith)) hw
      have hfball : f ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4) := by
        refine (convex_closedBall _ _).segment_subset ?_ ?_ hf
        · rw [mem_closedBall_zero_iff]
          exact (norm_add_le _ _).trans (by linarith)
        · rw [mem_closedBall_zero_iff]
          exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
      rw [segment_eq_image] at hf
      obtain ⟨θ, -, rfl⟩ := hf
      refine ⟨_, ⟨hfF, hfball⟩, ?_⟩
      have heq : ⟪e, q⟫ = 0 := by rw [real_inner_comm]; exact hqe
      have heu : ⟪e, u⟫ = 0 := by rw [real_inner_comm]; exact hue
      ext i
      fin_cases i <;>
        (simp [shadow, hv, inner_add_right, inner_neg_right, real_inner_smul_right, huq, heq,
          hue, heu, hu, he]; ring)
    refine le_trans ?_
      (le_hausdorffMeasure_of_shadow hu.le he.le (by norm_num) hsub)
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end LowDimensionalTopology
