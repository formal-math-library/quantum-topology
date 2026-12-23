/-
Strained balls in the proof of the volume comparison, and strainers.
-/
import Canon.Lemmas.Riemannian.VolumeComparison.Strainer.Basic
import Canon.Published3.MetricGeometry.Strainer
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Strained balls

The proof of the volume comparison uses balls that are strained by pairs of points: the sum of the
distances to a pair is nearly constant on the ball, and different pairs are seen at angles that are
nearly right or larger.  In a space of non-negative curvature this holds if the pairs are a strainer
at the points of the ball and of its surroundings.  It is weaker: on a circle a point between two
others has a strained ball about it, also when the two are close to each other on the other side.

## Main results

* `Published3.Links.StrainedBall.isStrained_of_isStrainer`
* `Published3.Links.StrainedBall.exists_isStrained_not_isStrainer`
-/

open Filter Metric Real Set Topology
open LocalModels (IsSeg IsStrained IsAlmostNonnegCurvedOn)

namespace Published3.Links.StrainedBall

open MetricGeometry

section General

variable {X : Type*} [MetricSpace X]

/-- The comparison angle does not depend on the order of the two outer points. -/
theorem comparisonAngle_comm (p y q : X) : comparisonAngle p y q = comparisonAngle q y p := by
  rw [comparisonAngle, comparisonAngle, dist_comm p q, add_comm, mul_right_comm]

/-- A lower bound of the comparison angle is a lower bound of the third side. -/
theorem sub_lt_of_lt_comparisonAngle {p y q : X} (hp : p ≠ y) (hq : q ≠ y) {θ : ℝ} (h0 : 0 ≤ θ)
    (hπ : θ ≤ π) (h : θ < comparisonAngle p y q) :
    dist p y ^ 2 + dist q y ^ 2 - dist p q ^ 2 < cos θ * (2 * (dist p y * dist q y)) := by
  have hpq := mul_pos (dist_pos.2 hp) (dist_pos.2 hq)
  rw [← div_lt_iff₀ (by positivity), ← mul_assoc]
  refine lt_of_not_ge fun h' => h.not_ge ?_
  exact (arccos_le_arccos h').trans_eq (arccos_cos h0 hπ)

/-- **A ball at whose points a family of pairs is a strainer is a strained ball**, in a space of
non-negative curvature. -/
theorem isStrained_of_isStrainer {S : Set X} (H : IsAlmostNonnegCurvedOn S 0) {δ ρ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ π / 2) {m : X} {k : ℕ} {a b : Fin k → X} (hρ : 0 < ρ)
    (hS : closedBall m (2 * ρ) ⊆ S) (hab : ∀ i, a i ∈ S ∧ b i ∈ S)
    (hfar : ∀ i, ∀ y ∈ closedBall m ρ, ρ ≤ 2 * δ * dist (a i) y ∧ ρ ≤ 2 * δ * dist (b i) y)
    (h : ∀ y ∈ closedBall m (2 * ρ), IsStrainer δ a b y) : IsStrained S 0 (2 * δ) ρ m a b := by
  have hsub : closedBall m ρ ⊆ closedBall m (2 * ρ) := closedBall_subset_closedBall (by linarith)
  refine ⟨hρ, hsub.trans hS, hab, hfar, fun i y hy z hz => ?_, fun i j hij p hp q hq y hy => ?_⟩
  · obtain ⟨γ, hγ⟩ := H.exists_seg z y
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall m (2 * ρ) := fun t ht => by
      have h1 := hγ.dist_left ht
      have h2 := hγ.dist_right ht
      have h3 := dist_triangle_left (γ t) m z
      have h4 := dist_triangle (γ t) y m
      have h5 := dist_triangle_right z y m
      rw [mem_closedBall] at hy hz ⊢
      rcases le_total t (1 / 2) with h6 | h6 <;> nlinarith [dist_nonneg (x := z) (y := y)]
    have := H.sum_dist_le hγ (hab i).1 (hab i).2 (fun t ht => hS (hmem t ht)) hδ0 fun t ht => by
      have h1 := h _ (hmem t ht)
      refine ⟨dist_pos.2 (h1.left_ne i), dist_pos.2 (h1.right_ne i), ?_⟩
      have h2 := sub_lt_of_lt_comparisonAngle (h1.left_ne i) (h1.right_ne i) (by linarith [pi_pos])
        (by linarith) (h1.opposite i)
      rw [cos_pi_sub] at h2
      have h3 := one_sub_sq_div_two_le_cos (x := δ)
      have h4 := mul_pos (dist_pos.2 (h1.left_ne i)) (dist_pos.2 (h1.right_ne i))
      nlinarith
    rw [dist_comm z y] at this
    nlinarith [dist_nonneg (x := y) (y := z)]
  · have h1 := h y (hsub hy)
    have hpy : p ≠ y := by rcases hp with rfl | rfl; exacts [h1.left_ne i, h1.right_ne i]
    have hqy : q ≠ y := by rcases hq with rfl | rfl; exacts [h1.left_ne j, h1.right_ne j]
    have h2 : π / 2 - δ < comparisonAngle p y q := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      exacts [h1.left_left i j hij, h1.left_right i j hij,
        comparisonAngle_comm (a j) y (b i) ▸ h1.left_right j i hij.symm, h1.right_right i j hij]
    have h3 := sub_lt_of_lt_comparisonAngle hpy hqy (by linarith) (by linarith) h2
    rw [cos_pi_div_two_sub] at h3
    have h4 := mul_pos (dist_pos.2 hpy) (dist_pos.2 hqy)
    nlinarith [sin_le hδ0]

end General

section Circle

variable {p : ℝ}

/-- A point of the circle is reached from another by a move of length their distance. -/
theorem exists_eq_add (x y : AddCircle p) : ∃ t : ℝ, y = x + t ∧ |t| = dist x y := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (y - x)
  refine ⟨t - round (p⁻¹ * t) * p, ?_, ?_⟩
  · rw [← zsmul_eq_mul, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
      sub_zero]
    exact (add_eq_of_eq_sub' ht).symm
  · rw [dist_comm, dist_eq_norm, ← ht]
    exact (AddCircle.norm_eq p).symm

/-- A move is at least as long as the distance. -/
theorem dist_add_add_le (x : AddCircle p) (s t : ℝ) : dist (x + s) (x + t) ≤ |s - t| := by
  rw [dist_add_left, dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- The circle has non-negative curvature. -/
theorem isAlmostNonnegCurvedOn_addCircle (hp : p ≠ 0) :
    IsAlmostNonnegCurvedOn (univ : Set (AddCircle p)) 0 where
  exists_seg x y := by
    obtain ⟨t, rfl, ht⟩ := exists_eq_add x y
    refine ⟨fun s => x + (s * t : ℝ), by simp, by simp, fun s hs u hu => ?_⟩
    have h1 : |t| ≤ |p| / 2 := by
      rw [ht, dist_eq_norm]
      exact AddCircle.norm_le_half_period p hp
    have h2 : |s - u| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, hu.2], by linarith [hs.2, hu.1]⟩
    rw [← ht, dist_add_left, dist_eq_norm, ← AddCircle.coe_sub, ← sub_mul,
      (AddCircle.norm_coe_eq_abs_iff p hp).2, abs_mul]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg t) h2).trans h1
  nonneg := le_rfl
  comparison {γ a b P} hγ _ _ _ t ht := by
    obtain ⟨α, ha, hα⟩ := exists_eq_add (γ t) a
    obtain ⟨β, hb, hβ⟩ := exists_eq_add (γ t) b
    obtain ⟨s, hP, hs⟩ := exists_eq_add (γ t) P
    have h1 := hγ.dist_left ht
    have h2 := hγ.dist_right ht
    rw [dist_comm] at h1
    rw [← hα] at h1
    rw [← hβ] at h2
    have h3 : dist a b ≤ |α - β| := by
      conv_lhs => rw [ha, hb]
      exact dist_add_add_le _ _ _
    have h4 : dist P a ≤ |s - α| := by
      conv_lhs => rw [hP, ha]
      exact dist_add_add_le _ _ _
    have h5 : dist P b ≤ |s - β| := by
      conv_lhs => rw [hP, hb]
      exact dist_add_add_le _ _ _
    rw [dist_comm P (γ t), ← hs, sq_abs]
    set L := dist a b
    have hL : 0 ≤ L := dist_nonneg
    have e1 : α ^ 2 = (t * L) ^ 2 := by rw [← h1, sq_abs]
    have e2 : β ^ 2 = ((1 - t) * L) ^ 2 := by rw [← h2, sq_abs]
    have e3 : L ^ 2 ≤ (α - β) ^ 2 := by
      rw [← sq_abs (α - β)]
      exact pow_le_pow_left₀ hL h3 2
    have e4 : (1 - t) * α + t * β = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
      have := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
      have e5 : α * β ≤ -(t * (1 - t) * L ^ 2) := by nlinarith
      rw [show ((1 - t) * α + t * β) ^ 2 = (1 - t) ^ 2 * α ^ 2 + t ^ 2 * β ^ 2 +
        2 * (t * (1 - t) * (α * β)) by ring, e1, e2]
      linarith [mul_le_mul_of_nonneg_left e5 this]
    have e5 : dist P a ^ 2 ≤ (s - α) ^ 2 := by
      rw [← sq_abs (s - α)]
      exact pow_le_pow_left₀ dist_nonneg h4 2
    have e6 : dist P b ^ 2 ≤ (s - β) ^ 2 := by
      rw [← sq_abs (s - β)]
      exact pow_le_pow_left₀ dist_nonneg h5 2
    have e7 : (1 - t) * (s - α) ^ 2 + t * (s - β) ^ 2 - (1 + 0) * L ^ 2 * (t * (1 - t)) =
        s ^ 2 := by
      linear_combination (-2 * s) * e4 + (1 - t) * e1 + t * e2
    rw [← e7]
    have := mul_le_mul_of_nonneg_left e5 (sub_nonneg.2 ht.2)
    have := mul_le_mul_of_nonneg_left e6 ht.1
    linarith
  eventually_sum_le {γ a b q c} hγ _ _ _ _ ha hb δ hδ h ε hε := by
    obtain ⟨α, ha', hα⟩ := exists_eq_add q a
    obtain ⟨β, hb', hβ⟩ := exists_eq_add q b
    rw [dist_comm a q, ← hα] at ha h ⊢
    rw [dist_comm b q, ← hβ] at hb h ⊢
    have h3 : dist a b ≤ |α - β| := by
      conv_lhs => rw [ha', hb']
      exact dist_add_add_le _ _ _
    have hlim : Tendsto (fun h : ℝ => h * dist q c) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (gt_mem_nhds ha), hlim.eventually (gt_mem_nhds hb),
      Ioc_mem_nhdsGT one_pos] with u k1 k2 k3
    obtain ⟨η, hq, hη⟩ := exists_eq_add q (γ u)
    rw [hγ.dist_left ⟨k3.1.le, k3.2⟩] at hη
    have k4 : dist a (γ u) ≤ |α - η| := by
      rw [ha', hq]
      exact dist_add_add_le _ _ _
    have k5 : dist b (γ u) ≤ |β - η| := by
      rw [hb', hq]
      exact dist_add_add_le _ _ _
    rw [← hη] at k1 k2 ⊢
    refine (add_le_add k4 k5).trans ?_
    have k6 : 0 ≤ (δ + ε) * |η| := mul_nonneg (by linarith) (abs_nonneg η)
    rcases lt_or_ge (α * β) 0 with k7 | k7
    · obtain ⟨k8, k9⟩ := abs_le.1 (le_refl |η|)
      rcases mul_neg_iff.1 k7 with ⟨k10, k11⟩ | ⟨k10, k11⟩
      · rw [abs_of_pos k10] at k1 ⊢
        rw [abs_of_neg k11] at k2 ⊢
        rw [abs_of_nonneg (a := α - η) (by linarith), abs_of_nonpos (a := β - η) (by linarith)]
        linarith
      · rw [abs_of_neg k10] at k1 ⊢
        rw [abs_of_pos k11] at k2 ⊢
        rw [abs_of_nonpos (a := α - η) (by linarith), abs_of_nonneg (a := β - η) (by linarith)]
        linarith
    · have k8 : dist a b ^ 2 ≤ (α - β) ^ 2 := by
        rw [← sq_abs (α - β)]
        exact pow_le_pow_left₀ dist_nonneg h3 2
      have k9 := mul_pos ha hb
      have k10 : |α| * |β| = α * β := by rw [← abs_mul, abs_of_nonneg k7]
      rw [k10] at h k9
      rw [sq_abs, sq_abs] at h
      have k11 : 2 ≤ δ := by
        by_contra k11
        have k12 : 0 < 4 - δ ^ 2 := by nlinarith
        linarith [mul_pos k12 k9]
      have k12 := abs_sub α η
      have k13 := abs_sub β η
      nlinarith [abs_nonneg η]

/-- Distances on the circle of length `20`. -/
theorem dist_coe {x t : ℝ} (h : |x - t| ≤ 10) :
    dist (x : AddCircle (20 : ℝ)) (t : AddCircle (20 : ℝ)) = |x - t| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_coe_eq_abs_iff _ (by norm_num)]
  exact h.trans_eq (by norm_num)

/-- **The converse fails**, also in a space of non-negative curvature: on the circle of length `20`
small balls about `0` are strained by the points `± 9` with any quality, since they lie between
these points.  But the two points are close to each other on the other side of the circle, so they
are no strainer at `0`. -/
theorem exists_isStrained_not_isStrainer :
    IsAlmostNonnegCurvedOn (univ : Set (AddCircle (20 : ℝ))) 0 ∧ ∃ m a b : AddCircle (20 : ℝ),
      (∀ δ > 0, ∃ ρ, IsStrained univ 0 δ ρ m ![a] ![b]) ∧
        ∀ δ ≤ π / 2, ¬ IsStrainer δ ![a] ![b] m := by
  refine ⟨isAlmostNonnegCurvedOn_addCircle (by norm_num), (0 : ℝ), (9 : ℝ), (-9 : ℝ),
    fun δ hδ => ⟨min 1 (8 * δ), ?_⟩, fun δ hδ h => ?_⟩
  · have key : ∀ y ∈ closedBall ((0 : ℝ) : AddCircle (20 : ℝ)) (min 1 (8 * δ)), ∃ t : ℝ, |t| ≤ 1 ∧
        dist ((9 : ℝ) : AddCircle (20 : ℝ)) y = 9 - t ∧
        dist ((-9 : ℝ) : AddCircle (20 : ℝ)) y = 9 + t := by
      intro y hy
      obtain ⟨t, rfl, ht⟩ := exists_eq_add ((0 : ℝ) : AddCircle (20 : ℝ)) y
      rw [mem_closedBall, dist_comm, ← ht] at hy
      have ht' := hy.trans (min_le_left _ _)
      obtain ⟨h1, h2⟩ := abs_le.1 ht'
      rw [← AddCircle.coe_add, zero_add, dist_coe (abs_le.2 ⟨by linarith, by linarith⟩),
        dist_coe (abs_le.2 ⟨by linarith, by linarith⟩)]
      exact ⟨t, ht', abs_of_nonneg (by linarith), by
        rw [abs_of_nonpos (by linarith)]
        ring⟩
    refine ⟨lt_min one_pos (by linarith), subset_univ _, fun _ => ⟨trivial, trivial⟩,
      fun i y hy => ?_, fun i y hy z hz => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    · obtain ⟨t, ht, h1, h2⟩ := key y hy
      obtain ⟨h3, h4⟩ := abs_le.1 ht
      simp only [Matrix.cons_val_fin_one, h1, h2]
      constructor <;> refine (min_le_right _ _).trans ?_ <;> nlinarith
    · obtain ⟨t, -, h1, h2⟩ := key y hy
      obtain ⟨u, -, h3, h4⟩ := key z hz
      simp only [Matrix.cons_val_fin_one, h1, h2, h3, h4]
      have := mul_nonneg hδ.le (dist_nonneg (x := y) (y := z))
      linarith
  · have h1 : dist ((9 : ℝ) : AddCircle (20 : ℝ)) (-9 : ℝ) = 2 := by
      have : ((-9 : ℝ) : AddCircle (20 : ℝ)) = (11 : ℝ) := by
        rw [← sub_eq_zero, ← AddCircle.coe_sub, show (-9 : ℝ) - 11 = -20 by norm_num,
          AddCircle.coe_neg, AddCircle.coe_period, neg_zero]
      rw [this, dist_coe] <;> norm_num
    have h2 : comparisonAngle ((9 : ℝ) : AddCircle (20 : ℝ)) (0 : ℝ) (-9 : ℝ) ≤ π / 2 := by
      rw [comparisonAngle, arccos_le_pi_div_two, h1, dist_coe (by norm_num), dist_coe (by norm_num)]
      norm_num
    exact absurd (h.opposite 0) (not_lt.2 (h2.trans (by linarith)))

end Circle

end Published3.Links.StrainedBall
