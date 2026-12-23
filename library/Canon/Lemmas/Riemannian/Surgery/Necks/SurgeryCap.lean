/-
The neck of a surgery cap and the caps that meet its core.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapCoordinates
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.Existence.CapGeometry
import Canon.Lemmas.Riemannian.Surgery.Existence.Stability
import Canon.Lemmas.Riemannian.Surgery.Necks.CappedComponent
import Canon.Lemmas.Riemannian.Surgery.Necks.Inversion

/-!
# The neck of a surgery cap

The standard cap is the cylinder outside the unit ball, so a surgery cap is a long neck there. Its
scalar curvature is comparable to its scale on all of its ball, and a cap of the manifold that
contains a point outside this ball misses the core bounded by a sphere well inside the neck.

* `Riemannian.Surgery.IsSurgeryCap.isNeck_far`, `isNeckCentre_far`: the neck.
* `Riemannian.Surgery.exists_scal_surgeryCap_ball`: the scalar curvature on the ball.
* `Riemannian.Surgery.exists_surgeryCap_core`: the core.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Metric

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)
open StandardCap (capCoord capCoord_of_one_le)

universe u

/-- Outside the unit ball the standard cap is the cylinder. -/
theorem capCoord_eq_cylinder {x : Space 3} (hx : 1 ≤ ‖x‖) : capCoord x = cylinder x := by
  ext u v
  rw [capCoord_of_one_le hx, cylinder_apply]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {δ ε Q t : ℝ} {ψ : Space 3 → M}

/-- Two points of one ball lie within the sum of the radii of each other. -/
theorem mem_ball_add_of_mem_ball_of_mem_ball {y w x : M} {r r' : ℝ}
    (hw : w ∈ Riemannian.ball g y r) (hx : x ∈ Riemannian.ball g y r') :
    x ∈ Riemannian.ball g w (r + r') := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have h1 : Manifold.riemannianEDist (𝓡 3) y w < ENNReal.ofReal r := hw
  have h2 : Manifold.riemannianEDist (𝓡 3) y x < ENNReal.ofReal r' := hx
  have hr : 0 < r := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le h1)
  have hr' : 0 < r' := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le h2)
  show Manifold.riemannianEDist (𝓡 3) w x < ENNReal.ofReal (r + r')
  rw [ENNReal.ofReal_add hr.le hr'.le]
  exact (Manifold.riemannianEDist_triangle (y := y)).trans_lt
    (ENNReal.add_lt_add (Manifold.riemannianEDist_comm.trans_lt h1) h2)

/-- The dilation by `exp t` of a point of the shell of width `1/ε` lies outside the unit ball and
in the ball of a cap, if the neck fits. -/
theorem one_lt_norm_exp_smul (ht : ε⁻¹ ≤ t) (htδ : t + ε⁻¹ ≤ δ⁻¹) {x : Space 3}
    (hx : x ∈ shell 3 ε⁻¹) :
    1 < ‖Real.exp t • x‖ ∧ Real.exp t • x ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹) := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) ≤ Real.exp t * Real.exp (-ε⁻¹) := by
          rw [← Real.exp_add]; exact Real.one_le_exp_iff.2 (by linarith)
      _ < Real.exp t * ‖x‖ := mul_lt_mul_of_pos_left hx.1 (Real.exp_pos t)
  · calc Real.exp t * ‖x‖ < Real.exp t * Real.exp ε⁻¹ :=
          mul_lt_mul_of_pos_left hx.2 (Real.exp_pos t)
      _ ≤ Real.exp δ⁻¹ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 htδ

/-- **The neck of a surgery cap.** Where the logarithm of the radius is at least `1/ε` away from
`0` and from the end, a cap of quality at most `ε` is an `ε`-neck. -/
theorem IsSurgeryCap.isNeck_far (h : IsSurgeryCap g δ Q ψ) (hQ : 0 < Q) (hε : 0 < ε) (hδ : 0 < δ)
    (hδε : δ ≤ ε) (ht : ε⁻¹ ≤ t) (htδ : t + ε⁻¹ ≤ δ⁻¹) :
    IsNeck g ε Q fun z => ψ (Real.exp t • z) := by
  have hmaps : MapsTo (fun z : Space 3 => Real.exp t • z) (shell 3 ε⁻¹)
      (Metric.ball 0 (Real.exp δ⁻¹)) := fun z hz => (one_lt_norm_exp_smul ht htδ hz).2
  have hc : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  refine ⟨hε, hQ, h.contMDiffOn.comp
    ((contDiff_const_smul (Real.exp t)).contMDiff.contMDiffOn) hmaps,
    fun a ha b hb hab => smul_right_injective (Space 3) hc (h.injOn (hmaps ha) (hmaps hb) hab),
    fun j hj x hx => ?_⟩
  set F : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ := fun w => Q • pullback g ψ w - capCoord w
  have hev : (fun z => Q • pullback g (fun z => ψ (Real.exp t • z)) z - cylinder z) =ᶠ[𝓝 x]
      fun z => Real.exp t ^ 2 • F (Real.exp t • z) := by
    filter_upwards [(isOpen_shell 3 ε⁻¹).mem_nhds hx] with z hz
    obtain ⟨h1, h2⟩ := one_lt_norm_exp_smul ht htδ hz
    rw [pullback_comp_smul g ((h.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds h2))
      |>.mdifferentiableAt (by simp)), smul_sub, capCoord_eq_cylinder h1.le,
      sq_smul_cylinder_smul hc, smul_comm]
  obtain ⟨h1, h2⟩ := one_lt_norm_exp_smul ht htδ hx
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds,
    norm_iteratedFDeriv_smul_comp_smul F (pow_ne_zero 2 hc) hc, abs_pow, Real.abs_exp, ← pow_add,
    ← mul_assoc, ← mul_pow, mul_comm ‖x‖, show Real.exp t * ‖x‖ = ‖Real.exp t • x‖ by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    ((h.close j (hj.trans (inv_anti₀ hδ hδε)) _ h2).trans hδε)
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _

/-- Points of a cap with logarithmic radius at least `1/ε` away from `0` and from the end are
centres of `ε`-necks. -/
theorem IsSurgeryCap.isNeckCentre_far (h : IsSurgeryCap g δ Q ψ) (hQ : 0 < Q) (hε : 0 < ε)
    (hδ : 0 < δ) (hδε : δ ≤ ε) {x : Space 3} (hx : x ≠ 0) (ht : ε⁻¹ ≤ Real.log ‖x‖)
    (htδ : Real.log ‖x‖ + ε⁻¹ ≤ δ⁻¹) : IsNeckCentre g ε (ψ x) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨Q, _, h.isNeck_far hQ hε hδ hδε ht htδ, ‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  · rw [Real.exp_log hx0, smul_inv_smul₀ hx0.ne']

/-- **The scalar curvature on the ball of a cap** of small quality is within a fixed factor of
its scale. -/
theorem exists_scal_surgeryCap_ball :
    ∃ δ₀ > 0, ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {δ Q : ℝ} {ψ : Space 3 → M}, IsSurgeryCap g δ Q ψ → 0 < δ → δ ≤ δ₀ → 0 < Q →
        ∀ x ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹),
          c * Q ≤ Global.scal g (ψ x) ∧ Global.scal g (ψ x) ≤ c⁻¹ * Q := by
  obtain ⟨δ₁, hδ₁, c₁, hc₁, C₁, hcore₁⟩ := exists_scal_surgeryCap.{u} 1
  set c := min c₁ (max C₁ 1)⁻¹ with hcdef
  have hc : 0 < c := lt_min hc₁ (by positivity)
  obtain ⟨ε₁, hε₁, hneck⟩ := exists_scal_near_neck (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min δ₁ (ε₁ / 2), lt_min hδ₁ (half_pos hε₁), min c (1 / 2), lt_min hc (by norm_num),
    min_le_right _ _, fun {_} _ _ _ g {δ Q ψ} hψ hδ hδ' hQ x hx => ?_⟩
  have hδε : δ ≤ ε₁ / 2 := hδ'.trans (min_le_right _ _)
  have hc' : (0 : ℝ) < min c (1 / 2) := lt_min hc (by norm_num)
  suffices hkey : c * Q ≤ Global.scal g (ψ x) ∧ Global.scal g (ψ x) ≤ c⁻¹ * Q ∨
      |Global.scal g (ψ x) - Q| ≤ 1 / 2 * Q by
    rcases hkey with ⟨h1, h2⟩ | h
    · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hQ.le).trans h1, h2.trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hc' (min_le_left _ _)) hQ.le)⟩
    · have h2 : (2 : ℝ) ≤ (min c (1 / 2))⁻¹ := by
        refine le_trans (le_of_eq ?_) (inv_anti₀ hc' (min_le_right c (1 / 2)))
        norm_num
      refine ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hQ.le).trans
        (by linarith [(abs_le.1 h).1]), le_trans ?_ (mul_le_mul_of_nonneg_right h2 hQ.le)⟩
      linarith [(abs_le.1 h).2]
  rcases le_or_gt ‖x‖ 1 with hx1 | hx1
  · obtain ⟨h1, h2⟩ := hcore₁ g hψ hδ (hδ'.trans (min_le_left _ _)) hQ x
      (mem_closedBall_zero_iff.2 hx1)
    refine Or.inl ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hQ.le).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right ((le_max_left C₁ 1).trans ?_) hQ.le)⟩
    exact (le_inv_comm₀ (by positivity) hc).2 (min_le_right _ _)
  refine Or.inr ?_
  set L := Real.log ‖x‖
  have hx0 : 0 < ‖x‖ := one_pos.trans hx1
  have hL0 : 0 < L := Real.log_pos hx1
  have hL1 : L < δ⁻¹ := (Real.log_lt_iff_lt_exp hx0).2 (mem_ball_zero_iff.1 hx)
  have hroom : 2 * ε₁⁻¹ ≤ δ⁻¹ := by
    have h := inv_anti₀ hδ hδε
    rwa [inv_div, div_eq_mul_inv] at h
  set t := max ε₁⁻¹ (min L (δ⁻¹ - ε₁⁻¹))
  have ht : ε₁⁻¹ ≤ t := le_max_left _ _
  have htδ : t + ε₁⁻¹ ≤ δ⁻¹ := by
    have : t ≤ δ⁻¹ - ε₁⁻¹ := max_le (by linarith) (min_le_right _ _)
    linarith
  have hlow : L - ε₁⁻¹ < t := lt_max_of_lt_right (lt_min (by linarith [inv_pos.2 hε₁]) (by linarith))
  have hhigh : t < L + ε₁⁻¹ := max_lt (by linarith) ((min_le_left _ _).trans_lt (by
    linarith [inv_pos.2 hε₁]))
  have hmem : Real.exp (-t) • x ∈ shell 3 ε₁⁻¹ := by
    have hn : ‖Real.exp (-t) • x‖ = Real.exp (L - t) := by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, sub_eq_neg_add, Real.exp_add,
        Real.exp_log hx0]
    exact ⟨by rw [hn]; exact Real.exp_lt_exp.2 (by linarith),
      by rw [hn]; exact Real.exp_lt_exp.2 (by linarith)⟩
  have h := hneck g (hψ.isNeck_far hQ hε₁ hδ (by linarith) ht htδ) le_rfl _ hmem
  rwa [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h

/-- **The core of a surgery cap.** For each `ε` and `C` there is a radius `exp t` with this: on
caps of small quality the image of that closed ball is compact, connected, bounded by the middle
sphere of an `ε`-neck, contains the closed unit ball inside, and no cap with constant `C` through
a point outside the ball of radius `exp (2 t)` of the surgery cap meets it. -/
theorem exists_surgeryCap_core :
    ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 1 ≤ C → ∃ δ₀ > 0, ∃ t : ℝ, 0 < t ∧
      ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {δ Q : ℝ} {ψ : Space 3 → M}, IsSurgeryCap g δ Q ψ → 0 < δ → δ ≤ δ₀ → 0 < Q →
        2 * t + ε⁻¹ ≤ δ⁻¹ ∧ δ ≤ ε ∧
        (IsNeck g ε Q fun z => ψ (Real.exp t • z)) ∧
        IsCompact (ψ '' closedBall 0 (Real.exp t)) ∧
        IsPreconnected (ψ '' closedBall 0 (Real.exp t)) ∧
        frontier (ψ '' closedBall 0 (Real.exp t)) ⊆
          (fun z => ψ (Real.exp t • z)) '' sphere 0 1 ∧
        ψ '' closedBall 0 1 ⊆ interior (ψ '' closedBall 0 (Real.exp t)) ∧
        ∀ x ∉ ψ '' Metric.ball 0 (Real.exp (2 * t)), ∀ (y : M) (K : Set M) (Q' : ℝ), 0 < Q' →
          IsPreconnected K → x ∈ K → (∀ w ∈ K, Q' ≤ C * Global.scal g w ∧
            Global.scal g w ≤ C * Q' ∧ w ∈ Riemannian.ball g y (C / √Q')) →
          Disjoint K (ψ '' closedBall 0 (Real.exp t)) := by
  intro ε hε C hC
  obtain ⟨δ₁, hδ₁, c, hc, -, hscal⟩ := exists_scal_surgeryCap_ball.{u}
  set L := 2 * C * √(C / c)
  have hL : 0 ≤ L := by positivity
  set ε' := min (min ε 1) (L + 2)⁻¹
  have hε' : 0 < ε' := lt_min (lt_min hε one_pos) (by positivity)
  have hε'ε : ε' ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hε'1 : ε' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hLε : L + 2 ≤ ε'⁻¹ := (le_inv_comm₀ (by positivity) hε').2 (min_le_right _ _)
  refine ⟨min δ₁ (ε' / 3), lt_min hδ₁ (div_pos hε' three_pos), ε'⁻¹,
    inv_pos.2 hε', fun {_} _ _ _ _ g {δ Q ψ} hψ hδ hδ₀ hQ => ?_⟩
  simp only [le_min_iff] at hδ₀
  obtain ⟨hd1, hd3⟩ := hδ₀
  set t := ε'⁻¹
  have h2tδ : 2 * t + ε⁻¹ ≤ δ⁻¹ := by
    have h := inv_anti₀ hδ hd3
    rw [inv_div, div_eq_mul_inv] at h
    linarith [inv_anti₀ hε' hε'ε]
  have htδ : t + ε'⁻¹ ≤ δ⁻¹ := by linarith [inv_pos.2 hε]
  have hN : IsNeck g ε' Q fun z => ψ (Real.exp t • z) :=
    hψ.isNeck_far hQ hε' hδ (by linarith) le_rfl htδ
  have hball : closedBall (0 : Space 3) (Real.exp t) ⊆ Metric.ball 0 (Real.exp δ⁻¹) :=
    Metric.closedBall_subset_ball (Real.exp_lt_exp.2 (by linarith [inv_pos.2 hε']))
  obtain ⟨Φ, hΦs, hΦψ, -, -⟩ := hψ.exists_openPartialHomeomorph hδ (by linarith) hQ
  have hcont : ContinuousOn ψ (closedBall 0 (Real.exp t)) :=
    hψ.contMDiffOn.continuousOn.mono hball
  have hKk := (isCompact_closedBall (0 : Space 3) (Real.exp t)).image_of_continuousOn hcont
  have hopen : IsOpen (ψ '' Metric.ball 0 (Real.exp t)) := by
    rw [← hΦψ]
    exact Φ.isOpen_image_of_subset_source Metric.isOpen_ball
      (hΦs ▸ Metric.ball_subset_closedBall.trans hball)
  have hsph : (fun z => ψ (Real.exp t • z)) '' sphere 0 1 = ψ '' sphere 0 (Real.exp t) := by
    rw [← image_image, image_smul, _root_.smul_sphere _ _ zero_le_one, smul_zero, Real.norm_eq_abs,
      Real.abs_exp, mul_one]
  have hfr : frontier (ψ '' closedBall 0 (Real.exp t)) ⊆ ψ '' sphere 0 (Real.exp t) := by
    rintro _ hy
    obtain ⟨z, hz, rfl⟩ := hKk.isClosed.frontier_subset hy
    refine ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz)
      (not_lt.1 fun hlt => hy.2 ?_)), rfl⟩
    exact interior_maximal (image_mono Metric.ball_subset_closedBall) hopen
      (mem_image_of_mem _ (mem_ball_zero_iff.2 hlt))
  refine ⟨h2tδ, by linarith, hN.mono hε'ε, hKk, (convex_closedBall _ _).isPreconnected.image _ hcont,
    hsph ▸ hfr, ?_, ?_⟩
  · refine Subset.trans (image_mono ?_)
      (interior_maximal (image_mono Metric.ball_subset_closedBall) hopen)
    exact Metric.closedBall_subset_ball (Real.one_lt_exp_iff.2 (inv_pos.2 hε'))
  intro x hx y K Q' hQ' hKc hxK hKb
  refine not_not.1 fun hmeet => hx ?_
  obtain ⟨w, hwK, hw⟩ : (K ∩ ψ '' sphere 0 (Real.exp t)).Nonempty := by
    by_contra hne
    rcases NecksCaps.subset_interior_or_disjoint hKc
      (disjoint_left.2 fun z hz hz' => hne ⟨z, hz, hfr hz'⟩) with h | h
    · exact hx (image_mono (Metric.closedBall_subset_ball
        (Real.exp_lt_exp.2 (by linarith [inv_pos.2 hε']))) (interior_subset (h hxK)))
    · exact hmeet h
  rw [← hsph] at hw
  obtain ⟨a, ha, rfl⟩ := hw
  have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.1 ha
  have ha0 : a ≠ 0 := ne_zero_of_mem_unit_sphere ⟨a, ha⟩
  obtain ⟨-, hwC, hwy⟩ := hKb _ hwK
  obtain ⟨-, -, hxy⟩ := hKb _ hxK
  have hwball : Real.exp t • a ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹) :=
    (one_lt_norm_exp_smul le_rfl htδ (mem_shell_of_norm_eq_one (inv_pos.2 hε') ha1)).2
  have hQQ : c / C * Q ≤ Q' := by
    have h := ((hscal g hψ hδ hd1 hQ _ hwball).1).trans hwC
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), mul_comm Q']
    exact h
  have hrad : C / √Q' + C / √Q' ≤ L / √Q := by
    have h1 : C / √Q' ≤ C / √(c / C * Q) :=
      div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt hQQ)
    have h2 : C / √(c / C * Q) = C * √(C / c) / √Q := by
      rw [Real.sqrt_mul (by positivity), ← inv_div c C, Real.sqrt_inv, div_mul_eq_div_div,
        ← div_eq_mul_inv]
    have h3 : L / √Q = C * √(C / c) / √Q + C * √(C / c) / √Q := by ring
    linarith
  have hz : x ∈ Riemannian.ball g (ψ (Real.exp t • a)) (L / √Q) :=
    ball_subset_ball hrad (mem_ball_add_of_mem_ball_of_mem_ball hwy hxy)
  obtain ⟨b, hb, hbx, -⟩ := hN.exists_abs_log_le_of_mem_ball hε'1 ha0
    (by rw [ha1, Real.log_one, abs_zero, zero_add]; linarith) hz
  refine ⟨_, ?_, hbx⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Real.abs_exp, two_mul, Real.exp_add]
  exact mul_lt_mul_of_pos_left hb.2 (Real.exp_pos t)

end Riemannian.Surgery

end
