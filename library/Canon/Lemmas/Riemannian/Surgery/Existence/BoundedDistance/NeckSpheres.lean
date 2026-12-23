/-
Separated points in a neck.
-/
import Canon.Lemmas.Riemannian.Geometrisation.ChartDistance
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckMetric

/-!
# Separated points in a neck

On the scale of a neck boundedly many points near its middle are separated by a given distance,
and its middle sphere is not small: it has two points equally far from any given point, at
distance at least `1/(3√Q)` from each other.

* `Riemannian.Surgery.IsNeck.scal_near_of_dist_lt`: the curvature near the middle of a neck.
* `Riemannian.Surgery.exists_card_le_of_separated`: the packing bound.
* `Riemannian.Surgery.IsNeck.exists_antipodes`: the two points.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Bundle Set Metric Function

noncomputable section

set_option maxSynthPendingDepth 4

namespace Riemannian.Surgery

open Coord (Space)

universe u

variable {M : Type u} [MetricSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {ε Q : ℝ} {φ : Space 3 → M}
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))

include hd in
/-- **Curvature near the middle of a neck.** -/
theorem IsNeck.scal_near_of_dist_lt (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {η : ℝ}
    (hscal : ∀ z ∈ shell 3 ε⁻¹, |Global.scal g (φ z) - Q| ≤ η * Q) {a : Space 3} (ha : ‖a‖ = 1)
    {z : M} (hz : √Q * dist (φ a) z < ε⁻¹) : |Global.scal g z - Q| ≤ η * Q := by
  obtain ⟨b, hb, hbz, -⟩ := h.exists_eq_of_dist_lt hd hε (norm_pos_iff.1 (ha ▸ one_pos)) (z := z)
    (by rwa [ha, Real.log_one, abs_zero, zero_add])
  exact hbz ▸ hscal b hb

/-- **Packing in a neck.** There are boundedly many points within `W/√Q` of a point of the middle
sphere of a neck of scale `Q` at mutual distances at least `δ/√Q`. -/
theorem exists_card_le_of_separated {δ : ℝ} (hδ : 0 < δ) (W : ℝ) :
    ∃ N : ℕ, ∀ {M : Type u} [MetricSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)},
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
        ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y)) →
      ∀ {ε Q : ℝ} {φ : Space 3 → M} {a : Space 3}, IsNeck g ε Q φ → ε ≤ 1 → W + 1 < ε⁻¹ →
        ‖a‖ = 1 → ∀ A : Finset M, (∀ x ∈ A, √Q * dist (φ a) x ≤ W) →
          (∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → δ ≤ √Q * dist x x') → A.card ≤ N := by
  classical
  set r := min (δ / 16) (1 / 4) * Real.exp (-W) with hr
  have hr0 : 0 < r := mul_pos (lt_min (by linarith) (by norm_num)) (Real.exp_pos _)
  have hc : IsCompact {x : Space 3 | Real.exp (-W) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp W} :=
    (isCompact_closedBall (0 : Space 3) (Real.exp W)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx => by simpa using hx.2
  obtain ⟨F, -, hF, hcov⟩ := hc.finite_cover_balls hr0
  refine ⟨hF.toFinset.card, fun {M} _ _ _ {g} hd {ε Q φ a} h hε hW ha A hA hsep => ?_⟩
  have hQ := Real.sqrt_pos.2 h.scale_pos
  have hlog : ∀ x ∈ A, ∃ b ∈ shell 3 ε⁻¹, φ b = x ∧ |Real.log ‖b‖| ≤ W := fun x hx => by
    obtain ⟨b, hb, hbx, hle⟩ := h.exists_eq_of_dist_lt hd hε (norm_pos_iff.1 (ha ▸ one_pos))
      (z := x) (by rw [ha, Real.log_one, abs_zero, zero_add]; linarith [hA x hx])
    rw [ha, Real.log_one, sub_zero] at hle
    exact ⟨b, hb, hbx, hle.trans (hA x hx)⟩
  choose! β hβ hβx hβW using hlog
  have hband : ∀ x ∈ A, Real.exp (-W) ≤ ‖β x‖ ∧ ‖β x‖ ≤ Real.exp W := fun x hx => by
    have h0 : 0 < ‖β x‖ := norm_pos_iff.2 (ne_zero_of_mem_shell (hβ x hx))
    obtain ⟨h1, h2⟩ := abs_le.1 (hβW x hx)
    exact ⟨(Real.le_log_iff_exp_le h0).1 h1, (Real.log_le_iff_le_exp h0).1 h2⟩
  have hcentre : ∀ x ∈ A, ∃ f ∈ F, β x ∈ Metric.ball f r := fun x hx => by
    simpa using hcov (hband x hx)
  choose! f hf hfr using hcentre
  refine Finset.card_le_card_of_injOn f (fun x hx => hF.mem_toFinset.2 (hf x hx))
    fun x hx x' hx' he => by_contra fun hne => ?_
  have hbb : ‖β x' - β x‖ < 2 * r := by
    have h1 := hfr x hx
    have h2 := hfr x' hx'
    rw [mem_ball] at h1 h2
    rw [← he] at h2
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (β x') (β x) (f x)]
  have hrW : r ≤ Real.exp (-W) / 4 := by
    rw [hr]
    nlinarith [min_le_right (δ / 16) (1 / 4 : ℝ), Real.exp_pos (-W)]
  let η : ℝ → Space 3 := fun t => β x + t • (β x' - β x)
  have hηn : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-W) / 2 ≤ ‖η t‖ ∧
      ‖η t‖ ≤ Real.exp W + Real.exp (-W) / 2 := fun t ht => by
    have h1 : ‖t • (β x' - β x)‖ ≤ Real.exp (-W) / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [mul_le_of_le_one_left (norm_nonneg (β x' - β x)) ht.2]
    obtain ⟨h2, h3⟩ := hband x hx
    exact ⟨by linarith [norm_le_add_norm_add (β x) (t • (β x' - β x))],
      (norm_add_le _ _).trans (by linarith)⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ shell 3 ε⁻¹ := fun t ht => by
    obtain ⟨h1, h2⟩ := hηn t ht
    have h0 : 0 < ‖η t‖ := lt_of_lt_of_le (by positivity) h1
    refine mem_shell_of_abs_log_lt (norm_pos_iff.1 h0) (lt_of_le_of_lt ?_ hW)
    refine abs_le.2 ⟨(Real.le_log_iff_exp_le h0).2 (le_trans ?_ h1),
      (Real.log_le_iff_le_exp h0).2 (h2.trans ?_)⟩
    · rw [neg_add, Real.exp_add, Real.exp_neg 1]
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ two_pos this) (Real.exp_pos _).le
    · rw [Real.exp_add]
      have h4 : 2 * Real.exp W ≤ Real.exp W * Real.exp 1 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)])
          (Real.exp_pos _).le
      have h5 : Real.exp (-W) / 2 ≤ Real.exp W := by
        linarith [(hband x hx).1, (hband x hx).2, Real.exp_pos W]
      linarith
  have hηd : ∀ t, HasDerivAt η (β x' - β x) t := fun t => by
    simpa [η] using ((hasDerivAt_id t).smul_const (β x' - β x)).const_add (β x)
  have hmain := h.dist_le_of_speed_le hd (b := δ / 2 / √Q) (η := η) (by positivity)
    (by fun_prop) hηd hmem fun t ht => ?_
  · simp only [η, zero_smul, add_zero, one_smul, add_sub_cancel, hβx x hx, hβx x' hx'] at hmain
    have h1 := hsep x hx x' hx' hne
    have h2 : √Q * dist x x' ≤ δ / 2 := by rwa [le_div_iff₀' hQ] at hmain
    linarith
  · refine (h.pullback_bounds hε (hmem t ht) _).2.trans ?_
    have h1 := (hηn t ht).1
    have h0 : 0 < ‖η t‖ := lt_of_lt_of_le (by positivity) h1
    rw [real_inner_self_eq_norm_sq, div_pow, Real.sq_sqrt h.scale_pos.le, div_mul_eq_mul_div,
      div_le_div_iff₀ (mul_pos h.scale_pos (pow_pos h0 2)) h.scale_pos]
    have h3 : r * 16 ≤ δ * Real.exp (-W) := by
      rw [hr]
      nlinarith [min_le_left (δ / 16) (1 / 4 : ℝ), Real.exp_pos (-W)]
    have h4 : 2 * ‖β x' - β x‖ ≤ δ / 2 * ‖η t‖ := by
      linarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ δ / 2)]
    have h5 : 4 * ‖β x' - β x‖ ^ 2 ≤ (δ / 2) ^ 2 * ‖η t‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (by positivity) h4 2]
    calc 3 * ‖β x' - β x‖ ^ 2 * Q ≤ (δ / 2) ^ 2 * ‖η t‖ ^ 2 * Q :=
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖β x' - β x‖]) h.scale_pos.le
      _ = (δ / 2) ^ 2 * (Q * ‖η t‖ ^ 2) := by ring

/-- A neck is an open map on its shell. -/
theorem IsNeck.isOpenMap_restrict (h : IsNeck g ε Q φ) (hε : ε < 2) :
    IsOpenMap ((shell 3 ε⁻¹).domRestrict φ) := by
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  rw [show (shell 3 ε⁻¹).domRestrict φ = φ ∘ Subtype.val from rfl, comp_apply, ← Filter.map_map,
    (isOpen_shell 3 ε⁻¹).isOpenEmbedding_subtypeVal.map_nhds_eq, h.map_nhds hε x.2]

include hd in
/-- Opposite points of the middle sphere of a neck are at distance at least `1/(3√Q)`. -/
theorem IsNeck.le_dist_neg (h : IsNeck g ε Q φ) (hε : ε ≤ 1 / 2) {v : Space 3} (hv : ‖v‖ = 1) :
    1 / (3 * √Q) ≤ dist (φ v) (φ (-v)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have hQ := Real.sqrt_pos.2 h.scale_pos
  have hε2 : 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ two_pos h.quality_pos]
    linarith
  -- the neck as a partial homeomorphism
  by_contra hlt
  have hball : closedBall v (1 / 2) ⊆ shell 3 ε⁻¹ := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le v w
    have h2 := norm_sub_norm_le w v
    rw [hv] at h1 h2
    rw [norm_sub_rev] at h1
    have hw0 : 0 < ‖w‖ := by linarith
    refine mem_shell_of_abs_log_lt (norm_pos_iff.1 hw0) (lt_of_lt_of_le ?_ hε2)
    refine abs_lt.2 ⟨(Real.lt_log_iff_exp_lt hw0).2 ?_, (Real.log_lt_iff_lt_exp hw0).2 ?_⟩
    · have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [Real.exp_neg]
      exact lt_of_le_of_lt (inv_anti₀ (by norm_num) h3) (by linarith)
    · linarith [Real.add_one_le_exp (2 : ℝ)]
  let f : OpenPartialHomeomorph (Space 3) M :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (h.injOn.toPartialEquiv φ (shell 3 ε⁻¹))
      h.contMDiffOn.continuousOn (h.isOpenMap_restrict (by linarith)) (isOpen_shell 3 ε⁻¹)
  have hdiff : ∀ w ∈ closedBall v (1 / 2), MDifferentiableAt (𝓡 3) (𝓡 3) φ w := fun w hw =>
    (h.contMDiffOn.contMDiffAt ((isOpen_shell 3 _).mem_nhds (hball hw))).mdifferentiableAt (by simp)
  have hlow : ∀ w ∈ closedBall v (1 / 2), ∀ u : Space 3, ENNReal.ofReal (2 / (3 * √Q)) * ‖u‖ₑ ≤
      ‖(mfderiv (𝓡 3) (𝓡 3) φ w u : TangentSpace (𝓡 3) (φ w))‖ₑ := fun w hw u => by
    have hwm := hball hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hw1 : ‖w‖ ≤ 3 / 2 := by linarith [norm_sub_norm_le w v, hv]
    rw [enorm_tangentSpace_eq g, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (h.pullback_bounds (by linarith) hwm u).1)
    have h0 : 0 < ‖w‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hwm)
    rw [real_inner_self_eq_norm_sq, mul_pow, div_pow, mul_pow, Real.sq_sqrt h.scale_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_div_iff₀ (mul_pos (by norm_num) h.scale_pos) (mul_pos h.scale_pos (pow_pos h0 2))]
    nlinarith [h.scale_pos, pow_le_pow_left₀ h0.le hw1 2]
  have hq : Manifold.riemannianEDist (𝓡 3) (φ v) (φ (-v)) <
      ENNReal.ofReal (2 / (3 * √Q) * (1 / 2)) := by
    rw [hd]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ((not_le.1 hlt).trans_eq ?_)
    ring
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) 1 f.symm f.target := by
    rintro z ⟨x, hx, rfl⟩
    exact ((h.contMDiffAt_invFunOn (by linarith) hx).of_le (by simp)).contMDiffWithinAt
  obtain ⟨w, hw, hwe⟩ := Manifold.exists_eq_of_riemannianEDist_lt (f := f) (y := v) (s := 1 / 2)
    (c := 2 / (3 * √Q)) one_half_pos (by positivity) hball hdiff hsm hlow (q := φ (-v)) hq
  have hwv : w = -v := h.injOn (hball hw) (mem_shell_of_norm_eq_one (by linarith) (by rw [norm_neg, hv])) hwe
  rw [hwv, mem_closedBall, dist_eq_norm, show -v - v = (-2 : ℝ) • v by module, norm_smul,
    hv] at hw
  norm_num at hw

include hd in
/-- **Two points of the middle sphere far apart**, at the same distance from a given point. -/
theorem IsNeck.exists_antipodes (h : IsNeck g ε Q φ) (hε : ε ≤ 1 / 2) (y : M) :
    ∃ v : Space 3, ‖v‖ = 1 ∧ dist y (φ v) = dist y (φ (-v)) ∧
      1 / (3 * √Q) ≤ dist (φ v) (φ (-v)) := by
  have hε2 : 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ two_pos h.quality_pos]
    linarith
  have hsh : ∀ v : Space 3, ‖v‖ = 1 → v ∈ shell 3 ε⁻¹ := fun v hv =>
    mem_shell_of_norm_eq_one (by linarith) hv
  -- a great circle and the intermediate value theorem
  let c : ℝ → Space 3 := fun θ =>
    Real.cos θ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.sin θ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hcn : ∀ θ, ‖c θ‖ = 1 := fun θ => by
    have : ‖c θ‖ ^ 2 = 1 := by
      simp only [c, norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
        EuclideanSpace.inner_single_left, PiLp.single_apply,
        PiLp.norm_single, Real.norm_eq_abs, mul_pow, sq_abs]
      simp
    nlinarith [norm_nonneg (c θ)]
  have hcπ : c Real.pi = -c 0 := by simp [c]
  set F : ℝ → ℝ := fun θ => dist y (φ (c θ)) - dist y (φ (-c θ)) with hFdef
  have hcont : ContinuousOn F (Icc 0 Real.pi) := by
    have hc : Continuous c := by fun_prop
    refine (continuous_dist.comp_continuousOn (continuousOn_const.prodMk
      (h.contMDiffOn.continuousOn.comp hc.continuousOn fun θ _ => hsh _ (hcn θ)))).sub ?_
    exact continuous_dist.comp_continuousOn (continuousOn_const.prodMk
      (h.contMDiffOn.continuousOn.comp hc.neg.continuousOn fun θ _ =>
        hsh _ (by simp only [Pi.neg_apply, norm_neg, hcn θ])))
  obtain ⟨θ, -, hθ⟩ : (0 : ℝ) ∈ F '' Icc 0 Real.pi := by
    have hF : F Real.pi = -F 0 := by simp [hFdef, hcπ]
    rcases le_total (F 0) 0 with h0 | h0
    · exact intermediate_value_Icc Real.pi_pos.le hcont ⟨h0, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hcont ⟨by linarith, h0⟩
  exact ⟨c θ, hcn θ, sub_eq_zero.1 hθ, h.le_dist_neg hd hε (hcn θ)⟩

end Riemannian.Surgery
