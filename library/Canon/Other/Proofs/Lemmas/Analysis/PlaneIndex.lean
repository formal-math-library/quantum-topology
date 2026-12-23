import Canon.Other.Proofs.Lemmas.Analysis.PlaneWinding
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Winding
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# The index of a transverse zero across an axis

Of three vectors along a small circle about a point let the second be independent of the first at
the point and the third vanish there with a derivative that completes the first to a positive
frame. Then the third winds once about the second.

## Main results

* `Canon.eventually_hasLogShift_acrossCoord`
-/

noncomputable section

open Set Filter Function Topology
open scoped RealInnerProductSpace Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Exchanging reference and vector conjugates the coordinate. -/
lemma conj_acrossCoord (a b d : E3) : (starRingEnd ℂ) (acrossCoord a b d) = acrossCoord a d b := by
  apply Complex.ext <;>
    simp [re_acrossCoord, im_acrossCoord, tripleProduct, Matrix.det_fin_three,
      real_inner_comm b d] <;> ring

/-- The coordinates of two vectors span the plane in the sense of their frame with the axis. -/
lemma im_conj_acrossCoord_mul_pos {a c u v : E3} (h : LinearIndependent ℝ ![a, c])
    (huv : 0 < tripleProduct a u v) :
    0 < ((starRingEnd ℂ) (acrossCoord a c u) * acrossCoord a c v).im := by
  rw [conj_acrossCoord, acrossCoord_mul, acrossCoord_self a c, Complex.im_ofReal_mul,
    im_acrossCoord]
  exact mul_pos (re_acrossCoord_self_pos h)
    (mul_pos (norm_pos_iff.2 (by simpa using h.ne_zero 0)) huv)

/-- Nearby windings: `w` winds once about `c` round a transverse zero. -/
theorem eventually_hasLogShift_acrossCoord {a c b : ℂ → E3} {D : ℂ →L[ℝ] E3} {U : Set ℂ}
    (hU : U ∈ 𝓝 0) (ha : ContinuousOn a U) (hc : ContinuousOn c U) (hb : ContinuousOn b U)
    (hD : HasFDerivAt b D 0) (hb0 : b 0 = 0) (hac : LinearIndependent ℝ ![a 0, c 0])
    (hpos : 0 < tripleProduct (a 0) (D 1) (D Complex.I)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HasLogShift (fun t => acrossCoord (a (r * unitPoint t))
      (c (r * unitPoint t)) (b (r * unitPoint t))) 1 := by
  have hu : Continuous unitPoint := by unfold unitPoint; fun_prop
  have hup : Periodic unitPoint 1 := fun t => by simp [unitPoint, mul_add, Circle.exp_add]
  have hun : ∀ t, ‖unitPoint t‖ = 1 := fun t => Circle.norm_coe _
  have hDu : ∀ t, D (unitPoint t) =
      Real.cos (2 * π * t) • D 1 + Real.sin (2 * π * t) • D Complex.I := fun t => by
    rw [← map_smul, ← map_smul, ← map_add, unitPoint, Circle.coe_exp]
    exact congrArg D (Complex.ext
      (by rw [Complex.exp_ofReal_mul_I_re]; simp only [Complex.add_re, Complex.smul_re,
        Complex.one_re, Complex.I_re, smul_eq_mul]; ring)
      (by rw [Complex.exp_ofReal_mul_I_im]; simp only [Complex.add_im, Complex.smul_im,
        Complex.one_im, Complex.I_im, smul_eq_mul]; ring))
  let G : ℂ → ℂ := fun u => acrossCoord (a 0) (c 0) (D u)
  have hG : Continuous G := continuous_acrossCoord continuous_const continuous_const D.continuous
  have hG1 : HasLogShift (fun t => G (unitPoint t)) 1 := by
    have h := hasLogShift_ellipse (im_conj_acrossCoord_mul_pos hac hpos)
    convert h using 2 with t
    simp only [G, hDu, acrossCoord_add, acrossCoord_smul]
  have hne : ∀ t, G (unitPoint t) ≠ 0 := fun t => by
    obtain ⟨θ, -, hθ, -⟩ := hG1
    exact fun e => Complex.exp_ne_zero _ ((hθ t).trans e)
  -- the least size of the linear coordinate
  obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hG.comp hu).norm.continuousOn
  set m := ‖G (unitPoint t₀)‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 (hne t₀)
  have hlow : ∀ t, m ≤ ‖G (unitPoint t)‖ := fun t => by
    have e : unitPoint (Int.fract t) = unitPoint t := by
      simpa [Int.self_sub_floor] using hup.sub_int_mul_eq ⌊t⌋ (x := t)
    rw [← e]
    exact hmin ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  -- the error is small near the zero
  have ha0 := ha.continuousAt hU
  have hc0 := hc.continuousAt hU
  let P : (ℂ × E3) → ℂ := fun p => acrossCoord (a p.1) (c p.1) p.2
  have hP : ∀ e, ContinuousAt P (0, e) := fun e => by
    have h : Continuous fun q : E3 × E3 × E3 => acrossCoord q.1 q.2.1 q.2.2 :=
      continuous_acrossCoord continuous_fst (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)
    have h1 : ContinuousAt (fun p : ℂ × E3 => a p.1) (0, e) := ha0.comp_of_eq continuousAt_fst rfl
    have h2 : ContinuousAt (fun p : ℂ × E3 => c p.1) (0, e) := hc0.comp_of_eq continuousAt_fst rfl
    exact ContinuousAt.comp (g := fun q : E3 × E3 × E3 => acrossCoord q.1 q.2.1 q.2.2)
      (f := fun p : ℂ × E3 => (a p.1, c p.1, p.2)) (x := ((0 : ℂ), e))
      h.continuousAt (h1.prodMk (h2.prodMk continuousAt_snd))
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      ‖P (z, D u) - G u‖ < m / 2 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun u _ => ?_
    have hc' : ContinuousAt (fun q : ℂ × ℂ => ‖P (q.1, D q.2) - G q.2‖) (0, u) :=
      (((hP (D u)).comp_of_eq (continuousAt_fst.prodMk (D.continuous.continuousAt.comp
        continuousAt_snd)) rfl).sub (hG.continuousAt.comp continuousAt_snd)).norm
    exact hc'.eventually (Iio_mem_nhds (by simpa [P, G] using half_pos hm0))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖P (z, ‖z‖⁻¹ • (b z - D z))‖ < m / 2 := by
    have he : Tendsto (fun z => ‖z‖⁻¹ • (b z - D z)) (𝓝 (0 : ℂ)) (𝓝 (0 : E3)) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
      filter_upwards [hD.isLittleO.def (half_pos hε)] with z hz
      simp only [hb0, sub_zero] at hz
      rw [dist_zero_right, norm_norm, norm_smul, norm_inv, norm_norm]
      rcases eq_or_ne z 0 with rfl | h
      · simpa using hε
      · rw [inv_mul_lt_iff₀ (norm_pos_iff.2 h)]
        have : 0 < ‖z‖ := norm_pos_iff.2 h
        nlinarith
    have h := ((hP 0).tendsto.comp (tendsto_id.prodMk_nhds he)).norm
    refine h.eventually (Iio_mem_nhds ?_)
    simpa [P, acrossCoord, tripleProduct, Matrix.det_fin_three, Complex.norm_def] using half_pos hm0
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (((h1.and h2).and hU))
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hz : ∀ t, dist ((r : ℂ) * unitPoint t) 0 < ρ := fun t => by
    rw [dist_zero_right, norm_mul, hun, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hzc : Continuous fun t => (r : ℂ) * unitPoint t := continuous_const.mul hu
  have hcomp : ∀ {f : ℂ → E3}, ContinuousOn f U → Continuous fun t => f (r * unitPoint t) :=
    fun hf => hf.comp_continuous hzc fun t => (hball (hz t)).2
  have hzp : Periodic (fun t => (r : ℂ) * unitPoint t) 1 := fun t => by simp only [hup t]
  have hr1 : HasLogShift (fun t => (r : ℂ) * G (unitPoint t)) 1 :=
    hG1.const_mul (Complex.ofReal_ne_zero.2 hr.1.ne')
  refine hr1.of_segment (continuous_const.mul (hG.comp hu))
    (continuous_acrossCoord (hcomp ha) (hcomp hc) (hcomp hb))
    (fun t => by simp only [hup t]) (fun t => by simp only [hup t]) fun s hs t e => ?_
  -- the error is less than the linear coordinate
  set z := (r : ℂ) * unitPoint t with hzdef
  have hzn : ‖z‖ = r := by simp [hzdef, hun, abs_of_pos hr.1]
  have hsplit : acrossCoord (a z) (c z) (b z) =
      (r : ℂ) * (P (z, D (unitPoint t)) + P (z, ‖z‖⁻¹ • (b z - D z))) := by
    simp only [P]
    rw [← acrossCoord_add, ← acrossCoord_smul]
    congr 1
    rw [hzn, show z = r • unitPoint t from Complex.real_smul.symm, map_smul, smul_add,
      smul_inv_smul₀ hr.1.ne']
    abel
  rw [hsplit] at e
  have e' : G (unitPoint t) = -((s : ℂ) * ((P (z, D (unitPoint t)) - G (unitPoint t)) +
      P (z, ‖z‖⁻¹ • (b z - D z)))) := by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
    apply mul_left_cancel₀ hr0
    push_cast at e
    linear_combination e
  have hn : ‖G (unitPoint t)‖ =
      s * ‖P (z, D (unitPoint t)) - G (unitPoint t) + P (z, ‖z‖⁻¹ • (b z - D z))‖ := by
    conv_lhs => rw [e', norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hle := hn.trans_le ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (norm_add_le _ _))
  have h1' := (hball (hz t)).1.1 (unitPoint t) (by simp [hun])
  have h2' := (hball (hz t)).1.2
  linarith [hlow t]

end Canon

end
