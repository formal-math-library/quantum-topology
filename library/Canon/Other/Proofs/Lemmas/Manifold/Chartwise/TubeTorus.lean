import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSurface
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Shell
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped

/-!
# The punctured solid torus round a circle in a tube

The points of a tube near a circle round its axis, the circle left out, are the image of the
product of a torus with the line: the angle round the axis, the angle round the circle, and the
distance from the circle.

## Main definitions

* `Canon.GraphThickening.tubeCoords`: the coordinates of a tube as a complex number and a real;
* `Canon.ringPos`: the position relative to a circle round the axis in a half plane.

## Main results

* `Canon.exists_ringChart`: the product structure in the model;
* `Canon.GraphThickening.exists_tubeTorus`: the embedding in the tube.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

namespace Canon

/-- The position relative to the circle of radius `r` at height one half, in a half plane through
the axis: radial and axial. -/
def ringPos (r : ℝ) (q : ℂ × ℝ) : ℂ :=
  ((‖q.1‖ - r : ℝ) : ℂ) + ((q.2 - 1 / 2 : ℝ) : ℂ) * Complex.I

/-- The position is continuous. -/
theorem continuous_ringPos (r : ℝ) : Continuous (ringPos r) := by
  unfold ringPos
  fun_prop

/-- The position bounds the two coordinates. -/
theorem abs_le_norm_ringPos (r : ℝ) (q : ℂ × ℝ) :
    |‖q.1‖ - r| ≤ ‖ringPos r q‖ ∧ |q.2 - 1 / 2| ≤ ‖ringPos r q‖ := by
  constructor
  · simpa [ringPos] using Complex.abs_re_le_norm (ringPos r q)
  · simpa [ringPos] using Complex.abs_im_le_norm (ringPos r q)

/-- The distance from the circle at a point of the line. -/
private def ringRadius (η s : ℝ) : ℝ := η / (1 + Real.exp (-s))

private theorem ringRadius_mem {η : ℝ} (hη : 0 < η) (s : ℝ) : ringRadius η s ∈ Ioo 0 η := by
  have h := Real.exp_pos (-s)
  exact ⟨by rw [ringRadius]; positivity, div_lt_self hη (by linarith)⟩

/-- The punctured neighbourhood of the circle in the model is the product of a torus with the
line. -/
theorem exists_ringChart {r η : ℝ} (hη : 0 < η) (hηr : η < r) :
    ∃ ψ : OpenPartialHomeomorph ((Circle × Circle) × ℝ) (ℂ × ℝ), ψ.source = univ ∧
      ψ.target = {q | ringPos r q ≠ 0 ∧ ‖ringPos r q‖ < η} ∧
      (∀ p, circleDir (ψ p).1 = p.1.1 ∧ circleDir (ringPos r (ψ p)) = p.1.2) ∧
      (∀ θ θ' φ s, ‖(ψ ((θ, φ), s)).1‖ = ‖(ψ ((θ', φ), s)).1‖ ∧
        (ψ ((θ, φ), s)).2 = (ψ ((θ', φ), s)).2) ∧
      (∀ θ s, ‖(ψ ((θ, -1), s)).1‖ < r ∧ (ψ ((θ, -1), s)).2 = 1 / 2) ∧
      ∀ R, ∃ ρ < η, ∀ p : (Circle × Circle) × ℝ, p.2 ≤ R → ‖ringPos r (ψ p)‖ ≤ ρ := by
  let E : (Circle × Circle) × ℝ → ℂ × ℝ := fun p =>
    (((r + ringRadius η p.2 * (p.1.2 : ℂ).re : ℝ) : ℂ) * p.1.1,
      1 / 2 + ringRadius η p.2 * (p.1.2 : ℂ).im)
  have hpos : ∀ p : (Circle × Circle) × ℝ, 0 < r + ringRadius η p.2 * (p.1.2 : ℂ).re := fun p => by
    have h1 := ringRadius_mem hη p.2
    have h2 := abs_le.1 ((Complex.abs_re_le_norm (p.1.2 : ℂ)).trans_eq (Circle.norm_coe _))
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hP : ∀ p, ringPos r (E p) = ((ringRadius η p.2 : ℝ) : ℂ) * p.1.2 := fun p => by
    refine Complex.ext ?_ ?_
    · simp only [ringPos, E, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hpos p).le]
      simp
    · simp [ringPos, E]
  have hnP : ∀ p, ‖ringPos r (E p)‖ = ringRadius η p.2 := fun p => by
    rw [hP, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (ringRadius_mem hη p.2).1.le]
  let V : Set (ℂ × ℝ) := {q | ringPos r q ≠ 0 ∧ ‖ringPos r q‖ < η}
  have hV : ∀ q ∈ V, q.1 ≠ 0 := fun q hq h => by
    have h1 := (abs_le_norm_ringPos r q).1.trans_lt hq.2
    rw [h, norm_zero, zero_sub, abs_neg, abs_of_pos (hη.trans hηr)] at h1
    linarith
  let G : ℂ × ℝ → (Circle × Circle) × ℝ := fun q =>
    ((circleDir q.1, circleDir (ringPos r q)),
      Real.log (‖ringPos r q‖ / (η - ‖ringPos r q‖)))
  have hlog : ∀ q ∈ V, 0 < ‖ringPos r q‖ / (η - ‖ringPos r q‖) := fun q hq =>
    div_pos (norm_pos_iff.2 hq.1) (sub_pos.2 hq.2)
  have hGc : ContinuousOn G V := fun q hq => ContinuousAt.continuousWithinAt <| by
    have hn : ContinuousAt (fun q => ‖ringPos r q‖) q := (continuous_ringPos r).norm.continuousAt
    exact ((ContinuousAt.comp (g := circleDir) (continuousAt_circleDir (hV q hq))
        continuousAt_fst).prodMk (ContinuousAt.comp (g := circleDir)
        (continuousAt_circleDir hq.1) (continuous_ringPos r).continuousAt)).prodMk
      ((hn.div (continuousAt_const.sub hn) (sub_pos.2 hq.2).ne').log (hlog q hq).ne')
  have hEc : Continuous E := by
    have hr : Continuous fun p : (Circle × Circle) × ℝ => ringRadius η p.2 :=
      continuous_const.div (by fun_prop) fun p => (by positivity : (0:ℝ) < 1 + Real.exp (-p.2)).ne'
    fun_prop
  have hEV : ∀ p, E p ∈ V := fun p => ⟨by
      rw [← norm_pos_iff, hnP]; exact (ringRadius_mem hη p.2).1, by
      rw [hnP]; exact (ringRadius_mem hη p.2).2⟩
  have hGE : ∀ p, G (E p) = p := fun p => by
    refine Prod.ext (Prod.ext (circleDir_mul (hpos p) _) ?_) ?_
    · change circleDir (ringPos r (E p)) = _
      rw [hP]
      exact circleDir_mul (ringRadius_mem hη p.2).1 _
    · change Real.log (‖ringPos r (E p)‖ / (η - ‖ringPos r (E p)‖)) = _
      rw [hnP, ringRadius]
      have h := Real.exp_pos (-p.2)
      rw [show η / (1 + Real.exp (-p.2)) / (η - η / (1 + Real.exp (-p.2))) =
        (Real.exp (-p.2))⁻¹ by field_simp; ring, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hEG : ∀ q ∈ V, E (G q) = q := fun q hq => by
    have hrad : ringRadius η (G q).2 = ‖ringPos r q‖ := by
      simp only [G, ringRadius, Real.exp_neg, Real.exp_log (hlog q hq)]
      have := norm_pos_iff.2 hq.1
      have := sub_pos.2 hq.2
      field_simp
      ring
    have hdir := norm_mul_circleDir (ringPos r q)
    have hre := congrArg Complex.re hdir
    have him := congrArg Complex.im hdir
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero] at hre him
    refine Prod.ext ?_ ?_
    · change ((r + ringRadius η (G q).2 * (circleDir (ringPos r q) : ℂ).re : ℝ) : ℂ) *
        circleDir q.1 = q.1
      rw [hrad, hre, show r + (ringPos r q).re = ‖q.1‖ by simp [ringPos], norm_mul_circleDir]
    · change 1 / 2 + ringRadius η (G q).2 * (circleDir (ringPos r q) : ℂ).im = q.2
      rw [hrad, him]
      simp [ringPos]
  have hVo : IsOpen V := (isOpen_ne_fun (continuous_ringPos r) continuous_const).inter
    (isOpen_lt (continuous_ringPos r).norm continuous_const)
  refine ⟨{
    toFun := E
    invFun := G
    source := univ
    target := V
    map_source' := fun p _ => hEV p
    map_target' := fun q _ => mem_univ _
    left_inv' := fun p _ => hGE p
    right_inv' := hEG
    open_source := isOpen_univ
    open_target := hVo
    continuousOn_toFun := hEc.continuousOn
    continuousOn_invFun := hGc }, rfl, rfl, fun p => ?_, fun θ θ' φ s => ⟨?_, rfl⟩,
    fun θ s => ?_, fun R => ⟨ringRadius η R, (ringRadius_mem hη R).2, fun p hp => ?_⟩⟩
  · exact ⟨congrArg (fun x => x.1.1) (hGE p), congrArg (fun x => x.1.2) (hGE p)⟩
  · change ‖_ * (θ : ℂ)‖ = ‖_ * (θ' : ℂ)‖
    simp only [norm_mul, Circle.norm_coe]
  · have h := hpos ((θ, -1), s)
    simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re] at h
    change ‖((r + ringRadius η s * ((-1 : Circle) : ℂ).re : ℝ) : ℂ) * θ‖ < r ∧ _ = _
    simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h.le]
    exact ⟨by linarith [(ringRadius_mem hη s).1], by simp [E]⟩
  · change ‖ringPos r (E p)‖ ≤ _
    rw [hnP, ringRadius, ringRadius]
    gcongr

variable {N : Type*} [TopologicalSpace N]

namespace GraphThickening

variable (T : GraphThickening N) (i : Fin T.edgeCount)

/-- The coordinates of a tube as a complex number and the progress. -/
def tubeCoords : OpenPartialHomeomorph N (ℂ × ℝ) :=
  (T.tube i).symm.trans (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.prodCongr
    (Homeomorph.refl ℝ)).toOpenPartialHomeomorph

/-- The coordinates are defined on the tube. -/
theorem tubeCoords_source : (T.tubeCoords i).source = (T.tube i).target := by
  simp [tubeCoords]

/-- Their values fill the open cylinder. -/
theorem tubeCoords_target : (T.tubeCoords i).target = ball 0 1 ×ˢ Ioo 0 1 := by
  ext q
  simp [tubeCoords, T.source_tube]

variable {T i} {y : N}

/-- The norm of the first coordinate is the height. -/
theorem norm_tubeCoords (hy : y ∈ (T.tube i).target) :
    ‖(T.tubeCoords i y).1‖ = T.height y := by
  conv_rhs => rw [← (T.tube i).right_inv hy]
  rw [T.height_tube i _ ((T.tube i).map_target hy)]
  exact Complex.orthonormalBasisOneI.repr.symm.norm_map _

/-- The second coordinate is the progress. -/
theorem snd_tubeCoords (hy : y ∈ (T.tube i).target) :
    (T.tubeCoords i y).2 = T.progress i y := by
  conv_rhs => rw [← (T.tube i).right_inv hy]
  rw [T.progress_tube i _ ((T.tube i).map_target hy)]
  rfl

/-- The punctured solid torus round a circle in a tube is the product of a torus with the line. -/
theorem exists_tubeTorus {r η : ℝ} (hη : 0 < η) (hηr : η < r) (hr1 : r + η ≤ 1) :
    ∃ e : (Circle × Circle) × ℝ → N, IsOpenEmbedding e ∧
      range e = {y ∈ (T.tube i).target | ringPos r (T.tubeCoords i y) ≠ 0 ∧
        ‖ringPos r (T.tubeCoords i y)‖ < η} ∧
      (∀ p, circleDir (T.tubeCoords i (e p)).1 = p.1.1 ∧
        circleDir (ringPos r (T.tubeCoords i (e p))) = p.1.2) ∧
      (∀ θ θ' φ s, ‖(T.tubeCoords i (e ((θ, φ), s))).1‖ = ‖(T.tubeCoords i (e ((θ', φ), s))).1‖ ∧
        (T.tubeCoords i (e ((θ, φ), s))).2 = (T.tubeCoords i (e ((θ', φ), s))).2) ∧
      (∀ θ s, ‖(T.tubeCoords i (e ((θ, -1), s))).1‖ < r ∧
        (T.tubeCoords i (e ((θ, -1), s))).2 = 1 / 2) ∧
      ∀ R, ∃ ρ < η, ∀ p : (Circle × Circle) × ℝ, p.2 ≤ R →
        ‖ringPos r (T.tubeCoords i (e p))‖ ≤ ρ := by
  obtain ⟨ψ, hψs, hψt, h1, h2, h3, h4⟩ := exists_ringChart (r := r) hη hηr
  have hsub : ψ.target ⊆ (T.tubeCoords i).target := by
    rw [hψt, T.tubeCoords_target]
    rintro q ⟨-, hq⟩
    obtain ⟨ha, hb⟩ := abs_le_norm_ringPos r q
    have ha' := abs_lt.1 (ha.trans_lt hq)
    have hb' := abs_lt.1 (hb.trans_lt hq)
    exact ⟨mem_ball_zero_iff.2 (by linarith [ha'.2]), by linarith [hb'.1],
      by linarith [hb'.2]⟩
  let κ := ψ.trans (T.tubeCoords i).symm
  have hκs : κ.source = univ := eq_univ_of_forall fun p =>
    ⟨by rw [ψ.symm_target, hψs]; trivial, hsub (ψ.map_source (by rw [hψs]; trivial))⟩
  have hκ : ∀ p, T.tubeCoords i (κ p) = ψ p := fun p =>
    (T.tubeCoords i).right_inv (hsub (ψ.map_source (by rw [hψs]; trivial)))
  refine ⟨κ, κ.isOpenEmbedding hκs, ?_, by simpa only [hκ] using h1, by simpa only [hκ] using h2,
    by simpa only [hκ] using h3, by simpa only [hκ] using h4⟩
  rw [← image_univ, ← hκs, κ.image_source_eq_target, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, T.tubeCoords_source, hψt]
  rfl

end GraphThickening

end Canon

end
