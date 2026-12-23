import Canon.Other.Proofs.Lemmas.Knot.Circle
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A knot that bounds a parametrised disc is an unknot

If a knot is the edge of an injectively immersed smooth closed disc then it shrinks inside the
disc, through the images of the concentric circles, to the image of a very small circle. This is
isotopic to the image of that circle under the derivative at the centre, which is an ellipse, and
a linear map of positive determinant carries the round unknot onto the ellipse.
-/

noncomputable section

open scoped ContDiff Topology NNReal
open Set Filter Function Metric Real

namespace Canon.Knot

/-- Three-dimensional Euclidean space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The Euclidean plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The edge of the unit disc, run anticlockwise once per unit time. -/
def discEdge (t : ℝ) : E2 := !₂[cos (2 * π * t), sin (2 * π * t)]

/-- The plane as the horizontal plane of space. -/
def horizontalIncl : E2 →L[ℝ] E3 :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z 0, z 1, 0]
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun c z => by ext i; fin_cases i <;> simp })

lemma horizontalIncl_apply (z : E2) : horizontalIncl z = !₂[z 0, z 1, 0] := rfl

lemma horizontalIncl_discEdge (t : ℝ) : horizontalIncl (discEdge t) = unknot.curve t := by
  ext i; fin_cases i <;> simp [horizontalIncl_apply, discEdge, unknot_curve]

lemma contDiff_discEdge : ContDiff ℝ ∞ discEdge := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [discEdge] <;> fun_prop

lemma periodic_discEdge : Function.Periodic discEdge 1 := fun t => by
  ext i
  fin_cases i <;> simp [discEdge, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma norm_discEdge (t : ℝ) : ‖discEdge t‖ = 1 := by
  simp [EuclideanSpace.norm_eq, discEdge, Fin.sum_univ_two]

lemma coe_eq_of_discEdge_eq {s t : ℝ} (h : discEdge s = discEdge t) :
    (s : UnitAddCircle) = t :=
  unknot.coe_eq_of_curve_eq (by rw [← horizontalIncl_discEdge, h, horizontalIncl_discEdge])

lemma deriv_discEdge_ne_zero (t : ℝ) : deriv discEdge t ≠ 0 := fun h => by
  have hd := horizontalIncl.hasFDerivAt.comp_hasDerivAt t
    (contDiff_discEdge.differentiable (by simp) t).hasDerivAt
  rw [h, map_zero, show horizontalIncl ∘ discEdge = unknot.curve from funext horizontalIncl_discEdge] at hd
  exact unknot.deriv_curve_ne_zero t hd.deriv

/-- An injective linear map of the plane into space extends along the horizontal plane to a linear
automorphism of space of positive determinant. -/
lemma exists_extend_det_pos {A : E2 →L[ℝ] E3} (hA : Injective A) :
    ∃ M : E3 ≃L[ℝ] E3, 0 < (M : E3 →L[ℝ] E3).det ∧ ∀ z, M (horizontalIncl z) = A z := by
  obtain ⟨w, hw⟩ : ∃ w : E3, w ∉ LinearMap.range A.toLinearMap := by
    by_contra! h
    have h2 : LinearMap.range A.toLinearMap = ⊤ := Submodule.eq_top_iff'.2 h
    have := LinearMap.finrank_range_of_inj (f := A.toLinearMap) hA
    rw [h2, finrank_top] at this
    simp at this
  let P : E3 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  let last : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let N : ℝ → E3 →L[ℝ] E3 := fun a => A.comp P + a • last.smulRight w
  have hP : ∀ x : E3, P x = !₂[x 0, x 1] := fun _ => rfl
  have hinj : ∀ a ≠ 0, Injective (N a) := fun a ha x y e => by
    rw [← sub_eq_zero, ← map_sub] at e
    rw [← sub_eq_zero]
    set v := x - y
    have h1 : A (P v) + (a * v 2) • w = 0 := by
      simpa [N, last, smul_smul] using e
    have h2 : v 2 = 0 := by
      by_contra h2
      refine hw ⟨(-(a * v 2)⁻¹) • P v, ?_⟩
      rw [ContinuousLinearMap.coe_coe, map_smul, eq_neg_of_add_eq_zero_left h1]
      simp [smul_smul]
      field_simp
      rw [one_smul]
    have h3 : P v = 0 := hA (by rw [map_zero]; simpa [h2] using h1)
    ext i
    fin_cases i
    · simpa [hP] using congrArg (· 0) h3
    · simpa [hP] using congrArg (· 1) h3
    · simpa using h2
  have hne : ∀ a ≠ 0, (N a).det ≠ 0 := fun a ha h0 => by
    have := LinearMap.bot_lt_ker_of_det_eq_zero h0
    rw [LinearMap.ker_eq_bot.2 (hinj a ha)] at this
    exact lt_irrefl _ this
  have hflip : (N (-1)).det = -(N 1).det := by
    let R : E3 →L[ℝ] E3 := horizontalIncl.comp P - last.smulRight (EuclideanSpace.single 2 1)
    have hR : N (-1) = (N 1).comp R := by
      ext x : 1
      have hlast : last (R x) = -x 2 := by simp [R, last, horizontalIncl_apply]
      have hPR : P (R x) = P x := by
        ext i; fin_cases i <;> simp [R, hP, horizontalIncl_apply]
      simp [N, hlast, hPR, last]
    have hdR : R.det = -1 := by
      rw [ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, R, hP, last, horizontalIncl_apply]
    rw [hR]
    show LinearMap.det ((N 1).toLinearMap ∘ₗ R.toLinearMap) = _
    rw [LinearMap.det_comp, show LinearMap.det R.toLinearMap = -1 from hdR, mul_neg_one]
  obtain ⟨a, ha, hdet⟩ : ∃ a ≠ (0 : ℝ), 0 < (N a).det := by
    rcases (hne 1 one_ne_zero).lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by rw [hflip]; linarith⟩
    · exact ⟨1, one_ne_zero, h⟩
  let M := (LinearEquiv.ofBijective (N a).toLinearMap ⟨hinj a ha,
    LinearMap.surjective_of_injective (hinj a ha)⟩).toContinuousLinearEquiv
  refine ⟨M, hdet, fun z => ?_⟩
  show N a (horizontalIncl z) = A z
  have : P (horizontalIncl z) = z := by ext i; fin_cases i <;> simp [hP, horizontalIncl_apply]
  simp only [N, add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  simp only [this]
  simp [last, horizontalIncl_apply]

/-- A knot on which an affine map of positive Jacobian carries the round unknot is an unknot. -/
lemma isUnknot_of_affine {K : Knot} {p : E3} {A : E2 →L[ℝ] E3} (hA : Injective A)
    (hK : ∀ t, K.curve t = p + A (discEdge t)) : K.1.IsUnknot := by
  obtain ⟨M, hM, hMA⟩ := exists_extend_det_pos hA
  have h : unknot.1.IsIsotopic K.1 :=
    Link.isIsotopic_of_diffeomorphism (Φ := fun x => p + M x) (Ψ := fun y => M.symm (y - p))
      (contDiff_const.add M.contDiff) (M.symm.contDiff.comp (contDiff_id.sub contDiff_const))
      (fun x => by simp) (fun y => by simp)
      (by rw [show (fderiv ℝ (fun x => p + M x) 0) = (M : E3 →L[ℝ] E3) from
            (M.hasFDerivAt.const_add p).fderiv]
          exact hM)
      (finCongr ((show unknot.1.numComponents = 1 from unknot.2).trans
        (show K.1.numComponents = 1 from K.2).symm)) (fun _ => .id) fun i t => by
        rw [curve_apply, curve_apply]
        show p + M (unknot.curve t) = K.curve t
        rw [hK, ← horizontalIncl_discEdge, hMA]
  exact h.symm.isIsotopicUnoriented

/-- The knot cut out of an injectively immersed smooth closed disc by a concentric circle. -/
lemma exists_knot_concentric {D : E2 → E3} (hD : ContDiffOn ℝ ∞ D (closedBall 0 1))
    (hinj : InjOn D (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : E2) 1, Injective (fderivWithin ℝ D (closedBall 0 1) z))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : ∃ K : Knot, K.curve = fun t => D (r • discEdge t) := by
  have hmem : ∀ t, r • discEdge t ∈ closedBall (0 : E2) 1 := fun t => by
    simp [norm_smul, norm_discEdge, abs_of_pos hr, hr1]
  refine ⟨ofCurve (fun t => D (r • discEdge t))
    (hD.comp_contDiff (contDiff_discEdge.const_smul r) hmem)
    (fun t => by simp only [periodic_discEdge t]) (fun t h => ?_) (fun s t h => ?_), rfl⟩
  · have hd := ((hD.differentiableOn (by simp) _ (hmem t)).hasFDerivWithinAt).comp_hasDerivAt t
      ((contDiff_discEdge.differentiable (by simp) t).hasDerivAt.fun_const_smul r)
      (Eventually.of_forall hmem)
    rw [show deriv (fun t => D (r • discEdge t)) t = _ from hd.deriv] at h
    exact smul_ne_zero hr.ne' (deriv_discEdge_ne_zero t) (himm _ (hmem t) (by simpa using h))
  · exact coe_eq_of_discEdge_eq (smul_right_injective E2 hr.ne' (hinj (hmem s) (hmem t) h))

/-- Shrinking the disc: the edge has the type of every concentric circle. -/
lemma type_eq_of_concentric {D : E2 → E3} (hD : ContDiffOn ℝ ∞ D (closedBall 0 1))
    (hinj : InjOn D (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : E2) 1, Injective (fderivWithin ℝ D (closedBall 0 1) z))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {K K' : Knot} (hK : ∀ t, K.curve t = D (discEdge t))
    (hK' : ∀ t, K'.curve t = D (ε • discEdge t)) : K.type = K'.type := by
  set r : ℝ → ℝ := fun u => ε + (1 - ε) * cos u ^ 2 with hrdef
  have hr : ∀ u, 0 < r u ∧ r u ≤ 1 := fun u => by
    have h1 : 0 ≤ cos u ^ 2 := sq_nonneg _
    have h2 : cos u ^ 2 ≤ 1 := cos_sq_le_one u
    constructor <;> simp only [hrdef] <;> nlinarith
  refine Knot.type_eq_of_family (H := fun u t => D (r u • discEdge t)) ?_ (a := 0) (b := π / 2)
    (fun u _ => exists_knot_concentric hD hinj himm (hr u).1 (hr u).2)
    (funext fun t => ?_) (funext fun t => ?_)
  · exact hD.comp_contDiff ((show ContDiff ℝ ∞ fun p : ℝ × ℝ => r p.1 by
      simp only [hrdef]; fun_prop).smul (contDiff_discEdge.comp contDiff_snd)) fun p => by
      simp [norm_smul, norm_discEdge, abs_of_pos (hr p.1).1, (hr p.1).2]
  · simp [hrdef, hK t]
  · simp [hrdef, hK' t]

/-- A vector that a perturbation of norm at most half the antilipschitz bound cancels is zero. -/
lemma eq_zero_of_perturbed {A : E2 →L[ℝ] E3} {k : ℝ} (hk : 0 < k)
    (hA : ∀ v, ‖v‖ ≤ k * ‖A v‖) {v : E2} {R : E3} {s : ℝ} (hs : |s| ≤ 1)
    (hR : ‖R‖ ≤ (2 * k)⁻¹ * ‖v‖) (h : A v + s • R = 0) : v = 0 := by
  rw [← norm_eq_zero]
  have h1 : ‖A v‖ ≤ (2 * k)⁻¹ * ‖v‖ := by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans hR
  have h2 := (hA v).trans (mul_le_mul_of_nonneg_left h1 hk.le)
  rw [show k * ((2 * k)⁻¹ * ‖v‖) = ‖v‖ / 2 by field_simp] at h2
  linarith [norm_nonneg v]

/-- The segment from the linear image of a small circle to its image consists of knots. -/
lemma exists_knot_segment {D : E2 → E3} {A : E2 →L[ℝ] E3} {k ε : ℝ} (hk : 0 < k)
    (hA : ∀ v, ‖v‖ ≤ k * ‖A v‖) (hε : 0 < ε)
    (hD : ∀ z ∈ closedBall (0 : E2) ε, ContDiffAt ℝ ∞ D z ∧ ‖fderiv ℝ D z - A‖ ≤ (2 * k)⁻¹)
    {s : ℝ} (hs : |s| ≤ 1) : ∃ K : Knot, K.curve = fun t =>
      D 0 + A (ε • discEdge t) + s • (D (ε • discEdge t) - D 0 - A (ε • discEdge t)) := by
  have hmem : ∀ t, ε • discEdge t ∈ closedBall (0 : E2) ε := fun t => by
    simp [norm_smul, norm_discEdge, abs_of_pos hε]
  have he : ContDiff ℝ ∞ fun t => ε • discEdge t := contDiff_discEdge.const_smul ε
  have hdiff : ∀ z ∈ closedBall (0 : E2) ε, DifferentiableAt ℝ D z := fun z hz =>
    (hD z hz).1.differentiableAt (by simp)
  have hcd : ContDiff ℝ ∞ fun t =>
      D 0 + A (ε • discEdge t) + s • (D (ε • discEdge t) - D 0 - A (ε • discEdge t)) := by
    have hA' : ContDiff ℝ ∞ fun t => A (ε • discEdge t) := A.contDiff.comp he
    have hD' : ContDiff ℝ ∞ fun t => D (ε • discEdge t) :=
      contDiff_iff_contDiffAt.2 fun t => (hD _ (hmem t)).1.comp t he.contDiffAt
    exact (contDiff_const.add hA').add (((hD'.sub contDiff_const).sub hA').const_smul s)
  refine ⟨ofCurve _ hcd (fun t => by simp only [periodic_discEdge t]) (fun t h => ?_)
    (fun t t' h => ?_), rfl⟩
  · have hv : HasDerivAt (fun t => ε • discEdge t) (ε • deriv discEdge t) t :=
      (contDiff_discEdge.differentiable (by simp) t).hasDerivAt.fun_const_smul ε
    set v := ε • deriv discEdge t
    set B := fderiv ℝ D (ε • discEdge t)
    have hDt : HasDerivAt (fun t => D (ε • discEdge t)) (B v) t :=
      (hdiff _ (hmem t)).hasFDerivAt.comp_hasDerivAt t hv
    have hAt : HasDerivAt (fun t => A (ε • discEdge t)) (A v) t :=
      A.hasFDerivAt.comp_hasDerivAt t hv
    have hGt : HasDerivAt
        (fun t => D 0 + A (ε • discEdge t) + s • (D (ε • discEdge t) - D 0 - A (ε • discEdge t)))
        (A v + s • (B v - A v)) t :=
      (hAt.const_add (D 0)).fun_add (((hDt.sub_const (D 0)).fun_sub hAt).fun_const_smul s)
    rw [hGt.deriv] at h
    refine smul_ne_zero hε.ne' (deriv_discEdge_ne_zero t) (eq_zero_of_perturbed hk hA hs ?_ h)
    rw [← sub_apply]
    exact ((B - A).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hD _ (hmem t)).2 (norm_nonneg v))
  · have hb := (convex_closedBall (0 : E2) ε).norm_image_sub_le_of_norm_fderiv_le' (φ := A) hdiff
      (fun x hx => (hD x hx).2) (hmem t') (hmem t)
    refine coe_eq_of_discEdge_eq (smul_right_injective E2 hε.ne' (sub_eq_zero.1
      (eq_zero_of_perturbed (s := s) hk hA hs hb ?_)))
    rw [map_sub]
    linear_combination (norm := module) h

/-- The image of a small circle under a map with nearly constant injective derivative is an
unknot. -/
lemma isUnknot_of_small_circle {D : E2 → E3} {A : E2 →L[ℝ] E3} {k ε : ℝ} (hk : 0 < k)
    (hA : ∀ v, ‖v‖ ≤ k * ‖A v‖) (hε : 0 < ε)
    (hD : ∀ z ∈ closedBall (0 : E2) ε, ContDiffAt ℝ ∞ D z ∧ ‖fderiv ℝ D z - A‖ ≤ (2 * k)⁻¹)
    {K : Knot} (hK : ∀ t, K.curve t = D (ε • discEdge t)) : K.1.IsUnknot := by
  have hmem : ∀ t, ε • discEdge t ∈ closedBall (0 : E2) ε := fun t => by
    simp [norm_smul, norm_discEdge, abs_of_pos hε]
  have he : ContDiff ℝ ∞ fun p : ℝ × ℝ => ε • discEdge p.2 :=
    (contDiff_discEdge.const_smul ε).comp contDiff_snd
  have hA' : ContDiff ℝ ∞ fun p : ℝ × ℝ => A (ε • discEdge p.2) := A.contDiff.comp he
  have hD' : ContDiff ℝ ∞ fun p : ℝ × ℝ => D (ε • discEdge p.2) :=
    contDiff_iff_contDiffAt.2 fun p => (hD _ (hmem p.2)).1.comp p he.contDiffAt
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      D 0 + A (ε • discEdge p.2) + p.1 • (D (ε • discEdge p.2) - D 0 - A (ε • discEdge p.2)) :=
    (contDiff_const.add hA').add (contDiff_fst.smul ((hD'.sub contDiff_const).sub hA'))
  obtain ⟨K₀, hK₀⟩ := exists_knot_segment hk hA hε hD (s := 0) (by simp)
  have h : K₀.type = K.type := Knot.type_eq_of_family (H := fun s t =>
      D 0 + A (ε • discEdge t) + s • (D (ε • discEdge t) - D 0 - A (ε • discEdge t))) hG
    (a := 0) (b := 1) (fun s hs => exists_knot_segment hk hA hε hD (s := s) (by
      rw [uIcc_of_le zero_le_one] at hs
      exact abs_le.2 ⟨by linarith [hs.1], hs.2⟩)) hK₀
    (funext fun t => by rw [hK t, one_smul]; abel)
  have hA0 : Injective A := fun x y e => sub_eq_zero.1 <| norm_le_zero_iff.1 <| by
    simpa [e] using hA (x - y)
  have hu : K₀.1.IsUnknot := isUnknot_of_affine (p := D 0) (A := ε • A)
    (fun x y e => hA0 (smul_right_injective E3 hε.ne' (by simpa using e)))
    (fun t => by rw [hK₀]; simp)
  exact (Knot.type_eq_iff.1 h).symm.isIsotopicUnoriented.trans hu

/-- A knot which is the edge of an injectively immersed smooth closed disc is an unknot. -/
theorem isUnknot_of_disc {K : Knot} {D : E2 → E3} (hD : ContDiffOn ℝ ∞ D (closedBall 0 1))
    (hinj : InjOn D (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : E2) 1, Injective (fderivWithin ℝ D (closedBall 0 1) z))
    (hK : ∀ t, K.curve t = D (discEdge t)) : K.1.IsUnknot := by
  have hball : closedBall (0 : E2) 1 ∈ 𝓝 (0 : E2) := closedBall_mem_nhds 0 one_pos
  have hD0 : ContDiffAt ℝ ∞ D 0 := hD.contDiffAt hball
  have hA : Injective (fderiv ℝ D 0) := by
    have := himm 0 (mem_closedBall_self zero_le_one)
    rwa [fderivWithin_of_mem_nhds hball] at this
  obtain ⟨k, hk, hAk⟩ :=
    (fderiv ℝ D 0).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
  have hk' : (0 : ℝ) < k := hk
  have hAk' : ∀ v : E2, ‖v‖ ≤ k * ‖fderiv ℝ D 0 v‖ := fun v => by
    simpa using hAk.le_mul_dist v 0
  obtain ⟨δ, hδ, hball'⟩ := Metric.eventually_nhds_iff.1
    ((((hD0.fderiv_right (m := 0) (by simp)).continuousAt).eventually
      (Metric.closedBall_mem_nhds (fderiv ℝ D 0) (show (0 : ℝ) < (2 * (k : ℝ))⁻¹ by positivity))).and
      (eventually_mem_nhds_iff.2 hball))
  set ε := min (δ / 2) 1 with hε
  have hεpos : 0 < ε := lt_min (half_pos hδ) one_pos
  obtain ⟨K₁, hK₁⟩ := exists_knot_concentric hD hinj himm hεpos (min_le_right _ _)
  have h1 := type_eq_of_concentric hD hinj himm hεpos (min_le_right _ _) hK (congrFun hK₁)
  refine (Knot.type_eq_iff.1 h1).isIsotopicUnoriented.trans
    (isUnknot_of_small_circle hk' hAk' hεpos (fun z hz => ?_) (congrFun hK₁))
  obtain ⟨h1, h2⟩ := hball' (lt_of_le_of_lt (mem_closedBall.1 hz)
    ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  exact ⟨hD.contDiffAt h2, by simpa [dist_eq_norm] using h1⟩

end Canon.Knot
