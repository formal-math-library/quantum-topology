import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.RateReparam
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Round legs at two crossings of a plane

A knot crossing the plane `x = 0` transversally at two parameters can be reparametrised so that its
first coordinate is that of the round circle near the crossings. An isotopy of space affine in
`(y, z)` on each plane `x = const`, and the identity away from a slab, then moves both legs onto
the round circle.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter Function

namespace Canon.Knot

/-- A knot crossing the plane `x = 0` upwards at `a` and downwards at `b` can be reparametrised so
that these become `-1/4` and `1/4` and the first coordinate is that of the circle near them. -/
theorem exists_reparam_crossing (K : Knot) {a b : ℝ} (hab : a < b) (hba : b < a + 1)
    (ha : K.curve a 0 = 0) (hb : K.curve b 0 = 0) (ha' : 0 < deriv K.curve a 0)
    (hb' : deriv K.curve b 0 < 0) :
    ∃ h : CircleReparam, h.toFun (-(1 / 4)) = a ∧ h.toFun (1 / 4) = b ∧
      ∃ δ > 0, ∀ t, |(|t| - 1 / 4)| ≤ δ → (K.reparam h).curve t 0 = unknot.curve t 0 := by
  set x : ℝ → ℝ := fun t => K.curve t 0
  have hx : ContDiff ℝ ∞ x := K.contDiff_curve_apply 0
  have hx' : ∀ t, HasDerivAt x (deriv x t) t := fun t => (hx.differentiable (by simp) t).hasDerivAt
  have hxd : ∀ t, deriv x t = deriv K.curve t 0 := fun t => deriv_coord K t 0
  set U : Set ℝ := {t | |x t| < 1 ∧ deriv x t ≠ 0}
  have hU : IsOpen U := (isOpen_lt hx.continuous.abs continuous_const).inter
    (isOpen_ne_fun (hx.continuous_deriv (by simp)) continuous_const)
  have hone : ∀ t ∈ U, 0 < 1 - x t ^ 2 := fun t ht => by nlinarith [abs_lt.1 ht.1]
  set G : ℝ → ℝ := fun t => √(deriv x t ^ 2 / (1 - x t ^ 2)) / (2 * π) with hG
  have hGval : ∀ t ∈ U, G t = |deriv x t| / √(1 - x t ^ 2) / (2 * π) := fun t _ => by
    simp only [hG]; rw [sqrt_div (sq_nonneg _), sqrt_sq_eq_abs]
  have hGs : ContDiffOn ℝ ∞ G U := fun t ht => by
    have h1 : 0 < deriv x t ^ 2 / (1 - x t ^ 2) := div_pos (sq_pos_of_ne_zero ht.2) (hone t ht)
    have hd : ContDiff ℝ ∞ (deriv x) := (contDiff_infty_iff_deriv.1 hx).2
    exact (((contDiffAt_sqrt h1.ne').comp t
      ((hd.contDiffAt.pow 2).div (contDiffAt_const.sub (hx.contDiffAt.pow 2))
        (hone t ht).ne')).div_const _).contDiffWithinAt
  have hGp : Periodic G 1 := fun t => by
    have hxp : Periodic x 1 := fun s => by simp only [x, K.periodic_curve s]
    have hdp : Periodic (deriv x) 1 := fun s => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · s) (funext hxp)
    simp only [hG, hxp t, hdp t]
  have hmem : ∀ t, x t = 0 → deriv x t ≠ 0 → t ∈ U := fun t h h' =>
    ⟨by rw [h, abs_zero]; exact one_pos, h'⟩
  have haU := hmem a ha (by rw [hxd]; exact ha'.ne')
  have hbU := hmem b hb (by rw [hxd]; exact hb'.ne)
  have hGpos : ∀ t ∈ U, 0 < G t := fun t ht => by
    rw [hGval t ht]
    have := abs_pos.2 ht.2
    have := sqrt_pos.2 (hone t ht)
    positivity
  obtain ⟨h₀, h₀a, h₀b, hda, hdb⟩ :=
    CircleReparam.exists_of_rate hab hba hGp hU hGs haU hbU (hGpos a haU) (hGpos b hbU)
  -- near a crossing the new parameter is the angle of the first coordinate
  have key : ∀ c ∈ U, x c = 0 → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → h₀.toFun c = σ / 4 →
      0 < -σ * deriv x c → (∀ᶠ t in 𝓝 c, deriv h₀.toFun t = G t) →
      ∀ᶠ t in 𝓝 c, x t = cos (2 * π * h₀.toFun t) := by
    intro c hc hxc σ hσ hhc hsgn hd
    set F : ℝ → ℝ := fun t => σ * arccos (x t) / (2 * π) - h₀.toFun t with hF
    have hev : ∀ᶠ t in 𝓝 c, t ∈ U ∧ 0 < -σ * deriv x t ∧ deriv h₀.toFun t = G t :=
      (Filter.eventually_mem_set.2 (hU.mem_nhds hc)).and
        (((continuous_const.mul (hx.continuous_deriv (by simp))).continuousAt.eventually_const_lt
          hsgn).and hd)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hder : ∀ t ∈ Metric.ball c r, HasDerivWithinAt F 0 (Metric.ball c r) t := fun t ht => by
      obtain ⟨htU, hts, htd⟩ := hball ht
      have h1 := abs_lt.1 htU.1
      have h2 := (((hasDerivAt_arccos (by linarith) (by linarith : x t ≠ 1)).comp t
        (hx' t)).const_mul σ).div_const (2 * π)
      have h3 : σ * (-(1 / √(1 - x t ^ 2)) * deriv x t) / (2 * π) = G t := by
        rw [hGval t htU]
        have : |deriv x t| = -σ * deriv x t := by
          rcases hσ with rfl | rfl
          · rw [abs_of_neg (by linarith)]; ring
          · rw [abs_of_pos (by linarith)]; ring
        rw [this]; ring
      have h4 := h2.sub ((h₀.differentiable t).hasDerivAt)
      rw [h3, htd, sub_self] at h4
      exact h4.hasDerivWithinAt
    have hF0 : F c = 0 := by
      simp only [hF, hhc, hxc, arccos_zero]
      field_simp
      ring
    filter_upwards [Metric.ball_mem_nhds c hr] with t ht
    have hFt : F t = 0 := by
      have := (convex_ball c r).norm_image_sub_le_of_norm_hasDerivWithin_le hder
        (C := 0) (fun _ _ => by simp) (Metric.mem_ball_self hr) ht
      rwa [zero_mul, norm_le_zero_iff, hF0, sub_zero] at this
    have h1 := abs_lt.1 (hball ht).1.1
    have he : 2 * π * h₀.toFun t = σ * arccos (x t) := by
      have := sub_eq_zero.1 hFt
      rw [← this]; field_simp
    rw [he]
    rcases hσ with rfl | rfl
    · rw [one_mul, cos_arccos h1.1.le h1.2.le]
    · rw [neg_one_mul, cos_neg, cos_arccos h1.1.le h1.2.le]
  have hA := key a haU ha (-1) (Or.inr rfl) (by rw [h₀a]; ring) (by rw [hxd]; linarith) hda
  have hB := key b hbU hb 1 (Or.inl rfl) (by rw [h₀b]) (by rw [hxd]; linarith) hdb
  have hsa : h₀.symm.toFun (-(1 / 4)) = a := by rw [← h₀a]; exact h₀.toOrderIso.symm_apply_apply a
  have hsb : h₀.symm.toFun (1 / 4) = b := by rw [← h₀b]; exact h₀.toOrderIso.symm_apply_apply b
  have hsc := h₀.symm.smooth.continuous
  obtain ⟨δa, hδa, hda'⟩ := Metric.eventually_nhds_iff.1
    (((hsc.tendsto' (-(1 / 4)) a hsa)).eventually hA)
  obtain ⟨δb, hδb, hdb'⟩ := Metric.eventually_nhds_iff.1
    (((hsc.tendsto' (1 / 4) b hsb)).eventually hB)
  refine ⟨h₀.symm, hsa, hsb, min δa δb / 2, by positivity, fun t ht => ?_⟩
  have hlt : |(|t| - 1 / 4)| < min δa δb := ht.trans_lt (half_lt_self (lt_min hδa hδb))
  have he : x (h₀.symm.toFun t) = cos (2 * π * h₀.toFun (h₀.symm.toFun t)) := by
    rcases abs_choice t with e | e <;> rw [e] at hlt
    · exact hdb' (by rw [Real.dist_eq]; exact hlt.trans_le (min_le_right _ _))
    · refine hda' ?_
      rw [Real.dist_eq, show t - -(1 / 4) = -(-t - 1 / 4) by ring, abs_neg]
      exact hlt.trans_le (min_le_left _ _)
  rw [reparam_curve]
  refine he.trans ?_
  rw [show h₀.toFun (h₀.symm.toFun t) = t from h₀.toFun_symm t, unknot_curve]
  simp

/-- The map of space which is affine in `(y, z)` on every plane `x = const`, with coefficients
`a, b, c, d` depending on `x`. -/
def sliceMap (a b c d : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, a (p 0) * p 1 + b (p 0), p 2 + c (p 0) * p 1 + d (p 0)]

@[simp] lemma sliceMap_zero (a b c d : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    sliceMap a b c d p 0 = p 0 := by simp [sliceMap]

/-- A slicewise affine map with positive stretching is the end of an ambient isotopy. -/
theorem exists_ambientIsotopy_sliceMap {a b c d : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (hpos : ∀ x, 0 < a x) :
    ∃ ψ : AmbientIsotopy, ∀ p, ψ.toFun 1 p = sliceMap a b c d p := by
  set s : ℝ → ℝ := smoothTransition
  set A : ℝ → ℝ → ℝ := fun u x => 1 + s u * (a x - 1) with hA
  have hA0 : ∀ u x, 0 < A u x := fun u x => by
    have h1 := smoothTransition.nonneg u
    have h2 := smoothTransition.le_one u
    simp only [hA, s]
    nlinarith [hpos x, mul_nonneg h1 (hpos x).le]
  set f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u p =>
    !₂[p 0, A u (p 0) * p 1 + s u * b (p 0), p 2 + s u * (c (p 0) * p 1 + d (p 0))] with hf
  set g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u p =>
    !₂[p 0, (p 1 - s u * b (p 0)) / A u (p 0),
      p 2 - s u * (c (p 0) * ((p 1 - s u * b (p 0)) / A u (p 0)) + d (p 0))] with hg
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 j := fun j =>
    (contDiff_euclidean.1 contDiff_id j).comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => s q.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hAs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => A q.1 (q.2 0) :=
    contDiff_const.add (hs.mul ((ha.comp (hp 0)).sub contDiff_const))
  have hdiv : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (q.2 1 - s q.1 * b (q.2 0)) / A q.1 (q.2 0) :=
    ((hp 1).sub (hs.mul (hb.comp (hp 0)))).div hAs fun q => (hA0 _ _).ne'
  refine ⟨⟨f, g, contDiff_euclidean.2 fun j => ?_, contDiff_euclidean.2 fun j => ?_,
    fun u p => ?_, fun u p => ?_, fun p => ?_⟩, fun p => ?_⟩
  · fin_cases j <;> simp [hf, uncurry]
    · exact hp 0
    · exact (hAs.mul (hp 1)).add (hs.mul (hb.comp (hp 0)))
    · exact (hp 2).add (hs.mul (((hc.comp (hp 0)).mul (hp 1)).add (hd.comp (hp 0))))
  · fin_cases j <;> simp [hg, uncurry]
    · exact hp 0
    · exact hdiv
    · exact (hp 2).sub (hs.mul (((hc.comp (hp 0)).mul hdiv).add (hd.comp (hp 0))))
  · have := (hA0 u (p 0)).ne'
    ext j; fin_cases j <;> simp [hf, hg] <;> field_simp <;> ring
  · have := (hA0 u (p 0)).ne'
    ext j; fin_cases j <;> simp [hf, hg] <;> field_simp <;> ring
  · ext j; fin_cases j <;> simp [hf, hA, s, smoothTransition.zero_of_nonpos le_rfl]
  · show f 1 p = _
    ext j
    fin_cases j <;>
      simp [hf, hA, s, sliceMap, smoothTransition.one_of_one_le le_rfl]
    ring

/-- The parameter in `[0, 1/2]` at which the round circle has first coordinate `x`. -/
def circleAngle (x : ℝ) : ℝ := arccos x / (2 * π)

lemma cos_circleAngle {x : ℝ} (hx : |x| ≤ 1) : cos (2 * π * circleAngle x) = x := by
  rw [circleAngle, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0),
    cos_arccos (abs_le.1 hx).1 (abs_le.1 hx).2]

lemma circleAngle_cos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    circleAngle (cos (2 * π * t)) = t := by
  rw [circleAngle, arccos_cos (by positivity) (by nlinarith [pi_pos]),
    mul_div_cancel_left₀ _ (by positivity : (2 * π) ≠ 0)]

lemma circleAngle_zero : circleAngle 0 = 1 / 4 := by
  rw [circleAngle, arccos_zero]; field_simp; ring

/-- The vertical distance data of the two legs over `x`: `K` at `± circleAngle x`. -/
def legGap (K : Knot) (j : Fin 3) (x : ℝ) : ℝ :=
  K.curve (circleAngle x) j - K.curve (-circleAngle x) j

/-- The stretching in `y` taking the legs of `K` over `x` to the distance of those of the
circle. -/
def legScale (K : Knot) (x : ℝ) : ℝ := 2 * √(1 - x ^ 2) / legGap K 1 x

/-- The map moving the two legs of `K` near `x = 0` onto the round circle: the identity for
`|x| ≥ η`, slicewise affine in `(y, z)`. -/
def straightenMap (η : ℝ) (K : Knot) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  sliceMap (fun x => 1 + plateau (η / 2) η x * (legScale K x - 1))
    (fun x => plateau (η / 2) η x * (√(1 - x ^ 2) - legScale K x * K.curve (circleAngle x) 1))
    (fun x => plateau (η / 2) η x * (-(legGap K 2 x / legGap K 1 x)))
    (fun x => plateau (η / 2) η x *
      (legGap K 2 x / legGap K 1 x * K.curve (circleAngle x) 1 - K.curve (circleAngle x) 2))

/-- Over `|x| ≤ η` the leg at positive parameter of `K` lies at greater `y` than the other. -/
def IsStraightenable (η : ℝ) (K : Knot) : Prop :=
  0 < η ∧ η < 1 ∧ ∀ x, |x| ≤ η → 0 < legGap K 1 x

/-- Legs with the upper one over the lower one at `x = 0` can be straightened in every thin
slab. -/
lemma eventually_isStraightenable (K : Knot) (h : K.curve (-(1 / 4)) 1 < K.curve (1 / 4) 1) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsStraightenable η K := by
  have hc : Continuous (legGap K 1) := by
    have ha : Continuous circleAngle := continuous_arccos.div_const _
    exact ((K.contDiff_curve_apply 1).continuous.comp ha).sub
      ((K.contDiff_curve_apply 1).continuous.comp ha.neg)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_const_lt
    (show 0 < legGap K 1 0 by simp only [legGap, circleAngle_zero]; linarith))
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (lt_min hr one_pos)).filter_mono nhdsWithin_le_nhds] with η h0 hη
  exact ⟨h0, hη.trans_le (min_le_right _ _), fun x hx =>
    hball (by rw [Real.dist_eq, sub_zero]; exact hx.trans_lt (hη.trans_le (min_le_left _ _)))⟩

/-- The stretching of the straightening map is positive. -/
lemma stretch_pos {η : ℝ} {K : Knot} (h : IsStraightenable η K) (x : ℝ) :
    0 < 1 + plateau (η / 2) η x * (legScale K x - 1) := by
  obtain ⟨hη, hη1, hgap⟩ := h
  rcases le_or_gt |x| η with h | h
  · have h1 : 0 < legScale K x := div_pos
      (mul_pos two_pos (sqrt_pos.2 (by nlinarith [abs_le.1 h]))) (hgap x h)
    have h2 : 0 ≤ plateau (η / 2) η x := smoothTransition.nonneg _
    have h3 : plateau (η / 2) η x ≤ 1 := smoothTransition.le_one _
    nlinarith [mul_nonneg h2 h1.le]
  · rw [plateau_eq_zero (a := η / 2) (b := η) (by positivity) (by linarith) h.le]
    norm_num

/-- The straightening map is the end of an ambient isotopy. -/
theorem exists_ambientIsotopy_straighten {η : ℝ} {K : Knot} (h : IsStraightenable η K) :
    ∃ ψ : AmbientIsotopy, ∀ p, ψ.toFun 1 p = straightenMap η K p := by
  have hK := h
  obtain ⟨hη, hη1, hgap⟩ := h
  -- a function smooth on a slab, cut off
  have cut : ∀ F : ℝ → ℝ, (∀ x, |x| < 1 → legGap K 1 x ≠ 0 → ContDiffAt ℝ ∞ F x) →
      ContDiff ℝ ∞ fun x => plateau (η / 2) η x * F x := by
    intro F hF
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    rcases le_or_gt |x| η with h | h
    · exact (contDiff_plateau _ _).contDiffAt.mul (hF x (h.trans_lt hη1) (hgap x h).ne')
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_abs.continuousAt.eventually_const_lt h] with y hy
      rw [plateau_eq_zero (a := η / 2) (b := η) (by positivity) (by linarith) hy.le, zero_mul]
  have hang : ∀ x, |x| < 1 → ContDiffAt ℝ ∞ circleAngle x := fun x hx =>
    (contDiffAt_arccos (abs_lt.1 hx).1.ne' (abs_lt.1 hx).2.ne).div_const _
  have hleg : ∀ j x, |x| < 1 → ContDiffAt ℝ ∞ (fun y => K.curve (circleAngle y) j) x ∧
      ContDiffAt ℝ ∞ (legGap K j) x := fun j x hx =>
    ⟨(K.contDiff_curve_apply j).contDiffAt.comp x (hang x hx),
      ((K.contDiff_curve_apply j).contDiffAt.comp x (hang x hx)).sub
        ((K.contDiff_curve_apply j).contDiffAt.comp x (hang x hx).neg)⟩
  have hroot : ∀ x, |x| < 1 → ContDiffAt ℝ ∞ (fun y => √(1 - y ^ 2)) x := fun x hx =>
    (contDiffAt_sqrt (show (1 : ℝ) - x ^ 2 ≠ 0 by nlinarith [abs_lt.1 hx])).comp x
      (contDiffAt_const.sub (contDiffAt_id.pow 2))
  have hscale : ∀ x, |x| < 1 → legGap K 1 x ≠ 0 → ContDiffAt ℝ ∞ (legScale K) x := fun x hx hg =>
    (contDiffAt_const.mul (hroot x hx)).div (hleg 1 x hx).2 hg
  refine exists_ambientIsotopy_sliceMap
    (contDiff_const.add (cut _ fun x hx hg => (hscale x hx hg).sub contDiffAt_const))
    (cut _ fun x hx hg => (hroot x hx).sub ((hscale x hx hg).mul (hleg 1 x hx).1))
    (cut _ fun x hx hg => ((hleg 2 x hx).2.div (hleg 1 x hx).2 hg).neg)
    (cut _ fun x hx hg => (((hleg 2 x hx).2.div (hleg 1 x hx).2 hg).mul (hleg 1 x hx).1).sub
      (hleg 2 x hx).1) (stretch_pos hK)

/-- The straightening map takes the legs of `K` near the crossings onto the circle. -/
theorem straightenMap_eq_unknot {η : ℝ} {K : Knot} (h : IsStraightenable η K) {t : ℝ}
    (ht : |t| ≤ 1 / 2) (hx : K.curve t 0 = unknot.curve t 0) (hsmall : |K.curve t 0| ≤ η / 2) :
    straightenMap η K (K.curve t) = unknot.curve t := by
  obtain ⟨hη, hη1, hgap⟩ := h
  set x := K.curve t 0 with hxdef
  have hg := (hgap x (by linarith)).ne'
  have hρ : plateau (η / 2) η x = 1 :=
    plateau_eq_one (by positivity) (by linarith) hsmall
  have hcos : x = cos (2 * π * |t|) := by
    rw [hx, unknot_curve]
    simp only [Matrix.cons_val_zero]
    rw [← cos_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have hang : circleAngle x = |t| := by rw [hcos, circleAngle_cos (abs_nonneg _) ht]
  have hsin : √(1 - x ^ 2) = sin (2 * π * |t|) := by
    rw [hcos, ← sin_eq_sqrt_one_sub_cos_sq]
    · exact mul_nonneg (by positivity) (abs_nonneg _)
    · nlinarith [pi_pos, abs_nonneg t]
  have hgg : ∀ j, legGap K j x = K.curve |t| j - K.curve (-|t|) j := fun j => by
    rw [legGap, hang]
  rw [hgg] at hg
  rw [straightenMap, sliceMap]
  simp only [← hxdef, hρ, legScale, hgg, hang, hsin, one_mul]
  rw [unknot_curve]
  ext j
  fin_cases j
  · simpa [unknot_curve] using hx
  · rcases abs_choice t with e | e <;> simp only [e] at hg ⊢
    · simp
    · rw [neg_neg] at hg ⊢
      simp
      field_simp
      ring
  · rcases abs_choice t with e | e <;> simp only [e] at hg ⊢
    · simp
      ring
    · rw [neg_neg] at hg ⊢
      simp
      field_simp
      ring

end Canon.Knot
