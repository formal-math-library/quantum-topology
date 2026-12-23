import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.WindowFamily
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Moves and bump functions for the cap normal form

The isotopies and real functions with which a knot is brought to the form in which it has a
standard planar cap.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Function

namespace Canon

namespace CapMoves

/-- Translation by a multiple of a fixed vector. -/
def translate (c : EuclideanSpace ℝ (Fin 3)) : AmbientIsotopy :=
  AmbientIsotopy.ofFlow (fun u p => p + u • c)
    (contDiff_snd.add (contDiff_fst.smul contDiff_const))
    (fun x => by simp)
    (fun s t x => by simp [add_smul]; abel)

lemma translate_apply (c p : EuclideanSpace ℝ (Fin 3)) : (translate c).toFun 1 p = p + c := by
  simp [translate, AmbientIsotopy.ofFlow]

/-- Rotation about the first axis, by the angle `φ` at time one. -/
def rotate (φ : ℝ) : AmbientIsotopy :=
  AmbientIsotopy.ofFlow
    (fun u p => !₂[p 0, cos (φ * u) * p 1 - sin (φ * u) * p 2,
      sin (φ * u) * p 1 + cos (φ * u) * p 2])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by ext j; fin_cases j <;> simp [mul_add, cos_add, sin_add] <;> ring)

lemma rotate_apply (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (rotate φ).toFun 1 p =
      !₂[p 0, cos φ * p 1 - sin φ * p 2, sin φ * p 1 + cos φ * p 2] := by
  simp [rotate, AmbientIsotopy.ofFlow]

/-- The bend `(x, y, z) ↦ (x - u (y² + z²), y, z)`. -/
def bend : AmbientIsotopy :=
  AmbientIsotopy.ofFlow (fun u p => !₂[p 0 - u * (p 1 ^ 2 + p 2 ^ 2), p 1, p 2])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by ext j; fin_cases j <;> simp; ring)

lemma bend_apply (p : EuclideanSpace ℝ (Fin 3)) :
    bend.toFun 1 p = !₂[p 0 - (p 1 ^ 2 + p 2 ^ 2), p 1, p 2] := by
  simp [bend, AmbientIsotopy.ofFlow]

/-- Stretching the two horizontal axes by positive factors. -/
def stretch (a b : ℝ) : AmbientIsotopy :=
  AmbientIsotopy.ofFlow
    (fun u p => !₂[exp (u * log a) * p 0, exp (u * log b) * p 1, p 2])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by ext j; fin_cases j <;> simp [add_mul, exp_add] <;> ring)

lemma stretch_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : EuclideanSpace ℝ (Fin 3)) :
    (stretch a b).toFun 1 p = !₂[a * p 0, b * p 1, p 2] := by
  simp [stretch, AmbientIsotopy.ofFlow, exp_log ha, exp_log hb]

/-- The half turn about the vertical axis, as the end of a rotation. -/
def halfTurn : AmbientIsotopy :=
  AmbientIsotopy.ofFlow
    (fun t p => !₂[cos (π * t) * p 0 - sin (π * t) * p 1,
      sin (π * t) * p 0 + cos (π * t) * p 1, p 2])
    (contDiff_euclidean.2 fun j => by
      fin_cases j <;> simp [uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by
      ext j; fin_cases j <;> simp [mul_add, cos_add, sin_add] <;> ring)

lemma halfTurn_apply (p : EuclideanSpace ℝ (Fin 3)) :
    halfTurn.toFun 1 p = !₂[-p 0, -p 1, p 2] := by
  ext j; fin_cases j <;> simp [halfTurn, AmbientIsotopy.ofFlow]

/-- An even function that is `1` on `[-1/2, 1/2]` and vanishes outside `(-1, 1)`. -/
def bump (s : ℝ) : ℝ := 1 - smoothTransition ((s ^ 2 - 1 / 4) / (3 / 4))

lemma contDiff_bump : ContDiff ℝ ∞ bump :=
  contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))

lemma bump_nonneg (s : ℝ) : 0 ≤ bump s := sub_nonneg.2 (smoothTransition.le_one _)

lemma bump_le_one (s : ℝ) : bump s ≤ 1 := sub_le_self _ (smoothTransition.nonneg _)

lemma bump_eq_one {s : ℝ} (h : |s| ≤ 1 / 2) : bump s = 1 := by
  have : s ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs s, abs_nonneg s]
  rw [bump, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by norm_num)), sub_zero]

lemma bump_eq_zero {s : ℝ} (h : 1 ≤ |s|) : bump s = 0 := by
  have : 1 ≤ s ^ 2 := by nlinarith [sq_abs s]
  rw [bump, smoothTransition.one_of_one_le (by rw [le_div_iff₀] <;> linarith), sub_self]

lemma deriv_bump_eq_zero {s : ℝ} (h : 1 ≤ |s|) : deriv bump s = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun u => by
    rw [bump_eq_zero h]; exact bump_nonneg u)

lemma exists_deriv_bump_le : ∃ C, 0 ≤ C ∧ ∀ s, |deriv bump s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_bump.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  rcases le_or_gt |s| 1 with h | h
  · exact ((Real.norm_eq_abs _).symm ▸ hC s (abs_le.1 h)).trans (le_max_left _ _)
  · rw [deriv_bump_eq_zero h.le]; simp

/-- The weight with which the parabola replaces the cosine in the cap. -/
def capBlend (s : ℝ) : ℝ := smoothTransition ((s ^ 2 - 4 / 25) / (9 / 100))

lemma contDiff_capBlend : ContDiff ℝ ∞ capBlend :=
  smoothTransition.contDiff.comp (by fun_prop)

/-- An even function that is `cos (2π s)` for `|s| ≤ 2/5`, is at most `cos (4π/5)` further out,
falls strictly away from zero and is at least `-2` on `[-1, 1]`. -/
def capTarget (s : ℝ) : ℝ :=
  (1 - capBlend s) * cos (2 * π * s) - capBlend s * (1 + s ^ 2)

lemma contDiff_capTarget : ContDiff ℝ ∞ capTarget :=
  ((contDiff_const.sub contDiff_capBlend).mul (by fun_prop)).sub
    (contDiff_capBlend.mul (by fun_prop))

lemma capTarget_neg (s : ℝ) : capTarget (-s) = capTarget s := by
  simp [capTarget, capBlend]

lemma neg_two_le_capTarget {s : ℝ} (h : |s| ≤ 1) : -2 ≤ capTarget s := by
  have h0 : 0 ≤ capBlend s := smoothTransition.nonneg _
  have h1 : capBlend s ≤ 1 := smoothTransition.le_one _
  have h2 := neg_one_le_cos (2 * π * s)
  have h3 : s ^ 2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
  unfold capTarget
  nlinarith

lemma capTarget_eq_cos {s : ℝ} (h : |s| ≤ 2 / 5) : capTarget s = cos (2 * π * s) := by
  have : s ^ 2 ≤ 4 / 25 := by nlinarith [sq_abs s, abs_nonneg s]
  rw [capTarget, capBlend, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

lemma capTarget_le {s : ℝ} (h : 2 / 5 ≤ |s|) : capTarget s ≤ cos (4 * π / 5) := by
  have h0 := smoothTransition.nonneg ((s ^ 2 - 4 / 25) / (9 / 100))
  have h1 := smoothTransition.le_one ((s ^ 2 - 4 / 25) / (9 / 100))
  rcases le_or_gt |s| (1 / 2) with hs | hs
  · have hc : cos (2 * π * s) ≤ cos (4 * π / 5) := by
      rw [← cos_abs (2 * π * s)]
      refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; nlinarith [pi_pos]
      · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; nlinarith [pi_pos]
    unfold capTarget capBlend
    nlinarith [neg_one_le_cos (4 * π / 5), sq_nonneg s]
  · have : 1 / 4 ≤ s ^ 2 := by nlinarith [sq_abs s]
    rw [capTarget, capBlend, smoothTransition.one_of_one_le (by rw [le_div_iff₀] <;> linarith)]
    nlinarith [neg_one_le_cos (4 * π / 5)]

/-- The cap falls strictly to the right of zero. -/
lemma deriv_capTarget_neg {s : ℝ} (h0 : 0 < s) : deriv capTarget s < 0 := by
  have hσ : HasDerivAt capBlend (deriv capBlend s) s :=
    (contDiff_capBlend.differentiable (by simp) s).hasDerivAt
  have hmono : MonotoneOn capBlend (Ici 0) := fun a ha b _ hab =>
    smoothTransition.monotone (by
      have := mem_Ici.1 ha
      gcongr)
  have hdnn : 0 ≤ deriv capBlend s := by
    rw [← hσ.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0).uniqueDiffWithinAt h0.le)]
    exact hmono.derivWithin_nonneg
  have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have hT : HasDerivAt capTarget (-deriv capBlend s * cos (2 * π * s) +
      (1 - capBlend s) * (-sin (2 * π * s) * (2 * π)) -
        (deriv capBlend s * (1 + s ^ 2) + capBlend s * (2 * s))) s := by
    have hp : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add 1
    exact ((hσ.const_sub 1).fun_mul ha.cos).fun_sub (hσ.fun_mul hp)
  rw [hT.deriv]
  have hb0 : 0 ≤ capBlend s := smoothTransition.nonneg _
  have hb1 : capBlend s ≤ 1 := smoothTransition.le_one _
  have h1 : -deriv capBlend s * cos (2 * π * s) - deriv capBlend s * (1 + s ^ 2) ≤ 0 := by
    nlinarith [neg_one_le_cos (2 * π * s), sq_nonneg s]
  rcases lt_or_ge s (1 / 2) with hs | hs
  · have hsin : 0 < sin (2 * π * s) :=
      sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
    have h2 : 0 < (1 - capBlend s) * (sin (2 * π * s) * (2 * π)) + capBlend s * (2 * s) := by
      rcases hb1.eq_or_lt with e | e
      · rw [e]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by positivity)) (by positivity)
    linarith
  · have : capBlend s = 1 := smoothTransition.one_of_one_le (by
      rw [le_div_iff₀] <;> nlinarith)
    rw [this]
    linarith

/-- The bump does not rise to the right of zero. -/
lemma deriv_bump_nonpos {s : ℝ} (h : 0 ≤ s) : deriv bump s ≤ 0 := by
  have hd := (contDiff_bump.differentiable (by simp) s).hasDerivAt
  rw [← hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0).uniqueDiffWithinAt h)]
  refine AntitoneOn.derivWithin_nonpos fun a ha b _ hab => ?_
  have := mem_Ici.1 ha
  exact sub_le_sub_left (smoothTransition.monotone (by gcongr)) _

/-- The bump is flat on its middle part. -/
lemma deriv_bump_eq_zero_of_le {s : ℝ} (h : |s| ≤ 1 / 2) : deriv bump s = 0 :=
  IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun u => by
    rw [bump_eq_one h]; exact bump_le_one u)

/-- The bump is even. -/
lemma bump_neg (s : ℝ) : bump (-s) = bump s := by simp [bump]

/-- The bump rises weakly to the left of zero and falls weakly to the right. -/
lemma deriv_bump_mul_nonpos (s : ℝ) : deriv bump s * s ≤ 0 := by
  rcases le_total 0 s with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (deriv_bump_nonpos h) h
  · have hodd : deriv bump s = -deriv bump (-s) := by
      have := deriv_comp_neg (f := bump) (x := s)
      rw [show (fun u => bump (-u)) = bump from funext bump_neg] at this
      exact this
    rw [hodd]
    exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.2 (deriv_bump_nonpos (by linarith))) h

/-- The cap falls strictly away from zero. -/
lemma deriv_capTarget_mul_neg {s : ℝ} (h : s ≠ 0) : deriv capTarget s * s < 0 := by
  rcases h.lt_or_gt with h | h
  · have hodd : deriv capTarget s = -deriv capTarget (-s) := by
      have := deriv_comp_neg (f := capTarget) (x := s)
      rw [show (fun u => capTarget (-u)) = capTarget from funext capTarget_neg] at this
      exact this
    rw [hodd]
    exact mul_neg_of_pos_of_neg (neg_pos.2 (deriv_capTarget_neg (neg_pos.2 h))) h
  · exact mul_neg_of_neg_of_pos (deriv_capTarget_neg h) h

/-- A smooth staircase: it is `n` on `[n - 2/5, n + 2/5]` and rises from `n` to `n + 1` on the
rest. -/
def stair (t : ℝ) : ℝ := ⌊t⌋ + smoothTransition ((Int.fract t - 2 / 5) * 5)

lemma stair_add_one (t : ℝ) : stair (t + 1) = stair t + 1 := by
  simp only [stair, Int.floor_add_one, Int.fract_add_one]
  push_cast
  ring

lemma stair_eq {t : ℝ} {n : ℤ} (h : t ∈ Ioo ((n : ℝ) - 2 / 5) (n + 7 / 5)) :
    stair t = n + smoothTransition ((t - n - 2 / 5) * 5) := by
  unfold stair
  rcases lt_or_ge t n with h1 | h1
  · have hf : ⌊t⌋ = n - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [h.1], by
      push_cast; linarith⟩
    rw [Int.fract, hf, smoothTransition.one_of_one_le (by push_cast; linarith [h.1]),
      smoothTransition.zero_of_nonpos (by linarith)]
    push_cast
    ring
  rcases lt_or_ge t ((n : ℝ) + 1) with h2 | h2
  · have hf : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨h1, h2⟩
    rw [Int.fract, hf]
  · have hf : ⌊t⌋ = n + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
      push_cast; linarith [h.2]⟩
    rw [Int.fract, hf, smoothTransition.zero_of_nonpos (by push_cast; linarith [h.2]),
      smoothTransition.one_of_one_le (by linarith)]
    push_cast
    ring

lemma stair_eventuallyEq (t : ℝ) :
    stair =ᶠ[𝓝 t] fun u => (⌊t⌋ : ℝ) + smoothTransition ((u - ⌊t⌋ - 2 / 5) * 5) := by
  have : Ioo ((⌊t⌋ : ℝ) - 2 / 5) (⌊t⌋ + 7 / 5) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith [Int.floor_le t]) (by linarith [Int.lt_floor_add_one t])
  filter_upwards [this] with u hu using stair_eq hu

lemma contDiff_stair : ContDiff ℝ ∞ stair :=
  contDiff_iff_contDiffAt.2 fun t =>
    (contDiff_const.add (smoothTransition.contDiff.comp (by fun_prop))).contDiffAt
      |>.congr_of_eventuallyEq (stair_eventuallyEq t)

lemma deriv_stair_nonneg (t : ℝ) : 0 ≤ deriv stair t := by
  rw [(stair_eventuallyEq t).deriv_eq]
  exact Monotone.deriv_nonneg fun a b hab =>
    add_le_add le_rfl (smoothTransition.monotone (by linarith))

/-- The reparametrisation with constant speed `b` on `[-2/5, 2/5]`. -/
def squeeze (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) : CircleReparam where
  toFun t := b * t + (1 - b) * stair t
  smooth := (contDiff_const.mul contDiff_id).add (contDiff_const.mul contDiff_stair)
  deriv_pos t := by
    have hd := ((hasDerivAt_id t).const_mul b).add
      (((contDiff_stair.differentiable (by simp) t).hasDerivAt).const_mul (1 - b))
    rw [show (fun t => b * t + (1 - b) * stair t) =
      (fun y => b * id y) + fun y => (1 - b) * stair y from rfl, hd.deriv]
    have := deriv_stair_nonneg t
    nlinarith
  map_add_one t := by rw [stair_add_one]; ring

lemma squeeze_apply {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {t : ℝ} (ht : |t| ≤ 2 / 5) :
    (squeeze b hb hb1).toFun t = b * t := by
  have h := abs_le.1 ht
  have : stair t = 0 := by
    rcases h.1.eq_or_lt with h' | h'
    · rw [stair_eq (n := -1) (by constructor <;> push_cast <;> linarith [h.2]),
        smoothTransition.one_of_one_le (by push_cast; linarith)]
      push_cast; ring
    · rw [stair_eq (n := 0) (by constructor <;> push_cast <;> linarith [h.2]),
        smoothTransition.zero_of_nonpos (by push_cast; linarith)]
      push_cast; ring
  simp [squeeze, this]

lemma squeeze_mem {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (2 / 5 : ℝ) (3 / 5)) :
    (squeeze b hb hb1).toFun t ∈ Icc (2 * b / 5) (1 - 2 * b / 5) := by
  have e0 := squeeze_apply hb hb1 (t := 2 / 5) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)])
  have e1 : (squeeze b hb hb1).toFun (3 / 5) = 1 - 2 * b / 5 := by
    have : stair (3 / 5) = 1 := by
      rw [stair_eq (n := 0) (by constructor <;> norm_num),
        smoothTransition.one_of_one_le (by norm_num)]
      simp
    simp [squeeze, this]; ring
  have hm := (squeeze b hb hb1).strictMono.monotone
  exact ⟨by linarith [hm ht.1], by linarith [hm ht.2]⟩

end CapMoves

namespace Knot

lemma hasDerivAt_curve_apply (K : Knot) (t : ℝ) (j : Fin 3) :
    HasDerivAt (fun s => K.curve s j) (deriv K.curve t j) t := by
  have h := (K.contDiff_curve.differentiable (by simp) t).hasDerivAt
  simpa [comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t h

lemma contDiff_curve_apply (K : Knot) (j : Fin 3) : ContDiff ℝ ∞ fun s => K.curve s j :=
  contDiff_euclidean.1 K.contDiff_curve j

lemma move_curve_apply (K : Knot) (ψ : AmbientIsotopy) (t : ℝ) :
    (K.move ψ).curve t = ψ.toFun 1 (K.curve t) := rfl

end Knot

end Canon

end
