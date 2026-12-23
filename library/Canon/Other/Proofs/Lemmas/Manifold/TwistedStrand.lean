import Canon.Other.Proofs.Lemmas.Knot.CirclePlusFraming
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.LinkingReflection
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples

/-!
# The framing number of a strand after one full twist

A strand through the disc of a twist with framing number zero gets framing number one from one
positive twist and minus one from a negative one, and two parallel strands get linking number one
from a positive twist. The twisted strand is moved back to the circle it came from, and its framing
is compared there with the positively twisted framing of the round circle.
-/

noncomputable section

open Real Filter
open scoped ContDiff Topology

namespace Canon.SurgeryExamples

/-- The normal of the strand, carried along by one full twist. -/
def twistedNormal (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (fullTwist 1) (strand t) ey

lemma contDiff_twistedNormal : ContDiff ℝ ∞ twistedNormal :=
  contDiff_fderiv_fullTwist_comp 1 contDiff_strand contDiff_const strand_notMem_twistWall

lemma periodic_twistedNormal : Function.Periodic twistedNormal 1 := fun t => by
  simp [twistedNormal, strand_periodic t]

/-- The angle by which the strand has been turned at the parameter `t`. -/
private def turn (t : ℝ) : ℝ := 2 * π * smoothTransition (sin (2 * π * t) + 1 / 2)

private lemma twist_of_inside {t : ℝ} (h : 1 / 2 < cos (2 * π * t)) :
    fullTwist 1 (strand t) = rotateVertical (turn t) (strand t) ∧
      twistedNormal t = !₂[-sin (turn t), cos (turn t), 0] := by
  have hang : (strand t 2 + 1) / 2 = sin (2 * π * t) + 1 / 2 := by simp [strand]; ring
  have hx : strand t 0 ^ 2 < 1 := by
    have := cos_le_one (2 * π * t)
    have h0 : strand t 0 = 2 - 2 * cos (2 * π * t) := by simp [strand]
    rw [h0]
    nlinarith
  have hin : ∀ s : ℝ, strand t 0 ^ 2 + s ^ 2 < 1 →
      fullTwist 1 (strand t + s • ey) =
        rotateVertical (turn t) (strand t) + s • !₂[-sin (turn t), cos (turn t), 0] :=
    fun s hs => by
    have h1 : (strand t + s • ey) 1 = s := by simp [strand, ey]
    have h0 : (strand t + s • ey) 0 = strand t 0 := by simp [ey]
    have h2 : (strand t + s • ey) 2 = strand t 2 := by simp [ey]
    rw [fullTwist, if_pos (by rw [h0, h1]; exact hs), h2, hang]
    ext j
    fin_cases j <;> simp [rotateVertical, turn, strand, ey] <;> ring
  refine ⟨by simpa using hin 0 (by rw [zero_pow two_ne_zero, add_zero]; exact hx), ?_⟩
  have hl : HasDerivAt (fun s : ℝ => strand t + s • ey) ey 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ey).const_add (strand t)
  have hd := ((contDiffAt_fullTwist 1 (strand_notMem_twistWall t)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  refine hd.unique (HasDerivAt.congr_of_eventuallyEq
    (f := fun s : ℝ => rotateVertical (turn t) (strand t) +
      s • !₂[-sin (turn t), cos (turn t), 0]) ?_ ?_)
  · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      !₂[-sin (turn t), cos (turn t), 0]).const_add (rotateVertical (turn t) (strand t))
  · filter_upwards [(by fun_prop : Continuous fun s : ℝ => strand t 0 ^ 2 + s ^ 2).continuousAt
      |>.eventually_lt continuousAt_const (by rw [zero_pow two_ne_zero, add_zero]; exact hx)]
      with s hs
    exact hin s hs

private lemma twist_of_outside {t : ℝ} (h : cos (2 * π * t) ≤ 1 / 2) :
    fullTwist 1 (strand t) = strand t ∧ twistedNormal t = ey := by
  have he : fullTwist 1 =ᶠ[𝓝 (strand t)] id := by
    have hx : 1 ≤ strand t 0 := by simp [strand]; linarith
    rcases hx.eq_or_lt with e | e
    · have hz : 1 < |strand t 2| := lt_of_not_ge fun hz =>
        strand_notMem_twistWall t ⟨by rw [← e]; simp [strand], hz⟩
      filter_upwards [continuousAt_const.eventually_lt
        (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q 2|).continuousAt hz]
        with q hq
      exact fullTwist_of_one_le_abs 1 hq.le
    · filter_upwards [continuousAt_const.eventually_lt
        (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0).continuousAt e]
        with q hq
      exact fullTwist_of_one_le_radius 1 (by nlinarith [sq_nonneg (q 1)])
  exact ⟨he.self_of_nhds, by simp [twistedNormal, he.fderiv_eq]⟩

lemma twistedNormal_two (t : ℝ) : twistedNormal t 2 = 0 := by
  rcases le_or_gt (cos (2 * π * t)) (1 / 2) with h | h
  · simp [(twist_of_outside h).2, ey]
  · simp [(twist_of_inside h).2]

private lemma twistedNormal_unit (t : ℝ) :
    twistedNormal t 0 ^ 2 + twistedNormal t 1 ^ 2 = 1 := by
  rcases le_or_gt (cos (2 * π * t)) (1 / 2) with h | h
  · simp [(twist_of_outside h).2, ey]
  · simp [(twist_of_inside h).2]

/-- The twist turns the strand in the same way as its normal. -/
lemma fullTwist_strand (t : ℝ) : fullTwist 1 (strand t) =
    !₂[strand t 0 * twistedNormal t 1, -(strand t 0 * twistedNormal t 0), strand t 2] := by
  rcases le_or_gt (cos (2 * π * t)) (1 / 2) with h | h
  · rw [(twist_of_outside h).1, (twist_of_outside h).2]
    ext j; fin_cases j <;> simp [strand, ey]
  · rw [(twist_of_inside h).1, (twist_of_inside h).2]
    ext j; fin_cases j <;> simp [rotateVertical, strand] <;> ring

/-- Above the horizontal plane the normal leans one way, below it the other way. -/
private lemma twistedNormal_zero_mul_sin (t : ℝ) :
    0 ≤ twistedNormal t 0 * sin (2 * π * t) := by
  rcases le_or_gt (cos (2 * π * t)) (1 / 2) with h | h
  · simp [(twist_of_outside h).2, ey]
  rw [(twist_of_inside h).2]
  simp only [Matrix.cons_val_zero]
  have hπ := pi_pos
  have h0 := smoothTransition.nonneg (sin (2 * π * t) + 1 / 2)
  have h1 := smoothTransition.le_one (sin (2 * π * t) + 1 / 2)
  rcases lt_trichotomy (sin (2 * π * t)) 0 with hs | hs | hs
  · have := smoothTransition_lt_half (x := sin (2 * π * t) + 1 / 2) (by linarith)
    have : 0 ≤ sin (turn t) :=
      sin_nonneg_of_nonneg_of_le_pi (by unfold turn; positivity) (by unfold turn; nlinarith)
    simp; nlinarith
  · simp [hs]
  · have := smoothTransition_gt_half (x := sin (2 * π * t) + 1 / 2) (by linarith)
    have h2 : 0 ≤ sin (turn t - π) :=
      sin_nonneg_of_nonneg_of_le_pi (by unfold turn; nlinarith) (by unfold turn; nlinarith)
    rw [sin_sub_pi] at h2
    simp; nlinarith

private lemma twistedNormal_one_of_sin_eq_zero {t : ℝ} (h : sin (2 * π * t) = 0) :
    twistedNormal t 1 = -cos (2 * π * t) := by
  have h1 := sin_sq_add_cos_sq (2 * π * t)
  rcases le_or_gt (cos (2 * π * t)) (1 / 2) with hc | hc
  · have : cos (2 * π * t) = -1 := by rw [h] at h1; nlinarith
    simp [(twist_of_outside hc).2, ey, this]
  · have hh : smoothTransition (1 / 2) = 1 / 2 := by
      rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      field_simp [(expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
      ring
    have : cos (2 * π * t) = 1 := by rw [h] at h1; nlinarith
    simp only [(twist_of_inside hc).2, turn, h, zero_add, hh, this]
    simp [show 2 * π * (2 : ℝ)⁻¹ = π by ring]

private lemma contDiff_transition :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
  smoothTransition.contDiff.comp contDiff_fst

/-- A path of circles from the horizontal unit circle to the strand. -/
private def circlePath (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * smoothTransition u +
      (1 + smoothTransition u) * cos (2 * π * t + smoothTransition u * π),
    (1 + smoothTransition u) * sin (2 * π * t + smoothTransition u * π) *
      cos (smoothTransition u * (π / 2)),
    -((1 + smoothTransition u) * sin (2 * π * t + smoothTransition u * π) *
      sin (smoothTransition u * (π / 2)))]

/-- The field along `circlePath` whose component in the plane of the circle is `b` and whose
component along the normal of that plane is `c`. -/
private def pathField (b c : ℝ → ℝ → ℝ) (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[b u t * cos (2 * π * t + smoothTransition u * π),
    b u t * sin (2 * π * t + smoothTransition u * π) * cos (smoothTransition u * (π / 2)) +
      c u t * sin (smoothTransition u * (π / 2)),
    -(b u t * sin (2 * π * t + smoothTransition u * π) * sin (smoothTransition u * (π / 2))) +
      c u t * cos (smoothTransition u * (π / 2))]

private lemma contDiff_circlePath : ContDiff ℝ ∞ (Function.uncurry circlePath) := by
  have := contDiff_transition
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [Function.uncurry, circlePath] <;> fun_prop

private lemma deriv_circlePath (u t : ℝ) : deriv (circlePath u) t =
    !₂[(1 + smoothTransition u) * (-sin (2 * π * t + smoothTransition u * π) * (2 * π)),
      (1 + smoothTransition u) * (cos (2 * π * t + smoothTransition u * π) * (2 * π)) *
        cos (smoothTransition u * (π / 2)),
      -((1 + smoothTransition u) * (cos (2 * π * t + smoothTransition u * π) * (2 * π)) *
        sin (smoothTransition u * (π / 2)))] := by
  have hl : HasDerivAt (fun x : ℝ => 2 * π * x + smoothTransition u * π) (2 * π) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * π)).add_const (smoothTransition u * π)
  have hd := ((contDiff_circlePath.comp (contDiff_prodMk_right u)).differentiable
    (by simp) t).hasDerivAt
  ext j
  refine ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd).unique ?_
  fin_cases j
  · exact ((hl.cos.const_mul (1 + smoothTransition u)).const_add
      (2 * smoothTransition u)).congr_deriv (by simp)
  · exact ((hl.sin.const_mul (1 + smoothTransition u)).mul_const
      (cos (smoothTransition u * (π / 2)))).congr_deriv (by simp)
  · exact ((hl.sin.const_mul (1 + smoothTransition u)).mul_const
      (sin (smoothTransition u * (π / 2)))).neg.congr_deriv (by simp)

private lemma periodic_circlePath (u : ℝ) : Function.Periodic (circlePath u) 1 := fun t => by
  simp [circlePath, mul_add, add_right_comm _ (2 * π)]

private lemma circlePath_injective {u s t : ℝ} (e : circlePath u s = circlePath u t) :
    ∃ k : ℤ, t = s + k := by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  simp [circlePath, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at h0 h1 h2
  have hr : (1 : ℝ) + smoothTransition u ≠ 0 := by
    linarith [smoothTransition.nonneg u]
  have hsin : (1 + smoothTransition u) * sin (2 * π * s + smoothTransition u * π) =
      (1 + smoothTransition u) * sin (2 * π * t + smoothTransition u * π) := by
    linear_combination cos (smoothTransition u * (π / 2)) * h1 +
      sin (smoothTransition u * (π / 2)) * h2 -
      ((1 + smoothTransition u) * (sin (2 * π * s + smoothTransition u * π) -
        sin (2 * π * t + smoothTransition u * π))) *
        sin_sq_add_cos_sq (smoothTransition u * (π / 2))
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin
    (s := s + smoothTransition u / 2) (t := t + smoothTransition u / 2)
    (by convert mul_left_cancel₀ hr h0 using 2 <;> ring)
    (by convert mul_left_cancel₀ hr hsin using 2 <;> ring)
  exact ⟨k, by linarith⟩

private lemma deriv_circlePath_ne_zero (u t : ℝ) : deriv (circlePath u) t ≠ 0 := fun e => by
  rw [deriv_circlePath] at e
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  simp [pi_ne_zero] at h0 h1 h2
  have hr : (1 : ℝ) + smoothTransition u ≠ 0 := by
    linarith [smoothTransition.nonneg u]
  simp [hr] at h0 h1 h2
  have a := sin_sq_add_cos_sq (smoothTransition u * (π / 2))
  have b' := sin_sq_add_cos_sq (2 * π * t + smoothTransition u * π)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h0, h1, h2] at a b'

private lemma circlePath_ends : circlePath 0 = HopfPair.horizontalCircle
    ∧ circlePath 1 = strand := by
  constructor <;> funext t <;> ext j <;> fin_cases j <;>
    norm_num [circlePath, HopfPair.horizontalCircle, strand, sub_eq_add_neg]

/-- The round circle is moved to the strand by an ambient isotopy, parameters kept. -/
theorem exists_ambientIsotopy_circle_strand :
    ∃ ψ : AmbientIsotopy, ∀ t, ψ.toFun 1 (HopfPair.horizontalCircle t) = strand t := by
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family (n := 1) (H := fun _ => circlePath)
    (fun _ => contDiff_circlePath) (a := 0) (b := 1) fun u _ =>
      ⟨⟨1, fun _ => circlePath u, fun _ => contDiff_circlePath.comp (contDiff_prodMk_right u),
        fun _ => periodic_circlePath u, fun _ => deriv_circlePath_ne_zero u,
        fun i j _ _ e => ⟨Subsingleton.elim i j, circlePath_injective e⟩⟩, Equiv.refl _,
        fun _ => rfl⟩
  exact ⟨ψ, fun t => by simpa only [circlePath_ends.1, circlePath_ends.2] using hψ 0 t⟩

private lemma hasPushOffLinking_strand_of_circle {b c : ℝ → ℝ → ℝ}
    (hb : ContDiff ℝ ∞ (Function.uncurry b)) (hc : ContDiff ℝ ∞ (Function.uncurry c))
    (hbp : ∀ u, Function.Periodic (b u) 1) (hcp : ∀ u, Function.Periodic (c u) 1)
    (hne : ∀ u t, b u t ≠ 0 ∨ c u t ≠ 0) {k : ℤ}
    (h : HasPushOffLinking HopfPair.horizontalCircle (pathField b c 0) k) :
    HasPushOffLinking strand (pathField b c 1) k := by
  obtain ⟨e0, e1⟩ := circlePath_ends
  have hW : ContDiff ℝ ∞ (Function.uncurry (pathField b c)) := by
    have := contDiff_transition
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [Function.uncurry, pathField] <;> fun_prop
  rw [← e1]
  refine HasPushOffLinking.of_family contDiff_circlePath hW periodic_circlePath
    (fun u s t e => circlePath_injective e) deriv_circlePath_ne_zero ?_ (e0.symm ▸ h)
  · intro u
    refine ⟨hW.comp (contDiff_prodMk_right u), fun t => ?_, fun t r e => ?_⟩
    · simp [pathField, hbp u t, hcp u t, mul_add, add_right_comm _ (2 * π)]
    · rw [deriv_circlePath] at e
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
      have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
      simp [pathField] at h0 h1 h2
      set φ := 2 * π * t + smoothTransition u * π
      set a := smoothTransition u * (π / 2)
      rcases hne u t with hh | hh <;> apply hh
      · linear_combination cos φ * h0 + sin φ * cos a * h1 - sin φ * sin a * h2 -
          b u t * sin φ ^ 2 * sin_sq_add_cos_sq a - b u t * sin_sq_add_cos_sq φ +
          r * ((1 + smoothTransition u) * (2 * π)) * sin φ * cos φ * sin_sq_add_cos_sq a
      · linear_combination sin a * h1 + cos a * h2 - c u t * sin_sq_add_cos_sq a

lemma hasPushOffLinking_strand_ey : HasPushOffLinking strand (fun _ => ey) 0 := by
  have h := hasPushOffLinking_strand_of_circle (b := fun _ _ => 0) (c := fun _ _ => 1)
    contDiff_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => .inr one_ne_zero) (k := 0) ?_
  · convert h using 2
    ext j; fin_cases j <;> simp [pathField, ey]
  · convert CircleFraming.hasPushOffLinking_up using 1
    funext t
    ext j; fin_cases j <;> simp [pathField, HopfPair.up]

/-- A field along the strand that makes one turn and has a simple formula. -/
private def turningNormal (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos (2 * π * t) * sin (2 * π * t), -cos (2 * π * t), -sin (2 * π * t) ^ 2]

private lemma hasPushOffLinking_turningNormal : HasPushOffLinking strand turningNormal 1 := by
  have hp : ∀ f : ℝ → ℝ, Function.Periodic f (2 * π) → ∀ a : ℝ,
      Function.Periodic (fun t => f (2 * π * t + a)) 1 := fun f hf a t => by
    show f _ = f _
    rw [show 2 * π * (t + 1) + a = 2 * π * t + a + 2 * π by ring, hf]
  have hs := contDiff_transition
  have h := hasPushOffLinking_strand_of_circle
    (b := fun u t => cos (2 * π * t + smoothTransition u * (π / 2)))
    (c := fun u t => -sin (2 * π * t + smoothTransition u * (π / 2)))
    (show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      cos (2 * π * p.2 + smoothTransition p.1 * (π / 2)) by fun_prop)
    (show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      -sin (2 * π * p.2 + smoothTransition p.1 * (π / 2)) by fun_prop)
    (fun u => hp cos cos_periodic _) (fun u t => congrArg Neg.neg (hp sin sin_periodic _ t))
    (fun u t => by
      by_contra hh
      push Not at hh
      have := sin_sq_add_cos_sq (2 * π * t + smoothTransition u * (π / 2))
      simp [hh.1, neg_eq_zero.1 hh.2] at this) (k := 1) ?_
  · convert h using 1
    funext t
    ext j; fin_cases j <;> simp [turningNormal, pathField, cos_add, sin_add] <;> ring
  · have h1 := CircleFraming.plusUnknot.hasPushOffLinking_framingNumber
      (⟨0, Nat.one_pos⟩ : Fin CircleFraming.plusUnknot.numComponents)
    rw [CircleFraming.framingNumber_plusUnknot] at h1
    have hcv : CircleFraming.plusUnknot.curve ⟨0, Nat.one_pos⟩ = HopfPair.horizontalCircle :=
      CircleFraming.curve_unlink_one _
    rw [hcv] at h1
    convert h1 using 1
    funext t
    ext j
    fin_cases j <;> simp [pathField, CircleFraming.plusUnknot, CircleFraming.untwistedField,
      Link.zReflection, CircleFraming.twistField]
    ring

private lemma hasPushOffLinking_twistedNormal : HasPushOffLinking strand twistedNormal 1 := by
  have hs := contDiff_transition
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ => twistedNormal p.2 :=
    contDiff_twistedNormal.comp contDiff_snd
  have ht : ContDiff ℝ ∞ turningNormal :=
    contDiff_euclidean.2 fun j => by fin_cases j <;> simp [turningNormal] <;> fun_prop
  have h := HasPushOffLinking.of_family (Γ := fun _ => strand)
    (W := fun u t => smoothTransition u • twistedNormal t +
      (1 - smoothTransition u) • turningNormal t)
    (contDiff_strand.comp contDiff_snd)
    (show ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 • twistedNormal p.2 +
      (1 - smoothTransition p.1) • turningNormal p.2 from
      (hs.smul hn).add ((contDiff_const.sub hs).smul (ht.comp contDiff_snd)))
    (fun _ => strand_periodic) (fun _ _ _ => strand_eq_imp) (fun _ => deriv_strand_ne_zero)
    (fun u => ⟨(contDiff_twistedNormal.const_smul (smoothTransition u)).add
      (ht.const_smul (1 - smoothTransition u)),
      fun t => by simp [periodic_twistedNormal t, turningNormal, mul_add], fun t r e => ?_⟩)
    (k := 1) (by simpa using hasPushOffLinking_turningNormal)
  · simpa using h
  rw [deriv_strand] at e
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  simp [turningNormal, twistedNormal_two] at h0 h1 h2
  set σ := smoothTransition u with hσ
  set s := sin (2 * π * t) with hs'
  set c := cos (2 * π * t) with hc'
  have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  -- The part of the field in the plane of the circle and normal to the circle.
  have hb : σ * twistedNormal t 0 * c + (1 - σ) * s = 0 := by
    linear_combination c * h0 - s * h2 - (1 - σ) * s * hcs
  have hσ0 : 0 ≤ σ := smoothTransition.nonneg u
  have hσ1 : σ ≤ 1 := smoothTransition.le_one u
  have hv : 0 ≤ c * (twistedNormal t 0 * s) := by
    rcases le_or_gt c (1 / 2) with hc | hc
    · simp [(twist_of_outside hc).2, ey]
    · exact mul_nonneg (by linarith) (twistedNormal_zero_mul_sin t)
  have hz : (1 - σ) * s ^ 2 = 0 := by
    have h5 : (1 - σ) * s ^ 2 + σ * (c * (twistedNormal t 0 * s)) = 0 := by
      linear_combination s * hb
    have := mul_nonneg hσ0 hv
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - σ) (sq_nonneg s)
    linarith
  rcases mul_eq_zero.1 hz with h3 | h3
  · have hσ' : σ = 1 := by linarith
    simp [hσ'] at hb h1
    rcases hb with hb | hb
    · simpa [hb, h1] using twistedNormal_unit t
    · simp [(twist_of_outside (show cos (2 * π * t) ≤ 1 / 2 by linarith)).2, ey] at h1
  · have h4 : s = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
    rw [twistedNormal_one_of_sin_eq_zero h4] at h1
    have : c = 0 := by linear_combination -h1
    simp [h4, this] at hcs

/-- A path from the strand to its twist, through curves of the same height. -/
private def twistPath (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[strand t 0 * (smoothTransition u * twistedNormal t 1 + (1 - smoothTransition u)),
    -(smoothTransition u * (strand t 0 * twistedNormal t 0)), strand t 2]

private lemma twistPath_eventuallyEq (u : ℝ) {t : ℝ} (h : cos (2 * π * t) = 0) :
    twistPath u =ᶠ[𝓝 t] strand := by
  filter_upwards [(by fun_prop : Continuous fun x : ℝ => cos (2 * π * x)).continuousAt
    |>.eventually_lt continuousAt_const (show cos (2 * π * t) < 1 / 2 by rw [h]; norm_num)]
    with x hx
  ext j
  fin_cases j <;> simp [twistPath, (twist_of_outside hx.le).2, ey, strand]

private lemma contDiff_twistPath : ContDiff ℝ ∞ (Function.uncurry twistPath) := by
  have hσ := contDiff_transition
  have hn : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => twistedNormal p.2 j :=
    fun j => (contDiff_euclidean.1 contDiff_twistedNormal j).comp contDiff_snd
  have hst : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => strand p.2 j :=
    fun j => (contDiff_euclidean.1 contDiff_strand j).comp contDiff_snd
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [Function.uncurry, twistPath]
  · exact (hst 0).mul ((hσ.mul (hn 1)).add (contDiff_const.sub hσ))
  · exact (hσ.mul ((hst 0).mul (hn 0))).neg
  · exact hst 2

private lemma periodic_twistPath (u : ℝ) : Function.Periodic (twistPath u) 1 := fun t => by
  simp [twistPath, strand_periodic t, periodic_twistedNormal t]

private lemma deriv_twistPath_two (u t : ℝ) :
    deriv (twistPath u) t 2 = 4 * π * cos (2 * π * t) := by
  have hd := ((contDiff_twistPath.comp (contDiff_prodMk_right u)).differentiable (by simp)
    t).hasDerivAt
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    (contDiff_strand.differentiable (by simp) t).hasDerivAt
  refine (h1.unique h2).trans ?_
  simp [deriv_strand]
  ring

private lemma deriv_twistPath_ne_zero (u t : ℝ) : deriv (twistPath u) t ≠ 0 := fun e => by
  have hc : cos (2 * π * t) = 0 := by
    have := deriv_twistPath_two u t
    simp [e, pi_ne_zero] at this
    exact this
  rw [(twistPath_eventuallyEq u hc).deriv_eq] at e
  exact deriv_strand_ne_zero t e

private lemma twistPath_injective {u s t : ℝ} (e : twistPath u s = twistPath u t) :
    ∃ k : ℤ, t = s + k := by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  simp [twistPath, strand] at h0 h2
  -- The first coordinate tells the two points of the strand at one height apart.
  have key : ∀ a b : ℝ, 0 < cos (2 * π * a) → cos (2 * π * b) < 0 →
      twistPath u a 0 ≠ twistPath u b 0 := fun a b ha hb h => by
    simp [twistPath, strand, (twist_of_outside (show cos (2 * π * b) ≤ 1 / 2 by linarith)).2,
      ey] at h
    have hv := abs_le.1 ((sq_le_one_iff_abs_le_one _).1
      (by nlinarith [twistedNormal_unit a, sq_nonneg (twistedNormal a 0)] :
        twistedNormal a 1 ^ 2 ≤ 1))
    have := mul_nonneg (mul_nonneg (smoothTransition.nonneg u)
      (by linarith [cos_le_one (2 * π * a)] : (0 : ℝ) ≤ 2 - 2 * cos (2 * π * a)))
      (by linarith : (0 : ℝ) ≤ 1 - twistedNormal a 1)
    nlinarith
  refine exists_int_of_cos_sin ?_ (by linarith)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cos (2 * π * s) ^ 2 = cos (2 * π * t) ^ 2 by
    rw [cos_sq', cos_sq', show sin (2 * π * s) = sin (2 * π * t) by linarith]) with hcc | hcc
  · exact hcc
  rcases lt_trichotomy (cos (2 * π * s)) 0 with hc | hc | hc
  · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e).symm
      (key t s (by linarith) hc)
  · linarith
  · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e)
      (key s t hc (by linarith))

private lemma twistPath_one : twistPath 1 = fun t => fullTwist 1 (strand t) := by
  funext t
  rw [fullTwist_strand]
  ext j; fin_cases j <;> simp [twistPath]

private lemma twistPath_zero : twistPath 0 = strand := by
  funext t
  ext j; fin_cases j <;> simp [twistPath, strand]

/-- A full twist moves the strand by an ambient isotopy, parameters kept. -/
theorem exists_ambientIsotopy_strand_fullTwist :
    ∃ ψ : AmbientIsotopy, ∀ t, ψ.toFun 1 (strand t) = fullTwist 1 (strand t) := by
  have hs : ∀ u, ContDiff ℝ ∞ (twistPath u) := fun u =>
    ContDiff.comp (g := Function.uncurry twistPath) (f := fun t : ℝ => (u, t)) contDiff_twistPath
      (contDiff_const.prodMk contDiff_id)
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family (n := 1) (H := fun _ => twistPath)
    (fun _ => contDiff_twistPath) (a := 0) (b := 1) fun u _ =>
      ⟨⟨1, fun _ => twistPath u, fun _ => hs u,
        fun _ => periodic_twistPath u, fun _ => deriv_twistPath_ne_zero u,
        fun i j _ _ e => ⟨Subsingleton.elim i j, twistPath_injective e⟩⟩, Equiv.refl _,
        fun _ => rfl⟩
  exact ⟨ψ, fun t => by simpa only [twistPath_zero, twistPath_one] using hψ 0 t⟩

/-- A horizontal field that is the normal where the strand is horizontal keeps its framing
number along the path to the twisted strand. -/
private lemma hasPushOffLinking_fullTwist_of_strand {W : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hW : ContDiff ℝ ∞ W) (hWp : Function.Periodic W 1) (hW2 : ∀ t, W t 2 = 0)
    (hW0 : ∀ t, W t ≠ 0) (hWh : ∀ t, cos (2 * π * t) = 0 → W t = ey) {k : ℤ}
    (hk : HasPushOffLinking strand W k) :
    HasPushOffLinking (fun t => fullTwist 1 (strand t)) W k ∧
      IsFraming (fun t => fullTwist 1 (strand t)) W := by
  have hfr : ∀ u, IsFraming (twistPath u) W := fun u => by
    refine ⟨hW, hWp, fun t r e => ?_⟩
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    simp [hW2, deriv_twistPath_two, pi_ne_zero] at h2
    rcases h2 with h2 | h2
    · exact hW0 t (by simpa [h2] using e)
    · rw [(twistPath_eventuallyEq u h2).deriv_eq, deriv_strand, hWh t h2] at e
      simpa [ey] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
  have e1 := twistPath_one
  refine ⟨?_, e1 ▸ hfr 1⟩
  have h := HasPushOffLinking.of_family (Γ := twistPath) (W := fun _ => W) contDiff_twistPath
    (hW.comp contDiff_snd)
    periodic_twistPath (fun u s t e => twistPath_injective e) deriv_twistPath_ne_zero hfr
    (k := k) ?_
  · exact e1 ▸ h
  · rw [twistPath_zero]
    exact hk

/-- One positive twist gives the strand, framed along its normal, framing number one. -/
theorem hasPushOffLinking_fullTwist_strand :
    HasPushOffLinking (fun t => fullTwist 1 (strand t)) twistedNormal 1 :=
  (hasPushOffLinking_fullTwist_of_strand contDiff_twistedNormal periodic_twistedNormal
    twistedNormal_two (fun t e => by simpa [e] using twistedNormal_unit t)
    (fun t h => (twist_of_outside (show cos (2 * π * t) ≤ 1 / 2 by rw [h]; norm_num)).2)
    hasPushOffLinking_twistedNormal).1

/-- The fixed normal `ey` frames the twisted strand too, with framing number zero. -/
theorem hasPushOffLinking_fullTwist_strand_ey :
    HasPushOffLinking (fun t => fullTwist 1 (strand t)) (fun _ => ey) 0 ∧
      IsFraming (fun t => fullTwist 1 (strand t)) fun _ => ey :=
  hasPushOffLinking_fullTwist_of_strand contDiff_const (fun _ => rfl) (fun _ => by simp [ey])
    (fun _ e => by simpa [ey] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e)
    (fun _ _ => rfl) hasPushOffLinking_strand_ey

/-- The negative twist is the positive one's mirror image. -/
lemma fullTwist_neg_one (p : EuclideanSpace ℝ (Fin 3)) :
    fullTwist (-1) p = Link.zReflection (fullTwist 1 (Link.zReflection p)) := by
  have hσ : ∀ x : ℝ, smoothTransition (1 - x) = 1 - smoothTransition x := fun x => by
    have := (smoothTransition.pos_denom x).ne'
    simp only [smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1 - x))]
    field_simp
    ring
  have hx : Link.zReflection p 0 ^ 2 + Link.zReflection p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    simp [Link.zReflection]
  by_cases h : p 0 ^ 2 + p 1 ^ 2 < 1
  · have ha : 2 * π * ((1 : ℤ) : ℝ) * smoothTransition ((Link.zReflection p 2 + 1) / 2) =
        2 * π * ((-1 : ℤ) : ℝ) * smoothTransition ((p 2 + 1) / 2) + 2 * π := by
      rw [show (Link.zReflection p 2 + 1) / 2 = 1 - (p 2 + 1) / 2 by
        simp [Link.zReflection]; ring, hσ]
      push_cast
      ring
    rw [fullTwist, if_pos h, fullTwist, if_pos (hx ▸ h), ha]
    ext j
    fin_cases j <;> simp [Link.zReflection, rotateVertical]
  · rw [fullTwist, if_neg h, fullTwist, if_neg (hx ▸ h), Link.zReflection_zReflection]

/-- A negative twist gives the strand, framed along its normal, framing number minus one. -/
theorem hasPushOffLinking_fullTwist_neg_strand :
    HasPushOffLinking (fun t => fullTwist (-1) (strand t))
      (fun t => fderiv ℝ (fullTwist (-1)) (strand t) ey) (-1) := by
  have hs : ∀ t, Link.zReflection (strand t) = strand (-t) := fun t => by
    ext j; fin_cases j <;> simp [Link.zReflection, strand]
  obtain ⟨R, hR⟩ := Link.zReflection_eq_linear
  have hn : ∀ t, fderiv ℝ (fullTwist (-1)) (strand t) ey =
      Link.zReflection (twistedNormal (-t)) := fun t => by
    have h1 : DifferentiableAt ℝ (fullTwist 1) (Link.zReflection (strand t)) :=
      (contDiffAt_fullTwist 1 (hs t ▸ strand_notMem_twistWall (-t))).differentiableAt (by simp)
    rw [← hR] at h1
    have h2 := (R.hasFDerivAt.comp (strand t)
      (h1.hasFDerivAt.comp (strand t) R.hasFDerivAt)).fderiv
    rw [show R ∘ fullTwist 1 ∘ R = fullTwist (-1) from funext fun p => by
      simp [hR, fullTwist_neg_one p]] at h2
    rw [h2]
    simp only [ContinuousLinearMap.comp_apply, hR, hs, twistedNormal]
    congr 2
    ext j; fin_cases j <;> simp [Link.zReflection, ey]
  have hd := SpatialFramedLink.eventually_areDisjointLoops_pushOff_framing
    (hopf.fullTwisted 1 1 (finSuccEquiv 1).symm fun k t => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact strand_notMem_twistWall t) (0 : Fin 1)
  change ∀ᶠ ε in 𝓝[>] (0 : ℝ), AreDisjointLoops (fun t => fullTwist 1 (strand t))
    fun t => fullTwist 1 (strand t) + ε • twistedNormal t at hd
  filter_upwards [hasPushOffLinking_fullTwist_strand.comp_neg hd, hd] with ε hε hdε
  simp only [hn, fullTwist_neg_one, hs]
  simp only [← hR, ← map_smul, ← map_add]
  have h := gaussLinkingIntegral_zReflection
    ((hdε.contDiff_left.differentiable one_ne_zero).comp differentiable_neg)
    ((hdε.contDiff_right.differentiable one_ne_zero).comp differentiable_neg)
  simp only [Function.comp_def, ← hR] at h
  rw [h, hε, Int.cast_neg]

/-- Along a strand that misses all its shifts of width up to `b`, every such shift has the
linking number of the small ones. -/
private lemma gaussLinkingIntegral_shift {γ v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (hv : ContDiff ℝ ∞ v) (hγp : Function.Periodic γ 1)
    (hvp : Function.Periodic v 1) {k : ℤ} (h : HasPushOffLinking γ v k) {b : ℝ}
    (hb : ∀ a ∈ Set.Ioc 0 b, ∀ s t, γ s ≠ γ t + a • v t) {a : ℝ} (ha : a ∈ Set.Ioc 0 b) :
    gaussLinkingIntegral γ (fun t => γ t + a • v t) = k := by
  obtain ⟨ε, hε, hεb⟩ := (h.and (Ioc_mem_nhdsGT (ha.1.trans_le ha.2))).exists
  have : PreconnectedSpace (Set.Ioc (0 : ℝ) b) :=
    Subtype.preconnectedSpace isPreconnected_Ioc
  have hd : ∀ (c : ℝ) (t : ℝ), deriv (fun t => γ t + c • v t) t = deriv γ t + c • deriv v t :=
    fun c t => ((hγ.differentiable (by simp) t).hasDerivAt.add
      ((hv.differentiable (by simp) t).hasDerivAt.const_smul c)).deriv
  have hc := hγ.continuous
  have hc' := hγ.continuous_deriv (by simp)
  have hvc := hv.continuous
  have hvc' := hv.continuous_deriv (by simp)
  have key := gaussLinkingIntegral_eq_of_homotopy (X := Set.Ioc (0 : ℝ) b)
    (Γ := fun _ => γ) (Δ := fun c t => γ t + (c : ℝ) • v t) (by fun_prop) (by fun_prop)
    (by fun_prop) (by simp only [hd]; fun_prop)
    (fun c => ⟨hγ.of_le (by simp), (hγ.add (hv.const_smul (c : ℝ))).of_le (by simp), hγp,
      fun t => by simp [hγp t, hvp t], hb c c.2⟩) ⟨a, ha⟩ ⟨ε, hεb⟩
  exact key.trans hε

lemma strand_ne_add {a : ℝ} (ha : a ≠ 0) (s t : ℝ) : strand s ≠ strand t + a • ey := fun h => by
  simpa [strand, ey, ha.symm] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h

/-- Parallel copies of the strand do not link it. -/
theorem gaussLinkingIntegral_strand_add {a : ℝ} (ha : 0 < a) :
    gaussLinkingIntegral strand (fun t => strand t + a • ey) = 0 := by
  simpa using gaussLinkingIntegral_shift contDiff_strand contDiff_const strand_periodic
    (fun _ => rfl) hasPushOffLinking_strand_ey (fun c hc => strand_ne_add hc.1.ne')
    (show a ∈ Set.Ioc 0 a from ⟨ha, le_rfl⟩)

/-- One twist carries a parallel copy of the strand to the shift along the twisted normal. -/
lemma fullTwist_strand_add (t : ℝ) {a : ℝ} (ha : |a| ≤ 1 / 2) :
    fullTwist 1 (strand t + a • ey) = fullTwist 1 (strand t) + a • twistedNormal t := by
  rcases le_or_gt 1 |strand t 2| with hz | hz
  · have hv : twistedNormal t = ey := by
      rcases le_or_gt (cos (2 * π * t)) (1 / 2) with h | h
      · exact (twist_of_outside h).2
      · rw [(twist_of_inside h).2]
        rcases le_abs'.1 (by simpa [strand] using hz : (1 : ℝ) ≤ |2 * sin (2 * π * t)|) with h | h
        · rw [turn, smoothTransition.zero_of_nonpos (by linarith)]
          ext j; fin_cases j <;> simp [ey]
        · rw [turn, smoothTransition.one_of_one_le (by linarith), mul_one]
          ext j; fin_cases j <;> simp [ey]
    rw [fullTwist_of_one_le_abs 1 hz, fullTwist_of_one_le_abs 1 (by simpa [ey] using hz), hv]
  have hs : sin (2 * π * t) ^ 2 < 1 / 4 := by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (by simpa [strand] using hz : |2 * sin (2 * π * t)| < 1)
    nlinarith
  have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs a, abs_nonneg a]
  have h1 := sin_sq_add_cos_sq (2 * π * t)
  rcases le_or_gt (cos (2 * π * t)) (1 / 2) with hc | hc
  · rw [(twist_of_outside hc).1, (twist_of_outside hc).2, fullTwist_of_one_le_radius]
    simp [strand, ey]
    nlinarith
  · have hr : (strand t + a • ey) 0 ^ 2 + (strand t + a • ey) 1 ^ 2 < 1 := by
      simp [strand, ey]
      nlinarith [cos_le_one (2 * π * t)]
    obtain ⟨h0, hn⟩ := twist_of_inside hc
    rw [h0, hn, fullTwist, if_pos hr,
      show (strand t + a • ey) 2 = strand t 2 by simp [ey],
      show (strand t 2 + 1) / 2 = sin (2 * π * t) + 1 / 2 by simp [strand]; ring]
    ext j
    fin_cases j <;> simp [rotateVertical, turn, strand, ey] <;> ring

/-- One positive twist through two parallel strands makes them link once. -/
theorem gaussLinkingIntegral_fullTwist_strand_add {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    gaussLinkingIntegral (fun t => fullTwist 1 (strand t))
      (fun t => fullTwist 1 (strand t + a • ey)) = 1 := by
  simp only [fullTwist_strand_add _ (show |a| ≤ 1 / 2 by rwa [abs_of_pos ha])]
  simpa [Function.comp_def] using gaussLinkingIntegral_shift
    (contDiff_fullTwist_comp 1 contDiff_strand strand_notMem_twistWall) contDiff_twistedNormal
    (strand_periodic.comp _) periodic_twistedNormal hasPushOffLinking_fullTwist_strand
    (b := 1 / 2) (fun c hc s t => by
      show fullTwist 1 (strand s) ≠ _
      rw [Function.comp_apply,
        ← fullTwist_strand_add t (show |c| ≤ 1 / 2 by rw [abs_of_pos hc.1]; exact hc.2)]
      exact (fullTwist_injective 1).ne (strand_ne_add hc.1.ne' s t))
    (show a ∈ Set.Ioc 0 (1 / 2) from ⟨ha, ha'⟩)

end Canon.SurgeryExamples

end
