import Canon.Other.Proofs.Lemmas.Knot.CircleFraming
import Canon.Other.Proofs.Lemmas.Knot.Linking.GaussPhase
import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CircleWinding
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.WallTube
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# The windings of a framed round circle and of the loop around the wall of a twist

A small shift of the horizontal unit circle along a framing with framing number `ε` runs round the
meridian `-ε` times for each turn along the circle. A twist by `j` turns the meridian of a solid
torus around the wall into a loop that also runs `-j` times along it.
-/

noncomputable section

open Set Filter Complex
open scoped Topology Real

namespace Canon

/-- Windings multiply under composition with a lift of a map of the circle. -/
lemma HasLogShift.comp_lift {f : ℝ → ℂ} {k : ℤ} (hf : HasLogShift f k) {h : ℝ → ℝ}
    (hh : Continuous h) {σ : ℤ} (hσ : ∀ t, h (t + 1) = h t + σ) :
    HasLogShift (fun t => f (h t)) (σ * k) := by
  obtain ⟨θ, hθ, eθ, pθ⟩ := hf
  have hper : Function.Periodic (fun t => θ t - t * (k * (2 * π * I))) 1 := fun t => by
    simp only [pθ]; push_cast; ring
  refine ⟨fun t => θ (h t), hθ.comp hh, fun t => eθ _, fun t => ?_⟩
  have e := hper.int_mul σ (h t)
  simp only [mul_one] at e
  simp only [hσ]
  push_cast at e ⊢
  linear_combination e

/-- Equal loops wind equally. -/
lemma HasLogShift.congr {f g : ℝ → ℂ} {k : ℤ} (hf : HasLogShift f k) (h : ∀ t, f t = g t) :
    HasLogShift g k := funext h ▸ hf

/-- A lift over one period determines the winding. -/
lemma hasLogShift_of_lift {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f 1)
    {A : ℝ → ℂ} (hA : Continuous A) (he : ∀ t ∈ Icc (0 : ℝ) 1, exp (A t) = f t) {n : ℤ}
    (hn : A 1 = A 0 + n * (2 * π * I)) : HasLogShift f n := by
  have h0 : ∀ t, f t ≠ 0 := fun t => by
    obtain ⟨s, hs, e⟩ := hp.exists_mem_Ico₀ one_pos t
    rw [e, ← he s (Ico_subset_Icc_self hs)]
    exact exp_ne_zero _
  obtain ⟨k, hk⟩ := exists_hasLogShift hc hp h0
  obtain ⟨θ, hθ, eθ, pθ⟩ := hk
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hd := WallTube.sub_eq_of_exp_eq (F := fun t : Icc (0 : ℝ) 1 => θ t) (G := fun t => A t)
    (hθ.comp continuous_subtype_val) (hA.comp continuous_subtype_val)
    (fun t => (eθ t).trans (he t t.2).symm) ⟨1, zero_le_one, le_rfl⟩ ⟨0, le_rfl, zero_le_one⟩
  simp only at hd
  have e1 := pθ 0
  rw [zero_add] at e1
  rw [e1, hn] at hd
  obtain rfl : k = n := by
    have h : ((k : ℂ) - n) * (2 * π * I) = 0 := by linear_combination hd
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right
      (by simp [Real.pi_ne_zero, I_ne_zero]))
  exact ⟨θ, hθ, eθ, pθ⟩

namespace WallTube

open HopfPair

variable {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 2))

lemma norm_axisCoord (x : EuclideanSpace ℝ (Fin 3)) :
    ‖axisCoord x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  rw [Complex.norm_def, axisCoord, Complex.normSq_mk]; congr 1; ring

lemma meridianCoord_eq_zero_iff (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) {x : EuclideanSpace ℝ (Fin 3)} :
    meridianCoord η x = 0 ↔ x ∈ horizontalUnitCircle := by
  have h1 : 1 + η ≠ 0 := by linarith [hη.1]
  simp [meridianCoord, Complex.ext_iff, norm_axisCoord, horizontalUnitCircle, hη.1.ne', h1,
    sub_eq_zero]

lemma meridianCoord_fullTwist (j : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    meridianCoord η (fullTwist j x) = meridianCoord η x := by
  simp [meridianCoord, norm_axisCoord, fullTwist_radius, fullTwist_apply_two]

lemma axisCoord_rotateVertical (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    axisCoord (rotateVertical θ x) = exp ((θ : ℂ) * I) * axisCoord x := by
  apply Complex.ext <;> simp [axisCoord, exp_re, exp_im]
  ring

include hη

lemma mem_solid_twistWall {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ twistWall) :
    ‖meridianCoord η x‖ < 1 := by
  obtain ⟨hr, hz⟩ := hx
  have e : meridianCoord η x = ((x 2 / (1 + η) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [meridianCoord, norm_axisCoord, hr, -ofReal_div]
  rw [e, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_div,
    abs_of_pos (show 0 < 1 + η by linarith [hη.1]), div_lt_one (by linarith [hη.1])]
  linarith [hη.1]

omit hη in
lemma hasLogShift_angle (φ : ℝ) :
    HasLogShift (fun t : ℝ => exp (((φ + 2 * π * t : ℝ) : ℂ) * I)) 1 :=
  (hasLogShift_exp ((φ : ℂ) * I) 1).congr fun t => by congr 1; push_cast; ring

/-- The meridian around the wall, twisted, also runs along the circle. -/
lemma hasLogShift_twisted_meridian {f : EuclideanSpace ℝ (Fin 3) → ℂ} {H : ℝ × ℝ × ℝ → ℂ} {b a : ℤ}
    (hH : IsCoverLog η f H b a) (j : ℤ) :
    HasLogShift (fun t => f (fullTwist j (puncturedPoint η (0, 0, 2 * π * t)))) (-(j * b) + a) := by
  have hw : ∀ φ : ℝ, ‖exp ((φ : ℂ) * I)‖ ≤ 1 := fun φ => by simp
  set P := fun t : ℝ => puncturedPoint η (0, 0, -(π / 2) + 2 * π * t) with hPd
  have hPm : ∀ t, meridianCoord η (P t) = exp (((-(π / 2) + 2 * π * t : ℝ) : ℂ) * I) := fun t => by
    simp only [hPd, puncturedPoint, depth, max_self, neg_zero, Real.exp_zero, ofReal_one, one_mul]
    exact meridianCoord_tubePoint hη _ (hw _)
  have hwall : ∀ t, P t ∉ twistWall := fun t h => by
    have := mem_solid_twistWall hη h
    rw [hPm, norm_exp_ofReal_mul_I] at this
    exact lt_irrefl _ this
  have hμc : Continuous fun t => fullTwist j (P t) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp_of_eq (f := P) (contDiffAt_fullTwist j (hwall t)).continuousAt
      ((continuous_puncturedPoint).comp
        (f := fun t : ℝ => ((0 : ℝ), (0 : ℝ), -(π / 2) + 2 * π * t)) (by fun_prop)).continuousAt rfl
  have hmem : ∀ t, fullTwist j (P t) ∈ punctured η := fun t => by
    have e : meridianCoord η (fullTwist j (P t)) =
        exp (((-(π / 2) + 2 * π * t : ℝ) : ℂ) * I) := by rw [meridianCoord_fullTwist, hPm]
    exact ⟨(congrArg norm e).trans_le (hw _), fun h0 => exp_ne_zero _ (e.symm.trans h0)⟩
  have hPp : Function.Periodic P 1 := fun t => by
    simp only [hPd, puncturedPoint]
    congr 2
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  set r : ℝ → ℝ := fun t => 1 + η * Real.sin (2 * π * t) with hr
  set z : ℝ → ℝ := fun t => -(1 + η) * Real.cos (2 * π * t) with hz
  have hax : ∀ t, axisCoord (P t) = (r t : ℂ) := fun t => by
    simp [hPd, hr, puncturedPoint, depth, axisCoord_tubePoint, exp_re, Real.cos_add]
  have hz2 : ∀ t, P t 2 = z t := fun t => by
    simp [hPd, hz, puncturedPoint, depth, tubePoint, exp_im, Real.sin_add]
    ring
  have hrpos : ∀ t, 0 < r t := fun t => by
    nlinarith [Real.neg_one_le_sin (2 * π * t), hη.1, hη.2]
  set A : ℝ → ℝ := fun t =>
    2 * π * j * Real.smoothTransition ((z (max t (1 / 2)) + 1) / 2) with hA
  have key : HasLogShift (fun t => axisCoord (fullTwist j (P t))) (-j) := by
    refine hasLogShift_of_lift (continuous_axisCoord.comp hμc)
      (fun t => congrArg (fun x => axisCoord (fullTwist j x)) (hPp t))
      (A := fun t => (Real.log (r t) : ℂ) + (A t : ℂ) * I) ?_ (fun t ht => ?_) ?_
    · exact (continuous_ofReal.comp ((show Continuous r by fun_prop).log fun t =>
        (hrpos t).ne')).add ((continuous_ofReal.comp (continuous_const.mul
          (Real.smoothTransition.continuous.comp (by fun_prop)))).mul continuous_const)
    · have hsq : P t 0 ^ 2 + P t 1 ^ 2 = r t ^ 2 := by
        rw [← Real.sq_sqrt (show 0 ≤ P t 0 ^ 2 + P t 1 ^ 2 by positivity), ← norm_axisCoord, hax,
          norm_real, Real.norm_eq_abs, sq_abs]
      rw [exp_add, ← ofReal_exp, Real.exp_log (hrpos t)]
      simp only [Function.comp, fullTwist]
      by_cases hin : P t 0 ^ 2 + P t 1 ^ 2 < 1
      · rw [if_pos hin, axisCoord_rotateVertical, hax, mul_comm, hz2, hA]
        have h12 : 1 / 2 ≤ t := by
          by_contra hlt
          rw [hsq] at hin
          have hs : 0 ≤ Real.sin (2 * π * t) := Real.sin_nonneg_of_nonneg_of_le_pi
            (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, not_le.1 hlt])
          have : 1 ≤ r t := le_add_of_nonneg_right (mul_nonneg hη.1.le hs)
          nlinarith
        simp only [max_eq_left h12]
      · rw [if_neg hin, hax]
        have h12 : Real.smoothTransition ((z (max t (1 / 2)) + 1) / 2) = 1 ∨
            Real.smoothTransition ((z (max t (1 / 2)) + 1) / 2) = 0 := by
          rcases le_or_gt t (1 / 2) with h | h
          · left
            rw [max_eq_right h]
            refine Real.smoothTransition.one_of_one_le ?_
            simp [hz, show 2 * π * (2 : ℝ)⁻¹ = π by ring]
            linarith [hη.1]
          · right
            rw [max_eq_left h.le]
            have hs : Real.sin (2 * π * t) = 0 := by
              rw [hsq] at hin
              rcases ht.2.eq_or_lt with rfl | h1
              · simp
              · exfalso
                apply hin
                have : 0 < Real.sin (2 * π * t - π) := Real.sin_pos_of_pos_of_lt_pi
                  (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
                rw [Real.sin_sub_pi] at this
                have : r t < 1 := by simp only [hr]; nlinarith [hη.1]
                nlinarith [hrpos t]
            rcases ht.2.eq_or_lt with rfl | h1
            · refine Real.smoothTransition.zero_of_nonpos ?_
              simp [hz]
              linarith [hη.1]
            · exfalso
              have : 0 < Real.sin (2 * π * t - π) := Real.sin_pos_of_pos_of_lt_pi
                (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
              rw [Real.sin_sub_pi, hs] at this
              simp at this
        rcases h12 with h | h <;> simp only [hA, h, mul_one, mul_zero, ofReal_zero, zero_mul,
          exp_zero]
        rw [show ((2 * π * j : ℝ) : ℂ) * I = (j : ℂ) * (2 * π * I) by push_cast; ring,
          exp_int_mul_two_pi_mul_I, mul_one]
    · have e0 : A 0 = 2 * π * j := by
        simp only [hA]
        rw [Real.smoothTransition.one_of_one_le, mul_one]
        rw [max_eq_right (by norm_num)]
        simp [hz, show 2 * π * (2 : ℝ)⁻¹ = π by ring]
        linarith [hη.1]
      have e1 : A 1 = 0 := by
        simp only [hA]
        rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
        norm_num [hz]
        linarith [hη.1]
      have er : r 1 = r 0 := by simp [hr]
      simp only [e0, e1, er]
      push_cast
      ring
  have := hH.hasLogShift hη hμc hmem key
    ((hasLogShift_angle (-(π / 2))).congr fun t => by rw [meridianCoord_fullTwist, hPm])
  have h := this.comp_lift (h := fun t => t + 1 / 4) (by fun_prop) (σ := 1) (fun t => by simp; ring)
  rw [one_mul, show -j * b + 1 * a = -(j * b) + a by ring] at h
  refine h.congr fun t => ?_
  simp only [hPd]
  rw [show -(π / 2) + 2 * π * (t + 1 / 4) = 2 * π * t by ring]

/-- The phase of the horizontal circle winds `0` along it and `-1` round its meridian. -/
lemma gaussPhase_circle_windings :
    ∃ H, IsCoverLog η (gaussPhase horizontalCircle) H 0 (-1) := by
  have hγ := contDiff_horizontalCircle
  have hγp := periodic_horizontalCircle
  have hout : ∀ x ∈ punctured η, ∀ s, horizontalCircle s ≠ x := fun x hx s e =>
    hx.2 ((meridianCoord_eq_zero_iff hη).2 (e ▸ ⟨by simp [horizontalCircle],
      by simp [horizontalCircle]⟩))
  obtain ⟨H, b, a, hH⟩ := exists_isCoverLog hη
    ((continuousOn_gaussPhase hγ hγp).mono hout) fun x _ => gaussPhase_ne_zero _ x
  have hshrink : ∀ (u t : ℝ) s, horizontalCircle s ≠
      !₂[Real.smoothTransition u * Real.cos (2 * π * t),
        Real.smoothTransition u * Real.sin (2 * π * t), 1 + η] := fun u t s e => by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
    simp [horizontalCircle] at this
    linarith [hη.1]
  have hb0 := hasLogShift_of_homotopy (a := 0) (k := 0)
    (F := fun u t => gaussPhase horizontalCircle
      !₂[Real.smoothTransition u * Real.cos (2 * π * t),
        Real.smoothTransition u * Real.sin (2 * π * t), 1 + η])
    (continuous_gaussPhase_comp hγ hγp (by fun_prop) fun p s => hshrink p.1 p.2 s)
    (fun u t => by simp [mul_add])
    (fun u t => gaussPhase_ne_zero _ _)
    (by simpa using hasLogShift_of_const (gaussPhase_ne_zero horizontalCircle
      !₂[(0 : ℝ), 0, 1 + η])) 1
  obtain rfl : b = 0 := by
    refine (hH.longitude 0 (π / 2)).unique (hb0.congr fun t => ?_)
    congr 1
    ext i
    fin_cases i <;> simp [puncturedPoint, depth, tubePoint, exp_mul_I]
  obtain ⟨s, hs⟩ := ((CircleFraming.hasPushOffLinking_twistField.and
    (Ioc_mem_nhdsGT (lt_min hη.1 one_pos)))).exists
  obtain ⟨hlk, hs0, hs1⟩ := hs
  set δ := fun t => horizontalCircle t + s • CircleFraming.twistField t with hδ
  have hd : AreDisjointLoops horizontalCircle δ :=
    CircleFraming.areDisjointLoops_twist ⟨hs0, hs1.trans (min_le_right _ _)⟩
  have hsη : s ≤ η := hs1.trans (min_le_left _ _)
  have hax : ∀ t : ℝ, axisCoord (δ t) =
      ((1 + s * Real.cos (2 * π * t) : ℝ) : ℂ) * exp (((0 + 2 * π * t : ℝ) : ℂ) * I) := fun t => by
    apply Complex.ext <;> simp only [mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      ofReal_re, ofReal_im] <;>
      simp [hδ, axisCoord, horizontalCircle, CircleFraming.twistField] <;> ring
  have hpos : ∀ t, 0 < 1 + s * Real.cos (2 * π * t) := fun t => by
    nlinarith [Real.neg_one_le_cos (2 * π * t), hη.2]
  have hm : ∀ t : ℝ, meridianCoord η (δ t) =
      (⟨s / η * Real.cos (2 * π * t), s / (1 + η) * Real.sin (2 * π * t)⟩ : ℂ) := fun t => by
    have hn : ‖axisCoord (δ t)‖ = 1 + s * Real.cos (2 * π * t) := by
      rw [hax, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (hpos t)]
    apply Complex.ext <;> simp [meridianCoord, hn]
    · ring
    · simp [hδ, horizontalCircle, CircleFraming.twistField]; ring
  have hslit : ∀ t : ℝ,
      meridianCoord η (δ t) / exp (((0 + 2 * π * t : ℝ) : ℂ) * I) ∈ slitPlane := fun t => by
    refine mem_slitPlane_iff.2 (.inl ?_)
    rw [hm, div_eq_mul_inv, ← exp_neg, mul_re]
    rw [← neg_mul, ← ofReal_neg, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    simp only [zero_add, Real.cos_neg, Real.sin_neg]
    have hp : 0 < s / (1 + η) := div_pos hs0 (by linarith [hη.1])
    have hle : s / (1 + η) ≤ s / η := div_le_div_of_nonneg_left hs0.le hη.1 (by linarith)
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * t), sq_nonneg (Real.cos (2 * π * t))]
  have hc : Continuous δ := hd.contDiff_right.continuous
  have hq : HasLogShift (fun t => meridianCoord η (δ t)) 1 := by
    refine (HasLogShift.mul_slitPlane (hasLogShift_angle 0)
      (((continuous_meridianCoord η).comp hc).div (by fun_prop) fun _ => exp_ne_zero _)
      (fun t => ?_) hslit).congr fun t => div_mul_cancel₀ _ (exp_ne_zero _)
    simp only [Pi.div_apply, Function.comp, show δ (t + 1) = δ t from hd.periodic_right t]
    congr 1
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  have hp : HasLogShift (fun t => axisCoord (δ t)) 1 :=
    ((hasLogShift_angle 0).mul_slitPlane (g := fun t => ((1 + s * Real.cos (2 * π * t) : ℝ) : ℂ))
      (by fun_prop) (fun t => by simp [mul_add]) fun t => ofReal_mem_slitPlane.2 (hpos t)).congr
      fun t => (hax t).symm
  have hmem : ∀ t, δ t ∈ punctured η := fun t => by
    have h0 : meridianCoord η (δ t) ≠ 0 := fun h => by
      simpa [h] using slitPlane_ne_zero (hslit t)
    refine ⟨?_, h0⟩
    show ‖meridianCoord η (δ t)‖ ≤ 1
    rw [hm, Complex.norm_def, Real.sqrt_le_one, normSq_mk]
    have h1 : s / η ≤ 1 := (div_le_one hη.1).2 hsη
    have h2 : s / (1 + η) ≤ 1 := (div_le_one (by linarith [hη.1])).2 (by linarith [hη.1])
    have p1 : 0 ≤ s / η := by have := hη.1; positivity
    have p2 : 0 ≤ s / (1 + η) := by have := hη.1; positivity
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * t), mul_le_mul h1 h1 p1 zero_le_one,
      mul_le_mul h2 h2 p2 zero_le_one, sq_nonneg (Real.cos (2 * π * t)),
      sq_nonneg (Real.sin (2 * π * t))]
  have h := hH.hasLogShift hη hc hmem hp hq
  have hl := hasLogShift_gaussPhase hd
  rw [linkingNumber_eq_of_eq_intCast hd (hlk.trans (by simp) :
    gaussLinkingIntegral horizontalCircle δ = ((-1 : ℤ) : ℝ))] at hl
  have := hl.unique h
  exact ⟨H, by rwa [show (-1 : ℤ) = a by omega]⟩

/-- A small shift of the round circle along a framing with framing number `ε` runs `-ε` times
round the meridian for each turn along the circle. -/
lemma exists_windings_pushOff (A : SpatialFramedLink) (i : Fin A.numComponents)
    (hK : range (A.curve i) = horizontalUnitCircle) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (∀ t, A.pushOff i s t ∈ punctured η) ∧
      ∃ p q : ℤ, p * q = -A.framingNumber i ∧
        HasLogShift (fun t => axisCoord (A.pushOff i s t)) p ∧
        HasLogShift (fun t => meridianCoord η (A.pushOff i s t)) q := by
  set K := A.curve i with hKd
  set v := A.framing i with hvd
  have hKc : Continuous K := (A.smooth i).continuous
  have hon : ∀ t, K t ∈ horizontalUnitCircle := fun t => hK ▸ mem_range_self t
  have hnorm : ∀ t, ‖axisCoord (K t)‖ = 1 := fun t => by
    rw [norm_axisCoord, (hon t).1, Real.sqrt_one]
  have hvc : Continuous v := (A.isFraming i).smooth.continuous
  have hc2 : Continuous fun p : ℝ × ℝ => K p.2 + p.1 • v p.2 :=
    (hKc.comp continuous_snd).add (continuous_fst.smul (hvc.comp continuous_snd))
  set N := {x : EuclideanSpace ℝ (Fin 3) | ‖meridianCoord η x‖ < 1} with hN
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, K t + s • v t ∈ N :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      hc2.continuousAt.eventually_mem ((isOpen_lt (continuous_meridianCoord η).norm
        continuous_const).mem_nhds (by
          show ‖meridianCoord η (K t + (0 : ℝ) • v t)‖ < 1
          rw [zero_smul, add_zero, (meridianCoord_eq_zero_iff hη).2 (hon t)]
          simp))
  obtain ⟨r, hr, hrN⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hdis := eventually_areDisjointLoops_pushOff (Γ := fun _ => K) (W := fun _ => v)
    ((A.smooth i).comp contDiff_snd) ((A.isFraming i).smooth.comp contDiff_snd)
    (fun _ => A.periodic i) (fun _ => (A.isFraming i).periodic)
    (fun _ a b e => (A.eq_imp i i a b e).2) (fun _ => A.deriv_ne_zero i)
    fun _ => (A.isFraming i).ne_smul_deriv
  filter_upwards [nhdsGT_le_nhdsNE 0 hdis, A.hasPushOffLinking_framingNumber i,
    Ioo_mem_nhdsGT hr] with s hd hlk hs
  have hd : AreDisjointLoops K (A.pushOff i s) := hd 0 (left_mem_Icc.2 zero_le_one)
  have hball : ∀ u : ℝ, 0 ≤ u → u ≤ s → ∀ t, K t + u • v t ∈ solid η := fun u h0 h1 t => by
    obtain ⟨t', ht', e⟩ := (show Function.Periodic (fun t => K t + u • v t) 1 from fun x => by
      simp [hKd, hvd, A.periodic i x, (A.isFraming i).periodic x]).exists_mem_Ico₀ one_pos t
    rw [e]
    exact (show ‖meridianCoord η _‖ < 1 from hrN u (by
      simp [abs_of_nonneg h0]; linarith [hs.2]) t' (Ico_subset_Icc_self ht')).le
  have hmem : ∀ t, A.pushOff i s t ∈ punctured η := fun t => by
    refine ⟨hball s hs.1.le le_rfl t, fun h => ?_⟩
    obtain ⟨t', e⟩ := hK ▸ (meridianCoord_eq_zero_iff hη).1 h
    exact hd.apply_ne t' t e
  have hPc : Continuous (A.pushOff i s) := hd.contDiff_right.continuous
  obtain ⟨p, hp⟩ := exists_hasLogShift (continuous_axisCoord.comp hPc)
    (fun t => congrArg axisCoord (hd.periodic_right t)) fun t => axisCoord_ne_zero hη (hmem t).1
  obtain ⟨q, hq⟩ := exists_hasLogShift ((continuous_meridianCoord η).comp hPc)
    (fun t => congrArg (meridianCoord η) (hd.periodic_right t)) fun t => (hmem t).2
  refine ⟨hmem, p, q, ?_, hp, hq⟩
  have hσ : ∀ u : ℝ, 0 ≤ Real.smoothTransition u * s ∧ Real.smoothTransition u * s ≤ s := fun u =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg u) hs.1.le,
      mul_le_of_le_one_left hs.1.le (Real.smoothTransition.le_one u)⟩
  have hpK : HasLogShift (fun t => axisCoord (K t)) p := by
    have := hasLogShift_of_homotopy (a := 1) (k := p)
      (F := fun u t => axisCoord (K t + (Real.smoothTransition u * s) • v t))
      (continuous_axisCoord.comp (hc2.comp (f := fun z : ℝ × ℝ =>
        (Real.smoothTransition z.1 * s, z.2)) (((Real.smoothTransition.continuous.comp
          continuous_fst).mul continuous_const).prodMk continuous_snd)))
      (fun u t => by simp [hKd, hvd, A.periodic i t, (A.isFraming i).periodic t])
      (fun u t => axisCoord_ne_zero hη (hball _ (hσ u).1 (hσ u).2 t))
      (hp.congr fun t => by simp [SpatialFramedLink.pushOff, hKd, hvd]) 0
    simpa using this
  obtain ⟨Θ, hΘ, eΘ, pΘ⟩ := hpK
  set h : ℝ → ℝ := fun t => (Θ t).im / (2 * π) with hh
  have hKh : ∀ t, K t = horizontalCircle (h t) := fun t => by
    have e : axisCoord (K t) = exp (((Θ t).im : ℂ) * I) := by
      have hn := hnorm t
      have eΘ' : exp (Θ t) = axisCoord (K t) := eΘ t
      rw [← eΘ', norm_exp] at hn
      conv_lhs => rw [← eΘ', ← re_add_im (Θ t), exp_add, ← ofReal_exp, hn, ofReal_one, one_mul]
    have er := congrArg re e
    have ei := congrArg im e
    simp [axisCoord, exp_re, exp_im] at er ei
    ext j
    fin_cases j <;> simp [horizontalCircle, hh, mul_div_cancel₀ _
      (show (2 * π : ℝ) ≠ 0 by positivity)]
    · exact er
    · exact ei
    · exact (hon t).2
  have hd0 : AreDisjointLoops horizontalCircle (A.pushOff i s) :=
    ⟨contDiff_horizontalCircle, hd.contDiff_right, periodic_horizontalCircle, hd.periodic_right,
      fun a b e => (hmem b).2 ((meridianCoord_eq_zero_iff hη).2 (e ▸ ⟨by simp [horizontalCircle],
        by simp [horizontalCircle]⟩))⟩
  obtain ⟨H, hH⟩ := gaussPhase_circle_windings hη
  have hlk0 : linkingNumber hd0 = -q := by
    refine linkingNumber_eq_of_hasLogShift hd0 ?_
    simpa using hH.hasLogShift hη hPc hmem hp hq
  have hlk' : linkingNumber hd = A.framingNumber i := linkingNumber_eq_of_eq_intCast hd hlk
  have h1 := hasLogShift_gaussPhase hd.symm
  have h2 := (hasLogShift_gaussPhase hd0.symm).comp_lift (h := h) (σ := p)
    ((continuous_im.comp hΘ).div_const _) fun t => by
      simp only [hh, pΘ, add_im]
      simp
      field_simp
  have h3 := h1.unique (h2.congr fun t => by rw [← hKh t])
  rw [← linkingNumber_comm hd.symm, ← linkingNumber_comm hd0.symm, hlk', hlk0] at h3
  linarith

end WallTube

end Canon
