import Canon.Other.Proofs.Lemmas.Analysis.AlexanderFamily
import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.Tie.Replace
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Arcs with one maximum of the first coordinate

Two knots that agree outside an arc, and on it have one first coordinate, even and with a single
maximum, above the rest of the knot, are isotopic: in the other two coordinates the chord between
the two points of one first coordinate is turned and stretched, and the midpoint is moved.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Complex MeasureTheory

namespace Canon.Knot

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The last two coordinates as a complex number. -/
private def plane (K : Knot) (t : ℝ) : ℂ := (K.curve t 1 : ℂ) + (K.curve t 2 : ℂ) * I

/-- The chord from the point at `-t` to that at `t`. -/
private def chord (K : Knot) (t : ℝ) : ℂ := plane K t - plane K (-t)

/-- The chord divided by the parameter. -/
private def chordSlope (K : Knot) (t : ℝ) : ℂ := ∫ s in (0 : ℝ)..1, deriv (chord K) (t * s)

private lemma contDiff_plane (K : Knot) : ContDiff ℝ ∞ (plane K) :=
  (ofRealCLM.contDiff.comp (K.contDiff_curve_apply 1)).add
    ((ofRealCLM.contDiff.comp (K.contDiff_curve_apply 2)).mul contDiff_const)

private lemma contDiff_chord (K : Knot) : ContDiff ℝ ∞ (chord K) :=
  (contDiff_plane K).sub ((contDiff_plane K).comp contDiff_neg)

private lemma contDiff_chordSlope (K : Knot) : ContDiff ℝ ∞ (chordSlope K) :=
  contDiff_integral_zero_one (F := fun p : ℝ × ℝ => deriv (chord K) (p.1 * p.2))
    ((contDiff_infty_iff_deriv.1 (contDiff_chord K)).2.comp (contDiff_fst.mul contDiff_snd))

private lemma mul_chordSlope (K : Knot) (t : ℝ) : (t : ℂ) * chordSlope K t = chord K t := by
  have hd := (contDiff_infty_iff_deriv.1 (contDiff_chord K))
  have h : ∀ s : ℝ, HasDerivAt (fun s => chord K (t * s)) (t • deriv (chord K) (t * s)) s :=
    fun s => (hd.1 (t * s)).hasDerivAt.scomp s (by simpa using (hasDerivAt_id s).const_mul t)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => h s)
    (((hd.2.continuous.comp (continuous_const.mul continuous_id)).const_smul t).intervalIntegrable
      0 1)
  rw [intervalIntegral.integral_smul, Complex.real_smul] at this
  rw [chordSlope, this]
  simp [chord]

private lemma hasDerivAt_plane_comp_neg (K : Knot) :
    HasDerivAt (fun t => plane K (-t)) (-deriv (plane K) 0) 0 := by
  have h := ((contDiff_plane K).differentiable (by simp) (-0)).hasDerivAt.scomp (0 : ℝ)
    (hasDerivAt_neg (0 : ℝ))
  simpa [Function.comp_def] using h

private lemma hasDerivAt_chord_zero (K : Knot) :
    HasDerivAt (chord K) (2 * deriv (plane K) 0) 0 := by
  refine (((contDiff_plane K).differentiable (by simp) 0).hasDerivAt.sub
    (hasDerivAt_plane_comp_neg K)).congr_deriv ?_
  ring

/-- Two knots that agree for `b ≤ |t| ≤ 1/2` and on `|t| < c` have the same first coordinate,
even and decreasing away from zero, which for `c ≤ |t|` stays at most its value at `b`, are
isotopic. -/
theorem isIsotopic_of_single_max {A B : Knot} {b c : ℝ} (hb : 0 < b) (hbc : b < c)
    (hc : c ≤ 1 / 2) (hout : ∀ t, b ≤ |t| → |t| ≤ 1 / 2 → B.curve t = A.curve t)
    (hsame : ∀ t, |t| < c → B.curve t 0 = A.curve t 0)
    (heven : ∀ t, |t| < c → A.curve (-t) 0 = A.curve t 0)
    (hdec : ∀ t, 0 < t → t < c → deriv (fun s => A.curve s 0) t < 0)
    (hrest : ∀ t, c ≤ |t| → |t| ≤ 1 / 2 → A.curve t 0 ≤ A.curve b 0) :
    A.1.IsIsotopic B.1 := by
  have hX : ContDiff ℝ ∞ fun s => A.curve s 0 := A.contDiff_curve_apply 0
  have hXd := hX.differentiable (by simp)
  have hanti : StrictAntiOn (fun s => A.curve s 0) (Ico 0 c) :=
    strictAntiOn_of_deriv_neg (convex_Ico 0 c) hX.continuous.continuousOn
      fun t ht => hdec t (interior_Ico (a := (0 : ℝ)) (b := c) ▸ ht).1
        (interior_Ico (a := (0 : ℝ)) (b := c) ▸ ht).2
  have habs : ∀ t, |t| < c → A.curve |t| 0 = A.curve t 0 := fun t ht => by
    rcases abs_choice t with e | e <;> rw [e]
    exact heven t ht
  have hX0 : deriv (fun s => A.curve s 0) 0 = 0 := by
    have h := (hXd (-0)).hasDerivAt.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have h' : HasDerivAt (fun s => A.curve s 0) _ 0 := h.congr_of_eventuallyEq <| by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |(0 : ℝ)| < c by simpa using hb.trans hbc)] with s hs
      exact (heven s hs).symm
    have := h'.deriv
    simp at this
    linarith
  have hsameX : ∀ K : Knot, K = A ∨ K = B → ∀ t, |t| < c → K.curve (-t) 0 = K.curve t 0 := by
    rintro K (rfl | rfl) t ht
    · exact heven t ht
    · rw [hsame t ht, hsame (-t) (by rwa [abs_neg]), heven t ht]
  have hKX0 : ∀ K : Knot, K = A ∨ K = B → deriv (fun s => K.curve s 0) 0 = 0 := by
    rintro K (rfl | rfl)
    · exact hX0
    · refine Eq.trans (EventuallyEq.deriv_eq ?_) hX0
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |(0 : ℝ)| < c by simpa using hb.trans hbc)] with s hs
      exact hsame s hs
  have hne : ∀ K : Knot, K = A ∨ K = B → ∀ t, |t| < c → chordSlope K t ≠ 0 := by
    intro K hK t ht h0
    have hch := mul_chordSlope K t
    rw [h0, mul_zero] at hch
    rcases eq_or_ne t 0 with rfl | ht0
    · have h1 : HasDerivAt (chord K) (chordSlope K 0) 0 := by
        have := (contDiff_chord K).differentiable (by simp) 0
        simpa [chordSlope] using this.hasDerivAt
      have hz : deriv (plane K) 0 = 0 := by
        have := h1.unique (hasDerivAt_chord_zero K)
        rw [h0] at this
        simpa using this.symm
      apply K.deriv_curve_ne_zero 0
      have hd := (K.contDiff_curve.differentiable (by simp) 0).hasDerivAt
      have hj : ∀ j : Fin 3, deriv (fun s => K.curve s j) 0 = deriv K.curve 0 j := fun j =>
        (K.hasDerivAt_curve_apply 0 j).deriv
      have hp : deriv (plane K) 0 =
          (deriv K.curve 0 1 : ℂ) + (deriv K.curve 0 2 : ℂ) * I := by
        exact (((K.hasDerivAt_curve_apply 0 1).ofReal_comp).add
          (((K.hasDerivAt_curve_apply 0 2).ofReal_comp).mul_const I)).deriv
      rw [hp] at hz
      ext j
      fin_cases j
      · simpa [hj 0] using hKX0 K hK
      · simpa using congrArg Complex.re hz
      · simpa using congrArg Complex.im hz
    · have he : K.curve t = K.curve (-t) := by
        have h1 := congrArg Complex.re hch
        have h2 := congrArg Complex.im hch
        simp [chord, plane] at h1 h2
        ext j
        fin_cases j
        · exact (hsameX K hK t ht).symm
        · simp; linarith
        · simp; linarith
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := t - -t)).1
        (by rw [AddCircle.coe_sub, K.coe_eq_of_curve_eq he, sub_self])
      simp only [zsmul_eq_mul, mul_one, sub_neg_eq_add] at hn
      have h3 : |(n : ℝ)| < 1 := by
        rw [hn, ← two_mul, abs_mul, abs_two]; linarith
      have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
      exact ht0 (by rw [h4] at hn; simp at hn; linarith)
  -- the logarithm of the ratio of the two chords
  set R : ℝ → ℂ := fun t => chordSlope B t / chordSlope A t with hR
  have hRd : ∀ t, |t| < c → ContDiffAt ℝ ∞ R t := fun t ht =>
    (contDiff_chordSlope B).contDiffAt.mul ((contDiff_chordSlope A).contDiffAt.inv
      (hne A (Or.inl rfl) t ht))
  have hRone : ∀ t, b ≤ |t| → |t| < c → R t = 1 := fun t ht ht' => by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 fun e => by
      rw [e, abs_zero] at ht; linarith
    have h : chordSlope B t = chordSlope A t := mul_left_cancel₀ ht0 <| by
      rw [mul_chordSlope, mul_chordSlope, chord, chord, plane, plane, plane, plane,
        hout t ht (by linarith), hout (-t) (by rwa [abs_neg]) (by rw [abs_neg]; linarith)]
    simp only [hR, h, div_self (hne A (Or.inl rfl) t ht')]
  have hslope : ∀ (K : Knot) t, chordSlope K (-t) = chordSlope K t := fun K t => by
    rcases eq_or_ne t 0 with rfl | h
    · simp
    refine mul_left_cancel₀ (ofReal_ne_zero.2 h) ?_
    have h1 := mul_chordSlope K (-t)
    have h2 := mul_chordSlope K t
    simp only [chord, neg_neg, ofReal_neg] at h1 h2 ⊢
    linear_combination -h1 - h2
  set q : ℝ → ℂ := fun t => if |t| < c then deriv R t / R t else 0 with hq
  have hRne : ∀ t, |t| < c → R t ≠ 0 := fun t ht =>
    div_ne_zero (hne B (Or.inr rfl) t ht) (hne A (Or.inl rfl) t ht)
  have hq0 : ∀ t, b < |t| → q t = 0 := fun t ht => by
    simp only [hq]
    split_ifs with h
    · have : R =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht,
          (isOpen_lt continuous_abs continuous_const).mem_nhds h] with s hs hs'
        exact hRone s hs.le hs'
      rw [this.deriv_eq, deriv_const, zero_div]
    · rfl
  have hqs : ContDiff ℝ ∞ q := contDiff_iff_contDiffAt.2 fun t => by
    rcases lt_or_ge |t| c with h | h
    · have hU : IsOpen {s : ℝ | |s| < c} := isOpen_lt continuous_abs continuous_const
      have hRU : ContDiffOn ℝ ∞ R {s | |s| < c} := fun s hs => (hRd s hs).contDiffWithinAt
      refine (((hRU.deriv_of_isOpen hU le_rfl).contDiffAt (hU.mem_nhds h)).mul
        ((hRd t h).inv (hRne t h))).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds h] with s hs
      simp only [hq, Pi.inv_apply]
      rw [if_pos hs, div_eq_mul_inv]
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (hbc.trans_le h)]
        with s hs
      exact hq0 s hs
  set l : ℝ → ℂ := fun t => ∫ s in b..t, q s with hl
  have hld : ∀ t, HasDerivAt l (q t) t := fun t =>
    (hqs.continuous.integral_hasStrictDerivAt b t).hasDerivAt
  have hls : ContDiff ℝ ∞ l := contDiff_infty_iff_deriv.2 ⟨fun t => (hld t).differentiableAt,
    by rw [funext fun t => (hld t).deriv]; exact hqs⟩
  have hlb : l b = 0 := by simp [hl]
  have hexp : ∀ t, |t| < c → exp (l t) = R t := fun t ht => by
    have key : ∀ s ∈ Ioo (-c) c, HasDerivAt (fun s => exp (-l s) * R s) 0 s := fun s hs => by
      have hs' : |s| < c := abs_lt.2 hs
      refine (((hld s).neg.cexp).mul ((hRd s hs').differentiableAt (by simp)).hasDerivAt
        ).congr_deriv ?_
      simp only [hq, if_pos hs', Pi.neg_apply]
      field_simp [hRne s hs']
      ring
    have h := (convex_Ioo (-c) c).is_const_of_fderivWithin_eq_zero
      (fun s hs => (key s hs).differentiableAt.differentiableWithinAt) (fun s hs => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hs, (key s hs).hasFDerivAt.fderiv]; ext; simp)
      (abs_lt.1 ht) (show b ∈ Ioo (-c) c from ⟨by linarith, hbc⟩)
    simp only [hlb, neg_zero, exp_zero, one_mul, hRone b (le_abs_self b)
      (by rwa [abs_of_pos hb])] at h
    calc exp (l t) = exp (l t) * (exp (-l t) * R t) := by rw [h, mul_one]
      _ = R t := by rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hqodd : ∀ t, q (-t) = -q t := fun t => by
    simp only [hq, abs_neg]
    split_ifs with h
    · have hev : (fun s => R (-s)) =ᶠ[𝓝 t] R :=
        Eventually.of_forall fun s => by simp only [hR, hslope]
      have h1 := ((hRd (-t) (by rwa [abs_neg])).differentiableAt (by simp)).hasDerivAt.scomp t
        (hasDerivAt_neg t)
      have h2 := (h1.congr_of_eventuallyEq hev.symm).deriv
      simp at h2
      rw [show R (-t) = R t by simp only [hR, hslope], h2, neg_div, neg_neg]
    · simp
  have hleven : ∀ t, l (-t) = l t := fun t => by
    have key : ∀ s, HasDerivAt (fun s => l (-s) - l s) 0 s := fun s => by
      refine (((hld (-s)).scomp s (hasDerivAt_neg s)).sub (hld s)).congr_deriv ?_
      simp [hqodd]
    have := is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt) (fun s => (key s).deriv)
      t 0
    simpa [sub_eq_zero] using this
  have hl0 : ∀ t, b ≤ |t| → l t = 0 := fun t ht => by
    suffices ∀ u, b ≤ u → l u = 0 by
      rcases abs_choice t with e | e <;> have := this _ ht <;> rw [e] at this
      · exact this
      · rwa [hleven] at this
    intro u hu
    rw [hl]
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun s hs => ?_)
    rw [uIoc_of_le hu] at hs
    exact hq0 s (hs.1.trans_le (le_abs_self s))
  -- the family
  set mid : Knot → ℝ → ℂ := fun K t => (plane K t + plane K (-t)) / 2
  set Z : ℝ → ℝ → ℂ := fun u t =>
    (1 - (u : ℂ)) * mid A t + (u : ℂ) * mid B t + exp ((u : ℂ) * l t) * (chord A t / 2) with hZ
  set g : ℝ → ℝ → E := fun u t => !₂[A.curve t 0, (Z u t).re, (Z u t).im] with hg
  have hmid : ∀ K, ContDiff ℝ ∞ (mid K) := fun K =>
    ((contDiff_plane K).add ((contDiff_plane K).comp contDiff_neg)).div_const 2
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) := ofRealCLM.contDiff.comp contDiff_fst
  have hZs : ContDiff ℝ ∞ (uncurry Z) :=
    (((contDiff_const.sub hu).mul ((hmid A).comp contDiff_snd)).add
      (hu.mul ((hmid B).comp contDiff_snd))).add
      ((hu.mul (hls.comp contDiff_snd)).cexp.mul
        (((contDiff_chord A).comp contDiff_snd).div_const 2))
  have hgs : ContDiff ℝ ∞ (uncurry g) := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [hg, uncurry]
    · exact hX.comp contDiff_snd
    · exact reCLM.contDiff.comp hZs
    · exact imCLM.contDiff.comp hZs
  have hsplit : ∀ (K : Knot) t, mid K t + chord K t / 2 = plane K t := fun K t => by
    simp only [mid, chord]; ring
  have hcurve : ∀ (K : Knot) t, !₂[K.curve t 0, (plane K t).re, (plane K t).im] = K.curve t :=
    fun K t => by ext j; fin_cases j <;> simp [plane]
  have hgb : ∀ u t, b ≤ |t| → |t| ≤ 1 / 2 → g u t = A.curve t := fun u t ht ht' => by
    have hm : mid B t = mid A t := by
      simp only [mid, plane, hout t ht ht', hout (-t) (by rwa [abs_neg]) (by rwa [abs_neg])]
    have hZA : Z u t = plane A t := by
      rw [← hsplit A t, hZ]
      simp only [hl0 t ht, mul_zero, exp_zero, one_mul, hm]
      ring
    simp only [hg, hZA, hcurve]
  have heq : ∀ u t, b ≤ |t| → |t| ≤ c → g u t = A.curve (0 + t) := fun u t ht ht' => by
    rw [zero_add, hgb u t ht (ht'.trans hc)]
  have h0 : A.curve = replaceFun A 0 c (g 0) := funext fun t => by
    rw [replaceFun]
    split_ifs with h
    · conv_lhs => rw [← A.curve_add_offset 0 t, zero_add]
      have : Z 0 (offset 0 t) = plane A (offset 0 t) := by
        rw [← hsplit A (offset 0 t), hZ]; simp
      simp only [hg, this, hcurve]
    · rfl
  have h1 : B.curve = replaceFun A 0 c (g 1) := funext fun t => by
    rw [replaceFun]
    conv_lhs => rw [← B.curve_add_offset 0 t, zero_add]
    split_ifs with h
    · set o := offset 0 t
      have hd : exp (l o) * chord A o = chord B o := by
        rw [hexp o h, ← mul_chordSlope A o, ← mul_chordSlope B o]
        simp only [hR]
        field_simp [hne A (Or.inl rfl) o h]
      have : Z 1 o = plane B o := by
        rw [← hsplit B o, ← hd, hZ]
        push_cast
        ring_nf
      simp only [hg, this]
      rw [← hsame o h, hcurve]
    · rw [hout _ (hbc.le.trans (not_lt.1 h)) (abs_offset_le 0 t), ← A.curve_add_offset 0 t,
        zero_add]
  refine type_eq_iff.1 (type_eq_of_replace_family hgs hbc hc heq (fun u _ s hs h => ?_)
    (fun u _ s s' hs hs' he => ?_) (fun u _ s t hs he => ?_) h0 h1)
  · have hgd := (hgs.comp ((contDiff_const (c := u)).prodMk contDiff_id)).differentiable (by simp) s
    have hj : ∀ j : Fin 3, deriv (fun s => g u s j) s = deriv (g u) s j := fun j =>
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hgd.hasDerivAt).deriv
    have hx : deriv (fun s => A.curve s 0) s = 0 := by
      rw [show (fun s => A.curve s 0) = fun s => g u s 0 from funext fun _ => by simp [hg], hj, h]
      simp
    have hs0 : s = 0 := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hn | hn
      · have := hdec (-s) (by linarith) (by linarith [(abs_lt.1 hs).1])
        have he : (fun s => A.curve s 0) =ᶠ[𝓝 s] fun s => A.curve (-s) 0 := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with y hy
          exact (heven y hy).symm
        rw [he.deriv_eq, deriv_comp_neg (f := fun s => A.curve s 0)] at hx
        linarith
      · linarith [hdec s hn (lt_of_le_of_lt (le_abs_self s) hs)]
    subst hs0
    have hdmid : ∀ K, HasDerivAt (mid K) 0 0 := fun K => by
      refine ((((contDiff_plane K).differentiable (by simp) 0).hasDerivAt.add
        (hasDerivAt_plane_comp_neg K)).div_const 2).congr_deriv ?_
      simp
    have hZd : HasDerivAt (Z u) (exp ((u : ℂ) * l 0) * deriv (plane A) 0) 0 := by
      have he : HasDerivAt (fun t => exp ((u : ℂ) * l t)) _ 0 := ((hld 0).const_mul (u : ℂ)).cexp
      refine ((((hdmid A).const_mul (1 - (u : ℂ))).add ((hdmid B).const_mul (u : ℂ))).add
        (he.mul ((hasDerivAt_chord_zero A).div_const 2))).congr_deriv ?_
      simp [chord]
    have h1' : deriv (fun s => g u s 1) 0 = (exp ((u : ℂ) * l 0) * deriv (plane A) 0).re := by
      rw [show (fun s => g u s 1) = reCLM ∘ Z u from funext fun _ => by simp [hg]]
      exact (reCLM.hasFDerivAt.comp_hasDerivAt 0 hZd).deriv
    have h2' : deriv (fun s => g u s 2) 0 = (exp ((u : ℂ) * l 0) * deriv (plane A) 0).im := by
      rw [show (fun s => g u s 2) = imCLM ∘ Z u from funext fun _ => by simp [hg]]
      exact (imCLM.hasFDerivAt.comp_hasDerivAt 0 hZd).deriv
    have hzero : exp ((u : ℂ) * l 0) * deriv (plane A) 0 = 0 :=
      Complex.ext (by rw [← h1', hj, h]; simp) (by rw [← h2', hj, h]; simp)
    refine hne A (Or.inl rfl) 0 hs ?_
    rw [mul_eq_zero, or_iff_right (exp_ne_zero _)] at hzero
    have h1c : HasDerivAt (chord A) (chordSlope A 0) 0 := by
      simpa [chordSlope] using ((contDiff_chord A).differentiable (by simp) 0).hasDerivAt
    rw [h1c.unique (hasDerivAt_chord_zero A), hzero, mul_zero]
  · have hX' : A.curve |s| 0 = A.curve |s'| 0 := by
      rw [habs s hs, habs s' hs']
      simpa [hg] using congrArg (fun v : E => v 0) he
    rcases abs_eq_abs.1 (hanti.injOn ⟨abs_nonneg s, hs⟩ ⟨abs_nonneg s', hs'⟩ hX') with e | e
    · exact e
    subst e
    by_contra hne'
    have hs0 : s' ≠ 0 := fun e => hne' (by simp [e])
    have hz : Z u (-s') = Z u s' :=
      Complex.ext (by simpa [hg] using congrArg (fun v : E => v 1) he)
        (by simpa [hg] using congrArg (fun v : E => v 2) he)
    have : exp ((u : ℂ) * l s') * chord A s' = 0 := by
      simp only [hZ, mid, chord, neg_neg, hleven] at hz ⊢
      linear_combination -hz
    rw [mul_eq_zero, or_iff_right (exp_ne_zero _), ← mul_chordSlope, mul_eq_zero] at this
    exact this.elim (fun e => hs0 (ofReal_eq_zero.1 e)) (hne A (Or.inl rfl) s' hs')
  · set o := offset 0 t
    have hKo : A.curve o = A.curve t := by simpa using A.curve_add_offset 0 t
    rcases le_or_gt b |s| with hsb | hsb
    · rw [hgb u s hsb (hs.le.trans hc)] at he
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := t - s)).1
        (by rw [AddCircle.coe_sub, A.coe_eq_of_curve_eq he.symm, sub_self])
      simp only [zsmul_eq_mul, mul_one] at hn
      rw [show o = t - 0 - n from offset_eq n (by
        rw [sub_zero, hn, sub_sub_cancel]; exact hs.trans_le hc), sub_zero, hn, sub_sub_cancel]
      exact hs
    · by_contra h
      have hlt : A.curve b 0 < A.curve |s| 0 :=
        hanti ⟨abs_nonneg s, hs⟩ ⟨hb.le, hbc⟩ hsb
      rw [habs s hs, show A.curve s 0 = A.curve o 0 by
        rw [hKo]; simpa [hg] using congrArg (fun v : E => v 0) he] at hlt
      linarith [hrest o (not_lt.1 h) (abs_offset_le 0 t)]

end Canon.Knot
