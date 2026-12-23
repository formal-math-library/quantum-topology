import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpMorse
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Window
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.RoundCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# From the round circle to the hump

Over the horizontal positions of the round circle the height `sin θ + w cos² θ` gives Morse curves
when `w` is a monotone function of `sin θ` between `0` and `1` that is `1` from `sin θ = 3/10` on.
With `w = 1` they are the hump; with `w = 0` up to `1/10` they differ from the round circle only
in a window on its upper half.
-/

noncomputable section

open Set Filter Function Topology Real
open scoped ContDiff

namespace Canon.Kontsevich

/-- The curves of the round circle. -/
def roundCurves : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ => roundKnot.curve

/-- The curves of the round circle, in coordinates. -/
lemma roundCurves_apply (c : Fin 1) (s : ℝ) :
    roundCurves c s = !₂[cos (2 * π * s), 0, sin (2 * π * s)] := by
  simp [roundCurves, Knot.curve, roundKnot, Knot.ofCurve]

/-- The slope of the round circle. -/
lemma deriv_height_roundCurves (s : ℝ) :
    deriv (height ∘ roundCurves 0) s = cos (2 * π * s) * (2 * π) :=
  heightSpeed_round s

/-- The round circle is Morse. -/
theorem isMorseCurves_round : IsMorseCurves roundCurves where
  smooth _ := roundKnot.contDiff_curve
  periodic _ := roundKnot.periodic_curve
  deriv_ne_zero _ := roundKnot.deriv_curve_ne_zero
  eq_imp i j s t h := ⟨Subsingleton.elim i j, (roundKnot.1.eq_imp _ _ s t h).2⟩
  morse _ := isMorse_round _

/-- The horizontal velocity of the round circle. -/
lemma deriv_horizontal_roundCurves (s : ℝ) :
    deriv (horizontal ∘ roundCurves 0) s = ((-sin (2 * π * s) * (2 * π) : ℝ) : ℂ) := by
  have he : horizontal ∘ roundCurves 0 = fun u => ((cos (2 * π * u) : ℝ) : ℂ) := funext fun u => by
    apply Complex.ext <;> simp [roundCurves_apply, horizontal, -Complex.ofReal_cos]
  rw [he]
  exact ((((hasDerivAt_id s).const_mul (2 * π)).congr_deriv (mul_one _)).cos.ofReal_comp).deriv

/-- Parameters with the same cosine differ by a period or add up to one. -/
lemma exists_int_of_cos_eq {s t : ℝ} (h : cos (2 * π * t) = cos (2 * π * s)) :
    (∃ k : ℤ, t = s + k) ∨ ∃ k : ℤ, t = -s + k := by
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h
  · refine .inl ⟨-k, mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) ?_⟩
    push_cast; linear_combination -hk
  · refine .inr ⟨k, mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) ?_⟩
    linear_combination hk

/-- The sine of a parameter in the first half period is positive. -/
lemma sin_two_pi_mul_pos {s : ℝ} (h₀ : 0 < s) (h₁ : s < 1 / 2) : 0 < sin (2 * π * s) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])

/-- An arc in the upper half of the round circle is a window, with the upper half-space as its
column. -/
theorem isWindow_round {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1 / 2) :
    IsWindow roundCurves 0 a b (Ioi 0) := by
  have hpos : ∀ s ∈ Icc a b, 0 < sin (2 * π * s) := fun s hs =>
    sin_two_pi_mul_pos (by linarith [hs.1]) (by linarith [hs.2])
  refine ⟨hab, by linarith, convex_Ioi 0, fun s hs => ?_, fun s hs => ?_,
    fun j t s hs he hJ => ⟨Subsingleton.elim _ _, ?_⟩⟩
  · simpa [roundCurves_apply, height] using hpos s hs
  · rw [deriv_horizontal_roundCurves]
    exact Complex.ofReal_ne_zero.2 (mul_ne_zero (neg_ne_zero.2 (hpos s hs).ne') (by positivity))
  · have hc : cos (2 * π * t) = cos (2 * π * s) := by
      simpa [roundCurves_apply, horizontal] using congrArg Complex.re he
    rcases exists_int_of_cos_eq hc with hk | ⟨k, rfl⟩
    · exact hk
    · exfalso
      simp only [roundCurves_apply, height, mem_Ioi] at hJ
      rw [show 2 * π * (-s + k) = -(2 * π * s) + k * (2 * π) by ring] at hJ
      simp [sin_add_int_mul_two_pi] at hJ
      linarith [hpos s hs]

/-- The weight of the hump: it rises from `1 - u` below `1/10` to `1` above `3/10`. -/
def humpWeight (u y : ℝ) : ℝ := 1 - u + u * smoothTransition (5 * y - 1 / 2)

/-- The heights between the hump and a change of the round circle in a window. -/
def humpHeight (u s : ℝ) : ℝ :=
  sin (2 * π * s) + humpWeight u (sin (2 * π * s)) * (1 - sin (2 * π * s) ^ 2)

/-- The heights are smooth in both variables. -/
lemma contDiff_humpHeight : ContDiff ℝ ∞ (uncurry humpHeight) := by
  have hS : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin (2 * π * p.2) := by fun_prop
  exact hS.add (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul hS).sub contDiff_const)))).mul
      (contDiff_const.sub (hS.pow 2)))

variable {u : ℝ}

/-- Each height is smooth. -/
lemma contDiff_humpHeight_apply (u : ℝ) : ContDiff ℝ ∞ (humpHeight u) := by
  have h := contDiff_humpHeight.comp (contDiff_prodMk_right (n := ∞) (𝕜 := ℝ) (F := ℝ) u)
  exact h

/-- The weight is monotone with values in `[0, 1]`. -/
lemma humpWeight_mem (hu : u ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    humpWeight u y ∈ Icc (0 : ℝ) 1 ∧ ∀ z, y ≤ z → humpWeight u y ≤ humpWeight u z := by
  have h₀ := smoothTransition.nonneg (5 * y - 1 / 2)
  have h₁ := smoothTransition.le_one (5 * y - 1 / 2)
  refine ⟨⟨?_, ?_⟩, fun z hz => ?_⟩ <;> simp only [humpWeight]
  · nlinarith [hu.1, hu.2, mul_nonneg hu.1 h₀]
  · nlinarith [hu.1, mul_le_mul_of_nonneg_left h₁ hu.1]
  · have := smoothTransition.monotone (show 5 * y - 1 / 2 ≤ 5 * z - 1 / 2 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hu.1]

/-- Above `3/10` the height is that of the hump. -/
lemma humpHeight_eq_hump {s : ℝ} (hs : 3 / 10 ≤ sin (2 * π * s)) (u : ℝ) :
    humpHeight u s = height (humpCurve s) := by
  rw [humpHeight, humpWeight, smoothTransition.one_of_one_le (by linarith)]
  simp [humpCurve, height, cos_sq']

/-- For parameter `0` the height is that of the hump. -/
lemma humpHeight_zero : humpHeight 0 = height ∘ humpCurve := funext fun s => by
  simp [humpHeight, humpWeight, humpCurve, height, cos_sq']

/-- For parameter `1` the height is that of the round circle below `1/10`. -/
lemma humpHeight_one {s : ℝ} (hs : sin (2 * π * s) ≤ 1 / 10) :
    humpHeight 1 s = sin (2 * π * s) := by
  rw [humpHeight, humpWeight, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The height as a function of the sine has the slope `g`, positive up to `3/10`. -/
lemma exists_humpSlope (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ (∀ y ∈ Icc (-1 : ℝ) (3 / 10), 0 < g y) ∧
      ∀ s, HasDerivAt (humpHeight u) (g (sin (2 * π * s)) * (cos (2 * π * s) * (2 * π))) s := by
  set F : ℝ → ℝ := fun y => y + humpWeight u y * (1 - y ^ 2) with hF
  have hw : ContDiff ℝ ∞ (humpWeight u) := contDiff_const.add (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hFs : ContDiff ℝ ∞ F := contDiff_id.add (hw.mul (contDiff_const.sub (contDiff_id.pow 2)))
  refine ⟨deriv F, (contDiff_infty_iff_deriv.1 hFs).2.differentiable (by simp), fun y hy => ?_,
    fun s => ?_⟩
  · have hd : HasDerivAt F (1 + (deriv (humpWeight u) y * (1 - y ^ 2) +
        humpWeight u y * -(2 * y))) y := by
      refine (hasDerivAt_id y).fun_add
        ((hw.differentiable (by simp) y).hasDerivAt.fun_mul ?_)
      simpa using (hasDerivAt_pow 2 y).const_sub 1
    rw [hd.deriv]
    have hm : 0 ≤ deriv (humpWeight u) y :=
      Monotone.deriv_nonneg fun x z hxz => (humpWeight_mem hu x).2 z hxz
    have h := (humpWeight_mem hu y).1
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    nlinarith [mul_nonneg hm (sub_nonneg.2 hy2), mul_le_mul_of_nonneg_left hy.2 h.1, h.2]
  · exact (hFs.differentiable (by simp) _).hasDerivAt.comp s
      (((hasDerivAt_id s).const_mul (2 * π)).congr_deriv (mul_one _)).sin

/-- The critical points of the heights are those of the hump, and they are non-degenerate. -/
lemma deriv_humpHeight (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (deriv (humpHeight u) s = 0 ↔ deriv (height ∘ humpCurve) s = 0) ∧
      (deriv (humpHeight u) s = 0 → deriv (deriv (humpHeight u)) s ≠ 0) := by
  obtain ⟨g, hg, hpos, hd⟩ := exists_humpSlope hu
  by_cases hy : 3 / 10 < sin (2 * π * s)
  · have he : humpHeight u =ᶠ[𝓝 s] height ∘ humpCurve := by
      filter_upwards [(show Continuous fun s => sin (2 * π * s) by fun_prop).continuousAt.eventually
        (lt_mem_nhds hy)] with x hx using humpHeight_eq_hump hx.le u
    rw [he.deriv_eq, he.deriv.deriv_eq]
    exact ⟨Iff.rfl, fun h => isMorse_hump (0 : Fin 1) s h⟩
  have hg0 : g (sin (2 * π * s)) ≠ 0 := (hpos _ ⟨neg_one_le_sin _, not_lt.1 hy⟩).ne'
  have hpi : 2 * π ≠ 0 := by positivity
  have hone : (1 : ℝ) - 2 * sin (2 * π * s) ≠ 0 := by intro e; linarith [not_lt.1 hy]
  refine ⟨?_, fun h0 => ?_⟩
  · rw [(hd s).deriv, deriv_height_hump]
    simp [hg0, hpi, hone]
  · have hc : cos (2 * π * s) = 0 := by
      rw [(hd s).deriv] at h0
      simpa [hg0, hpi] using h0
    have ha : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) s :=
      ((hasDerivAt_id s).const_mul (2 * π)).congr_deriv (mul_one _)
    have h2 := (((hg _).hasDerivAt.comp s ha.sin).fun_mul (ha.cos.mul_const (2 * π))).deriv
    simp only [comp_apply] at h2
    rw [show deriv (humpHeight u) = fun x => g (sin (2 * π * x)) * (cos (2 * π * x) * (2 * π)) from
      funext fun x => (hd x).deriv, h2]
    have hsin : sin (2 * π * s) ≠ 0 := fun e => by
      have := sin_sq_add_cos_sq (2 * π * s)
      rw [e, hc] at this
      norm_num at this
    simp [hc, hg0, hpi, hsin]

/-- The curve over the round circle with the height `humpHeight u`. -/
lemma hasDerivAt_humpHeight_curve (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    ContDiff ℝ ∞ (withHeight (roundCurves 0) (humpHeight u)) ∧
      deriv (withHeight (roundCurves 0) (humpHeight u)) s ≠ 0 := by
  set v := withHeight (roundCurves 0) (humpHeight u)
  have h0 : (fun x => v x 0) = fun x => cos (2 * π * x) := funext fun x => by
    simp [v, withHeight, roundCurves_apply]
  have h1 : (fun x => v x 1) = fun _ => (0 : ℝ) := funext fun x => by
    simp [v, withHeight, roundCurves_apply]
  have h2 : (fun x => v x 2) = humpHeight u := funext fun x => by simp [v, withHeight]
  have hv : ContDiff ℝ ∞ v := by
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l
    · exact h0 ▸ (show ContDiff ℝ ∞ fun x : ℝ => cos (2 * π * x) by fun_prop)
    · exact h1 ▸ contDiff_const
    · show ContDiff ℝ ∞ fun x => v x 2
      rw [h2]
      exact contDiff_humpHeight_apply u
  refine ⟨hv, fun hz => ?_⟩
  have hvd := (hv.differentiable (by simp) s).hasDerivAt
  rw [hz] at hvd
  have hj : ∀ j : Fin 3, HasDerivAt (fun x => v x j) 0 s := fun j => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hvd
    rwa [map_zero] at this
  have e0 := hj 0
  rw [h0] at e0
  have hs : sin (2 * π * s) = 0 := by
    simpa [pi_ne_zero] using
      (e0.unique (((hasDerivAt_id s).const_mul (2 * π)).congr_deriv (mul_one _)).cos).symm
  obtain ⟨g, -, hpos, hd⟩ := exists_humpSlope hu
  have e2 := hj 2
  rw [h2] at e2
  have hc : cos (2 * π * s) = 0 := by
    have := (e2.unique (hd s)).symm
    rw [hs] at this
    simpa [pi_ne_zero, (hpos 0 ⟨by norm_num, by norm_num⟩).ne'] using this
  have := sin_sq_add_cos_sq (2 * π * s)
  rw [hs, hc] at this
  norm_num at this

/-- Two parameters with one image on such a curve differ by periods. -/
lemma exists_int_of_humpHeight_eq (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (hc : cos (2 * π * t) = cos (2 * π * s)) (hh : humpHeight u t = humpHeight u s) :
    ∃ k : ℤ, t = s + k := by
  rcases exists_int_of_cos_eq hc with hk | ⟨k, rfl⟩
  · exact hk
  have hS : sin (2 * π * (-s + k)) = -sin (2 * π * s) := by
    rw [show 2 * π * (-s + k) = -(2 * π * s) + k * (2 * π) by ring, sin_add_int_mul_two_pi,
      sin_neg]
  simp only [humpHeight, hS, neg_sq] at hh
  have hq := sub_nonneg.2 (sin_sq_le_one (2 * π * s))
  have h0 : sin (2 * π * s) = 0 := by
    rcases lt_trichotomy (sin (2 * π * s)) 0 with h | h | h
    · nlinarith [mul_le_mul_of_nonneg_right ((humpWeight_mem hu _).2 _
        (show sin (2 * π * s) ≤ -sin (2 * π * s) by linarith)) hq]
    · exact h
    · nlinarith [mul_le_mul_of_nonneg_right ((humpWeight_mem hu _).2 _
        (show -sin (2 * π * s) ≤ sin (2 * π * s) by linarith)) hq]
  obtain ⟨l, hl⟩ := sin_eq_zero_iff.1 h0
  refine ⟨k - l, mul_left_cancel₀ pi_ne_zero ?_⟩
  push_cast
  linear_combination hl

/-- The heights over the round circle give Morse curves. -/
theorem isMorseCurves_humpHeight (hu : u ∈ Icc (0 : ℝ) 1) :
    IsMorseCurves (replaceHeight roundCurves 0 (humpHeight u)) := by
  have hγ : ∀ c, replaceHeight roundCurves 0 (humpHeight u) c =
      withHeight (roundCurves 0) (humpHeight u) := fun c => by
    obtain rfl := Subsingleton.elim c 0
    exact replaceHeight_self ..
  refine ⟨⟨fun c => ?_, fun c => ?_, fun c s => ?_, fun c c' s t he => ⟨Subsingleton.elim _ _, ?_⟩⟩,
    fun c s h0 => ?_⟩
  · rw [hγ]; exact (hasDerivAt_humpHeight_curve hu 0).1
  · rw [hγ]
    intro s
    simp [withHeight, roundCurves_apply, humpHeight, mul_add, cos_add_two_pi, sin_add_two_pi]
  · rw [hγ]; exact (hasDerivAt_humpHeight_curve hu s).2
  · rw [hγ, hγ] at he
    refine exists_int_of_humpHeight_eq hu ?_ ?_
    · simpa [withHeight, roundCurves_apply] using
        (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) he).symm
    · simpa [withHeight] using (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) he).symm
  · rw [hγ, height_withHeight] at h0 ⊢
    exact (deriv_humpHeight hu s).2 h0

/-- A height in a window on the upper half of the round circle gives curves joined to the hump. -/
theorem exists_humpHeight : ∃ G, IsWindowHeight roundCurves 0 (1 / 100) (49 / 100) (Ioi 0) G ∧
    IsMorseCurves (replaceHeight roundCurves 0 G) ∧
    {s ∈ Icc (1 / 100 : ℝ) (49 / 100) | deriv G s = 0}.ncard = 3 ∧
    MorseDeformation (replaceHeight roundCurves 0 G) (fun _ => hump.curve) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hpi := pi_pos
  have hpi4 := pi_le_four
  refine ⟨humpHeight 1, ⟨contDiff_humpHeight_apply 1,
    fun s => by simp [humpHeight, mul_add, sin_add_two_pi], fun s hs => ?_, fun s hs => ?_⟩,
    isMorseCurves_humpHeight h1, ?_, ?_⟩
  · have hle : sin (2 * π * s) ≤ 1 / 10 := by
      rcases le_or_gt s (1 / 2) with h | h
      · rw [← sin_pi_sub]
        exact (Real.sin_le (by nlinarith)).trans (by nlinarith [hs.1])
      rcases le_or_gt s 1 with h' | h'
      · have := sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * π * s - 2 * π)
          (by nlinarith) (by nlinarith)
        rw [sin_sub_two_pi] at this
        linarith
      · rw [← sin_sub_two_pi]
        exact (Real.sin_le (by nlinarith)).trans (by nlinarith [hs.2])
    simp [humpHeight_one hle, roundCurves_apply, height]
  · have hpos := sin_two_pi_mul_pos (s := s) (by linarith [hs.1]) (by linarith [hs.2])
    have := mul_nonneg (humpWeight_mem h1 (sin (2 * π * s))).1.1
      (sub_nonneg.2 (sin_sq_le_one (2 * π * s)))
    show 0 < humpHeight 1 s
    simp only [humpHeight]; linarith
  · have he : {s ∈ Icc (1 / 100 : ℝ) (49 / 100) | deriv (humpHeight 1) s = 0} =
        {(1 / 12 : ℝ), 1 / 4, 5 / 12} := by
      ext s
      simp only [mem_ofPred_eq, (deriv_humpHeight h1 s).1, mem_insert_iff, mem_singleton_iff]
      have hcrit := Set.ext_iff.1 criticalPoints_hump s
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
        show hump.curve = humpCurve from rfl] at hcrit
      constructor
      · rintro ⟨hs, h0⟩
        rcases hcrit.1 ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, h0⟩ with e | e | e | e
        exacts [.inl e, .inr (.inl e), .inr (.inr e), absurd hs.2 (by rw [e]; norm_num)]
      · intro h
        refine ⟨by rcases h with rfl | rfl | rfl <;> norm_num, (hcrit.2 ?_).2⟩
        rcases h with e | e | e
        exacts [.inl e, .inr (.inl e), .inr (.inr (.inl e))]
    rw [he]
    norm_num [Set.ncard_eq_toFinset_card']
  · have hd := deformation_of_heights (γ := roundCurves) (i := 0) isMorseCurves_round
      (g := humpHeight) contDiff_humpHeight fun u hu => isMorseCurves_humpHeight hu
    have e : replaceHeight roundCurves 0 (humpHeight 0) = fun _ => hump.curve := funext fun c => by
      obtain rfl := Subsingleton.elim c 0
      rw [replaceHeight_self, humpHeight_zero, show hump.curve = humpCurve from rfl]
      funext s; ext l; fin_cases l <;> simp [withHeight, roundCurves_apply, humpCurve, height]
    rw [e] at hd
    exact hd.symm

end Canon.Kontsevich
