import Canon.Other.Proofs.Lemmas.Analysis.CornerProfile
import Canon.Other.Proofs.Lemmas.Knot.GenusCut.SingleMax
import Canon.Other.Proofs.Lemmas.Knot.PlaneSum.RoundLegs
import Canon.Other.Proofs.Lemmas.Knot.Tie.Replace

/-!
# Closing the sides of a sum along a monotone arc

A plane sum in normal form meets the plane `x = 0` at `(0, ±1, 0)` along round legs. An arc in
the plane between these points, on which a height is monotone, closes each side with rounded
corners to a knot of the type of that summand. Away from the corners the height has the critical
points it has on the sum, and of the four corners exactly one is a maximum.

## Main definitions

* `Canon.BridgeSphere.closingMap`: the strip along the arc that ends on the round legs.

## Main statements

* `Canon.BridgeSphere.exists_closing`: one side.
* `Canon.BridgeSphere.exists_closings`: both sides together have at most one more maximum.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Function Filter

namespace Canon.BridgeSphere

open CornerProfile Knot

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The strip along the arc `γ` of the plane `x = 0`: at `(x, θ)` the point with first coordinate
`x` over `γ θ`, drawn towards the axis as `√(1 - x ^ 2)` for `|x| ≤ 3/4`. -/
def closingMap (γ : ℝ → E) (p : ℝ × ℝ) : E :=
  p.1 • EuclideanSpace.single 0 1 + √(1 - plateau (3 / 4) (7 / 8) p.1 * p.1 ^ 2) • γ p.2

lemma closingMap_den_pos (x : ℝ) : 0 < 1 - plateau (3 / 4) (7 / 8) x * x ^ 2 := by
  rcases le_or_gt (7 / 8) |x| with h | h
  · rw [plateau_eq_zero (by norm_num) (by norm_num) h]; norm_num
  · have h1 : x ^ 2 ≤ 49 / 64 := by
      nlinarith [sq_abs x, abs_nonneg x]
    have h2 : plateau (3 / 4) (7 / 8) x * x ^ 2 ≤ 1 * x ^ 2 :=
      mul_le_mul_of_nonneg_right (smoothTransition.le_one _) (sq_nonneg x)
    linarith

variable {γ : ℝ → E}

lemma contDiff_closingMap (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (closingMap γ) :=
  (contDiff_fst.smul contDiff_const).add <|
    ((contDiff_const.sub (((contDiff_plateau _ _).comp contDiff_fst).mul
      (contDiff_fst.pow 2))).sqrt fun p => (closingMap_den_pos p.1).ne').smul (hγ.comp contDiff_snd)

lemma closingMap_zero_apply (hγ0 : ∀ θ, γ θ 0 = 0) (p : ℝ × ℝ) : closingMap γ p 0 = p.1 := by
  simp [closingMap, hγ0]

lemma closingMap_zero (θ : ℝ) : closingMap γ (0, θ) = γ θ := by
  simp [closingMap]

/-- The strip ends on the round legs. -/
lemma closingMap_circle (hγp : γ (-1) = !₂[0, -1, 0]) (hγq : γ 1 = !₂[0, 1, 0]) {t : ℝ}
    (ht : |t| ≤ 1 / 2) (hc : |cos (2 * π * t)| ≤ 3 / 4) :
    closingMap γ (cos (2 * π * t), if 0 ≤ t then 1 else -1) = unknot.curve t := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have hs : √(1 - plateau (3 / 4) (7 / 8) (cos (2 * π * t)) * cos (2 * π * t) ^ 2) =
      |sin (2 * π * t)| := by
    rw [plateau_eq_one (by norm_num) (by norm_num) hc, one_mul, ← sin_sq, sqrt_sq_eq_abs]
  rw [unknot_curve]
  split_ifs with h0
  · rw [closingMap, hγq, hs, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi
      (by positivity) (by nlinarith [pi_pos]))]
    ext j; fin_cases j <;> simp
  · rw [closingMap, hγp, hs, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith [pi_pos, not_le.1 h0]) (by nlinarith [pi_pos]))]
    ext j; fin_cases j <;> simp

/-- Outside the cap and up to the eighth beyond it the round circle is low. -/
lemma cos_leg {t : ℝ} (h : 1 / 4 ≤ |t|) (h' : |t| ≤ 3 / 8) :
    |cos (2 * π * t)| ≤ 3 / 4 ∧ cos (2 * π * t) ≤ 0 := by
  have hn := CornerProfile.cos_nonpos_of_le_abs h (h'.trans (by norm_num))
  refine ⟨?_, hn⟩
  rw [abs_of_nonpos hn, show cos (2 * π * t) = cos (2 * π * |t|) by
    rcases abs_choice t with e | e <;> rw [e]; rw [mul_neg, cos_neg]]
  have h1 : cos (3 * π / 4) ≤ cos (2 * π * |t|) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by nlinarith [pi_pos])
  rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four] at h1
  have : √2 ≤ 3 / 2 := (sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith

/-- The knot with its first coordinate squeezed on the side `x > 0` has the same type. -/
lemma exists_squeezed_curve (A : Knot) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    ∃ A₁ : Knot, A.1.IsIsotopic A₁.1 ∧ ∀ t, A₁.curve t =
      A.curve t + (squeeze σ (A.curve t 0) - A.curve t 0) • EuclideanSpace.single 0 1 := by
  set H : ℝ → ℝ → E := fun u t =>
    A.curve t + (u * (squeeze σ (A.curve t 0) - A.curve t 0)) • EuclideanSpace.single 0 1
  have hH : ContDiff ℝ ∞ (uncurry H) := by
    have hx := (A.contDiff_curve_apply 0).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact (A.contDiff_curve.comp contDiff_snd).add
      ((contDiff_fst.mul (((contDiff_squeeze σ).comp hx).sub hx)).smul contDiff_const)
  have hfam : ∀ u ∈ uIcc (0 : ℝ) 1, ∃ K : Knot, K.curve = H u := fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    have hpos : ∀ x, 0 < 1 + u * (slope σ x - 1) := fun x => by
      rcases hu.2.eq_or_lt with rfl | h
      · linarith [hσ.trans_le (CornerProfile.le_slope hσ' x)]
      · nlinarith [hσ.trans_le (CornerProfile.le_slope hσ' x), hu.1]
    have hd : ∀ x, HasDerivAt (fun x => x + u * (squeeze σ x - x)) (1 + u * (slope σ x - 1)) x :=
      fun x => (hasDerivAt_id x).add (((hasDerivAt_squeeze σ x).sub (hasDerivAt_id x)).const_mul u)
    have hmono : StrictMono fun x => x + u * (squeeze σ x - x) :=
      strictMono_of_deriv_pos fun x => by rw [(hd x).deriv]; exact hpos x
    have hc : ∀ t j, H u t j = if j = 0 then
        A.curve t 0 + u * (squeeze σ (A.curve t 0) - A.curve t 0) else A.curve t j := fun t j => by
      fin_cases j <;> simp [H]
    have hsm : ContDiff ℝ ∞ (H u) := hH.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨ofCurve (H u) hsm (fun t => by simp [H, A.periodic_curve t]) (fun t h0 => ?_)
      (fun a b e => A.coe_eq_of_curve_eq ?_), rfl⟩
    · have hj : ∀ j, HasDerivAt (fun s => H u s j) (deriv (H u) t j) t := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
          (hsm.differentiable (by simp) t).hasDerivAt
      refine A.deriv_curve_ne_zero t ?_
      ext j
      have e := hj j
      rw [h0] at e
      fin_cases j
      · have h2 := ((hd (A.curve t 0)).comp t (A.hasDerivAt_curve_apply t 0)).unique
          (e.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [hc]))
        simpa [(hpos _).ne'] using h2
      · exact (A.hasDerivAt_curve_apply t 1).unique
          (e.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [hc]))
      · exact (A.hasDerivAt_curve_apply t 2).unique
          (e.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [hc]))
    · ext j
      have hj : H u a j = H u b j := by rw [e]
      rw [hc, hc] at hj
      fin_cases j
      · exact hmono.injective (by simpa using hj)
      · simpa using hj
      · simpa using hj
  obtain ⟨A₁, hA₁⟩ := hfam 1 (by simp)
  exact ⟨A₁, Knot.type_eq_iff.1 (Knot.type_eq_of_family hH hfam
    (funext fun t => by simp [H]) hA₁), fun t => by rw [hA₁]; simp [H]⟩

/-- One side closed along the arc: only its corners may carry new maxima. -/
theorem exists_closing {A L : Knot} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (hA : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 4 + δ → A.curve t = unknot.curve t)
    (hA' : ∀ t : ℝ, 1 / 4 < ‖(t : UnitAddCircle)‖ → A.curve t 0 < 0)
    (hL : ∀ t : ℝ, 1 / 4 ≤ ‖(t : UnitAddCircle)‖ → L.curve t = A.curve t) {U : Set E}
    (hU : IsOpen U) (hLU : ∀ t, L.curve t ∈ U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hγ : ContDiff ℝ ∞ γ) (hγ0 : ∀ θ, γ θ 0 = 0) (hγp : γ (-1) = !₂[0, -1, 0])
    (hγq : γ 1 = !₂[0, 1, 0]) (hγU : ∀ θ ∈ Icc (-1 : ℝ) 1, γ θ ∈ U) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hmono : ∀ θ ∈ Icc (-1 : ℝ) 1, 0 < e * deriv (f ∘ γ) θ)
    (hM : HasSimpleCriticalPoints fun t => f (L.curve t))
    (hq : deriv (fun t => f (L.curve t)) (1 / 4) ≠ 0)
    (hp : deriv (fun t => f (L.curve t)) (-(1 / 4)) ≠ 0) :
    ∃ A' : Knot, A.1.IsIsotopic A'.1 ∧ (∀ t, A'.curve t ∈ U) ∧
      HasSimpleCriticalPoints (fun t => f (A'.curve t)) ∧
      (peaks fun t => f (A'.curve t)).ncard ≤
        {p ∈ peaks (fun t => f (L.curve t)) | 1 / 4 < ‖p‖}.ncard +
        if e = 1 ∧ deriv (fun t => f (L.curve t)) (1 / 4) < 0 ∨
          e = -1 ∧ 0 < deriv (fun t => f (L.curve t)) (-(1 / 4)) then 1 else 0 := by
  set F := fun t => f (L.curve t)
  set V := closingMap γ ⁻¹' U
  have hV : IsOpen V := hU.preimage (contDiff_closingMap hγ).continuous
  set Ψ := f ∘ closingMap γ
  have hΨ : ContDiffOn ℝ ∞ Ψ V := hf.comp (contDiff_closingMap hγ).contDiffOn fun _ h => h
  have hseg : ∀ θ ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), θ) ∈ V := fun θ hθ => by
    simpa [V, closingMap_zero] using hγU θ hθ
  have hΨd : ∀ θ ∈ Icc (-1 : ℝ) 1, HasFDerivAt Ψ (fderiv ℝ Ψ (0, θ)) (0, θ) := fun θ hθ =>
    ((hΨ.contDiffAt (hV.mem_nhds (hseg θ hθ))).differentiableAt (by simp)).hasFDerivAt
  have hD₂ : ∀ θ ∈ Icc (-1 : ℝ) 1, 0 < e * fderiv ℝ Ψ (0, θ) (0, 1) := fun θ hθ => by
    have h := (hΨd θ hθ).comp_hasDerivAt θ ((hasDerivAt_const θ (0 : ℝ)).prodMk (hasDerivAt_id θ))
    have e1 : deriv (f ∘ γ) θ = fderiv ℝ Ψ (0, θ) (0, 1) :=
      (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
        simp [Ψ, closingMap_zero])).deriv
    rw [← e1]; exact hmono θ hθ
  -- the normal derivatives at the ends, read on the legs
  have hleg : ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ a b t, a < b → t ∈ Icc a b → cos (2 * π * t) = 0 →
      (∀ s ∈ Icc a b, closingMap γ (cos (2 * π * s), θ) = L.curve s) →
      deriv F t = -(2 * π) * sin (2 * π * t) * fderiv ℝ Ψ (0, θ) (1, 0) := by
    intro θ hθ a b t hab ht hc heq
    have hat : (0, θ) = (cos (2 * π * t), θ) := by rw [hc]
    have h1 := (hat ▸ hΨd θ hθ).comp_hasDerivAt t
      ((hasDerivAt_cap t).prodMk (hasDerivAt_const t θ))
    rw [← hat, apply_pair, zero_mul, add_zero] at h1
    have h2 : DifferentiableAt ℝ F t :=
      ((hf.contDiffAt (hU.mem_nhds (hLU t))).comp t L.contDiff_curve.contDiffAt).differentiableAt
        (by simp)
    exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ h2.hasDerivAt.hasDerivWithinAt
      (h1.hasDerivWithinAt.congr (fun s hs => by simp [F, Ψ, heq s hs])
        (by simp [F, Ψ, heq t ht]))
  have hcirc : ∀ t, 1 / 4 ≤ |t| → |t| ≤ 1 / 4 + δ →
      closingMap γ (cos (2 * π * t), if 0 ≤ t then 1 else -1) = A.curve t := fun t h h' => by
    rw [closingMap_circle hγp hγq (by linarith) (cos_leg h (by linarith)).1,
      hA t (by rwa [Tie.norm_coe_of_abs_le (by linarith)])]
  have hcirc' : ∀ t, 1 / 4 ≤ |t| → |t| ≤ 1 / 4 + δ →
      closingMap γ (cos (2 * π * t), if 0 ≤ t then 1 else -1) = L.curve t := fun t h h' => by
    rw [hcirc t h h', hL t (by rwa [Tie.norm_coe_of_abs_le (by linarith)])]
  have hq' : deriv F (1 / 4) = -(2 * π) * fderiv ℝ Ψ (0, 1) (1, 0) := by
    have h4 : 2 * π * (1 / 4) = π / 2 := by ring
    rw [hleg 1 (by norm_num) (1 / 4) (1 / 4 + δ) (1 / 4) (by linarith) ⟨le_rfl, by linarith⟩
      (by rw [h4, cos_pi_div_two]) fun s hs => ?_, h4, sin_pi_div_two, mul_one]
    have hs0 : 0 ≤ s := by linarith [hs.1]
    simpa [hs0] using hcirc' s (by rw [abs_of_nonneg hs0]; exact hs.1)
      (by rw [abs_of_nonneg hs0]; exact hs.2)
  have hp' : deriv F (-(1 / 4)) = 2 * π * fderiv ℝ Ψ (0, -1) (1, 0) := by
    have h4 : 2 * π * -(1 / 4) = -(π / 2) := by ring
    rw [hleg (-1) (by norm_num) (-(1 / 4) - δ) (-(1 / 4)) (-(1 / 4)) (by linarith)
      ⟨by linarith, le_rfl⟩ (by rw [h4, cos_neg, cos_pi_div_two]) fun s hs => ?_, h4, sin_neg,
      sin_pi_div_two]
    · ring
    have hs0 : s < 0 := by linarith [hs.2]
    simpa [not_le.2 hs0] using hcirc' s (by rw [abs_of_neg hs0]; linarith [hs.2])
      (by rw [abs_of_neg hs0]; linarith [hs.1])
  obtain ⟨σ, hσ, hσ', hVp, hsimple, hsub, hside⟩ := CornerProfile.exists_small hV hΨ hseg he hD₂
    (right_ne_zero_of_mul (hp' ▸ hp)) (right_ne_zero_of_mul (hq' ▸ hq))
  -- the closed side
  set g : ℝ → E := fun s => closingMap γ (path σ s)
  have hg : ContDiff ℝ ∞ g := (contDiff_closingMap hγ).comp
    (((contDiff_squeeze σ).comp (contDiff_cos.comp (contDiff_const.mul contDiff_id))).prodMk
      (contDiff_turning σ))
  have hg0 : ∀ s, g s 0 = squeeze σ (cos (2 * π * s)) := fun s => closingMap_zero_apply hγ0 _
  have hgA : ∀ s, 1 / 4 ≤ |s| → |s| ≤ 1 / 4 + δ → g s = A.curve s := fun s h h' => by
    rw [← hcirc s h h']
    simp only [g, path]
    rw [squeeze_of_nonpos hσ.le (cos_leg h (by linarith)).2,
      turning_eq hσ hσ' h (by linarith)]
  have hcap : ∀ s, |s| < 1 / 4 → 0 < squeeze σ (cos (2 * π * s)) := fun s h =>
    (CornerProfile.squeeze_zero σ).ge.trans_lt (strictMono_squeeze hσ (by linarith) (cos_pos_of_abs_lt h))
  have hdec : ∀ t, 0 < t → t < 1 / 2 → deriv (fun s => squeeze σ (cos (2 * π * s))) t < 0 :=
    fun t h h' => by
      have hd' : HasDerivAt (fun s => squeeze σ (cos (2 * π * s))) _ t :=
        (hasDerivAt_squeeze σ _).comp t (hasDerivAt_cap t)
      rw [hd'.deriv]
      have := sin_pos_of_pos_of_lt_pi (x := 2 * π * t) (by positivity) (by nlinarith [pi_pos])
      nlinarith [hσ.trans_le (CornerProfile.le_slope (σ := σ) (by linarith) (cos (2 * π * t))),
        mul_pos two_pi_pos this]
  have hw : 1 / 4 + δ ≤ 1 / 2 := by linarith
  have hd : ∀ s, |s| < 1 / 4 + δ → deriv g s ≠ 0 := fun s hs h0 => by
    rcases lt_or_ge (1 / 4) |s| with h | h
    · refine A.deriv_curve_ne_zero s (Eq.trans ?_ h0)
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h,
        (isOpen_lt continuous_abs continuous_const).mem_nhds hs] with y h1 h2
      exact (hgA y h1.le h2.le).symm
    · have hg1 := (hg.differentiable (by simp) s).hasDerivAt
      rw [h0] at hg1
      have hx : HasDerivAt (fun u => g u 0) 0 s := by
        simpa [Function.comp_def] using
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hg1
      have hxd : deriv (fun u => squeeze σ (cos (2 * π * u))) s = 0 := by
        rw [← hx.deriv]; simp [hg0]
      rcases lt_trichotomy s 0 with hs0 | rfl | hs0
      · have := hdec (-s) (by linarith) (by linarith [(abs_lt.1 hs).1])
        have hd' : ∀ t, HasDerivAt (fun u => squeeze σ (cos (2 * π * u)))
            (slope σ (cos (2 * π * t)) * (-(2 * π) * sin (2 * π * t))) t := fun t =>
          (hasDerivAt_squeeze σ _).comp t (hasDerivAt_cap t)
        rw [(hd' _).deriv] at this hxd
        simp only [mul_neg, cos_neg, sin_neg] at this
        linarith
      · set x₀ := squeeze σ (cos (2 * π * 0))
        set θ₀ := turning σ 0
        have hc := ((contDiff_closingMap hγ).differentiable (by simp) (x₀, θ₀)).hasFDerivAt
        have h1 := hc.comp_hasDerivAt θ₀ ((hasDerivAt_const θ₀ x₀).prodMk (hasDerivAt_id θ₀))
        have h2 : HasDerivAt (fun θ => closingMap γ (x₀, θ))
            (√(1 - plateau (3 / 4) (7 / 8) x₀ * x₀ ^ 2) • deriv γ θ₀) θ₀ :=
          ((hγ.differentiable (by simp) θ₀).hasDerivAt.fun_const_smul
            √(1 - plateau (3 / 4) (7 / 8) x₀ * x₀ ^ 2)).const_add
              (x₀ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        have hg3 : HasDerivAt g (fderiv ℝ (closingMap γ) (x₀, θ₀) (velocity σ 0)) 0 :=
          HasFDerivAt.comp_hasDerivAt (l := closingMap γ) (0 : ℝ) hc (hasDerivAt_path σ 0)
        have h3 := hg3.deriv.symm.trans h0
        rw [show velocity σ 0 = (rate σ * speed σ 0) • ((0 : ℝ), (1 : ℝ)) by simp [velocity],
          map_smul, h1.unique h2, smul_smul, smul_eq_zero] at h3
        have hθ₀ := turning_mem hσ hσ' (t := 0) (by norm_num)
        refine h3.elim (mul_ne_zero (mul_ne_zero (by linarith [(rate_mem hσ hσ').1])
          (smoothTransition.pos_of_pos (div_pos (cos_pos_of_abs_lt (by norm_num)) hσ)).ne')
          (sqrt_ne_zero'.2 (closingMap_den_pos _))) fun hz => ?_
        have h4 := hmono _ hθ₀
        rw [((((hf.contDiffAt (hU.mem_nhds (hγU _ hθ₀))).differentiableAt
          (by simp)).hasFDerivAt).comp_hasDerivAt _
            (hγ.differentiable (by simp) _).hasDerivAt).deriv, hz] at h4
        simp at h4
      · exact (hdec s hs0 (by linarith [(abs_lt.1 hs).2])).ne hxd
  have hinjγ : InjOn γ (Icc (-1) 1) := fun x hx y hy hxy => by
    have hcont : ContinuousOn (fun θ => e * f (γ θ)) (Icc (-1) 1) :=
      continuousOn_const.mul (hf.continuousOn.comp hγ.continuous.continuousOn hγU)
    refine (strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun θ hθ => ?_).injOn hx hy
      (by simp only [hxy])
    rw [interior_Icc] at hθ
    rw [deriv_const_mul_field']
    exact hmono θ (Ioo_subset_Icc_self hθ)
  have hx_nonneg : ∀ s, |s| ≤ 1 / 4 → 0 ≤ g s 0 := fun s h => by
    rcases h.eq_or_lt with e | e
    · rw [hg0, show cos (2 * π * s) = cos (2 * π * |s|) by
        rcases abs_choice s with e | e <;> rw [e]; rw [mul_neg, cos_neg], e,
        show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two, CornerProfile.squeeze_zero]
    · rw [hg0]; exact (hcap s e).le
  have hneg : ∀ s, 1 / 4 < |s| → |s| < 1 / 4 + δ → g s 0 < 0 := fun s h h' => by
    rw [hgA s h.le h'.le]
    exact hA' s (by rwa [Tie.norm_coe_of_abs_le (by linarith)])
  have hinj : ∀ s s', |s| < 1 / 4 + δ → |s'| < 1 / 4 + δ → g s = g s' → s = s' := by
    intro s s' hs hs' hss
    have hx0 : g s 0 = g s' 0 := by rw [hss]
    rcases lt_or_ge (1 / 4) |s| with h | h <;> rcases lt_or_ge (1 / 4) |s'| with h' | h'
    · rw [hgA s h.le hs.le, hgA s' h'.le hs'.le] at hss
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := s - s')).1
        (by rw [AddCircle.coe_sub, A.coe_eq_of_curve_eq hss, sub_self])
      simp only [zsmul_eq_mul, mul_one] at hk
      have h4 : k = 0 := Int.abs_lt_one_iff.1 (by
        have : |(k : ℝ)| < 1 := by
          rw [hk]; exact abs_lt.2 ⟨by linarith [abs_lt.1 hs, abs_lt.1 hs'],
            by linarith [abs_lt.1 hs, abs_lt.1 hs']⟩
        exact_mod_cast this)
      rw [h4] at hk; simp at hk; linarith
    · linarith [hneg s h hs, hx_nonneg s' h']
    · linarith [hneg s' h' hs', hx_nonneg s h]
    · rw [hg0, hg0] at hx0
      simp only [g, closingMap, path, hx0, add_right_inj] at hss
      refine (strictMonoOn_turning hσ hσ').injOn (abs_le.1 h) (abs_le.1 h')
        (hinjγ (turning_mem hσ hσ' h) (turning_mem hσ hσ' h') ?_)
      exact smul_right_injective E (sqrt_ne_zero'.2 (closingMap_den_pos _)) hss
  have hoff : ∀ t : ℝ, |offset 0 t| = ‖(t : UnitAddCircle)‖ := fun t => by
    rw [UnitAddCircle.norm_eq, offset, sub_zero]
  have havoid : ∀ s t, |s| < 1 / 4 + δ → g s = A.curve t → |offset 0 t| < 1 / 4 + δ := by
    intro s t hs he'
    rw [hoff]
    rcases lt_or_ge (1 / 4) |s| with h | h
    · rw [hgA s h.le hs.le] at he'
      rw [← A.coe_eq_of_curve_eq he', Tie.norm_coe_of_abs_le (by linarith)]
      exact hs
    · by_contra hge
      have := hA' t (by linarith [not_lt.1 hge])
      rw [← he'] at this
      linarith [hx_nonneg s h]
  obtain ⟨A', hA'c⟩ := exists_replace (K := A) (t₀ := 0) hg (w' := 1 / 4)
    (by linarith : 1 / 4 < 1 / 4 + δ) hw (fun s h h' => by rw [zero_add]; exact hgA s h h')
    hd hinj havoid
  have hout : ∀ t : ℝ, 1 / 4 ≤ ‖(t : UnitAddCircle)‖ → A'.curve t = A.curve t := fun t ht => by
    rw [hA'c]
    exact replaceFun_of_notMem (fun s h h' => by rw [zero_add]; exact hgA s h h')
      (by rwa [hoff])
  have hin : ∀ (k : ℤ) (t : ℝ), |t - k| < 1 / 4 + δ → A'.curve t = g (t - k) := fun k t ht => by
    have := replaceFun_of_mem (K := A) (t₀ := 0) hw (g := g) k (t := t) (by rwa [sub_zero])
    rw [hA'c, this, sub_zero]
  have hA'L : ∀ t : ℝ, 1 / 4 ≤ ‖(t : UnitAddCircle)‖ → A'.curve t = L.curve t := fun t ht =>
    (hout t ht).trans (hL t ht).symm
  -- the type
  obtain ⟨A₁, hA₁, hA₁c⟩ := exists_squeezed_curve A hσ (by linarith)
  have hA₁x : ∀ t, |t| < 1 / 4 + δ → A₁.curve t 0 = squeeze σ (cos (2 * π * t)) := fun t ht => by
    rw [hA₁c, hA t (by rw [Tie.norm_coe_of_abs_le (by linarith)]; linarith)]
    simp [unknot_curve]
  have hA₁out : ∀ t, 1 / 4 ≤ |t| → |t| ≤ 1 / 2 → A₁.curve t = A.curve t ∧ A.curve t 0 ≤ 0 :=
    fun t h h' => by
      have h0 : A.curve t 0 ≤ 0 := by
        rcases h.eq_or_lt with e | e
        · rw [hA t (by rw [Tie.norm_coe_of_abs_le h']; linarith), unknot_curve]
          simpa using cos_nonpos_of_le_abs h h'
        · exact (hA' t (by rwa [Tie.norm_coe_of_abs_le h'])).le
      exact ⟨by rw [hA₁c, squeeze_of_nonpos hσ.le h0]; simp, h0⟩
  have hiso : A₁.1.IsIsotopic A'.1 := by
    refine isIsotopic_of_single_max (b := 1 / 4) (c := 1 / 4 + δ) (by norm_num) (by linarith) hw
      (fun t h h' => by rw [(hA₁out t h h').1, hout t (by rwa [Tie.norm_coe_of_abs_le h'])])
      (fun t ht => by
        rw [hA₁x t ht, ← hg0, hin 0 t (by simpa using ht)]; simp)
      (fun t ht => by rw [hA₁x t ht, hA₁x (-t) (by rwa [abs_neg])]; simp) (fun t h0 ht => ?_)
      fun t h h' => ?_
    · refine lt_of_eq_of_lt ?_ (hdec t h0 (by linarith))
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [Metric.ball_mem_nhds t (show 0 < 1 / 4 + δ - |t| by
        rw [abs_of_pos h0]; linarith)] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      exact hA₁x y (by linarith [abs_add_le (y - t) t, show |y - t + t| = |y| by ring_nf])
    · rw [hA₁x (1 / 4) (by rw [abs_of_pos (by norm_num)]; linarith),
        show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two, CornerProfile.squeeze_zero,
        (hA₁out t (by linarith) h').1]
      exact (hA₁out t (by linarith) h').2
  have hU' : ∀ t, A'.curve t ∈ U := fun t => by
    rcases lt_or_ge ‖(t : UnitAddCircle)‖ (1 / 4) with h | h
    · rw [UnitAddCircle.norm_eq] at h
      rw [hin (round t) t (by linarith)]
      exact hVp _ h.le
    · rw [hA'L t h]; exact hLU t
  -- the critical points
  set G := fun t => f (A'.curve t)
  have hnear : ∀ t : ℝ, 1 / 4 < ‖(t : UnitAddCircle)‖ → G =ᶠ[𝓝 t] F := fun t ht => by
    filter_upwards [(continuous_norm.comp (AddCircle.continuous_mk' 1)).continuousAt.eventually
      (eventually_gt_nhds ht)] with y hy
    simp [G, F, hA'L y hy.le]
  have hmid : ∀ (k : ℤ) (t : ℝ), |t - k| < 1 / 4 + δ →
      G =ᶠ[𝓝 t] fun y => (Ψ ∘ path σ) (y - k) := fun k t ht => by
    filter_upwards [(isOpen_lt (f := fun y : ℝ => |y - k|) (by fun_prop)
      continuous_const).mem_nhds ht] with y hy
    simp [G, hin k y hy, g, Ψ]
  refine ⟨A', hA₁.trans hiso, hU', fun t h0 => ?_, ?_⟩
  · rcases lt_or_ge (1 / 4) ‖(t : UnitAddCircle)‖ with h | h
    · rw [(hnear t h).deriv.deriv_eq]
      rw [(hnear t h).deriv_eq] at h0
      exact hM t h0
    · rw [UnitAddCircle.norm_eq] at h
      have hk := hmid (round t) t (by linarith)
      rw [hk.deriv.deriv_eq, funext fun y => deriv_comp_sub_const (f := Ψ ∘ path σ) (a := (round t : ℝ)) (x := y),
        deriv_comp_sub_const]
      rw [hk.deriv_eq, deriv_comp_sub_const] at h0
      exact hsimple _ h h0
  · set S := {t | |t| ≤ 1 / 4 ∧ IsLocalMax (Ψ ∘ path σ) t}
    have hFp : Periodic F 1 := L.periodic_curve.comp f
    have hfin : {p ∈ peaks F | 1 / 4 < ‖p‖}.Finite :=
      (hM.finite_peaks (contDiff_iff_contDiffAt.2 fun t =>
        (hf.contDiffAt (hU.mem_nhds (hLU t))).comp t L.contDiff_curve.contDiffAt) hFp).subset
        fun p hp => hp.1
    have hSf : ((fun t : ℝ => (t : UnitAddCircle)) '' S).Finite := hsub.finite.image _
    have hcov : peaks G ⊆ {p ∈ peaks F | 1 / 4 < ‖p‖} ∪ (fun t : ℝ => (t : UnitAddCircle)) '' S := by
      rintro _ ⟨t, ht, rfl⟩
      rcases lt_or_ge (1 / 4) ‖(t : UnitAddCircle)‖ with h | h
      · exact .inl ⟨⟨t, (hnear t h).isLocalMax_iff.1 ht, rfl⟩, h⟩
      · rw [UnitAddCircle.norm_eq] at h
        have h1 := ((hmid (round t) t (by linarith)).isLocalMax_iff).1 ht
        refine .inr ⟨t - round t, ⟨h, ?_⟩, ?_⟩
        · have := IsLocalMax.comp_continuous (g := fun y : ℝ => y + round t)
            (b := t - round t) (by simpa using h1) (continuous_add_const _).continuousAt
          simpa [Function.comp_def] using this
        · exact unitAddCircle_coe_eq_iff.2 ⟨round t, by ring⟩
    refine (ncard_le_ncard hcov (hfin.union hSf)).trans ((ncard_union_le _ _).trans ?_)
    refine add_le_add le_rfl ((ncard_image_le hsub.finite).trans ?_)
    have := hsub.finite.to_subtype
    split_ifs with hc
    · exact ncard_le_one_iff_subsingleton.2 hsub
    · refine ((ncard_eq_zero hsub.finite).2 (not_nonempty_iff_eq_empty.1 fun hne => hc ?_)).le
      refine (hside hne).imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩
      · rw [hq']; nlinarith [h.2, pi_pos]
      · rw [hp']; nlinarith [h.2, pi_pos]

/-- Both sides closed along the arc have together at most one maximum more than the sum. -/
theorem exists_closings {A B L : Knot} {δ : ℝ} (h : Tie.IsNormalForm A B L δ) {U : Set E}
    (hU : IsOpen U) (hLU : ∀ t, L.curve t ∈ U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hγ : ContDiff ℝ ∞ γ) (hγ0 : ∀ θ, γ θ 0 = 0) (hγp : γ (-1) = !₂[0, -1, 0])
    (hγq : γ 1 = !₂[0, 1, 0]) (hγU : ∀ θ ∈ Icc (-1 : ℝ) 1, γ θ ∈ U) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hmono : ∀ θ ∈ Icc (-1 : ℝ) 1, 0 < e * deriv (f ∘ γ) θ)
    (hM : HasSimpleCriticalPoints fun t => f (L.curve t))
    (hq : deriv (fun t => f (L.curve t)) (1 / 4) ≠ 0)
    (hp : deriv (fun t => f (L.curve t)) (-(1 / 4)) ≠ 0) :
    ∃ A' B' : Knot, A.1.IsIsotopic A'.1 ∧ B.1.IsIsotopic B'.1 ∧ (∀ t, A'.curve t ∈ U) ∧
      (∀ t, B'.curve t ∈ U) ∧ HasSimpleCriticalPoints (fun t => f (A'.curve t)) ∧
      HasSimpleCriticalPoints (fun t => f (B'.curve t)) ∧
      (peaks fun t => f (A'.curve t)).ncard + (peaks fun t => f (B'.curve t)).ncard ≤
        (peaks fun t => f (L.curve t)).ncard + 1 := by
  set F := fun t => f (L.curve t)
  set R : E → E := CapMoves.halfTurn.toFun 1
  have hR : ContDiff ℝ ∞ R := CapMoves.halfTurn.smooth_at 1
  have hR2 : ∀ p, R (R p) = p := halfTurn_halfTurn
  have hlegs : ∀ θ : ℝ, R !₂[0, θ, 0] = !₂[0, -θ, 0] := fun θ => by
    simp only [R, CapMoves.halfTurn_apply]; ext j; fin_cases j <;> simp
  have hδ := h.pos
  have hδ' := h.le_eighth
  -- the right side, turned to the left
  have hT : ∀ t, f (R ((turned L).curve t)) = F (t + 1 / 2) := fun t => by
    simp only [R, turned_curve, halfTurn_halfTurn]; rfl
  have hTd : ∀ t, deriv (fun u => f (R ((turned L).curve u))) t = deriv F (t + 1 / 2) := fun t => by
    rw [funext hT, deriv_comp_add_const]
  have hFp : Periodic F 1 := L.periodic_curve.comp f
  have hFs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun t =>
    (hf.contDiffAt (hU.mem_nhds (hLU t))).comp t L.contDiff_curve.contDiffAt
  have hp3 : deriv F (1 / 4 + 1 / 2) = deriv F (-(1 / 4)) := by
    have e := deriv_comp_add_const (f := F) (a := (1 : ℝ)) (x := -(1 / 4))
    rw [funext hFp] at e
    rw [e]; norm_num
  obtain ⟨A', hA, hAU, hAM, hAc⟩ := exists_closing hδ hδ' h.left_circle h.left_neg h.eq_left hU hLU
    hf hγ hγ0 hγp hγq hγU he hmono hM hq hp
  obtain ⟨B₁, hB, hBU, hBM, hBc⟩ := exists_closing (A := turned B) (L := turned L)
    (γ := fun θ => R (γ (-θ))) (U := R ⁻¹' U) (f := f ∘ R) (e := -e) hδ hδ'
    (fun t ht => by
      rw [turned_curve, h.right_circle _ (by rw [norm_coe_add_half]; linarith), unknot_add_half])
    (fun t ht => by
      rw [turned_curve_zero]
      linarith [h.right_pos (t + 1 / 2) (by rw [norm_coe_add_half]; linarith)])
    (fun t ht => by
      rw [turned_curve, turned_curve, h.eq_right _ (by rw [norm_coe_add_half]; linarith)])
    (hU.preimage hR.continuous)
    (fun t => by
      simp only [R, mem_preimage, turned_curve, halfTurn_halfTurn]; exact hLU _)
    (hf.comp hR.contDiffOn fun _ hx => hx) (hR.comp (hγ.comp contDiff_neg))
    (fun θ => by simp [R, CapMoves.halfTurn_apply, hγ0])
    (by simp only [neg_neg, hγq, hlegs])
    (by simp only [hγp, hlegs, neg_neg])
    (fun θ hθ => by
      rw [mem_preimage, hR2]; exact hγU _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
    (he.elim (fun h => .inr (by rw [h])) fun h => .inl (by rw [h, neg_neg]))
    (fun θ hθ => by
      rw [show (f ∘ R) ∘ (fun θ => R (γ (-θ))) = fun θ => (f ∘ γ) (-θ) from
        funext fun θ => by simp [hR2], deriv_comp_neg, neg_mul_neg]
      exact hmono _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
    (fun t ht => by
      simp only [comp_apply] at ht ⊢
      rw [hTd] at ht
      rw [funext hTd, deriv_comp_add_const]
      exact hM _ ht)
    (by simp only [comp_apply]; rw [hTd, hp3]; exact hp)
    (by
      simp only [comp_apply]
      rw [hTd, show -(1 / 4) + 1 / 2 = (1 / 4 : ℝ) by norm_num]; exact hq)
  set B' := B₁.move CapMoves.halfTurn
  have hB' : ∀ t, B'.curve t = R (B₁.curve t) := fun t => move_curve_apply ..
  refine ⟨A', B', hA, (isIsotopic_turned B).trans (hB.trans (B₁.isIsotopic_move _)), hAU,
    fun t => by rw [hB']; exact hBU t, hAM, by simpa [hB'] using hBM, ?_⟩
  -- one corner in all, and each other maximum of the sum lies on one side
  simp only [comp_apply, hTd, hp3, show -(1 / 4) + 1 / 2 = (1 / 4 : ℝ) by norm_num] at hBc
  set S₁ := {p ∈ peaks F | 1 / 4 < ‖p‖}
  set S₂ := {p ∈ peaks fun t => f (R ((turned L).curve t)) | 1 / 4 < ‖p‖}
  set S₃ := {p ∈ peaks F | ‖p‖ < 1 / 4}
  have hfin : (peaks F).Finite := hM.finite_peaks hFs hFp
  have hS₂ : S₂.ncard ≤ S₃.ncard := by
    refine ncard_le_ncard_of_injOn (fun p => p + ((1 / 2 : ℝ) : UnitAddCircle)) ?_
      (add_left_injective _).injOn (hfin.subset fun p hp => hp.1)
    rintro _ ⟨⟨t, ht, rfl⟩, hn⟩
    rw [show (fun t => f (R ((turned L).curve t))) = fun t => F (t + 1 / 2) from funext hT] at ht
    refine ⟨⟨t + 1 / 2, ?_, AddCircle.coe_add ..⟩, ?_⟩
    · have := IsLocalMax.comp_continuous (g := fun y : ℝ => y - 1 / 2) (b := t + 1 / 2)
        (by simpa using ht) (continuous_sub_right _).continuousAt
      simpa [Function.comp_def] using this
    · rw [← AddCircle.coe_add, norm_coe_add_half]; linarith
  have hdisj : S₁.ncard + S₃.ncard ≤ (peaks F).ncard := by
    rw [← ncard_union_eq (Set.disjoint_left.2 fun p h1 h3 => by
      linarith [h1.2, h3.2]) (hfin.subset fun p hp => hp.1) (hfin.subset fun p hp => hp.1)]
    exact ncard_le_ncard (union_subset (fun p hp => hp.1) fun p hp => hp.1) hfin
  show (peaks fun t => f (A'.curve t)).ncard + (peaks fun t => f (B'.curve t)).ncard ≤ _
  rw [show (fun t => f (B'.curve t)) = fun t => f (R (B₁.curve t)) from funext fun t => by rw [hB']]
  split_ifs at hAc hBc with h1 h2 h2
  · exfalso
    rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      linarith
  all_goals omega

end Canon.BridgeSphere
