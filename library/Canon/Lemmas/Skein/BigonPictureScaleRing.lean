/-
The circle in a free column of a picture chart, at every scale.
-/
import Canon.Lemmas.Skein.BigonPictureShear
import Canon.Lemmas.Skein.BigonStrip.AffineChart
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.FramedIsotopy
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The circle in a free column, at every scale

A framed tangle of the box which is, over the square of half side `5/2` of a picture chart,
exactly the circle of radius `3/√2` at depth `0`, and which is a framed tangle `B` off the
column over that square, where `B` does not meet the column, is fixed-end isotopic to one which
is the circle of radius `u` there, for every `u` in `(0, 1]`
(`Skein.Bigon.exists_ring_scale`).

The isotopy is made of two shears of the chart (`Skein.Bigon.exists_isMoveOf_chartShear`): the
scaling of `ξ` by `u √2 / 3` and then the scaling of `ζ` by the same factor, both cut off
outside the box `|ξ|, |ζ| ≤ 5/2`, `|θ| ≤ 2` of the chart.  On the disc of radius `3/√2` at
depth `0` they are the scalings, and there they do not vary with the depth, so that the vectors
`(0, l g'(0), 0)` on the circle are carried to the same vectors.  Nothing moves outside the
column.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.Bigon

/-! ### Rules of chart shears -/

/-- The differential of a function in a direction is the derivative along the line. -/
private theorem fderiv_apply_eq_of_hasDerivAt {F : ℝ × ℝ × ℝ → ℝ} {q v : ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F q) {D : ℝ} (h : HasDerivAt (fun t : ℝ => F (q + t • v)) D 0) :
    fderiv ℝ F q v = D :=
  HasDerivAt.unique (hF.hasFDerivAt.hasLineDerivAt v) h

/-- The rule of a map which is the identity outside the image of a box of a chart fixes the
points outside the column, with their vectors. -/
private theorem tangentRule_eq_self {w h : ℝ} {f g : ℝ → ℝ} {Z₀ κ Θ : ℝ}
    (hc : IsPictureChart w h f g Z₀ κ) {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΨ : ∀ p, p ∉ pictureChart f g Z₀ κ ''
      {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} → Ψ p = p)
    {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hx : x.1 ∉ pictureColumn f Z₀ κ (5 / 2)) :
    tangentRule Ψ x = x := by
  have hmem : x.1 ∉ pictureChart f g Z₀ κ ''
      {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} := by
    rintro ⟨q, hq, e⟩
    refine hx ⟨q.1, q.2.2, hq.1, hq.2.2, ?_, ?_⟩
    · rw [← e]
      rfl
    · rw [← e]
      rfl
  have hev : Ψ =ᶠ[𝓝 x.1] id := by
    filter_upwards [((isCompact_setOf_abs_le Θ).image
      hc.contDiff.continuous).isClosed.isOpen_compl.mem_nhds hmem] with p hp using hΨ p hp
  refine Prod.ext hev.self_of_nhds ?_
  show fderiv ℝ Ψ x.1 x.2 = x.2
  rw [hev.fderiv_eq, fderiv_id]
  rfl

/-- The rule of a shear of a chart along `ξ` or `ζ`, at a point where the shear does not vary
with the depth: the image of `l ∂/∂θ` is carried to the image of `l ∂/∂θ`. -/
private theorem tangentRule_chartShear {w h : ℝ} {f g : ℝ → ℝ} {Z₀ κ : ℝ}
    (hc : IsPictureChart w h f g Z₀ κ) {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : Differentiable ℝ Ψ)
    {V : ℝ × ℝ × ℝ → ℝ} (hV : Differentiable ℝ V) {e : ℝ × ℝ × ℝ} (he : e.2.1 = 0)
    (hΨV : ∀ q, Ψ (pictureChart f g Z₀ κ q) = pictureChart f g Z₀ κ (q + V q • e))
    {q : ℝ × ℝ × ℝ} (hq : fderiv ℝ V q (0, 1, 0) = 0) (l : ℝ) :
    tangentRule Ψ (pictureChart f g Z₀ κ q, ((0 : ℝ), l * deriv g q.2.1, (0 : ℝ))) =
      (pictureChart f g Z₀ κ (q + V q • e), ((0 : ℝ), l * deriv g q.2.1, (0 : ℝ))) := by
  refine Prod.ext (hΨV q) ?_
  show fderiv ℝ Ψ (pictureChart f g Z₀ κ q) ((0 : ℝ), l * deriv g q.2.1, (0 : ℝ)) =
    ((0 : ℝ), l * deriv g q.2.1, (0 : ℝ))
  have hcd : Differentiable ℝ (pictureChart f g Z₀ κ) := hc.contDiff.differentiable (by simp)
  have hS : HasFDerivAt (fun q' : ℝ × ℝ × ℝ => q' + V q' • e)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) + (fderiv ℝ V q).smulRight e) q :=
    (hasFDerivAt_id q).add ((hV q).hasFDerivAt.smul_const e)
  have h1 := (hΨ (pictureChart f g Z₀ κ q)).hasFDerivAt.comp q (hcd q).hasFDerivAt
  have h2 := (hcd (q + V q • e)).hasFDerivAt.comp q hS
  have h3 : Ψ ∘ pictureChart f g Z₀ κ =
      pictureChart f g Z₀ κ ∘ fun q' : ℝ × ℝ × ℝ => q' + V q' • e := funext hΨV
  rw [h3] at h1
  have h4 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L ((0 : ℝ), l, (0 : ℝ)))
    (h1.unique h2)
  have h5 : (fderiv ℝ V q) ((0 : ℝ), l, (0 : ℝ)) = 0 := by
    have : ((0 : ℝ), l, (0 : ℝ)) = l • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by simp
    rw [this, map_smul, hq, smul_zero]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, h5, zero_smul, add_zero, hc.fderiv_apply, mul_zero,
    Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, he] at h4
  rw [mul_comm l]
  exact h4

/-! ### The two scalings -/

/-- The scalings by `lam` of `ξ` and of `ζ`, cut off outside the box `|ξ|, |ζ| ≤ 5/2`,
`|θ| ≤ 2` of a chart, as shears: on the disc of radius `3/√2` at depth `0` they are the
scalings, and they do not vary with the depth there. -/
private theorem exists_ringShear {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ∃ V₁ V₂ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ V₁ ∧ ContDiff ℝ ∞ V₂ ∧
      (∀ q, V₁ q ≠ 0 → |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ 2 ∧ |q.2.2| ≤ 5 / 2) ∧
      (∀ q, V₂ q ≠ 0 → |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ 2 ∧ |q.2.2| ≤ 5 / 2) ∧
      (∀ q, -1 < fderiv ℝ V₁ q (1, 0, 0)) ∧ (∀ q, -1 < fderiv ℝ V₂ q (0, 0, 1)) ∧
      ∀ q : ℝ × ℝ × ℝ, q.1 ^ 2 ≤ 9 / 2 → q.2.2 ^ 2 ≤ 9 / 2 → q.2.1 = 0 →
        V₁ q = (lam - 1) * q.1 ∧ V₂ q = (lam - 1) * q.2.2 ∧
        fderiv ℝ V₁ q (0, 1, 0) = 0 ∧ fderiv ℝ V₂ q (0, 1, 0) = 0 := by
  -- the cut-offs
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ → ℝ, χ = fun t => Real.smoothTransition ((25 - 4 * t ^ 2) / 7) :=
    ⟨_, rfl⟩
  obtain ⟨χ₃, hχ₃def⟩ : ∃ χ₃ : ℝ → ℝ, χ₃ = fun t => Real.smoothTransition (2 - t ^ 2) := ⟨_, rfl⟩
  have hχ : ContDiff ℝ ∞ χ := by
    rw [hχdef]
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ₃ : ContDiff ℝ ∞ χ₃ := by
    rw [hχ₃def]
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => by
    rw [hχdef]
    exact Real.smoothTransition.nonneg _
  have hχ1 : ∀ t, χ t ≤ 1 := fun t => by
    rw [hχdef]
    exact Real.smoothTransition.le_one _
  have hχ₃0 : ∀ t, 0 ≤ χ₃ t := fun t => by
    rw [hχ₃def]
    exact Real.smoothTransition.nonneg _
  have hχ₃1 : ∀ t, χ₃ t ≤ 1 := fun t => by
    rw [hχ₃def]
    exact Real.smoothTransition.le_one _
  have hχin : ∀ t : ℝ, t ^ 2 ≤ 9 / 2 → χ t = 1 := fun t ht => by
    rw [hχdef]
    exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hχout : ∀ t : ℝ, χ t ≠ 0 → |t| ≤ 5 / 2 := fun t ht => by
    by_contra hcon
    refine ht ?_
    rw [hχdef]
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
    have := sq_abs t
    nlinarith [not_le.1 hcon]
  have hχ₃in : ∀ t : ℝ, t ^ 2 ≤ 1 → χ₃ t = 1 := fun t ht => by
    rw [hχ₃def]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hχ₃out : ∀ t : ℝ, χ₃ t ≠ 0 → |t| ≤ 2 := fun t ht => by
    by_contra hcon
    refine ht ?_
    rw [hχ₃def]
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := sq_abs t
    nlinarith [not_le.1 hcon]
  -- the cut-off decreases away from the origin
  have hχd : ∀ t, t * deriv χ t ≤ 0 := fun t => by
    have hin : HasDerivAt (fun t : ℝ => (25 - 4 * t ^ 2) / 7) (-(8 * t) / 7) t := by
      have := (((hasDerivAt_pow 2 t).const_mul 4).const_sub 25).div_const 7
      refine this.congr_deriv ?_
      norm_num
      ring
    have hd : HasDerivAt χ (deriv Real.smoothTransition ((25 - 4 * t ^ 2) / 7) * (-(8 * t) / 7))
        t := by
      rw [hχdef]
      exact ((Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp)) _).hasDerivAt.comp
        t hin
    rw [hd.deriv]
    have := Real.smoothTransition.monotone.deriv_nonneg (x := (25 - 4 * t ^ 2) / 7)
    nlinarith [mul_nonneg this (sq_nonneg t)]
  -- the shear as a function of the sheared coordinate, the other one and the depth
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ → ℝ → ℝ → ℝ, W = fun a b c => (lam - 1) * χ a * χ b * χ₃ c * a :=
    ⟨_, rfl⟩
  have hWline : ∀ a b c, ∃ D : ℝ, -1 < D ∧ HasDerivAt (fun t : ℝ => W (a + t) b c) D 0 := by
    intro a b c
    have hd1 : HasDerivAt (fun t : ℝ => χ (a + t)) (deriv χ a) 0 := by
      have h := HasDerivAt.comp_const_add a 0 ((hχ.differentiable (by simp)) (a + 0)).hasDerivAt
      rwa [add_zero] at h
    have hd2 : HasDerivAt (fun t : ℝ => a + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add a
    have hd3 := (hd1.mul hd2).const_mul ((lam - 1) * χ b * χ₃ c)
    rw [add_zero, mul_one] at hd3
    refine ⟨(lam - 1) * χ b * χ₃ c * (deriv χ a * a + χ a), ?_, ?_⟩
    · have hs0 : 0 ≤ χ b * χ₃ c := mul_nonneg (hχ0 b) (hχ₃0 c)
      have hs1 : χ b * χ₃ c ≤ 1 := mul_le_one₀ (hχ1 b) (hχ₃0 c) (hχ₃1 c)
      have hm : deriv χ a * a + χ a ≤ 1 := by
        linarith [hχd a, hχ1 a, mul_comm a (deriv χ a)]
      have hk : 0 ≤ (1 - lam) * (χ b * χ₃ c) := mul_nonneg (by linarith) hs0
      nlinarith [mul_le_mul_of_nonneg_left hm hk, mul_le_mul_of_nonneg_left hs1
        (by linarith : (0 : ℝ) ≤ 1 - lam)]
    · refine hd3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      rw [hWdef]
      simp only [Pi.mul_apply]
      ring
  have hWdepth : ∀ a b, HasDerivAt (fun t : ℝ => W a b (0 + t)) 0 0 := by
    intro a b
    have hev : (fun t : ℝ => W a b (0 + t)) =ᶠ[𝓝 0] fun _ => (lam - 1) * χ a * χ b * a := by
      have hopen : IsOpen {t : ℝ | t ^ 2 < 1} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds (by simp : ((0 : ℝ)) ∈ {t : ℝ | t ^ 2 < 1})] with t ht
      rw [hWdef]
      simp only [zero_add, hχ₃in t (le_of_lt ht), mul_one]
    exact (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2 := by
    rw [hWdef]
    fun_prop
  have hV₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => W q.1 q.2.2 q.2.1 :=
    hW.comp (contDiff_fst.prodMk ((contDiff_snd.comp contDiff_snd).prodMk
      (contDiff_fst.comp contDiff_snd)))
  have hV₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => W q.2.2 q.1 q.2.1 :=
    hW.comp ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.prodMk
      (contDiff_fst.comp contDiff_snd)))
  have hWsupp : ∀ a b c, W a b c ≠ 0 → |a| ≤ 5 / 2 ∧ |b| ≤ 5 / 2 ∧ |c| ≤ 2 := by
    intro a b c h
    rw [hWdef] at h
    simp only [ne_eq, mul_eq_zero, not_or] at h
    exact ⟨hχout a h.1.1.1.2, hχout b h.1.1.2, hχ₃out c h.1.2⟩
  have hWin : ∀ a b : ℝ, a ^ 2 ≤ 9 / 2 → b ^ 2 ≤ 9 / 2 → W a b 0 = (lam - 1) * a := by
    intro a b ha hb
    rw [hWdef]
    simp only [hχin a ha, hχin b hb, hχ₃in 0 (by norm_num), mul_one]
  refine ⟨fun q => W q.1 q.2.2 q.2.1, fun q => W q.2.2 q.1 q.2.1, hV₁, hV₂, fun q h => ?_,
    fun q h => ?_, fun q => ?_, fun q => ?_, fun q hq1 hq2 hq3 => ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨ha, hb, hc⟩ := hWsupp _ _ _ h
    exact ⟨ha, hc, hb⟩
  · obtain ⟨ha, hb, hc⟩ := hWsupp _ _ _ h
    exact ⟨hb, hc, ha⟩
  · obtain ⟨D, hD, hDd⟩ := hWline q.1 q.2.2 q.2.1
    rw [fderiv_apply_eq_of_hasDerivAt ((hV₁.differentiable (by simp)) q) (D := D)]
    · exact hD
    · convert hDd using 2 with t
      simp
  · obtain ⟨D, hD, hDd⟩ := hWline q.2.2 q.1 q.2.1
    rw [fderiv_apply_eq_of_hasDerivAt ((hV₂.differentiable (by simp)) q) (D := D)]
    · exact hD
    · convert hDd using 2 with t
      simp
  · show W q.1 q.2.2 q.2.1 = (lam - 1) * q.1
    rw [hq3]
    exact hWin _ _ hq1 hq2
  · show W q.2.2 q.1 q.2.1 = (lam - 1) * q.2.2
    rw [hq3]
    exact hWin _ _ hq2 hq1
  · refine fderiv_apply_eq_of_hasDerivAt ((hV₁.differentiable (by simp)) q) ?_
    convert hWdepth q.1 q.2.2 using 2 with t
    simp [hq3]
  · refine fderiv_apply_eq_of_hasDerivAt ((hV₂.differentiable (by simp)) q) ?_
    convert hWdepth q.2.2 q.1 using 2 with t
    simp [hq3]

/-! ### The ring -/

/-- A framed tangle which is exactly the circle of radius `3/√2` over the
square of a chart whose column is free of `B`, and is `B` off the column: it is fixed-end
isotopic to one with the circle of radius `u`.  (Two chart shears, the scalings by `u √2 / 3` of
`ξ` and of `ζ`, cut off outside `|ξ|, |ζ| ≤ 5/2`.) -/
theorem exists_ring_scale {f g : ℝ → ℝ} {Z₀ κ : ℝ} {a c a' c' : ℕ} {B : FramedTangleB a c}
    {B' : FramedTangleB a' c'} (hc : IsPictureChart B.width B.height f g Z₀ κ) {l : ℝ}
    (hl : 0 < l) (hfree : ∀ x ∈ B.framing, x.1 ∉ pictureColumn f Z₀ κ (5 / 2))
    (hring : IsExactPictureOn f g Z₀ κ l (ringCore (3 / Real.sqrt 2)) B')
    (hoff : EqOff B B' (pictureColumn f Z₀ κ (5 / 2))) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∃ B'' : FramedTangleB a' c', B'.FixedEndIsotopic B'' ∧
      IsPictureOn f g Z₀ κ (5 / 2) (ringCore u) B'' ∧
      EqOff B B'' (pictureColumn f Z₀ κ (2 * u)) := by
  have hgd : ∀ x, deriv g x < 0 := hc.2.2.2.1
  -- the factor of the scalings
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr : (3 / Real.sqrt 2) ^ 2 = 9 / 2 := by
    rw [div_pow, hs2]
    norm_num
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = u * Real.sqrt 2 / 3 := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlamdef]
    exact div_pos (mul_pos hu.1 hs0) (by norm_num)
  have hlam1 : lam ≤ 1 := by
    rw [hlamdef, div_le_one (by norm_num)]
    nlinarith [hu.1, hu.2]
  have hlam2 : lam ^ 2 * (9 / 2) = u ^ 2 := by
    rw [hlamdef, div_pow, mul_pow, hs2]
    ring
  -- the two shears and their moves
  obtain ⟨V₁, V₂, hV₁, hV₂, hs₁, hs₂, hm₁, hm₂, hval⟩ := exists_ringShear hlam0 hlam1
  obtain ⟨Ψ₁, hΨ₁, hΨV₁, hΨid₁, hmove₁⟩ :=
    exists_isMoveOf_chartShear hc hV₁ hs₁ hm₁
  obtain ⟨Ψ₂, hΨ₂, hΨV₂, hΨid₂, hmove₂⟩ :=
    exists_isMoveOf_chartShear hc hV₂ hs₂ hm₂
  obtain ⟨B₁, hiso₁, hfr₁⟩ := hmove₁ a' c' B' hoff.1.symm hoff.2.1.symm
  have hw₁ : B₁.width = B.width := hiso₁.toTangleB.width_eq.symm.trans hoff.1.symm
  have hh₁ : B₁.height = B.height := hiso₁.toTangleB.height_eq.symm.trans hoff.2.1.symm
  obtain ⟨B₂, hiso₂, hfr₂⟩ := hmove₂ a' c' B₁ hw₁ hh₁
  have hw₂ : B.width = B₂.width := hw₁.symm.trans hiso₂.toTangleB.width_eq
  have hh₂ : B.height = B₂.height := hh₁.symm.trans hiso₂.toTangleB.height_eq
  have hmem : ∀ y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), y ∈ B₂.framing ↔
      ∃ x ∈ B'.framing, tangentRule Ψ₂ (tangentRule Ψ₁ x) = y := fun y => by
    rw [hfr₂, hfr₁, image_image]
    rfl
  -- off the column nothing moves
  have hout : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∉ pictureColumn f Z₀ κ (5 / 2) →
      tangentRule Ψ₂ (tangentRule Ψ₁ x) = x := fun x hx => by
    rw [tangentRule_eq_self hc hΨid₁ hx, tangentRule_eq_self hc hΨid₂ hx]
  -- the circle is scaled
  have hin : ∀ x ∈ ringCore (3 / Real.sqrt 2),
      tangentRule Ψ₂ (tangentRule Ψ₁
        (pictureChart f g Z₀ κ x, ((0 : ℝ), l * deriv g x.2.1, (0 : ℝ)))) =
      (pictureChart f g Z₀ κ (lam * x.1, 0, lam * x.2.2),
        (-(l * deriv g 0)) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) := by
    rintro x ⟨hx, hx0⟩
    rw [hr] at hx
    have hx1 : x.1 ^ 2 ≤ 9 / 2 := by nlinarith [sq_nonneg x.2.2]
    have hx2 : x.2.2 ^ 2 ≤ 9 / 2 := by nlinarith [sq_nonneg x.1]
    obtain ⟨e1, -, d1, -⟩ := hval x hx1 hx2 hx0
    have hx' : x + V₁ x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (lam * x.1, 0, x.2.2) := by
      rw [e1]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
        ring
      · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
          mul_zero, add_zero, hx0]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    have hy1 : (lam * x.1) ^ 2 ≤ 9 / 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg x.1, mul_le_one₀ hlam1 hlam0.le hlam1, sq_nonneg lam,
        mul_le_mul_of_nonneg_right (by nlinarith : lam ^ 2 ≤ 1) (sq_nonneg x.1)]
    obtain ⟨-, e2, -, d2⟩ := hval (lam * x.1, 0, x.2.2) hy1 hx2 rfl
    have hy' : ((lam * x.1, (0 : ℝ), x.2.2) : ℝ × ℝ × ℝ) +
        V₂ (lam * x.1, 0, x.2.2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = (lam * x.1, 0, lam * x.2.2) := by
      rw [e2]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
          mul_zero, add_zero]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
        ring
    rw [tangentRule_chartShear hc (hΨ₁.differentiable (by simp))
      (hV₁.differentiable (by simp)) rfl hΨV₁ d1 l, hx', hx0]
    have h2 := tangentRule_chartShear hc (hΨ₂.differentiable (by simp))
      (hV₂.differentiable (by simp)) rfl hΨV₂ d2 l
    rw [hy'] at h2
    rw [h2]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
  have hpos : 0 < -(l * deriv g 0) := by nlinarith [hgd 0]
  -- the scaled circle lies over the square of half side `u`
  have hsmall : ∀ x ∈ ringCore (3 / Real.sqrt 2), |lam * x.1| ≤ u ∧ |lam * x.2.2| ≤ u := by
    rintro x ⟨hx, -⟩
    rw [hr] at hx
    have h1 : (lam * x.1) ^ 2 ≤ u ^ 2 := by
      rw [← hlam2, mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x.2.2]) (sq_nonneg lam)
    have h2 : (lam * x.2.2) ^ 2 ≤ u ^ 2 := by
      rw [← hlam2, mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x.1]) (sq_nonneg lam)
    exact ⟨abs_le_of_sq_le_sq h1 hu.1.le, abs_le_of_sq_le_sq h2 hu.1.le⟩
  refine ⟨B₂, hiso₁.trans hiso₂, ⟨fun q hq _ _ => ?_, fun y hy hycol => ?_⟩, hw₂, hh₂,
    fun y hy => ⟨fun hyB => ?_, fun hyB => ?_⟩⟩
  · -- every point of the circle of radius `u` is the image of a point of the first circle
    obtain ⟨hq1, hq0⟩ := hq
    have hx : ((q.1 / lam, (0 : ℝ), q.2.2 / lam) : ℝ × ℝ × ℝ) ∈ ringCore (3 / Real.sqrt 2) := by
      refine ⟨?_, rfl⟩
      rw [hr, div_pow, div_pow, ← add_div, hq1, ← hlam2]
      field_simp
    have hx1 : |q.1 / lam| ≤ 5 / 2 := by
      have h := hx.1
      rw [hr] at h
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (q.2.2 / lam)]
    have hx2 : |q.2.2 / lam| ≤ 5 / 2 := by
      have h := hx.1
      rw [hr] at h
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (q.1 / lam)]
    refine ⟨-(l * deriv g 0), hpos, (hmem _).2 ⟨_, (hring _ ⟨_, _, hx1, hx2, rfl, rfl⟩).2
      ⟨_, hx, hx1, hx2, rfl⟩, ?_⟩⟩
    rw [hin _ hx]
    refine Prod.ext ?_ rfl
    show pictureChart f g Z₀ κ (lam * (q.1 / lam), 0, lam * (q.2.2 / lam)) =
      pictureChart f g Z₀ κ q
    rw [mul_div_cancel₀ _ hlam0.ne', mul_div_cancel₀ _ hlam0.ne', ← hq0]
  · -- a framed point of the new tangle over the square is on the circle of radius `u`
    obtain ⟨x, hx, rfl⟩ := (hmem y).1 hy
    by_cases hxcol : x.1 ∈ pictureColumn f Z₀ κ (5 / 2)
    · obtain ⟨x₀, hx₀, -, -, rfl⟩ := (hring x hxcol).1 hx
      rw [hin x₀ hx₀]
      refine ⟨(lam * x₀.1, 0, lam * x₀.2.2), ⟨?_, rfl⟩, rfl, -(l * deriv g 0), hpos, rfl⟩
      have h := hx₀.1
      rw [hr] at h
      show (lam * x₀.1) ^ 2 + (lam * x₀.2.2) ^ 2 = u ^ 2
      rw [← hlam2, mul_pow, mul_pow, ← mul_add, h]
    · rw [hout x hxcol] at hycol
      exact absurd hycol hxcol
  · -- the points of `B` are not moved
    have hycol := hfree y hyB
    exact (hmem y).2 ⟨y, (hoff.2.2 y hycol).1 hyB, hout y hycol⟩
  · -- a framed point of the new tangle off the small column was not moved
    obtain ⟨x, hx, rfl⟩ := (hmem y).1 hyB
    by_cases hxcol : x.1 ∈ pictureColumn f Z₀ κ (5 / 2)
    · obtain ⟨x₀, hx₀, -, -, rfl⟩ := (hring x hxcol).1 hx
      rw [hin x₀ hx₀] at hy
      obtain ⟨h1, h2⟩ := hsmall x₀ hx₀
      exact absurd ⟨lam * x₀.1, lam * x₀.2.2, h1.trans (by linarith [hu.1]),
        h2.trans (by linarith [hu.1]), rfl, rfl⟩ hy
    · rw [hout x hxcol]
      exact (hoff.2.2 x hxcol).2 hx

end Skein.Bigon
