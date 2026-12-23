/-
The nudge: a translation of the column of a picture along the box.
-/
import Canon.Lemmas.Skein.BigonPictureMove
import Canon.Lemmas.Analysis.SteepInverse

/-!
# The nudge of a picture along the box

The column over the unit square of a picture chart of a box is translated by `τ` along the box,
by a rule which is the identity outside the column over the square of half side `2`, only
changes the third coordinate, monotonically on each line of the direction `z`, and moves every
framed tangle of the box: `Skein.Bigon.exists_move_nudge`.

The map is `(x, y, z) ↦ (x, y, z + α x (m z - z))` (`Skein.Bigon.nudge`), where `α` is a cut-off
across the box and `m` is an increasing diffeomorphism of the line which is the translation by
`τ` near the levels of the unit square and the identity away from the levels of the square of
half side `2` (`Skein.Bigon.exists_nudgeProfile`).
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Skein.Bigon

/-- **The profile of the nudge.**  For `0 ≤ τ ≤ κ / 2` there is a smooth function of the line
with positive derivative which is the translation by `τ` at the distance at most `9 κ / 8` from
`Z₀`, the identity at the distance at least `15 κ / 8`, and lies between the identity and the
translation everywhere. -/
theorem exists_nudgeProfile (Z₀ : ℝ) {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ) (hτ' : τ ≤ κ / 2) :
    ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧ (∀ z, 0 < deriv m z) ∧ (∀ z, z ≤ m z ∧ m z ≤ z + τ) ∧
      (∀ z, |z - Z₀| ≤ 9 / 8 * κ → m z = z + τ) ∧ ∀ z, 15 / 8 * κ ≤ |z - Z₀| → m z = z := by
  have hL : Z₀ - 15 / 8 * κ < Z₀ - 9 / 8 * κ := by linarith
  have hR : Z₀ + 9 / 8 * κ + τ < Z₀ + 15 / 8 * κ := by linarith
  obtain ⟨sL, hsL⟩ : ∃ sL : ℝ → ℝ,
      sL = MonotoneInterpolation.switch (Z₀ - 15 / 8 * κ) (Z₀ - 9 / 8 * κ) := ⟨_, rfl⟩
  obtain ⟨sR, hsR⟩ : ∃ sR : ℝ → ℝ,
      sR = MonotoneInterpolation.switch (Z₀ + 9 / 8 * κ + τ) (Z₀ + 15 / 8 * κ) := ⟨_, rfl⟩
  have hsLc : ContDiff ℝ ∞ sL := hsL ▸ MonotoneInterpolation.contDiff_switch _ _
  have hsRc : ContDiff ℝ ∞ sR := hsR ▸ MonotoneInterpolation.contDiff_switch _ _
  have hsLd : ∀ t, HasDerivAt sL (deriv sL t) t := fun t =>
    (hsLc.differentiable (by simp)).differentiableAt.hasDerivAt
  have hsRd : ∀ t, HasDerivAt sR (deriv sR t) t := fun t =>
    (hsRc.differentiable (by simp)).differentiableAt.hasDerivAt
  have hsL0 : ∀ t, 0 ≤ deriv sL t := fun t => hsL ▸ MonotoneInterpolation.deriv_switch_nonneg hL t
  have hsR0 : ∀ t, 0 ≤ deriv sR t := fun t => hsR ▸ MonotoneInterpolation.deriv_switch_nonneg hR t
  have hsLn : ∀ t, 0 ≤ sL t := fun t => hsL ▸ MonotoneInterpolation.switch_nonneg _ _ t
  have hsL1 : ∀ t, sL t ≤ 1 := fun t => hsL ▸ MonotoneInterpolation.switch_le_one _ _ t
  have hsRn : ∀ t, 0 ≤ sR t := fun t => hsR ▸ MonotoneInterpolation.switch_nonneg _ _ t
  have hsR1 : ∀ t, sR t ≤ 1 := fun t => hsR ▸ MonotoneInterpolation.switch_le_one _ _ t
  have hsLle : ∀ t, t ≤ Z₀ - 15 / 8 * κ → sL t = 0 := fun t ht =>
    hsL ▸ MonotoneInterpolation.switch_of_le hL ht
  have hsLge : ∀ t, Z₀ - 9 / 8 * κ ≤ t → sL t = 1 := fun t ht =>
    hsL ▸ MonotoneInterpolation.switch_of_ge hL ht
  have hsRle : ∀ t, t ≤ Z₀ + 9 / 8 * κ + τ → sR t = 0 := fun t ht =>
    hsR ▸ MonotoneInterpolation.switch_of_le hR ht
  have hsRge : ∀ t, Z₀ + 15 / 8 * κ ≤ t → sR t = 1 := fun t ht =>
    hsR ▸ MonotoneInterpolation.switch_of_ge hR ht
  -- the steep map, twice the inverse of the right half of the profile
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun t => 2 * (t - τ * (1 - sR t)) := ⟨_, rfl⟩
  have hkc : ContDiff ℝ ∞ k := by
    rw [hk]
    exact contDiff_const.mul (contDiff_id.sub (contDiff_const.mul (contDiff_const.sub hsRc)))
  have hkd : ∀ t, 1 < deriv k t := fun t => by
    have h1 : HasDerivAt k (2 * (1 - τ * (0 - deriv sR t))) t := by
      rw [hk]
      exact ((hasDerivAt_id t).sub (((hasDerivAt_const t (1 : ℝ)).sub (hsRd t)).const_mul τ)).const_mul 2
    rw [h1.deriv]
    nlinarith [mul_nonneg hτ (hsR0 t)]
  obtain ⟨ι, hιc, hιk, -, hιd⟩ := MonotoneInterpolation.exists_inverse_of_one_lt_deriv hkc hkd
  have hιm : StrictMono ι := strictMono_of_deriv_pos fun v => (hιd v).1
  have hkv : ∀ t, k t = 2 * (t - τ * (1 - sR t)) := fun t => by rw [hk]
  refine ⟨fun z => ι (2 * (z - τ * (1 - sL z))), hιc.comp (contDiff_const.mul
    (contDiff_id.sub (contDiff_const.mul (contDiff_const.sub hsLc)))), fun z => ?_, fun z => ⟨?_, ?_⟩,
    fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : HasDerivAt (fun z => 2 * (z - τ * (1 - sL z))) (2 * (1 - τ * (0 - deriv sL z))) z :=
      ((hasDerivAt_id z).sub (((hasDerivAt_const z (1 : ℝ)).sub (hsLd z)).const_mul τ)).const_mul 2
    have h2 : HasDerivAt ι (deriv ι (2 * (z - τ * (1 - sL z)))) (2 * (z - τ * (1 - sL z))) :=
      (hιc.differentiable (by simp)).differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun z => ι (2 * (z - τ * (1 - sL z)))) _ z := h2.comp z h1
    rw [h3.deriv]
    exact mul_pos (hιd _).1 (by nlinarith [mul_nonneg hτ (hsL0 z)])
  · -- `z ≤ m z`
    have h : k z ≤ 2 * (z - τ * (1 - sL z)) := by
      rw [hkv]
      rcases le_total z (Z₀ + 9 / 8 * κ + τ) with h | h
      · rw [hsRle z h]
        nlinarith [mul_nonneg hτ (hsLn z)]
      · rw [hsLge z (by linarith)]
        nlinarith [mul_nonneg hτ (sub_nonneg.2 (hsR1 z))]
    calc z = ι (k z) := (hιk z).symm
      _ ≤ ι (2 * (z - τ * (1 - sL z))) := hιm.monotone h
  · -- `m z ≤ z + τ`
    have h : 2 * (z - τ * (1 - sL z)) ≤ k (z + τ) := by
      rw [hkv]
      nlinarith [mul_nonneg hτ (hsRn (z + τ)), mul_nonneg hτ (sub_nonneg.2 (hsL1 z))]
    calc ι (2 * (z - τ * (1 - sL z))) ≤ ι (k (z + τ)) := hιm.monotone h
      _ = z + τ := hιk (z + τ)
  · -- the translation near `Z₀`
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    have h : 2 * (z - τ * (1 - sL z)) = k (z + τ) := by
      rw [hkv, hsRle (z + τ) (by linarith), hsLge z (by linarith)]
      ring
    show ι (2 * (z - τ * (1 - sL z))) = z + τ
    rw [h, hιk]
  · -- the identity away from `Z₀`
    have h : 2 * (z - τ * (1 - sL z)) = k z := by
      rw [hkv]
      rcases le_abs'.1 hz with h | h
      · rw [hsRle z (by linarith), hsLle z (by linarith)]
      · rw [hsRge z (by linarith), hsLge z (by linarith)]
    show ι (2 * (z - τ * (1 - sL z))) = z
    rw [h, hιk]

/-- The nudge with the cut-off `α` across the box and the profile `m` along the box, at the
time `u`: only the third coordinate changes. -/
def nudge (α m : ℝ → ℝ) (u : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2 + u * (α p.1 * (m p.2.2 - p.2.2)))

/-- The nudges are a jointly smooth family. -/
theorem contDiff_nudge {α m : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => nudge α m p.1 p.2 := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.1 := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hz : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact hx.prodMk (hy.prodMk (hz.add (contDiff_fst.mul ((hα.comp hx).mul ((hm.comp hz).sub hz)))))

/-- The differential of the nudge. -/
theorem fderiv_nudge_apply {α m : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hm : ContDiff ℝ ∞ m) (u : ℝ)
    (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (nudge α m u) p v = (v.1, v.2.1, v.2.2 + u * (α p.1 * (deriv m p.2.2 * v.2.2 - v.2.2)
      + m p.2.2 * (deriv α p.1 * v.1) - p.2.2 * (deriv α p.1 * v.1))) := by
  have hαd : HasDerivAt α (deriv α p.1) p.1 :=
    (hα.differentiable (by simp)).differentiableAt.hasDerivAt
  have hmd : HasDerivAt m (deriv m p.2.2) p.2.2 :=
    (hm.differentiable (by simp)).differentiableAt.hasDerivAt
  have hx : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (hasFDerivAt_fst (p := p.2)).comp p hasFDerivAt_snd
  have hz : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (hasFDerivAt_snd (p := p.2)).comp p hasFDerivAt_snd
  have h3 := hz.add (((hαd.comp_hasFDerivAt p hx).mul ((hmd.comp_hasFDerivAt p hz).sub hz)).const_mul u)
  have h := hx.prodMk (hy.prodMk h3)
  have e : fderiv ℝ (nudge α m u) p = _ := h.fderiv
  rw [e]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply, add_apply,
    smul_apply, sub_apply, Pi.sub_apply, smul_eq_mul, Prod.mk.injEq, true_and]
  ring

/-- The third coordinate of the nudge is strictly increasing along the lines of the direction
`z`. -/
theorem nudge_lt_nudge {α m : ℝ → ℝ} (hm : StrictMono m) {u x : ℝ} (h0 : 0 ≤ u * α x)
    (h1 : u * α x ≤ 1) {z z' : ℝ} (hz : z < z') :
    z + u * (α x * (m z - z)) < z' + u * (α x * (m z' - z')) := by
  have h2 := hm hz
  have h3 : 0 ≤ (1 - u * α x) * (z' - z) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ u * α x * (m z' - m z) := mul_nonneg h0 (by linarith)
  rcases le_total (u * α x) (1 / 2) with h | h
  · nlinarith
  · nlinarith

/-- **The nudge moves every framed tangle of the box.**  If the cut-off `α` has values in
`[0, 1]` and the profile `m` has positive derivative, lies above the identity and fixes the
levels `0` and `h`, the rule of the nudge at the time `1` moves every framed tangle of the box of
height `h`. -/
theorem exists_isMoveOf_nudge {α m : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hα0 : ∀ x, 0 ≤ α x)
    (hα1 : ∀ x, α x ≤ 1) (hm : ContDiff ℝ ∞ m) (hmd : ∀ z, 0 < deriv m z) (hmz : ∀ z, z ≤ m z)
    {w h : ℝ} (hm0 : m 0 = 0) (hmh : m h = h) {a c : ℕ} (B : FramedTangleB a c)
    (hw : B.width = w) (hh : B.height = h) :
    ∃ B' : FramedTangleB a c, IsMoveOf (tangentRule (nudge α m 1)) B B' := by
  have hms : StrictMono m := strictMono_of_deriv_pos hmd
  have hc01 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ u * α x ∧ u * α x ≤ 1 := fun u hu x =>
    ⟨mul_nonneg hu.1 (hα0 x), mul_le_one₀ hu.2 (hα0 x) (hα1 x)⟩
  refine exists_isMoveOf_tangentRule (H := nudge α m) (contDiff_nudge hα hm) (fun p => ?_)
    (fun u hu p p' hpp' => ?_) (fun u hu p v hv => ?_) (fun u hu p hp => ?_)
    (fun u hu p hp => ⟨?_, ?_⟩) B hw hh
  · simp [nudge]
  · -- the nudge is injective
    have h1 : p.1 = p'.1 := (Prod.ext_iff.1 hpp').1
    have h2 : p.2.1 = p'.2.1 := (Prod.ext_iff.1 (Prod.ext_iff.1 hpp').2).1
    have h3 : p.2.2 + u * (α p.1 * (m p.2.2 - p.2.2)) =
        p'.2.2 + u * (α p'.1 * (m p'.2.2 - p'.2.2)) :=
      (Prod.ext_iff.1 (Prod.ext_iff.1 hpp').2).2
    rw [← h1] at h3
    have h4 : p.2.2 = p'.2.2 := by
      rcases lt_trichotomy p.2.2 p'.2.2 with h | h | h
      · exact absurd h3 (nudge_lt_nudge hms (hc01 u hu _).1 (hc01 u hu _).2 h).ne
      · exact h
      · exact absurd h3 (nudge_lt_nudge hms (hc01 u hu _).1 (hc01 u hu _).2 h).ne'
    exact Prod.ext h1 (Prod.ext h2 h4)
  · -- its differential is injective
    rw [fderiv_nudge_apply hα hm] at hv
    have h1 : v.1 = 0 := (Prod.ext_iff.1 hv).1
    have h2 : v.2.1 = 0 := (Prod.ext_iff.1 (Prod.ext_iff.1 hv).2).1
    have h3 : v.2.2 + u * (α p.1 * (deriv m p.2.2 * v.2.2 - v.2.2)
        + m p.2.2 * (deriv α p.1 * v.1) - p.2.2 * (deriv α p.1 * v.1)) = 0 :=
      (Prod.ext_iff.1 (Prod.ext_iff.1 hv).2).2
    rw [h1] at h3
    obtain ⟨c0, c1⟩ := hc01 u hu p.1
    have hpos : 0 < 1 + u * α p.1 * (deriv m p.2.2 - 1) := by
      have hd := hmd p.2.2
      rcases le_total 1 (deriv m p.2.2) with h | h
      · nlinarith [mul_nonneg c0 (sub_nonneg.2 h)]
      · nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 h)]
    have h4 : v.2.2 * (1 + u * α p.1 * (deriv m p.2.2 - 1)) = 0 := by linear_combination h3
    exact Prod.ext h1 (Prod.ext h2 ((mul_eq_zero.1 h4).resolve_right hpos.ne'))
  · -- the open box is kept
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
    obtain ⟨c0, c1⟩ := hc01 u hu p.1
    have hz := hmz p.2.2
    have hlt : m p.2.2 < h := by
      have := hms p6
      rwa [hmh] at this
    refine ⟨p1, p2, p3, p4, ?_, ?_⟩
    · show 0 < p.2.2 + u * (α p.1 * (m p.2.2 - p.2.2))
      nlinarith [mul_nonneg c0 (sub_nonneg.2 hz)]
    · show p.2.2 + u * (α p.1 * (m p.2.2 - p.2.2)) < h
      nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 hz)]
  · -- the planes of the faces are fixed
    have h1 : m p.2.2 = p.2.2 := by
      rcases hp with h | h
      · rw [h, hm0]
      · rw [h, hmh]
    simp [nudge, h1]
  · rw [fderiv_nudge_apply hα hm]
    simp

/-- **The nudge.**  The translation by `τ` along the box of the column over the unit
square of a chart, cut off outside the column over the square of half side `2`: a rule which
only changes the third coordinate, monotonically on each line of the direction `z`, and moves
every framed tangle of the box. -/
theorem exists_move_nudge {f g : ℝ → ℝ} {Z₀ κ : ℝ} {w h : ℝ}
    (hc : IsPictureChart w h f g Z₀ κ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ κ / 2) :
    ∃ J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      (∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∈ pictureColumn f Z₀ κ 1 →
        J x = (x.1 + (0, 0, τ), x.2)) ∧
      (∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∉ pictureColumn f Z₀ κ 2 → J x = x) ∧
      (∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), (J x).1.1 = x.1.1 ∧ (J x).1.2.1 = x.1.2.1 ∧
        x.1.2.2 ≤ (J x).1.2.2 ∧ (J x).1.2.2 ≤ x.1.2.2 + τ) ∧
      (∀ x y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1.1 = y.1.1 → x.1.2.2 < y.1.2.2 →
        (J x).1.2.2 < (J y).1.2.2) ∧
      ∀ (a' c' : ℕ) (B : FramedTangleB a' c'), B.width = w → B.height = h →
        ∃ B', IsMoveOf J B B' := by
  obtain ⟨hf, -, hfd, -, hκ, hbox⟩ := hc
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  obtain ⟨m, hm, hmd, hmb, hmin, hmout⟩ := exists_nudgeProfile Z₀ hκ hτ hτ'
  have hms : StrictMono m := strictMono_of_deriv_pos hmd
  -- the cut-off across the box
  have h1 : f (-7 / 4) < f (-3 / 2) := hfm (by norm_num)
  have h2 : f (3 / 2) < f (7 / 4) := hfm (by norm_num)
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ → ℝ, α = fun x =>
      MonotoneInterpolation.switch (f (-7 / 4)) (f (-3 / 2)) x *
        (1 - MonotoneInterpolation.switch (f (3 / 2)) (f (7 / 4)) x) := ⟨_, rfl⟩
  have hα : ContDiff ℝ ∞ α := by
    rw [hαdef]
    exact (MonotoneInterpolation.contDiff_switch _ _).mul
      (contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _))
  have hα0 : ∀ x, 0 ≤ α x := fun x => by
    rw [hαdef]
    exact mul_nonneg (MonotoneInterpolation.switch_nonneg _ _ _)
      (sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _))
  have hα1 : ∀ x, α x ≤ 1 := fun x => by
    rw [hαdef]
    exact mul_le_one₀ (MonotoneInterpolation.switch_le_one _ _ _)
      (sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _))
      (by linarith [MonotoneInterpolation.switch_nonneg (f (3 / 2)) (f (7 / 4)) x])
  have hαin : ∀ x, f (-3 / 2) ≤ x → x ≤ f (3 / 2) → α x = 1 := fun x hx hx' => by
    rw [hαdef]
    simp only
    rw [MonotoneInterpolation.switch_of_ge h1 hx, MonotoneInterpolation.switch_of_le h2 hx']
    norm_num
  have hαout : ∀ x, x ≤ f (-7 / 4) ∨ f (7 / 4) ≤ x → α x = 0 := fun x hx => by
    rw [hαdef]
    simp only
    rcases hx with hx | hx
    · rw [MonotoneInterpolation.switch_of_le h1 hx, zero_mul]
    · rw [MonotoneInterpolation.switch_of_ge h2 hx, sub_self, mul_zero]
  have hαdin : ∀ x, f (-3 / 2) < x → x < f (3 / 2) → deriv α x = 0 := fun x hx hx' => by
    have h : α =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx hx'] with y hy using hαin y hy.1.le hy.2.le
    rw [h.deriv_eq, deriv_const]
  have hαdout : ∀ x, x < f (-7 / 4) ∨ f (7 / 4) < x → deriv α x = 0 := fun x hx => by
    have h : α =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      rcases hx with hx | hx
      · filter_upwards [Iio_mem_nhds hx] with y hy using hαout y (Or.inl (le_of_lt hy))
      · filter_upwards [Ioi_mem_nhds hx] with y hy using hαout y (Or.inr (le_of_lt hy))
    rw [h.deriv_eq, deriv_const]
  have hmdin : ∀ z, |z - Z₀| < 9 / 8 * κ → deriv m z = 1 := fun z hz => by
    have h : m =ᶠ[𝓝 z] fun y => y + τ := by
      have hopen : IsOpen {y : ℝ | |y - Z₀| < 9 / 8 * κ} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hz] with y hy using hmin y (le_of_lt hy)
    rw [h.deriv_eq]
    simp
  have hmdout : ∀ z, 15 / 8 * κ < |z - Z₀| → deriv m z = 1 := fun z hz => by
    have h : m =ᶠ[𝓝 z] fun y => y := by
      have hopen : IsOpen {y : ℝ | 15 / 8 * κ < |y - Z₀|} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hz] with y hy using hmout y (le_of_lt hy)
    rw [h.deriv_eq]
    simp
  -- the levels of the faces are far from the column
  have hb0 : 15 / 8 * κ ≤ |0 - Z₀| := by
    have h := (hbox (0, 0, -3) (by norm_num) (by norm_num)).2.2.2.2.1
    simp only [pictureChart] at h
    rw [zero_sub, abs_neg]
    exact le_trans (by linarith) (le_abs_self _)
  have hbh : 15 / 8 * κ ≤ |h - Z₀| := by
    have h := (hbox (0, 0, 3) (by norm_num) (by norm_num)).2.2.2.2.2
    simp only [pictureChart] at h
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨tangentRule (nudge α m 1), fun x hx => ?_, fun x hx => ?_, fun x => ⟨rfl, rfl, ?_, ?_⟩,
    fun x y hxy hlt => ?_, fun a' c' B hw hh => exists_isMoveOf_nudge hα hα0 hα1 hm hmd
      (fun z => (hmb z).1) (hmout 0 hb0) (hmout h hbh) B hw hh⟩
  · -- the translation on the column over the unit square
    obtain ⟨ξ, ζ, hξ, hζ, e1, e2⟩ := hx
    obtain ⟨hξ1, hξ2⟩ := abs_le.1 hξ
    have hx1 : f (-3 / 2) < x.1.1 := e1 ▸ hfm (by linarith)
    have hx2 : x.1.1 < f (3 / 2) := e1 ▸ hfm (by linarith)
    have hz : |x.1.2.2 - Z₀| < 9 / 8 * κ := by
      rw [e2, add_sub_cancel_left, abs_mul, abs_of_pos hκ]
      nlinarith
    have ea := hαin _ hx1.le hx2.le
    have ed := hαdin _ hx1 hx2
    have em := hmin _ hz.le
    have emd := hmdin _ hz
    refine Prod.ext ?_ ?_
    · show nudge α m 1 x.1 = x.1 + (0, 0, τ)
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [nudge, ea, em]
    · show fderiv ℝ (nudge α m 1) x.1 x.2 = x.2
      rw [fderiv_nudge_apply hα hm, ea, ed, emd]
      simp
  · -- the identity outside the column over the square of half side `2`
    have hcases : x.1.1 < f (-7 / 4) ∨ f (7 / 4) < x.1.1 ∨ 15 / 8 * κ < |x.1.2.2 - Z₀| := by
      by_contra hcon
      rw [not_or, not_or, not_lt, not_lt, not_lt] at hcon
      obtain ⟨ξ, hξ, e⟩ := intermediate_value_Icc (by norm_num : (-7 / 4 : ℝ) ≤ 7 / 4)
        hf.continuous.continuousOn ⟨hcon.1, hcon.2.1⟩
      refine hx ⟨ξ, (x.1.2.2 - Z₀) / κ, abs_le.2 ⟨by linarith [hξ.1], by linarith [hξ.2]⟩, ?_,
        e.symm, ?_⟩
      · rw [abs_div, abs_of_pos hκ, div_le_iff₀ hκ]
        linarith [hcon.2.2]
      · field_simp
        ring
    have key : (α x.1.1 = 0 ∧ deriv α x.1.1 = 0) ∨
        (m x.1.2.2 = x.1.2.2 ∧ deriv m x.1.2.2 = 1) := by
      rcases hcases with h | h | h
      · exact Or.inl ⟨hαout _ (Or.inl h.le), hαdout _ (Or.inl h)⟩
      · exact Or.inl ⟨hαout _ (Or.inr h.le), hαdout _ (Or.inr h)⟩
      · exact Or.inr ⟨hmout _ h.le, hmdout _ h⟩
    refine Prod.ext ?_ ?_
    · show nudge α m 1 x.1 = x.1
      rcases key with ⟨ea, -⟩ | ⟨em, -⟩
      · simp [nudge, ea]
      · simp [nudge, em]
    · show fderiv ℝ (nudge α m 1) x.1 x.2 = x.2
      rw [fderiv_nudge_apply hα hm]
      rcases key with ⟨ea, ed⟩ | ⟨em, emd⟩
      · rw [ea, ed]
        simp
      · rw [em, emd]
        simp
  · show x.1.2.2 ≤ x.1.2.2 + 1 * (α x.1.1 * (m x.1.2.2 - x.1.2.2))
    nlinarith [mul_nonneg (hα0 x.1.1) (sub_nonneg.2 (hmb x.1.2.2).1)]
  · show x.1.2.2 + 1 * (α x.1.1 * (m x.1.2.2 - x.1.2.2)) ≤ x.1.2.2 + τ
    nlinarith [mul_nonneg (sub_nonneg.2 (hα1 x.1.1)) (sub_nonneg.2 (hmb x.1.2.2).1),
      (hmb x.1.2.2).2, hα0 x.1.1, hα1 x.1.1]
  · show x.1.2.2 + 1 * (α x.1.1 * (m x.1.2.2 - x.1.2.2)) <
      y.1.2.2 + 1 * (α y.1.1 * (m y.1.2.2 - y.1.2.2))
    rw [← hxy]
    exact nudge_lt_nudge hms (by rw [one_mul]; exact hα0 _) (by rw [one_mul]; exact hα1 _) hlt

end Skein.Bigon
