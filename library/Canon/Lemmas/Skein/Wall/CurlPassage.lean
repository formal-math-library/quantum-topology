/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CurlLegFirst
import Canon.Lemmas.Skein.Wall.CurlLegLast
import Canon.Lemmas.Skein.Wall.CurlLegs
import Canon.Lemmas.Skein.Wall.CurlParams
import Canon.Lemmas.Skein.Wall.TranslationPush

/-!
# The passage of a curl through the wall: the shears

A curl (`Skein.KRel.IsCurl`) placed on the left of the wall `x = 0` is carried to the same curl
placed on the right of the wall by shears in the first coordinate (`Skein.KRel.xShear`), in three
legs separated by two cup moves.  This file constructs the shears and proves what the wall
isotopies (`Canon/Lemmas/Skein/Wall/ShearIsotopy.lean`) and the cup moves
(`Canon/Lemmas/Skein/Wall/CupNose.lean`) ask of them.

* First leg: the curl is translated to the right until its first turning point is at a small
  distance on the left of the wall, and the strand is flattened to a plane `x = const` near that
  turning point.
* First cup move: a needle at the flat piece is pushed through the wall.
* Middle leg: the configuration with the first needle is deformed, by a convex combination of
  profiles, into the curl with its second turning point at a small distance on the right of the
  wall, flattened there, and with a needle pushed back through the wall.
* Second cup move: the second needle is withdrawn.
* Last leg: the flattening is undone and the curl is translated to its place on the right.

## Main results

* `Skein.KRel.isXShearFamily_needleProfile_heightCut`, `Skein.KRel.isXShearFamily_boxCoeff`,
  `Skein.KRel.isXShearFamily_flatCoeff`: the needle, the translation of a box and the flattening
  near a turning point are families of shears supported in a box.
* `Skein.KRel.tipFlat`: the profile of the curl translated and flattened near a turning point.
* `Skein.KRel.IsCurl.leg_clauses`: what a wall isotopy asks of a leg, from the zeros of its
  first coordinate along the strand.
* `Skein.KRel.IsCurl.exists_passage`: the shears of the whole passage.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.KRel

/-! ### The families of shears -/

/-- The needle of size `4 w` at a point beside the wall is a (constant) family of shears with
support in the box. -/
theorem isXShearFamily_needleProfile_heightCut {xa yc vy mz zc w R z₀ H : ℝ} (hxa : xa ≠ 0)
    (hR : 3 * |xa| ≤ R) (hw : 0 < w) (hmz : 0 < mz) (hvy : vy ≠ 0)
    (hy : |yc| + 2 * w * |vy| / mz ≤ 3 / 2) (hz : |zc - z₀| + 12 * w ≤ H) :
    IsXShearFamily (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      needleProfile xa (fun y => mz * (y - yc) / (2 * w * vy)) (fun _ => 1)
        (fun z' => heightCut ((z' - zc) / (4 * w))) z.2) (shearBox R z₀ H) := by
  rw [needleProfile_eq_blendProfile]
  refine isXShearFamily_blendProfile ?_ ?_ ?_ ?_ ?_ ?_
  · exact contDiff_const.mul (contDiff_fingerPush.comp (contDiff_id.div_const _))
  · intro x
    have h1 : HasDerivAt (fun x : ℝ => -xa * fingerPush (x / -xa))
        (-xa * (deriv fingerPush (x / -xa) * (1 / -xa))) x :=
      ((contDiff_fingerPush.differentiable (by simp) _).hasDerivAt.comp x
        ((hasDerivAt_id x).div_const (-xa))).const_mul (-xa)
    rw [h1.deriv]
    have h2 := deriv_fingerPush_pos (x / -xa)
    have h3 : -xa * (deriv fingerPush (x / -xa) * (1 / -xa)) = deriv fingerPush (x / -xa) := by
      field_simp
    rw [h3]
    exact h2
  · intro x hx
    have h3 : 3 ≤ |x / -xa| := by
      rw [abs_div, abs_neg, le_div_iff₀ (abs_pos.2 hxa)]
      linarith
    show -xa * fingerPush (x / -xa) = x
    rw [fingerPush_of_three_le_abs h3]
    field_simp
  · exact ((contDiff_hill.comp
      ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).div_const _)).mul
        contDiff_const).mul
          (contDiff_heightCut.comp ((contDiff_snd.sub contDiff_const).div_const _))
  · intro p
    refine ⟨mul_nonneg (mul_nonneg (hill_nonneg _) zero_le_one) (heightCut_nonneg _), ?_⟩
    rw [mul_one]
    exact mul_le_one₀ (hill_le_one _) (heightCut_nonneg _) (heightCut_le_one _)
  · intro p hp
    by_cases h1 : |p.1| ≤ 3 / 2
    · have h2 : H < |p.2 - z₀| := not_le.1 fun h2 => hp ⟨h1, h2⟩
      have h3 : 3 ≤ |(p.2 - zc) / (4 * w)| := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 4 * w), le_div_iff₀ (by linarith)]
        have h4 : |p.2 - z₀| ≤ |p.2 - zc| + |zc - z₀| := abs_sub_le _ _ _
        linarith
      show hill _ * 1 * heightCut _ = 0
      rw [heightCut_of_three_le_abs h3, mul_zero]
    · have h2 : 1 ≤ |mz * (p.1 - yc) / (2 * w * vy)| := by
        have hv : 0 < |vy| := abs_pos.2 hvy
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hmz, abs_two, abs_of_pos hw,
          le_div_iff₀ (by positivity)]
        have h3 : |p.1| - |yc| ≤ |p.1 - yc| := abs_sub_abs_le_abs_sub _ _
        have h4 : 2 * w * |vy| / mz ≤ 3 / 2 - |yc| := by linarith
        rw [div_le_iff₀ hmz] at h4
        nlinarith [not_le.1 h1]
      show hill _ * 1 * heightCut _ = 0
      rw [hill_of_one_le_abs h2, zero_mul, zero_mul]

/-- A translation of the curl is a (constant) family of shears with support in the box. -/
theorem isXShearFamily_boxCoeff {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ' : ∀ x, 0 < deriv Φ x)
    {R : ℝ} (hΦR : ∀ x, R ≤ |x| → Φ x = x) {z₀ h H : ℝ} (hh : 0 ≤ h) (hhH : h < H) :
    IsXShearFamily (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      blendProfile Φ (boxCoeff z₀ h H) z.2) (shearBox R z₀ H) :=
  isXShearFamily_blendProfile hΦ hΦ' hΦR (contDiff_boxCoeff _ _ _) (boxCoeff_mem_Icc _ _ _)
    fun _ hp => boxCoeff_of_not hh hhH hp

/-- A flattening is a (constant) family of shears with support in the box. -/
theorem isXShearFamily_flatCoeff {X Y : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) {sT rf a C z₀ h H : ℝ}
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ' : ∀ x, 0 < deriv Φ x) {R : ℝ}
    (hΦR : ∀ x, R ≤ |x| → Φ x = x) (hrf : 0 < rf)
    (hB : ∀ σ, |σ| ≤ 2 * rf → (a + X sT - X (sT + σ)) / C ∈ Icc (0 : ℝ) 1) (hY : |Y sT| ≤ 1)
    (hv : deriv Y sT ≠ 0) (hrv : 2 * rf * |deriv Y sT| ≤ 1 / 2) (hh : 0 ≤ h) (hhH : h < H) :
    IsXShearFamily (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      blendProfile Φ (flatCoeff X Y sT rf a C z₀ h H) z.2) (shearBox R z₀ H) :=
  isXShearFamily_blendProfile hΦ hΦ' hΦR (contDiff_flatCoeff hX _ _ _ _ _ _ _ _)
    (flatCoeff_mem_Icc hrf hB) fun _ hp => flatCoeff_of_not hrf hY hv hrv hh hhH hp

/-- The profile of the shear which translates the curl, by the blend of `ΦD`, and flattens it
near a tip, by the blend of `ΦF`. -/
def tipFlat (X Y : ℝ → ℝ) (sT rf a C z₀ h H : ℝ) (ΦD ΦF : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  blendProfile ΦF (flatCoeff X Y sT rf a C z₀ h H) (xShear (blendProfile ΦD (boxCoeff z₀ h H)) q)

/-- **The strand at a tip.**  Along the ribbon of the curl placed at `dL`, the translation which
brings the tip `sT` to the point `a₁` of the first axis followed by the flattening to the plane
`x = af` has the first coordinate `flatFst`, and with the needle `needleFst`, at the parameter
`ΦD x - (a₁ - X sT)` of the curl, which has the second coordinate and the height of the
parameter `x - dL`. -/
theorem IsCurl.tipFlat_curlPoint {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (hc : IsCurl X Y Z sE sW ρ)
    {sT m : ℝ} (hT : IsTip X Y Z sT ρ m) {η h H z₀ dL a₁ af C rf w : ℝ} (hZ : ∀ s, |Z s| ≤ η)
    (hh : 0 ≤ h) (hhH : h < H) (hηw : η + w ≤ h) {ΦD ΦF : ℝ → ℝ} (hΦD : StrictMono ΦD)
    (hΦDD : ∀ x ∈ Icc (dL - 3) (dL + 3), ΦD x = x + (a₁ - X sT - dL)) (hrf : 0 < rf)
    (hrρ : 2 * rf ≤ ρ) (hvm : 2 * rf * |deriv Y sT| ≤ m) (hC : C ≠ 0)
    (hΦC : ∀ σ, |σ| ≤ 2 * rf → ΦF (a₁ + (X (sT + σ) - X sT)) = a₁ + (X (sT + σ) - X sT) + C)
    (hΦid : ∀ x, m ≤ |x - a₁| → ΦF x = x) (hw : 0 < w) (hwr : 2 * w ≤ deriv Z sT * rf)
    (haf : af ≠ 0) (ham : |a₁| + 3 * |af| ≤ m) (x τ : ℝ) (hτ : |τ| ≤ w) :
    tipFlat X Y sT rf (af - a₁) C z₀ h H ΦD ΦF (curlPoint X Y Z z₀ dL (x - dL) τ) =
        flatFst X sT rf a₁ af (ΦD x - (a₁ - X sT)) ∧
      needleProfile af (fun y => deriv Z sT * (y - Y sT) / (2 * w * deriv Y sT)) (fun _ => 1)
          (fun z => heightCut ((z - (z₀ + Z sT)) / (4 * w)))
          (xShear (tipFlat X Y sT rf (af - a₁) C z₀ h H ΦD ΦF)
            (curlPoint X Y Z z₀ dL (x - dL) τ)) =
        needleFst X Z sT rf a₁ af w (ΦD x - (a₁ - X sT)) ∧
      Y (x - dL) = Y (ΦD x - (a₁ - X sT)) ∧ Z (x - dL) = Z (ΦD x - (a₁ - X sT)) := by
  have h1 := hc.xShear_blendProfile_boxCoeff_curlPoint (z₀ := z₀) hZ hh hhH hΦD hΦDD x τ
    (by linarith)
  rw [show dL + (a₁ - X sT - dL) = a₁ - X sT by ring] at h1
  set σ := ΦD x - (a₁ - X sT) with hσ
  have hY : Y (x - dL) = Y σ := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h1
  have hZ' : Z (x - dL) = Z σ := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h1
  have hflat : tipFlat X Y sT rf (af - a₁) C z₀ h H ΦD ΦF (curlPoint X Y Z z₀ dL (x - dL) τ) =
      flatFst X sT rf a₁ af σ := by
    rw [tipFlat, h1]
    have h2 := hT.blendProfile_flatCoeff_curlPoint (a := af - a₁) (z₀ := z₀) hrf hrρ hvm hC hΦC
      hΦid hh hhH σ τ ((abs_add_le _ _).trans (by linarith [hZ σ]))
    rwa [show a₁ + (af - a₁) = af by ring] at h2
  refine ⟨hflat, ?_, hY, hZ'⟩
  rw [xShear, hflat]
  simp only [curlPoint_apply_one, curlPoint_apply_two]
  rw [hY, hZ']
  exact hT.needleProfile_flat_curlPoint hrf hrρ hvm hw hwr haf ham σ τ hτ

/-- **From the strand to the clauses of the wall isotopy.**  Let `g` be a family of shears with
support in the box, `R < L`, which at the time `v` is the convex combination, with the
coefficient `Real.smoothTransition v`, of two profiles `A` and `B` whose values on the ribbon of
the curl placed at `dL` are functions `QA`, `QB` of the parameter of the window.  If the convex
combinations of `QA` and `QB` have only simple zeros, and two zeros at heights within `2 w`
coincide, then along the family the profiles do not depend on the height on the strand, the
zeros of the first coordinate of the sheared strand are simple and lie inside the window, and
two zeros at heights within `2 w` coincide. -/
theorem IsCurl.leg_clauses {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (hc : IsCurl X Y Z sE sW ρ)
    {g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {R z₀ H L dL w : ℝ}
    (hg : IsXShearFamily g (shearBox R z₀ H)) (hRL : R < L) (hL₁ : -L < dL - 3)
    (hL₂ : dL + 3 < L) (hw : 0 ≤ w) {A B : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hgAB : ∀ v q, g (v, q) =
      (1 - Real.smoothTransition v) * A q + Real.smoothTransition v * B q)
    {QA QB : ℝ → ℝ} (hA : ∀ x τ, |τ| ≤ w → A (curlPoint X Y Z z₀ dL (x - dL) τ) = QA x)
    (hB : ∀ x τ, |τ| ≤ w → B (curlPoint X Y Z z₀ dL (x - dL) τ) = QB x)
    (hzero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, (1 - u) * QA x + u * QB x = 0 →
      deriv (fun x => (1 - u) * QA x + u * QB x) x ≠ 0)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x x', (1 - u) * QA x + u * QB x = 0 →
      (1 - u) * QA x' + u * QB x' = 0 → |Z (x - dL) - Z (x' - dL)| ≤ 2 * w → x = x') :
    (∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-L) L, ∀ t ∈ Icc (-1 : ℝ) 1,
      g (v, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t]) =
        g (v, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL)])) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-L) L,
      g (v, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL)]) = 0 →
      x ∈ Ioo (-L) L ∧ deriv (fun x' =>
        g (v, !₂[dL + X (x' - dL), Y (x' - dL), z₀ + Z (x' - dL)])) x ≠ 0) ∧
    ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-L) L, ∀ x' ∈ Icc (-L) L,
      g (v, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL)]) = 0 →
      g (v, !₂[dL + X (x' - dL), Y (x' - dL), z₀ + Z (x' - dL)]) = 0 →
      |Z (x - dL) - Z (x' - dL)| ≤ 2 * w → x = x' := by
  have hpt0 : ∀ x, (!₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL)] :
      EuclideanSpace ℝ (Fin 3)) = curlPoint X Y Z z₀ dL (x - dL) 0 := by
    intro x
    simp [curlPoint]
  have hpt : ∀ x τ, (!₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + τ] :
      EuclideanSpace ℝ (Fin 3)) = curlPoint X Y Z z₀ dL (x - dL) τ := fun _ _ => rfl
  have hval : ∀ v x τ, |τ| ≤ w → g (v, curlPoint X Y Z z₀ dL (x - dL) τ) =
      (1 - Real.smoothTransition v) * QA x + Real.smoothTransition v * QB x := by
    intro v x τ hτ
    rw [hgAB, hA x τ hτ, hB x τ hτ]
  have hST : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have h0w : |(0 : ℝ)| ≤ w := by simpa using hw
  have hL : 0 < L := by linarith
  -- at the two ends of the window the shears are the identity
  have hend : ∀ v x, 3 ≤ |x - dL| → L ≤ |x| →
      g (v, curlPoint X Y Z z₀ dL (x - dL) 0) = x := by
    intro v x h3 hxL
    obtain ⟨e1, -, -⟩ := hc.eq_of_two_le_abs (x - dL) (by linarith)
    rw [hg.eq_of_notMem v _ ?_, curlPoint_apply_zero, e1]
    · ring
    · intro hmem
      have h1 := hmem.1
      rw [curlPoint_apply_zero, e1, show dL + (x - dL) = x by ring] at h1
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro v _ x _ t ht
    rw [hpt, hpt0, hval v x (w * t) ?_, hval v x 0 h0w]
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw (abs_le.2 ⟨ht.1, ht.2⟩)
  · intro v _ x hx h0
    rw [hpt0, hval v x 0 h0w] at h0
    refine ⟨⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, ?_⟩
    · rintro rfl
      have h1 := hend v (-L) (le_abs.2 (Or.inr (by linarith))) (by rw [abs_neg, abs_of_pos hL])
      rw [hval v (-L) 0 h0w, h0] at h1
      linarith
    · rintro rfl
      have h1 := hend v x (le_abs.2 (Or.inl (by linarith))) (le_abs_self x)
      rw [hval v x 0 h0w, h0] at h1
      linarith
    · have hfun : (fun x' => g (v, !₂[dL + X (x' - dL), Y (x' - dL), z₀ + Z (x' - dL)])) =
          fun x' => (1 - Real.smoothTransition v) * QA x' + Real.smoothTransition v * QB x' := by
        funext x'
        rw [hpt0, hval v x' 0 h0w]
      rw [hfun]
      exact hzero _ (hST v) x h0
  · intro v _ x _ x' _ h0 h0' hZ
    rw [hpt0, hval v x 0 h0w] at h0
    rw [hpt0, hval v x' 0 h0w] at h0'
    exact hsep _ (hST v) x x' h0 h0' hZ

/-! ### The passage -/

/-- A convex combination of two positive numbers is positive. -/
theorem combo_pos {u a b : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - u) * a + u * b := by
  rcases hu.2.lt_or_eq with h | h
  · nlinarith [mul_pos (sub_pos.2 h) ha, mul_nonneg hu.1 hb.le]
  · rw [h]
    simpa using hb

/-- Far from the curl, the first coordinate along the flattened curl with the needle is the
parameter, moved by the place of the tip. -/
theorem IsCurl.needleFst_of_three_le_abs {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ}
    (hc : IsCurl X Y Z sE sW ρ) {sT rf a₁ af w s : ℝ} (hsT : |sT| < 2) (hrf : 0 < rf)
    (hrf1 : 2 * rf ≤ 1) (hw : 0 < w) (hm : 0 < deriv Z sT) (hwr : 2 * w ≤ deriv Z sT * rf)
    (hs : 3 ≤ |s|) : needleFst X Z sT rf a₁ af w s = s - X sT + a₁ := by
  have h1 : 1 ≤ |s - sT| := by
    have := abs_sub_abs_le_abs_sub s sT
    linarith
  have h2 : hill (deriv Z sT * (s - sT) / (2 * w)) = 0 := by
    refine hill_of_one_le_abs ?_
    rw [abs_div, abs_mul, abs_of_pos hm, abs_of_pos (by linarith : (0 : ℝ) < 2 * w),
      le_div_iff₀ (by linarith)]
    nlinarith
  rw [needleFst, flatFst_of_le_abs hrf (by linarith), h2, (hc.eq_of_two_le_abs s (by linarith)).1]
  ring

/-- **The middle leg in the coordinate of the window.**  `σ` and `σ'` are the parameters of the
curl after the two translations which bring the first turning point to `-δ₁` and the second one
to `δ₁`.  The convex combinations of the first coordinates of the two needle configurations
have only simple zeros, and two zeros at heights within `2 w` coincide. -/
theorem IsCurl.middleLeg_window {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (hc : IsCurl X Y Z sE sW ρ)
    {sa sb δf δ₁ rf w dL : ℝ} (hsa : sa < sE - 2 * rf) (hsb : sW + 2 * rf < sb)
    (hZ : StrictMonoOn Z (Icc sa sb)) (hδf : 0 < δf) (hδ : δf < δ₁) (hδ1 : δ₁ < 1)
    (hδa : δ₁ < X sW - X sa) (hδb : δ₁ < X sb - X sE) (hrf : 0 < rf) (hrρ : 2 * rf ≤ ρ)
    (hXE : ∀ s, |s - sE| ≤ 2 * rf → X sW < X s) (hXW : ∀ s, |s - sW| ≤ 2 * rf → X s < X sE)
    (hw : 0 < w) (hwE : 2 * w ≤ deriv Z sE * rf) (hwW : 2 * w ≤ deriv Z sW * rf)
    {σ σ' : ℝ → ℝ} (hσB : ∀ x, |x - dL| ≤ 3 → σ x = x - dL)
    (hσR : ∀ x, 3 ≤ x - dL → 3 ≤ σ x) (hσL : ∀ x, x - dL ≤ -3 → σ x ≤ -3)
    (hσ'B : ∀ x, |x - dL| ≤ 3 → σ' x = x - dL) (hσ'R : ∀ x, 3 ≤ x - dL → 3 ≤ σ' x)
    (hσ'L : ∀ x, x - dL ≤ -3 → σ' x ≤ -3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∀ x, (1 - u) * needleFst X Z sE rf (-δ₁) (-δf) w (σ x) +
        u * needleFst X Z sW rf δ₁ δf w (σ' x) = 0 →
      deriv (fun x => (1 - u) * needleFst X Z sE rf (-δ₁) (-δf) w (σ x) +
        u * needleFst X Z sW rf δ₁ δf w (σ' x)) x ≠ 0) ∧
    ∀ x x', (1 - u) * needleFst X Z sE rf (-δ₁) (-δf) w (σ x) +
        u * needleFst X Z sW rf δ₁ δf w (σ' x) = 0 →
      (1 - u) * needleFst X Z sE rf (-δ₁) (-δf) w (σ x') +
        u * needleFst X Z sW rf δ₁ δf w (σ' x') = 0 →
      |Z (x - dL) - Z (x' - dL)| ≤ 2 * w → x = x' := by
  have hρ1 : ρ < 1 := by linarith [hc.zones.1, hc.zones.2.1, hc.zones.2.2]
  have hrf1 : 2 * rf ≤ 1 := by linarith
  have hxE := abs_le.1 (hc.abs_fst_le sE hc.abs_sE_lt.le)
  have hxW := abs_le.1 (hc.abs_fst_le sW hc.abs_sW_lt.le)
  obtain ⟨hzero, hsep⟩ := hc.middleLeg_zeros hsa hsb hZ hδf hδ hδa hδb hrf hrρ hXE hXW
    (contDiff_bumpCut rf (2 * rf)) (bumpCut_mem_Icc rf (2 * rf))
    (fun σ hσ => bumpCut_of_abs_le hrf.le (by linarith) hσ)
    (fun σ hσ => bumpCut_of_le_abs hrf.le (by linarith) hσ)
    (fun σ hσ => deriv_bumpCut_nonneg hrf.le (by linarith) hσ)
    (fun σ hσ => deriv_bumpCut_nonpos hrf.le (by linarith) hσ) hw hwE hwW hu
  -- the function of the parameter of the curl
  set F : ℝ → ℝ := fun s => (1 - u) * needleFst X Z sE rf (-δ₁) (-δf) w s +
    u * needleFst X Z sW rf δ₁ δf w s with hF
  have hFeq : ∀ s, F s = (1 - u) * ((1 - bumpCut rf (2 * rf) (s - sE)) * (X s - X sE - δ₁) +
      bumpCut rf (2 * rf) (s - sE) * (-δf) + 2 * δf * hill (deriv Z sE * (s - sE) / (2 * w))) +
      u * ((1 - bumpCut rf (2 * rf) (s - sW)) * (X s - X sW + δ₁) +
        bumpCut rf (2 * rf) (s - sW) * δf - 2 * δf * hill (deriv Z sW * (s - sW) / (2 * w))) := by
    intro s
    simp only [hF, needleFst, flatFst]
    ring
  have hFfun : F = fun s => (1 - u) * ((1 - bumpCut rf (2 * rf) (s - sE)) * (X s - X sE - δ₁) +
      bumpCut rf (2 * rf) (s - sE) * (-δf) + 2 * δf * hill (deriv Z sE * (s - sE) / (2 * w))) +
      u * ((1 - bumpCut rf (2 * rf) (s - sW)) * (X s - X sW + δ₁) +
        bumpCut rf (2 * rf) (s - sW) * δf - 2 * δf * hill (deriv Z sW * (s - sW) / (2 * w))) :=
    funext hFeq
  -- a zero lies in the part of the window where the two parameters are `x - dL`
  have hB : ∀ x, (1 - u) * needleFst X Z sE rf (-δ₁) (-δf) w (σ x) +
      u * needleFst X Z sW rf δ₁ δf w (σ' x) = 0 → |x - dL| < 3 := by
    intro x h0
    by_contra h3
    rcases le_abs.1 (not_lt.1 h3) with h4 | h4
    · have e1 := hc.needleFst_of_three_le_abs (a₁ := -δ₁) (af := -δf) (s := σ x) hc.abs_sE_lt
        hrf hrf1 hw hc.deriv_height_pos.1 hwE (le_abs.2 (Or.inl (hσR x h4)))
      have e2 := hc.needleFst_of_three_le_abs (a₁ := δ₁) (af := δf) (s := σ' x) hc.abs_sW_lt
        hrf hrf1 hw hc.deriv_height_pos.2 hwW (le_abs.2 (Or.inl (hσ'R x h4)))
      have := combo_pos hu (a := needleFst X Z sE rf (-δ₁) (-δf) w (σ x))
        (b := needleFst X Z sW rf δ₁ δf w (σ' x)) (by rw [e1]; linarith [hσR x h4])
        (by rw [e2]; linarith [hσ'R x h4])
      linarith
    · have h5 : σ x ≤ -3 := hσL x (by linarith)
      have h6 : σ' x ≤ -3 := hσ'L x (by linarith)
      have e1 := hc.needleFst_of_three_le_abs (a₁ := -δ₁) (af := -δf) (s := σ x) hc.abs_sE_lt
        hrf hrf1 hw hc.deriv_height_pos.1 hwE (le_abs.2 (Or.inr (by linarith)))
      have e2 := hc.needleFst_of_three_le_abs (a₁ := δ₁) (af := δf) (s := σ' x) hc.abs_sW_lt
        hrf hrf1 hw hc.deriv_height_pos.2 hwW (le_abs.2 (Or.inr (by linarith)))
      have := combo_neg hu (a := needleFst X Z sE rf (-δ₁) (-δf) w (σ x))
        (b := needleFst X Z sW rf δ₁ δf w (σ' x))
        (by rw [e1]; linarith) (by rw [e2]; linarith)
      linarith
  have hval : ∀ x, |x - dL| < 3 → (1 - u) * needleFst X Z sE rf (-δ₁) (-δf) w (σ x) +
      u * needleFst X Z sW rf δ₁ δf w (σ' x) = F (x - dL) := by
    intro x hx
    rw [hσB x hx.le, hσ'B x hx.le]
  refine ⟨fun x h0 => ?_, fun x x' h0 h0' hZZ => ?_⟩
  · have hx := hB x h0
    have hev : (fun x => (1 - u) * needleFst X Z sE rf (-δ₁) (-δf) w (σ x) +
        u * needleFst X Z sW rf δ₁ δf w (σ' x)) =ᶠ[nhds x] fun x => F (x - dL) := by
      have hopen : IsOpen {x : ℝ | |x - dL| < 3} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hval y hy
    rw [hev.deriv_eq, deriv_comp_sub_const]
    rw [hval x hx, hFeq] at h0
    have := (hzero (x - dL) h0).2.2
    rwa [← hFfun] at this
  · have hx := hB x h0
    have hx' := hB x' h0'
    rw [hval x hx, hFeq] at h0
    rw [hval x' hx', hFeq] at h0'
    have := hsep (x - dL) (x' - dL) h0 h0' hZZ
    linarith

-- The proof is one long construction (five pushes, two flattenings, three blended legs and
-- eleven groups of clauses) over a large context; it needs more than the default heartbeats.
set_option maxHeartbeats 800000 in
/-- The shears of the passage of a curl through the wall, with what the wall
isotopies and the cup moves ask of them.  The strand is the ribbon of the curl placed at `dL`,
`curlGerm X Y Z z₀ dL (x, w t)`, `|x| ≤ L`, `|t| ≤ 1`.  For every small width `w` there are
three families of shears with support in the box `shearBox R z₀ H'`, `R < L`, `H' < H`, such
that

* `gI` starts at the identity; along each family the profiles do not depend on the height on the
  strand, the first coordinate of the sheared strand has only simple zeros, inside the window,
  and two zeros at heights within `2 w` coincide;
* after `gI` the strand is flat, in the plane `x = -δf`, for `|x - (dL + sE)| ≤ rf`; it meets
  the box of the needle of size `4 w` there in this flat piece only; it has no point on the wall
  at a height within `4 w` of that of the turning point; and `gII` starts at `gI` followed by
  the needle;
* the same with `gIII` at its start, the plane `x = δf` and the second turning point, `gII`
  ending at the start of `gIII` followed by the needle;
* `gIII` ends at a shear which takes the strand to the ribbon of the curl placed at `dR`, up to
  an increasing change `Φ` of the parameter of the window. -/
theorem IsCurl.exists_passage {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (hc : IsCurl X Y Z sE sW ρ)
    {η H L dL dR z₀ : ℝ} (hZ : ∀ s, |Z s| ≤ η) (hηH : η < H) (hL₁ : -L < dL - 3)
    (hdL : dL + 2 < 0) (hdR : 2 < dR) (hL₂ : dR + 3 < L) :
    ∃ R H' δf rf w₁ : ℝ, R < L ∧ H' < H ∧ 0 < δf ∧ 0 < rf ∧ 2 * rf ≤ ρ ∧ 0 < w₁ ∧
      ∀ w : ℝ, 0 < w → w ≤ w₁ → η + 4 * w < H' ∧ 6 * w < deriv Z sE * rf ∧
        6 * w < deriv Z sW * rf ∧
        ∃ (gI gII gIII : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (Φ : ℝ → ℝ),
          IsXShearFamily gI (shearBox R z₀ H') ∧ IsXShearFamily gII (shearBox R z₀ H') ∧
          IsXShearFamily gIII (shearBox R z₀ H') ∧
          IsXShearFamily (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
            needleProfile (-δf) (fun y => deriv Z sE * (y - Y sE) / (2 * w * deriv Y sE))
              (fun _ => 1) (fun z' => heightCut ((z' - (z₀ + Z sE)) / (4 * w))) z.2)
            (shearBox R z₀ H') ∧
          IsXShearFamily (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
            needleProfile δf (fun y => deriv Z sW * (y - Y sW) / (2 * w * deriv Y sW))
              (fun _ => 1) (fun z' => heightCut ((z' - (z₀ + Z sW)) / (4 * w))) z.2)
            (shearBox R z₀ H') ∧
          (∀ g ∈ ({gI, gII, gIII} : Set (ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)),
            (∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-L) L, ∀ t ∈ Icc (-1 : ℝ) 1,
              g (v, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t]) =
                g (v, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL)])) ∧
            (∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-L) L,
              g (v, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL)]) = 0 →
              x ∈ Ioo (-L) L ∧ deriv (fun x' =>
                g (v, !₂[dL + X (x' - dL), Y (x' - dL), z₀ + Z (x' - dL)])) x ≠ 0) ∧
            ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-L) L, ∀ x' ∈ Icc (-L) L,
              g (v, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL)]) = 0 →
              g (v, !₂[dL + X (x' - dL), Y (x' - dL), z₀ + Z (x' - dL)]) = 0 →
              |Z (x - dL) - Z (x' - dL)| ≤ 2 * w → x = x') ∧
          (∀ q, gI (0, q) = q 0) ∧
          (∀ q, gII (0, q) =
            needleProfile (-δf) (fun y => deriv Z sE * (y - Y sE) / (2 * w * deriv Y sE))
              (fun _ => 1) (fun z' => heightCut ((z' - (z₀ + Z sE)) / (4 * w)))
              (xShear (fun q => gI (1, q)) q)) ∧
          (∀ q, gII (1, q) =
            needleProfile δf (fun y => deriv Z sW * (y - Y sW) / (2 * w * deriv Y sW))
              (fun _ => 1) (fun z' => heightCut ((z' - (z₀ + Z sW)) / (4 * w)))
              (xShear (fun q => gIII (0, q)) q)) ∧
          (∀ x, |x - (dL + sE)| ≤ rf → ∀ t ∈ Icc (-1 : ℝ) 1,
            gI (1, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t]) = -δf) ∧
          (∀ x ∈ Icc (-L) L, ∀ t ∈ Icc (-1 : ℝ) 1,
            |gI (1, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t])| ≤ 3 * |-δf| →
            |Y (x - dL) - Y sE| ≤ 6 * w * |deriv Y sE| / deriv Z sE →
            |x - (dL + sE)| < rf) ∧
          (∀ x ∈ Icc (-L) L, ∀ t ∈ Icc (-1 : ℝ) 1,
            gI (1, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t]) = 0 →
            4 * w < |z₀ + Z (x - dL) + w * t - (z₀ + Z sE)|) ∧
          (∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 3 * |-δf| →
            |q 1 - Y sE| ≤ 6 * w * |deriv Y sE| / deriv Z sE → |q 2 - (z₀ + Z sE)| ≤ 12 * w →
            q ∈ shearBox R z₀ H') ∧
          (∀ x, |x - (dL + sW)| ≤ rf → ∀ t ∈ Icc (-1 : ℝ) 1,
            gIII (0, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t]) = δf) ∧
          (∀ x ∈ Icc (-L) L, ∀ t ∈ Icc (-1 : ℝ) 1,
            |gIII (0, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t])| ≤ 3 * |δf| →
            |Y (x - dL) - Y sW| ≤ 6 * w * |deriv Y sW| / deriv Z sW →
            |x - (dL + sW)| < rf) ∧
          (∀ x ∈ Icc (-L) L, ∀ t ∈ Icc (-1 : ℝ) 1,
            gIII (0, !₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + w * t]) = 0 →
            4 * w < |z₀ + Z (x - dL) + w * t - (z₀ + Z sW)|) ∧
          (∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 3 * |δf| →
            |q 1 - Y sW| ≤ 6 * w * |deriv Y sW| / deriv Z sW → |q 2 - (z₀ + Z sW)| ≤ 12 * w →
            q ∈ shearBox R z₀ H') ∧
          StrictMono Φ ∧ Continuous Φ ∧ Φ (-L) = -L ∧ Φ L = L ∧
          ∀ x ∈ Icc (-L) L, ∀ t ∈ Icc (-1 : ℝ) 1,
            xShear (fun q => gIII (1, q)) (curlGerm X Y Z z₀ dL (x, w * t)) =
              curlGerm X Y Z z₀ dR (Φ x, w * t) := by
  obtain ⟨sa, sb, m, rf, δ₀, hsa, hsb, hZm, hm, hm1, hTE, hTW, hrf, hrρ, hvE, hvW, hXE, hXW,
    hδ₀, hδ₀m, hδ₀a, hδ₀b⟩ := hc.exists_passage_params
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hZ 0)
  have hmE := hc.deriv_height_pos.1
  have hmW := hc.deriv_height_pos.2
  have hxE := abs_le.1 (hc.abs_fst_le sE hc.abs_sE_lt.le)
  have hxW := abs_le.1 (hc.abs_fst_le sW hc.abs_sW_lt.le)
  have hsE := abs_lt.1 hc.abs_sE_lt
  have hsW := abs_lt.1 hc.abs_sW_lt
  have hρ1 : ρ < 1 := by linarith [hc.zones.1, hc.zones.2.1, hc.zones.2.2]
  have hzone := hc.zones.2.1
  -- the distances from the wall
  obtain ⟨δ₁, hδ₁, hδ₁le, hδ₁dR⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ δ₁ < dR - 2 :=
    ⟨min δ₀ ((dR - 2) / 2), lt_min hδ₀ (by linarith), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨δf, hδfdef⟩ : ∃ δf : ℝ, δf = δ₁ / 2 := ⟨_, rfl⟩
  have hδf : 0 < δf := by rw [hδfdef]; positivity
  have hδfδ : δf < δ₁ := by rw [hδfdef]; linarith
  have hδ₁1 : δ₁ < 1 := by linarith
  -- the box
  obtain ⟨R, hRL, hR1, hR2⟩ : ∃ R : ℝ, R < L ∧ 3 - dL < R ∧ dR + 3 < R :=
    ⟨(L + max (3 - dL) (dR + 3)) / 2, by linarith [max_lt (by linarith : 3 - dL < L) hL₂],
      by linarith [le_max_left (3 - dL) (dR + 3), max_lt (by linarith : 3 - dL < L) hL₂],
      by linarith [le_max_right (3 - dL) (dR + 3), max_lt (by linarith : 3 - dL < L) hL₂]⟩
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = η + (H - η) / 3 := ⟨_, rfl⟩
  obtain ⟨H', hH'def⟩ : ∃ H' : ℝ, H' = η + 2 * (H - η) / 3 := ⟨_, rfl⟩
  have hh : 0 ≤ h := by rw [hhdef]; linarith
  have hhH' : h < H' := by rw [hhdef, hH'def]; linarith
  have hH'H : H' < H := by rw [hH'def]; linarith
  have hγ : 0 < Z sW - Z sE :=
    sub_pos.2 (hZm ⟨by linarith, by linarith [hc.sE_lt_sW]⟩ ⟨by linarith [hc.sE_lt_sW], by linarith⟩
      hc.sE_lt_sW)
  -- the widths
  obtain ⟨w₁, hw₁, hw₁a, hw₁b, hw₁c, hw₁d⟩ : ∃ w₁ : ℝ, 0 < w₁ ∧ w₁ ≤ (H - η) / 36 ∧
      w₁ ≤ (Z sW - Z sE) / 6 ∧ w₁ ≤ deriv Z sE * rf / 7 ∧ w₁ ≤ deriv Z sW * rf / 7 :=
    ⟨min (min ((H - η) / 36) ((Z sW - Z sE) / 6))
      (min (deriv Z sE * rf / 7) (deriv Z sW * rf / 7)),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the translations
  obtain ⟨Φ₁, hΦ₁, hΦ₁', hΦ₁id, hΦ₁D⟩ := exists_translationPush (a₀ := -R) (a₁ := dL - 3)
    (b₀ := dL + 3) (b₁ := R) (D := -δ₁ - X sE - dL) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨Φ₄, hΦ₄, hΦ₄', hΦ₄id, hΦ₄D⟩ := exists_translationPush (a₀ := -R) (a₁ := dL - 3)
    (b₀ := dL + 3) (b₁ := R) (D := δ₁ - X sW - dL) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨Φ₅, hΦ₅, hΦ₅', hΦ₅id, hΦ₅D⟩ := exists_translationPush (a₀ := -R) (a₁ := dL - 3)
    (b₀ := dL + 3) (b₁ := R) (D := dR - dL) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  -- the flattenings
  obtain ⟨ΦE, hΦE, hΦE', hΦEid, hΦED⟩ := exists_translationPush (a₀ := -δ₁ - m)
    (a₁ := -δ₁ - m / 4) (b₀ := -δ₁) (b₁ := -δ₁ + m) (D := m / 2) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨ΦW, hΦW, hΦW', hΦWid, hΦWD⟩ := exists_translationPush (a₀ := δ₁ - m) (a₁ := δ₁)
    (b₀ := δ₁ + m / 4) (b₁ := δ₁ + m) (D := -(m / 2)) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hidR : ∀ {Φ : ℝ → ℝ}, (∀ x, x ≤ -R ∨ R ≤ x → Φ x = x) → ∀ x, R ≤ |x| → Φ x = x := by
    intro Φ hΦ x hx
    rcases le_abs.1 hx with h1 | h1
    · exact hΦ x (Or.inr h1)
    · exact hΦ x (Or.inl (by linarith))
  have hΦER : ∀ x, R ≤ |x| → ΦE x = x := by
    intro x hx
    rcases le_abs.1 hx with h1 | h1
    · exact hΦEid x (Or.inr (by linarith))
    · exact hΦEid x (Or.inl (by linarith))
  have hΦWR : ∀ x, R ≤ |x| → ΦW x = x := by
    intro x hx
    rcases le_abs.1 hx with h1 | h1
    · exact hΦWid x (Or.inr (by linarith))
    · exact hΦWid x (Or.inl (by linarith))
  have hΦEC : ∀ σ, |σ| ≤ 2 * rf →
      ΦE (-δ₁ + (X (sE + σ) - X sE)) = -δ₁ + (X (sE + σ) - X sE) + m / 2 := by
    intro σ hσ
    have h1 := (hXE (sE + σ) (by rwa [add_sub_cancel_left])).2
    have h2 := hc.fst_le_fst_sE (s := sE + σ) (by linarith [(abs_le.1 hσ).2])
    exact hΦED _ ⟨by linarith, by linarith⟩
  have hΦEid' : ∀ x, m ≤ |x - -δ₁| → ΦE x = x := by
    intro x hx
    rcases le_abs.1 hx with h1 | h1
    · exact hΦEid x (Or.inr (by linarith))
    · exact hΦEid x (Or.inl (by linarith))
  have hΦWC : ∀ σ, |σ| ≤ 2 * rf →
      ΦW (δ₁ + (X (sW + σ) - X sW)) = δ₁ + (X (sW + σ) - X sW) + -(m / 2) := by
    intro σ hσ
    have h1 := (hXW (sW + σ) (by rwa [add_sub_cancel_left])).2
    have h2 := hc.fst_sW_le_fst (s := sW + σ) (by linarith [(abs_le.1 hσ).1])
    exact hΦWD _ ⟨by linarith, by linarith⟩
  have hΦWid' : ∀ x, m ≤ |x - δ₁| → ΦW x = x := by
    intro x hx
    rcases le_abs.1 hx with h1 | h1
    · exact hΦWid x (Or.inr (by linarith))
    · exact hΦWid x (Or.inl (by linarith))
  have hBE : ∀ σ, |σ| ≤ 2 * rf → (-δf - -δ₁ + X sE - X (sE + σ)) / (m / 2) ∈ Icc (0 : ℝ) 1 := by
    intro σ hσ
    have h1 := (hXE (sE + σ) (by rwa [add_sub_cancel_left])).2
    have h2 := hc.fst_le_fst_sE (s := sE + σ) (by linarith [(abs_le.1 hσ).2])
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hBW : ∀ σ, |σ| ≤ 2 * rf → (δf - δ₁ + X sW - X (sW + σ)) / -(m / 2) ∈ Icc (0 : ℝ) 1 := by
    intro σ hσ
    have h1 := (hXW (sW + σ) (by rwa [add_sub_cancel_left])).2
    have h2 := hc.fst_sW_le_fst (s := sW + σ) (by linarith [(abs_le.1 hσ).1])
    rw [div_neg, ← neg_div]
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  refine ⟨R, H', δf, rf, w₁, hRL, hH'H, hδf, hrf, hrρ, hw₁, fun w hw hww => ?_⟩
  refine ⟨by rw [hH'def]; linarith, by linarith, by linarith, ?_⟩
  have hηw : η + w ≤ h := by rw [hhdef]; linarith
  have hvmE : 2 * rf * |deriv Y sE| ≤ m := by linarith
  have hvmW : 2 * rf * |deriv Y sW| ≤ m := by linarith
  have hamE : |-δ₁| + 3 * |-δf| ≤ m := by
    rw [abs_neg, abs_neg, abs_of_pos hδ₁, abs_of_pos hδf, hδfdef]
    linarith
  have hamW : |δ₁| + 3 * |δf| ≤ m := by
    rw [abs_of_pos hδ₁, abs_of_pos hδf, hδfdef]
    linarith
  -- the parameters of the curl after the translations
  have hσ₁B : ∀ x, |x - dL| ≤ 3 → Φ₁ x - (-δ₁ - X sE) = x - dL := by
    intro x hx
    rw [hΦ₁D x ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩]
    ring
  have hσ₄B : ∀ x, |x - dL| ≤ 3 → Φ₄ x - (δ₁ - X sW) = x - dL := by
    intro x hx
    rw [hΦ₄D x ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩]
    ring
  have hσ₅B : ∀ x, |x - dL| ≤ 3 → Φ₅ x - dR = x - dL := by
    intro x hx
    rw [hΦ₅D x ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩]
    ring
  have hm₁ := strictMono_of_deriv_pos hΦ₁'
  have hm₄ := strictMono_of_deriv_pos hΦ₄'
  have hm₅ := strictMono_of_deriv_pos hΦ₅'
  have hσ₁R : ∀ x, 3 ≤ x - dL → 3 ≤ Φ₁ x - (-δ₁ - X sE) := by
    intro x hx
    have h1 : Φ₁ (dL + 3) ≤ Φ₁ x := hm₁.monotone (by linarith)
    rw [hΦ₁D (dL + 3) ⟨by linarith, le_rfl⟩] at h1
    linarith
  have hσ₁L : ∀ x, x - dL ≤ -3 → Φ₁ x - (-δ₁ - X sE) ≤ -3 := by
    intro x hx
    have h1 : Φ₁ x ≤ Φ₁ (dL - 3) := hm₁.monotone (by linarith)
    rw [hΦ₁D (dL - 3) ⟨le_rfl, by linarith⟩] at h1
    linarith
  have hσ₄R : ∀ x, 3 ≤ x - dL → 3 ≤ Φ₄ x - (δ₁ - X sW) := by
    intro x hx
    have h1 : Φ₄ (dL + 3) ≤ Φ₄ x := hm₄.monotone (by linarith)
    rw [hΦ₄D (dL + 3) ⟨by linarith, le_rfl⟩] at h1
    linarith
  have hσ₄L : ∀ x, x - dL ≤ -3 → Φ₄ x - (δ₁ - X sW) ≤ -3 := by
    intro x hx
    have h1 : Φ₄ x ≤ Φ₄ (dL - 3) := hm₄.monotone (by linarith)
    rw [hΦ₄D (dL - 3) ⟨le_rfl, by linarith⟩] at h1
    linarith
  -- the strand at the two tips
  have hE := fun x τ (hτ : |τ| ≤ w) => hc.tipFlat_curlPoint hTE (z₀ := z₀) (dL := dL)
    (a₁ := -δ₁) (af := -δf) (C := m / 2) hZ hh hhH' hηw hm₁ hΦ₁D hrf hrρ hvmE (by linarith)
    hΦEC hΦEid' hw (by linarith) (neg_ne_zero.2 hδf.ne') hamE x τ hτ
  have hW := fun x τ (hτ : |τ| ≤ w) => hc.tipFlat_curlPoint hTW (z₀ := z₀) (dL := dL)
    (a₁ := δ₁) (af := δf) (C := -(m / 2)) hZ hh hhH' hηw hm₄ hΦ₄D hrf hrρ hvmW (by linarith)
    hΦWC hΦWid' hw (by linarith) hδf.ne' hamW x τ hτ
  have h5 := fun x τ (hτ : |τ| ≤ w) => hc.xShear_blendProfile_boxCoeff_curlPoint (z₀ := z₀)
    hZ hh hhH' hm₅ hΦ₅D x τ (by linarith)
  -- the families of shears
  have hK1 := isXShearFamily_boxCoeff (z₀ := z₀) hΦ₁ hΦ₁' (hidR hΦ₁id) hh hhH'
  have hK4 := isXShearFamily_boxCoeff (z₀ := z₀) hΦ₄ hΦ₄' (hidR hΦ₄id) hh hhH'
  have hK5 := isXShearFamily_boxCoeff (z₀ := z₀) hΦ₅ hΦ₅' (hidR hΦ₅id) hh hhH'
  have hKFE := isXShearFamily_flatCoeff (Y := Y) (z₀ := z₀) hc.contDiff_fst hΦE hΦE' hΦER hrf
    hBE (hc.abs_snd_le sE) hTE.deriv_snd_ne (by linarith) hh hhH'
  have hKFW := isXShearFamily_flatCoeff (Y := Y) (z₀ := z₀) hc.contDiff_fst hΦW hΦW' hΦWR hrf
    hBW (hc.abs_snd_le sW) hTW.deriv_snd_ne (by linarith) hh hhH'
  have hrvE : rf * |deriv Y sE| ≤ 1 / 4 := by linarith
  have hrvW : rf * |deriv Y sW| ≤ 1 / 4 := by linarith
  have hwvE : 6 * w * |deriv Y sE| / deriv Z sE ≤ 1 / 2 := by
    rw [div_le_iff₀ hmE]
    have h1 : w * |deriv Y sE| ≤ deriv Z sE * rf / 7 * |deriv Y sE| :=
      mul_le_mul_of_nonneg_right (hww.trans hw₁c) (abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left hrvE hmE.le
    linarith [h1, h2, hmE]
  have hwvW : 6 * w * |deriv Y sW| / deriv Z sW ≤ 1 / 2 := by
    rw [div_le_iff₀ hmW]
    have h1 : w * |deriv Y sW| ≤ deriv Z sW * rf / 7 * |deriv Y sW| :=
      mul_le_mul_of_nonneg_right (hww.trans hw₁d) (abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left hrvW hmW.le
    linarith [h1, h2, hmW]
  have hKNE : IsXShearFamily (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      needleProfile (-δf) (fun y => deriv Z sE * (y - Y sE) / (2 * w * deriv Y sE))
        (fun _ => 1) (fun z' => heightCut ((z' - (z₀ + Z sE)) / (4 * w))) z.2)
      (shearBox R z₀ H') := by
    refine isXShearFamily_needleProfile_heightCut (neg_ne_zero.2 hδf.ne') ?_ hw hmE
      hTE.deriv_snd_ne ?_ ?_
    · rw [abs_neg, abs_of_pos hδf]
      linarith
    · have h1 : 2 * w * |deriv Y sE| / deriv Z sE ≤ 6 * w * |deriv Y sE| / deriv Z sE :=
        div_le_div_of_nonneg_right
          (by have := mul_nonneg hw.le (abs_nonneg (deriv Y sE)); linarith) hmE.le
      linarith [hc.abs_snd_le sE]
    · rw [add_sub_cancel_left, hH'def]
      linarith [hZ sE]
  have hKNW : IsXShearFamily (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      needleProfile δf (fun y => deriv Z sW * (y - Y sW) / (2 * w * deriv Y sW))
        (fun _ => 1) (fun z' => heightCut ((z' - (z₀ + Z sW)) / (4 * w))) z.2)
      (shearBox R z₀ H') := by
    refine isXShearFamily_needleProfile_heightCut hδf.ne' ?_ hw hmW hTW.deriv_snd_ne ?_ ?_
    · rw [abs_of_pos hδf]
      linarith
    · have h1 : 2 * w * |deriv Y sW| / deriv Z sW ≤ 6 * w * |deriv Y sW| / deriv Z sW :=
        div_le_div_of_nonneg_right
          (by have := mul_nonneg hw.le (abs_nonneg (deriv Y sW)); linarith) hmW.le
      linarith [hc.abs_snd_le sW]
    · rw [add_sub_cancel_left, hH'def]
      linarith [hZ sW]
  -- the configurations
  obtain ⟨G₁, hG₁⟩ : ∃ G : EuclideanSpace ℝ (Fin 3) → ℝ,
      G = tipFlat X Y sE rf (-δf - -δ₁) (m / 2) z₀ h H' Φ₁ ΦE := ⟨_, rfl⟩
  obtain ⟨G₄, hG₄⟩ : ∃ G : EuclideanSpace ℝ (Fin 3) → ℝ,
      G = tipFlat X Y sW rf (δf - δ₁) (-(m / 2)) z₀ h H' Φ₄ ΦW := ⟨_, rfl⟩
  have hKG₁ : IsXShearFamily (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => G₁ z.2)
      (shearBox R z₀ H') := by
    rw [hG₁]
    exact hK1.comp hKFE
  have hKG₄ : IsXShearFamily (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => G₄ z.2)
      (shearBox R z₀ H') := by
    rw [hG₄]
    exact hK4.comp hKFW
  have hST01 : ∀ v : ℝ, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  obtain ⟨gI, hgIK, hgI⟩ : ∃ g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ,
      IsXShearFamily g (shearBox R z₀ H') ∧ ∀ v q, g (v, q) =
        (1 - Real.smoothTransition v) * q 0 + Real.smoothTransition v * G₁ q :=
    ⟨_, (isXShearFamily_id hKG₁.isCompact).convex hKG₁ Real.smoothTransition.contDiff hST01,
      fun _ _ => rfl⟩
  obtain ⟨gII, hgIIK, hgII⟩ : ∃ g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ,
      IsXShearFamily g (shearBox R z₀ H') ∧ ∀ v q, g (v, q) =
        (1 - Real.smoothTransition v) *
          needleProfile (-δf) (fun y => deriv Z sE * (y - Y sE) / (2 * w * deriv Y sE))
            (fun _ => 1) (fun z' => heightCut ((z' - (z₀ + Z sE)) / (4 * w))) (xShear G₁ q) +
        Real.smoothTransition v *
          needleProfile δf (fun y => deriv Z sW * (y - Y sW) / (2 * w * deriv Y sW))
            (fun _ => 1) (fun z' => heightCut ((z' - (z₀ + Z sW)) / (4 * w))) (xShear G₄ q) :=
    ⟨_, (hKG₁.comp hKNE).convex (hKG₄.comp hKNW) Real.smoothTransition.contDiff hST01,
      fun _ _ => rfl⟩
  obtain ⟨gIII, hgIIIK, hgIII⟩ : ∃ g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ,
      IsXShearFamily g (shearBox R z₀ H') ∧ ∀ v q, g (v, q) =
        (1 - Real.smoothTransition v) * G₄ q +
          Real.smoothTransition v * blendProfile Φ₅ (boxCoeff z₀ h H') q :=
    ⟨_, hKG₄.convex hK5 Real.smoothTransition.contDiff hST01, fun _ _ => rfl⟩
  -- the values at the ends of the legs
  have hgI0 : ∀ q, gI (0, q) = q 0 := fun q => by
    rw [hgI, Real.smoothTransition.zero]
    ring
  have hgI1 : ∀ q, gI (1, q) = G₁ q := fun q => by
    rw [hgI, Real.smoothTransition.one]
    ring
  have hgIII0 : ∀ q, gIII (0, q) = G₄ q := fun q => by
    rw [hgIII, Real.smoothTransition.zero]
    ring
  have hgIII1 : ∀ q, gIII (1, q) = blendProfile Φ₅ (boxCoeff z₀ h H') q := fun q => by
    rw [hgIII, Real.smoothTransition.one]
    ring
  have hfI1 : (fun q => gI (1, q)) = G₁ := funext hgI1
  have hfIII0 : (fun q => gIII (0, q)) = G₄ := funext hgIII0
  have hfIII1 : (fun q => gIII (1, q)) = blendProfile Φ₅ (boxCoeff z₀ h H') := funext hgIII1
  -- the strand under the configurations
  have hA1 : ∀ x τ, |τ| ≤ w → G₁ (curlPoint X Y Z z₀ dL (x - dL) τ) =
      flatFst X sE rf (-δ₁) (-δf) (Φ₁ x - (-δ₁ - X sE)) := fun x τ hτ => by
    rw [hG₁]
    exact (hE x τ hτ).1
  have hA4 : ∀ x τ, |τ| ≤ w → G₄ (curlPoint X Y Z z₀ dL (x - dL) τ) =
      flatFst X sW rf δ₁ δf (Φ₄ x - (δ₁ - X sW)) := fun x τ hτ => by
    rw [hG₄]
    exact (hW x τ hτ).1
  have hA5 : ∀ x τ, |τ| ≤ w → blendProfile Φ₅ (boxCoeff z₀ h H')
      (curlPoint X Y Z z₀ dL (x - dL) τ) = dR + X (Φ₅ x - dR) := fun x τ hτ => by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (h5 x τ hτ)
    simp only [xShear_apply_zero, curlPoint_apply_zero] at h1
    rw [h1]
    ring_nf
  have hpt : ∀ x τ, (!₂[dL + X (x - dL), Y (x - dL), z₀ + Z (x - dL) + τ] :
      EuclideanSpace ℝ (Fin 3)) = curlPoint X Y Z z₀ dL (x - dL) τ := fun _ _ => rfl
  have hwt : ∀ t ∈ Icc (-1 : ℝ) 1, |w * t| ≤ w := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.2 ⟨ht.1, ht.2⟩)
  have hdLL : dL + 3 < L := by linarith
  -- the zeros of the three legs
  have hσ₁c : ContDiff ℝ ∞ fun x => Φ₁ x - (-δ₁ - X sE) := hΦ₁.sub contDiff_const
  have hσ₄c : ContDiff ℝ ∞ fun x => Φ₄ x - (δ₁ - X sW) := hΦ₄.sub contDiff_const
  have hσ₅c : ContDiff ℝ ∞ fun x => Φ₅ x - dR := hΦ₅.sub contDiff_const
  have hσ₁d : ∀ x, 0 < deriv (fun x => Φ₁ x - (-δ₁ - X sE)) x := fun x => by
    rw [deriv_sub_const]
    exact hΦ₁' x
  have hσ₄d : ∀ x, 0 < deriv (fun x => Φ₄ x - (δ₁ - X sW)) x := fun x => by
    rw [deriv_sub_const]
    exact hΦ₄' x
  have hσ₅d : ∀ x, 0 < deriv (fun x => Φ₅ x - dR) x := fun x => by
    rw [deriv_sub_const]
    exact hΦ₅' x
  have hsa' : sa < sE := by linarith
  have hsb' : sW < sb := by linarith
  have hlegI := fun u (hu : u ∈ Icc (0 : ℝ) 1) => hc.firstLeg_zeros (dL := dL) (δf := δf) hdL
    hsa' hsb' hZm hδf hδ₁ hδ₁1 (by linarith) hrf hrρ hσ₁c hσ₁d hσ₁B hu
  have hlegIII := fun u (hu : u ∈ Icc (0 : ℝ) 1) => hc.lastLeg_zeros (dL := dL) (δf := δf) hdR
    hsa' hsb' hZm hδf hδ₁ hδ₁1 (by linarith) hrf hrρ hσ₄c hσ₄d hσ₄B hσ₅c hσ₅d hσ₅B hu
  have hlegII := fun u (hu : u ∈ Icc (0 : ℝ) 1) => hc.middleLeg_window (dL := dL) hsa hsb hZm
    hδf hδfδ hδ₁1 (by linarith) (by linarith) hrf hrρ (fun s hs => (hXE s hs).1)
    (fun s hs => (hXW s hs).1) hw (by linarith) (by linarith) hσ₁B hσ₁R hσ₁L hσ₄B hσ₄R hσ₄L hu
  have hclI := hc.leg_clauses hgIK hRL hL₁ hdLL hw.le hgI
    (QA := fun x => dL + X (x - dL)) (fun x τ _ => curlPoint_apply_zero X Y Z z₀ dL (x - dL) τ)
    hA1 (fun u hu x h0 => ((hlegI u hu).1 x h0).ne')
    (fun u hu x x' h0 h0' _ => (hlegI u hu).2.1 x x' h0 h0')
  have hclII := hc.leg_clauses hgIIK hRL hL₁ hdLL hw.le hgII
    (fun x τ hτ => by rw [hG₁]; exact (hE x τ hτ).2.1)
    (fun x τ hτ => by rw [hG₄]; exact (hW x τ hτ).2.1)
    (fun u hu => (hlegII u hu).1) (fun u hu => (hlegII u hu).2)
  have hclIII := hc.leg_clauses hgIIIK hRL hL₁ hdLL hw.le hgIII hA4 hA5
    (fun u hu x h0 => ((hlegIII u hu).1 x h0).ne')
    (fun u hu x x' h0 h0' _ => (hlegIII u hu).2.1 x x' h0 h0')
  refine ⟨gI, gII, gIII, Φ₅, hgIK, hgIIK, hgIIIK, hKNE, hKNW, ?_, hgI0, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, hm₅, hΦ₅.continuous, hΦ₅id _ (Or.inl (by linarith)),
    hΦ₅id _ (Or.inr hRL.le), ?_⟩
  · -- the three legs
    rintro g (rfl | rfl | rfl)
    · exact hclI
    · exact hclII
    · exact hclIII
  · -- the middle leg starts at the first needle
    intro q
    rw [hfI1, hgII, Real.smoothTransition.zero]
    ring
  · -- the middle leg ends at the second needle
    intro q
    rw [hfIII0, hgII, Real.smoothTransition.one]
    ring
  · -- the flat piece at the first turning point
    intro x hx t ht
    rw [hpt, hgI1, hA1 x _ (hwt t ht), hσ₁B x (by
      have := abs_le.1 hx
      rw [abs_le]
      constructor <;> linarith)]
    exact flatFst_of_abs_le hrf (by rwa [show x - dL - sE = x - (dL + sE) by ring])
  · -- the box of the first needle
    intro x _ t ht h0 h1
    rw [hpt, hgI1, hA1 x _ (hwt t ht)] at h0
    rw [(hE x _ (hwt t ht)).2.2.1] at h1
    have h2 := hTE.abs_sub_lt_of_mem_needleBox hrf hrρ hvmE (by linarith) hamE h0 h1
    have h3 : |x - dL| ≤ 3 := by
      by_contra h3
      rcases le_abs.1 (not_le.1 h3).le with h4 | h4
      · have := hσ₁R x h4
        have := abs_lt.1 h2
        linarith
      · have := hσ₁L x (by linarith)
        have := abs_lt.1 h2
        linarith
    rw [hσ₁B x h3] at h2
    rwa [show x - (dL + sE) = x - dL - sE by ring]
  · -- the gap at the first needle
    intro x _ t ht h0
    rw [hpt, hgI1, hA1 x _ (hwt t ht)] at h0
    have h1 := (hlegI 0 ⟨le_rfl, zero_le_one⟩).2.2 x h0
    have h2 : -w ≤ w * t := by
      have := mul_le_mul_of_nonneg_left ht.1 hw.le
      linarith
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith
  · -- the box of the first needle lies in the box of the shears
    intro q h0 h1 h2
    rw [abs_neg, abs_of_pos hδf] at h0
    refine ⟨by linarith, ?_, ?_⟩
    · have h3 : |q 1| ≤ |q 1 - Y sE| + |Y sE| := by
        have := abs_add_le (q 1 - Y sE) (Y sE)
        rwa [sub_add_cancel] at this
      linarith [hc.abs_snd_le sE]
    · have h3 : |q 2 - z₀| ≤ |q 2 - (z₀ + Z sE)| + |Z sE| := by
        have := abs_add_le (q 2 - (z₀ + Z sE)) (Z sE)
        rwa [show q 2 - (z₀ + Z sE) + Z sE = q 2 - z₀ by ring] at this
      rw [hH'def]
      linarith [hZ sE]
  · -- the flat piece at the second turning point
    intro x hx t ht
    rw [hpt, hgIII0, hA4 x _ (hwt t ht), hσ₄B x (by
      have := abs_le.1 hx
      rw [abs_le]
      constructor <;> linarith)]
    exact flatFst_of_abs_le hrf (by rwa [show x - dL - sW = x - (dL + sW) by ring])
  · -- the box of the second needle
    intro x _ t ht h0 h1
    rw [hpt, hgIII0, hA4 x _ (hwt t ht)] at h0
    rw [(hW x _ (hwt t ht)).2.2.1] at h1
    have h2 := hTW.abs_sub_lt_of_mem_needleBox hrf hrρ hvmW (by linarith) hamW h0 h1
    have h3 : |x - dL| ≤ 3 := by
      by_contra h3
      rcases le_abs.1 (not_le.1 h3).le with h4 | h4
      · have := hσ₄R x h4
        have := abs_lt.1 h2
        linarith
      · have := hσ₄L x (by linarith)
        have := abs_lt.1 h2
        linarith
    rw [hσ₄B x h3] at h2
    rwa [show x - (dL + sW) = x - dL - sW by ring]
  · -- the gap at the second needle
    intro x _ t ht h0
    rw [hpt, hgIII0, hA4 x _ (hwt t ht)] at h0
    have h1 := (hlegIII 0 ⟨le_rfl, zero_le_one⟩).2.2 x h0
    have h2 : w * t ≤ w := by
      have := mul_le_mul_of_nonneg_left ht.2 hw.le
      linarith
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    linarith
  · -- the box of the second needle lies in the box of the shears
    intro q h0 h1 h2
    rw [abs_of_pos hδf] at h0
    refine ⟨by linarith, ?_, ?_⟩
    · have h3 : |q 1| ≤ |q 1 - Y sW| + |Y sW| := by
        have := abs_add_le (q 1 - Y sW) (Y sW)
        rwa [sub_add_cancel] at this
      linarith [hc.abs_snd_le sW]
    · have h3 : |q 2 - z₀| ≤ |q 2 - (z₀ + Z sW)| + |Z sW| := by
        have := abs_add_le (q 2 - (z₀ + Z sW)) (Z sW)
        rwa [show q 2 - (z₀ + Z sW) + Z sW = q 2 - z₀ by ring] at this
      rw [hH'def]
      linarith [hZ sW]
  · -- the end of the passage
    intro x _ t ht
    rw [hfIII1, curlGerm_eq_curlPoint, curlGerm_eq_curlPoint, h5 x _ (hwt t ht),
      show dL + (dR - dL) = dR by ring]

end Skein.KRel
