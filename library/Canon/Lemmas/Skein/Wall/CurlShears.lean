/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TwistCurl
import Canon.Lemmas.Skein.Wall.XShear

/-!
# The shears which move a curl through the wall

A curl (`Skein.KRel.IsCurl`) is moved through the wall `x = 0` of a wall chart by shears along
the first coordinate: translations of the curl, which are blends of the identity and of a
diffeomorphism of the line; flattenings of the curl near a turning point, which make the ribbon
a piece of a plane parallel to the wall; and needles (`Skein.KRel.needleProfile`), which push
the flat piece through the wall.  This file defines the profiles of these shears and computes
them along the curl.

## Main definitions

* `Skein.KRel.bumpCut a b`: the even cut-off which is `1` on `[-a, a]` and `0` outside
  `(-b, b)`.
* `Skein.KRel.blendProfile Φ B`: the profile `(1 - B (y, z)) x + B (y, z) Φ x` of a blend.
* `Skein.KRel.shearBox R z₀ H`: the box `|x| ≤ R`, `|y| ≤ 3/2`, `|z - z₀| ≤ H` which contains
  the supports of the shears.
* `Skein.KRel.curlPoint X Y Z z₀ d s τ`: the point at the height `τ` of the transversal at the
  parameter `s` of the curl placed at `d`.
* `Skein.KRel.boxCoeff`, `Skein.KRel.flatCoeff`: the coefficients of the translations and of
  the flattenings.
* `Skein.KRel.IsTip X Y Z sT ρ m`: the properties of a turning point of a curl which the
  flattening and the needle use.
* `Skein.KRel.flatFst`, `Skein.KRel.needleFst`: the first coordinate along the flattened curve,
  without and with the needle.

## Main results

* `Skein.KRel.isXShearFamily_blendProfile`: blends are shears with support in the box.
* `Skein.KRel.IsCurl.xShear_blendProfile_boxCoeff_curlPoint`: a translation takes the curl to
  the curl at another place, up to a change of the parameter.
* `Skein.KRel.IsTip.blendProfile_flatCoeff_curlPoint`: the first coordinate along the flattened
  curl.
* `Skein.KRel.IsTip.needleProfile_flat_curlPoint`: the first coordinate along the flattened curl
  with the needle.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.KRel

/-! ### Cut-offs -/

/-- The even cut-off which is `1` on `[-a, a]` and `0` outside `(-b, b)`, for `0 ≤ a < b`. -/
def bumpCut (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((b * b - x * x) / (b * b - a * a))

/-- The cut-off is smooth. -/
theorem contDiff_bumpCut (a b : ℝ) : ContDiff ℝ ∞ (bumpCut a b) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.mul contDiff_id)).div_const _)

/-- The cut-off takes its values in `[0, 1]`. -/
theorem bumpCut_mem_Icc (a b x : ℝ) : bumpCut a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off is `1` on `[-a, a]`. -/
theorem bumpCut_of_abs_le {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : |x| ≤ a) :
    bumpCut a b x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : 0 < b * b - a * a := by nlinarith
  have h2 : x * x ≤ a * a := by
    have := mul_le_mul hx hx (abs_nonneg x) ha
    rwa [abs_mul_abs_self] at this
  rw [le_div_iff₀ h1]
  linarith

/-- The cut-off vanishes outside `(-b, b)`. -/
theorem bumpCut_of_le_abs {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : b ≤ |x|) :
    bumpCut a b x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 0 < b * b - a * a := by nlinarith
  have h2 : b * b ≤ x * x := by
    have := mul_le_mul hx hx (ha.trans hab.le) (abs_nonneg x)
    rwa [abs_mul_abs_self] at this
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le

/-- The derivative of the cut-off. -/
theorem deriv_bumpCut (a b x : ℝ) :
    deriv (bumpCut a b) x =
      deriv Real.smoothTransition ((b * b - x * x) / (b * b - a * a)) *
        (-(2 * x) / (b * b - a * a)) := by
  have h1 : HasDerivAt (fun x : ℝ => (b * b - x * x) / (b * b - a * a))
      (-(1 * x + x * 1) / (b * b - a * a)) x :=
    (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_sub (b * b)).div_const _
  have h2 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((b * b - x * x) / (b * b - a * a)))
      ((b * b - x * x) / (b * b - a * a)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have h3 := h2.comp x h1
  have h4 : (Real.smoothTransition ∘ fun x : ℝ => (b * b - x * x) / (b * b - a * a)) =
      bumpCut a b := rfl
  rw [h4] at h3
  rw [h3.deriv]
  ring

/-- The cut-off increases on the left of the origin. -/
theorem deriv_bumpCut_nonneg {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : x ≤ 0) :
    0 ≤ deriv (bumpCut a b) x := by
  rw [deriv_bumpCut]
  have h1 : 0 < b * b - a * a := by nlinarith
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
    (div_nonneg (by linarith) h1.le)

/-- The cut-off decreases on the right of the origin. -/
theorem deriv_bumpCut_nonpos {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : 0 ≤ x) :
    deriv (bumpCut a b) x ≤ 0 := by
  rw [deriv_bumpCut]
  have h1 : 0 < b * b - a * a := by nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)

/-! ### Blends -/

/-- The profile of a *blend*: the convex combination `(1 - B (y, z)) x + B (y, z) Φ x` of the
identity and of a map `Φ` of the line, with a coefficient depending on the last two
coordinates. -/
def blendProfile (Φ : ℝ → ℝ) (B : ℝ × ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - B (q 1, q 2)) * q 0 + B (q 1, q 2) * Φ (q 0)

section Blend

variable {Φ : ℝ → ℝ} {B : ℝ × ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 3)}

/-- Where the coefficient vanishes the blend is the identity. -/
theorem blendProfile_of_coeff_eq_zero (h : B (q 1, q 2) = 0) : blendProfile Φ B q = q 0 := by
  simp [blendProfile, h]

/-- Where the coefficient is `1` the blend is the map of the line. -/
theorem blendProfile_of_coeff_eq_one (h : B (q 1, q 2) = 1) : blendProfile Φ B q = Φ (q 0) := by
  simp [blendProfile, h]

/-- At a fixed point of the map of the line the blend is the identity. -/
theorem blendProfile_of_eq_self (h : Φ (q 0) = q 0) : blendProfile Φ B q = q 0 := by
  rw [blendProfile, h]
  ring

/-- Where the map of the line is the translation by `C` the blend is the translation by the
coefficient times `C`. -/
theorem blendProfile_of_eq_add {C : ℝ} (h : Φ (q 0) = q 0 + C) :
    blendProfile Φ B q = q 0 + B (q 1, q 2) * C := by
  rw [blendProfile, h]
  ring

end Blend

/-- The box `|x| ≤ R`, `|y| ≤ 3/2`, `|z - z₀| ≤ H` of `ℝ³`. -/
def shearBox (R z₀ H : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0| ≤ R ∧ |q 1| ≤ 3 / 2 ∧ |q 2 - z₀| ≤ H}

/-- **Blends are shears.**  Let `Φ` be an increasing diffeomorphism of the line which is the
identity outside `[-R, R]`, and `B` a smooth function with values in `[0, 1]` which vanishes
outside the rectangle `|y| ≤ 3/2`, `|z - z₀| ≤ H`.  The blend of `Φ` with the coefficient `B` is
a (constant) family of shears with support in the box. -/
theorem isXShearFamily_blendProfile {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ' : ∀ x, 0 < deriv Φ x) {R : ℝ}
    (hΦR : ∀ x, R ≤ |x| → Φ x = x) {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ ∞ B)
    (hB01 : ∀ p, B p ∈ Icc (0 : ℝ) 1) {z₀ H : ℝ}
    (hBK : ∀ p : ℝ × ℝ, ¬(|p.1| ≤ 3 / 2 ∧ |p.2 - z₀| ≤ H) → B p = 0) :
    IsXShearFamily (fun z : P × EuclideanSpace ℝ (Fin 3) => blendProfile Φ B z.2)
      (shearBox R z₀ H) := by
  have hK : IsCompact {p : ℝ × ℝ | |p.1| ≤ 3 / 2 ∧ |p.2 - z₀| ≤ H} := by
    convert (isCompact_Icc (a := -(3 / 2 : ℝ)) (b := 3 / 2)).prod
      (isCompact_Icc (a := z₀ - H) (b := z₀ + H)) using 1
    ext p
    simp only [mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
  exact isXShearFamily_blend (P := P) hΦ hΦ' hΦR (B := fun z : P × ℝ × ℝ => B z.2)
    (hB.comp contDiff_snd) (fun z => hB01 z.2) hK fun _ y hy => hBK y hy

/-- The needle is a blend. -/
theorem needleProfile_eq_blendProfile (xa : ℝ) (κ χ ζ : ℝ → ℝ) :
    needleProfile xa κ χ ζ =
      blendProfile (fun x => -xa * fingerPush (x / -xa)) fun p => hill (κ p.1) * χ p.1 * ζ p.2 :=
  rfl

/-! ### The curl and its translations -/

/-- The point at the height `τ` of the transversal at the parameter `s` of the curl
`s ↦ (X s, Y s, Z s)` placed at `d` along the first axis, at the height `z₀`. -/
def curlPoint (X Y Z : ℝ → ℝ) (z₀ d s τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[d + X s, Y s, z₀ + Z s + τ]

section CurlPoint

variable (X Y Z : ℝ → ℝ) (z₀ d s τ : ℝ)

@[simp]
theorem curlPoint_apply_zero : curlPoint X Y Z z₀ d s τ 0 = d + X s :=
  rfl

@[simp]
theorem curlPoint_apply_one : curlPoint X Y Z z₀ d s τ 1 = Y s :=
  rfl

@[simp]
theorem curlPoint_apply_two : curlPoint X Y Z z₀ d s τ 2 = z₀ + Z s + τ :=
  rfl

/-- The ribbon of the curl placed at `d` is made of the points of the curl. -/
theorem curlGerm_eq_curlPoint (x t : ℝ) :
    curlGerm X Y Z z₀ d (x, t) = curlPoint X Y Z z₀ d (x - d) t :=
  rfl

/-- A shear moves the points of the curl along the first axis. -/
theorem xShear_curlPoint (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    xShear g (curlPoint X Y Z z₀ d s τ) =
      !₂[g (curlPoint X Y Z z₀ d s τ), Y s, z₀ + Z s + τ] :=
  rfl

end CurlPoint

/-- The coefficient of the translations: `1` on the rectangle `|y| ≤ 1`, `|z - z₀| ≤ h`, and
`0` outside the rectangle `|y| ≤ 3/2`, `|z - z₀| ≤ H`. -/
def boxCoeff (z₀ h H : ℝ) (p : ℝ × ℝ) : ℝ :=
  bumpCut 1 (3 / 2) p.1 * bumpCut h H (p.2 - z₀)

/-- The coefficient of the translations is smooth. -/
theorem contDiff_boxCoeff (z₀ h H : ℝ) : ContDiff ℝ ∞ (boxCoeff z₀ h H) :=
  ((contDiff_bumpCut 1 (3 / 2)).comp contDiff_fst).mul
    ((contDiff_bumpCut h H).comp (contDiff_snd.sub contDiff_const))

/-- The coefficient of the translations takes its values in `[0, 1]`. -/
theorem boxCoeff_mem_Icc (z₀ h H : ℝ) (p : ℝ × ℝ) : boxCoeff z₀ h H p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := bumpCut_mem_Icc 1 (3 / 2) p.1
  obtain ⟨h3, h4⟩ := bumpCut_mem_Icc h H (p.2 - z₀)
  exact ⟨mul_nonneg h1 h3, mul_le_one₀ h2 h3 h4⟩

/-- The coefficient of the translations vanishes outside the rectangle. -/
theorem boxCoeff_of_not {z₀ h H : ℝ} (hh : 0 ≤ h) (hhH : h < H) {p : ℝ × ℝ}
    (hp : ¬(|p.1| ≤ 3 / 2 ∧ |p.2 - z₀| ≤ H)) : boxCoeff z₀ h H p = 0 := by
  rw [boxCoeff]
  by_cases h1 : |p.1| ≤ 3 / 2
  · have h2 : H ≤ |p.2 - z₀| := (not_le.1 fun h2 => hp ⟨h1, h2⟩).le
    rw [bumpCut_of_le_abs hh hhH h2, mul_zero]
  · rw [bumpCut_of_le_abs zero_le_one (by norm_num) (not_le.1 h1).le, zero_mul]

/-- The coefficient of the translations is `1` on the inner rectangle. -/
theorem boxCoeff_eq_one {z₀ h H : ℝ} (hh : 0 ≤ h) (hhH : h < H) {p : ℝ × ℝ}
    (h1 : |p.1| ≤ 1) (h2 : |p.2 - z₀| ≤ h) : boxCoeff z₀ h H p = 1 := by
  rw [boxCoeff, bumpCut_of_abs_le zero_le_one (by norm_num) h1, bumpCut_of_abs_le hh hhH h2,
    mul_one]

/-- **A translation of the curl.**  Let `Φ` be an increasing map of the line which is the
translation by `D` on `[d - 3, d + 3]`.  The blend of `Φ` with the coefficient of the
translations takes the point of the ribbon of the curl placed at `d`, at the parameter `x` of the
first axis, to the point of the ribbon of the curl placed at `d + D`, at the parameter `Φ x`. -/
theorem IsCurl.xShear_blendProfile_boxCoeff_curlPoint {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ}
    (hc : IsCurl X Y Z sE sW ρ) {η h H z₀ d D : ℝ} (hZ : ∀ s, |Z s| ≤ η) (hh : 0 ≤ h)
    (hhH : h < H) {Φ : ℝ → ℝ} (hΦ : StrictMono Φ)
    (hΦD : ∀ x ∈ Icc (d - 3) (d + 3), Φ x = x + D) (x τ : ℝ) (hτ : η + |τ| ≤ h) :
    xShear (blendProfile Φ (boxCoeff z₀ h H)) (curlPoint X Y Z z₀ d (x - d) τ) =
      curlPoint X Y Z z₀ (d + D) (Φ x - (d + D)) τ := by
  have h0 : blendProfile Φ (boxCoeff z₀ h H) (curlPoint X Y Z z₀ d (x - d) τ) =
      Φ (d + X (x - d)) := by
    rw [blendProfile_of_coeff_eq_one, curlPoint_apply_zero]
    refine boxCoeff_eq_one hh hhH (hc.abs_snd_le _) ?_
    rw [curlPoint_apply_two, show z₀ + Z (x - d) + τ - z₀ = Z (x - d) + τ by ring]
    exact (abs_add_le _ _).trans ((add_le_add_left (hZ _) _).trans hτ)
  rw [xShear_curlPoint, h0, curlPoint]
  rcases le_total |x - d| 3 with h3 | h3
  · have hx : x ∈ Icc (d - 3) (d + 3) := by
      rw [abs_le] at h3
      exact ⟨by linarith, by linarith⟩
    have hX : d + X (x - d) ∈ Icc (d - 3) (d + 3) := by
      have := abs_le.1 (hc.abs_fst_le_three h3)
      exact ⟨by linarith, by linarith⟩
    have e1 : Φ x - (d + D) = x - d := by
      rw [hΦD x hx]
      ring
    rw [e1, hΦD _ hX]
    congr 2
    ring
  · obtain ⟨e1, e2, e3⟩ := hc.eq_of_two_le_abs (x - d) (by linarith)
    have h2 : 2 ≤ |Φ x - (d + D)| := by
      rcases le_abs.1 h3 with h4 | h4
      · have h5 : Φ (d + 3) ≤ Φ x := hΦ.monotone (by linarith)
        rw [hΦD (d + 3) ⟨by linarith, le_rfl⟩] at h5
        exact le_abs.2 (Or.inl (by linarith))
      · have h5 : Φ x ≤ Φ (d - 3) := hΦ.monotone (by linarith)
        rw [hΦD (d - 3) ⟨le_rfl, by linarith⟩] at h5
        exact le_abs.2 (Or.inr (by linarith))
    obtain ⟨f1, f2, f3⟩ := hc.eq_of_two_le_abs _ h2
    rw [e1, e2, e3, f1, f2, f3, show d + (x - d) = x by ring]
    congr 2
    ring

/-! ### Turning points -/

/-- The parameter `sT` is a *tip* of the curve `s ↦ (X s, Y s, Z s)`: for `|s - sT| ≤ ρ` the
second coordinate and the height are affine in the parameter, the second coordinate not
stationary and the height increasing; and a parameter outside this zone whose first coordinate
is within `m` of that of the tip has its second coordinate at least `m` away from that of the
tip.  The two turning points of a curl are tips (`Skein.KRel.IsCurl.exists_isTip_fst`,
`Skein.KRel.IsCurl.exists_isTip_snd`). -/
structure IsTip (X Y Z : ℝ → ℝ) (sT ρ m : ℝ) : Prop where
  /-- Near the tip the second coordinate and the height are affine. -/
  affine : ∀ s, |s - sT| ≤ ρ →
    Y s = Y sT + deriv Y sT * (s - sT) ∧ Z s = Z sT + deriv Z sT * (s - sT)
  /-- The second coordinate is not stationary at the tip. -/
  deriv_snd_ne : deriv Y sT ≠ 0
  /-- The height increases at the tip. -/
  deriv_height_pos : 0 < deriv Z sT
  /-- The tip is isolated in the plane curve. -/
  isolated : ∀ s, ρ ≤ |s - sT| → |X s - X sT| ≤ m → m ≤ |Y s - Y sT|

/-- The first turning point of a curl is a tip. -/
theorem IsCurl.exists_isTip_fst {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (h : IsCurl X Y Z sE sW ρ) :
    ∃ m : ℝ, 0 < m ∧ IsTip X Y Z sE ρ m := by
  obtain ⟨m, hm, hiso⟩ := h.isolated_fst
  exact ⟨m, hm, h.affine_fst, h.deriv_snd_ne.1, h.deriv_height_pos.1, hiso⟩

/-- The second turning point of a curl is a tip. -/
theorem IsCurl.exists_isTip_snd {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (h : IsCurl X Y Z sE sW ρ) :
    ∃ m : ℝ, 0 < m ∧ IsTip X Y Z sW ρ m := by
  obtain ⟨m, hm, hiso⟩ := h.isolated_snd
  exact ⟨m, hm, h.affine_snd, h.deriv_snd_ne.2, h.deriv_height_pos.2, hiso⟩

namespace IsTip

variable {X Y Z : ℝ → ℝ} {sT ρ m : ℝ}

/-- A tip with a margin is a tip with every smaller margin. -/
theorem mono (hT : IsTip X Y Z sT ρ m) {m' : ℝ} (hm : m' ≤ m) : IsTip X Y Z sT ρ m' :=
  ⟨hT.affine, hT.deriv_snd_ne, hT.deriv_height_pos, fun s hs hX =>
    hm.trans (hT.isolated s hs (hX.trans hm))⟩

/-- In the affine zone the second coordinate recovers the parameter. -/
theorem div_eq (hT : IsTip X Y Z sT ρ m) {s : ℝ} (hs : |s - sT| ≤ ρ) :
    (Y s - Y sT) / deriv Y sT = s - sT := by
  rw [(hT.affine s hs).1, add_sub_cancel_left, mul_div_cancel_left₀ _ hT.deriv_snd_ne]

/-- A point of the curve at a parameter away from the tip is away from the tip in the second
coordinate, or in the first one. -/
theorem le_abs_div_or (hT : IsTip X Y Z sT ρ m) {r : ℝ} (hrm : r * |deriv Y sT| ≤ m) {s : ℝ}
    (hs : r ≤ |s - sT|) :
    r ≤ |(Y s - Y sT) / deriv Y sT| ∨ (ρ ≤ |s - sT| ∧ m < |X s - X sT|) := by
  rcases le_total |s - sT| ρ with h1 | h1
  · left
    rw [hT.div_eq h1]
    exact hs
  · by_cases h2 : |X s - X sT| ≤ m
    · left
      rw [abs_div, le_div_iff₀ (abs_pos.2 hT.deriv_snd_ne)]
      exact hrm.trans (hT.isolated s h1 h2)
    · exact Or.inr ⟨h1, not_le.1 h2⟩

end IsTip

/-- The coefficient of the flattening of a curve near its tip `sT`: at the point `(y, z)`, with
`σ = (y - Y sT) / Y' sT` the parameter, measured from the tip, of the point of the affine zone
with the second coordinate `y`, it is the cut-off `bumpCut rf (2 rf) σ` times the fraction
`(a + X sT - X (sT + σ)) / C` of the translation by `C` which moves that point by
`a + X sT - X (sT + σ)`, times a cut-off of the heights. -/
def flatCoeff (X Y : ℝ → ℝ) (sT rf a C z₀ h H : ℝ) (p : ℝ × ℝ) : ℝ :=
  bumpCut rf (2 * rf) ((p.1 - Y sT) / deriv Y sT) *
    ((a + X sT - X (sT + (p.1 - Y sT) / deriv Y sT)) / C) * bumpCut h H (p.2 - z₀)

/-- The coefficient of the flattening is smooth. -/
theorem contDiff_flatCoeff {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (Y : ℝ → ℝ)
    (sT rf a C z₀ h H : ℝ) : ContDiff ℝ ∞ (flatCoeff X Y sT rf a C z₀ h H) := by
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 - Y sT) / deriv Y sT :=
    (contDiff_fst.sub contDiff_const).div_const _
  exact (((contDiff_bumpCut rf (2 * rf)).comp hσ).mul
    (((contDiff_const.sub (hX.comp (contDiff_const.add hσ))).div_const _))).mul
    ((contDiff_bumpCut h H).comp (contDiff_snd.sub contDiff_const))

/-- The coefficient of the flattening takes its values in `[0, 1]`, when the fraction of the
translation does so on the support of the cut-off. -/
theorem flatCoeff_mem_Icc {X Y : ℝ → ℝ} {sT rf a C z₀ h H : ℝ} (hrf : 0 < rf)
    (hB : ∀ σ, |σ| ≤ 2 * rf → (a + X sT - X (sT + σ)) / C ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    flatCoeff X Y sT rf a C z₀ h H p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := bumpCut_mem_Icc rf (2 * rf) ((p.1 - Y sT) / deriv Y sT)
  obtain ⟨h3, h4⟩ := bumpCut_mem_Icc h H (p.2 - z₀)
  rw [flatCoeff]
  rcases le_total |(p.1 - Y sT) / deriv Y sT| (2 * rf) with h5 | h5
  · obtain ⟨h6, h7⟩ := hB _ h5
    exact ⟨mul_nonneg (mul_nonneg h1 h6) h3, mul_le_one₀ (mul_le_one₀ h2 h6 h7) h3 h4⟩
  · rw [bumpCut_of_le_abs hrf.le (by linarith) h5, zero_mul, zero_mul]
    exact ⟨le_rfl, zero_le_one⟩

/-- The coefficient of the flattening vanishes outside the rectangle `|y| ≤ 3/2`,
`|z - z₀| ≤ H`. -/
theorem flatCoeff_of_not {X Y : ℝ → ℝ} {sT rf a C z₀ h H : ℝ} (hrf : 0 < rf)
    (hY : |Y sT| ≤ 1) (hv : deriv Y sT ≠ 0) (hrv : 2 * rf * |deriv Y sT| ≤ 1 / 2) (hh : 0 ≤ h)
    (hhH : h < H) {p : ℝ × ℝ} (hp : ¬(|p.1| ≤ 3 / 2 ∧ |p.2 - z₀| ≤ H)) :
    flatCoeff X Y sT rf a C z₀ h H p = 0 := by
  rw [flatCoeff]
  by_cases h1 : |p.1| ≤ 3 / 2
  · have h2 : H ≤ |p.2 - z₀| := (not_le.1 fun h2 => hp ⟨h1, h2⟩).le
    rw [bumpCut_of_le_abs hh hhH h2, mul_zero]
  · have h2 : 2 * rf ≤ |(p.1 - Y sT) / deriv Y sT| := by
      rw [abs_div, le_div_iff₀ (abs_pos.2 hv)]
      have h3 : |p.1| - |Y sT| ≤ |p.1 - Y sT| := abs_sub_abs_le_abs_sub _ _
      linarith [not_le.1 h1]
    rw [bumpCut_of_le_abs hrf.le (by linarith) h2, zero_mul, zero_mul]

/-- The first coordinate along the curve placed with its tip `sT` at the point `a₁` of the
first axis and flattened near the tip to the plane `x = af`: the convex combination of
`X s - X sT + a₁` and `af` with the coefficient `bumpCut rf (2 rf) (s - sT)`. -/
def flatFst (X : ℝ → ℝ) (sT rf a₁ af s : ℝ) : ℝ :=
  (1 - bumpCut rf (2 * rf) (s - sT)) * (X s - X sT + a₁) + bumpCut rf (2 * rf) (s - sT) * af

/-- The first coordinate along the flattened curve with the needle of size `4 w` pushed from the
plane `x = af` through the wall at the tip. -/
def needleFst (X Z : ℝ → ℝ) (sT rf a₁ af w s : ℝ) : ℝ :=
  flatFst X sT rf a₁ af s - 2 * af * hill (deriv Z sT * (s - sT) / (2 * w))

/-- On the flat piece the first coordinate is `af`. -/
theorem flatFst_of_abs_le {X : ℝ → ℝ} {sT rf a₁ af s : ℝ} (hrf : 0 < rf) (hs : |s - sT| ≤ rf) :
    flatFst X sT rf a₁ af s = af := by
  rw [flatFst, bumpCut_of_abs_le hrf.le (by linarith) hs]
  ring

/-- Off the zone of the flattening the curve has not moved. -/
theorem flatFst_of_le_abs {X : ℝ → ℝ} {sT rf a₁ af s : ℝ} (hrf : 0 < rf)
    (hs : 2 * rf ≤ |s - sT|) : flatFst X sT rf a₁ af s = X s - X sT + a₁ := by
  rw [flatFst, bumpCut_of_le_abs hrf.le (by linarith) hs]
  ring

namespace IsTip

variable {X Y Z : ℝ → ℝ} {sT ρ m : ℝ}

/-- **The flattened curl.**  Let the curve be placed with its tip at the point `a₁` of the
first axis, and let `Φ` be the translation by `C` along the part of the curve near the tip and
the identity at the distance `m` from `a₁`.  The blend of `Φ` with the coefficient of the
flattening moves the points of the ribbon over the curve to the points with the first coordinate
`flatFst X sT rf a₁ (a₁ + a) s`: the ribbon becomes a piece of the plane `x = a₁ + a` for
`|s - sT| ≤ rf` and does not move for `|s - sT| ≥ 2 rf`. -/
theorem blendProfile_flatCoeff_curlPoint (hT : IsTip X Y Z sT ρ m) {rf a₁ a C z₀ h H : ℝ}
    {Φ : ℝ → ℝ} (hrf : 0 < rf) (hrρ : 2 * rf ≤ ρ) (hvm : 2 * rf * |deriv Y sT| ≤ m)
    (hC : C ≠ 0)
    (hΦC : ∀ σ, |σ| ≤ 2 * rf → Φ (a₁ + (X (sT + σ) - X sT)) = a₁ + (X (sT + σ) - X sT) + C)
    (hΦid : ∀ x, m ≤ |x - a₁| → Φ x = x) (hh : 0 ≤ h) (hhH : h < H) (s τ : ℝ)
    (hτ : |Z s + τ| ≤ h) :
    blendProfile Φ (flatCoeff X Y sT rf a C z₀ h H) (curlPoint X Y Z z₀ (a₁ - X sT) s τ) =
      flatFst X sT rf a₁ (a₁ + a) s := by
  rw [flatFst]
  have hq0 : curlPoint X Y Z z₀ (a₁ - X sT) s τ 0 = a₁ + (X s - X sT) := by
    rw [curlPoint_apply_zero]
    ring
  rcases le_total |s - sT| (2 * rf) with h1 | h1
  · have hσ := hT.div_eq (h1.trans hrρ)
    have e : sT + (s - sT) = s := by ring
    have hΦ1 := hΦC (s - sT) h1
    rw [e] at hΦ1
    rw [blendProfile_of_eq_add (C := C) (by rw [hq0]; exact hΦ1), hq0]
    simp only [curlPoint_apply_one, curlPoint_apply_two, flatCoeff]
    rw [hσ, e, show z₀ + Z s + τ - z₀ = Z s + τ by ring, bumpCut_of_abs_le hh hhH hτ]
    field_simp
    ring
  · have hl : bumpCut rf (2 * rf) (s - sT) = 0 := bumpCut_of_le_abs hrf.le (by linarith) h1
    have h2 : blendProfile Φ (flatCoeff X Y sT rf a C z₀ h H)
        (curlPoint X Y Z z₀ (a₁ - X sT) s τ) = curlPoint X Y Z z₀ (a₁ - X sT) s τ 0 := by
      rcases hT.le_abs_div_or hvm h1 with h3 | ⟨-, h3⟩
      · refine blendProfile_of_coeff_eq_zero ?_
        simp only [curlPoint_apply_one, flatCoeff]
        rw [bumpCut_of_le_abs hrf.le (by linarith) h3, zero_mul, zero_mul]
      · refine blendProfile_of_eq_self ?_
        rw [hq0]
        refine hΦid _ ?_
        rw [add_sub_cancel_left]
        exact h3.le
    rw [h2, hq0, hl]
    ring

/-- **The needle on the flattened curl.**  The needle of size `4 w` at the tip, from the plane
`x = af` of the flattened curl through the wall, adds `-2 af` times the hill
`hill (Z' sT (s - sT) / (2 w))` to the first coordinate along the ribbon. -/
theorem needleProfile_flat_curlPoint (hT : IsTip X Y Z sT ρ m) {rf a₁ af w z₀ : ℝ}
    (hrf : 0 < rf) (hrρ : 2 * rf ≤ ρ) (hvm : 2 * rf * |deriv Y sT| ≤ m) (hw : 0 < w)
    (hwr : 2 * w ≤ deriv Z sT * rf) (haf : af ≠ 0) (ham : |a₁| + 3 * |af| ≤ m) (s τ : ℝ)
    (hτ : |τ| ≤ w) :
    needleProfile af (fun y => deriv Z sT * (y - Y sT) / (2 * w * deriv Y sT)) (fun _ => 1)
        (fun z => heightCut ((z - (z₀ + Z sT)) / (4 * w)))
        !₂[flatFst X sT rf a₁ af s, Y s, z₀ + Z s + τ] = needleFst X Z sT rf a₁ af w s := by
  rw [needleFst, flatFst]
  have hm := hT.deriv_height_pos
  have hv := hT.deriv_snd_ne
  set q : EuclideanSpace ℝ (Fin 3) :=
    !₂[(1 - bumpCut rf (2 * rf) (s - sT)) * (X s - X sT + a₁) +
      bumpCut rf (2 * rf) (s - sT) * af, Y s, z₀ + Z s + τ] with hq
  have hq0 : q 0 = (1 - bumpCut rf (2 * rf) (s - sT)) * (X s - X sT + a₁) +
      bumpCut rf (2 * rf) (s - sT) * af := rfl
  have hq1 : q 1 = Y s := rfl
  have hq2 : q 2 = z₀ + Z s + τ := rfl
  rw [← hq0]
  -- the parameter of the hill
  have hκ : deriv Z sT * (Y s - Y sT) / (2 * w * deriv Y sT) =
      deriv Z sT * ((Y s - Y sT) / deriv Y sT) / (2 * w) := by
    field_simp
  -- far in the second coordinate the amplitude vanishes
  have hfar : rf ≤ |(Y s - Y sT) / deriv Y sT| →
      hill (deriv Z sT * (Y s - Y sT) / (2 * w * deriv Y sT)) = 0 := by
    intro h1
    refine hill_of_one_le_abs ?_
    rw [hκ, abs_div, abs_mul, abs_of_pos hm, abs_of_pos (by linarith : (0 : ℝ) < 2 * w),
      le_div_iff₀ (by linarith)]
    nlinarith
  rcases le_total |s - sT| rf with h1 | h1
  · -- on the flat piece
    have hl : bumpCut rf (2 * rf) (s - sT) = 1 := bumpCut_of_abs_le hrf.le (by linarith) h1
    have hσ := hT.div_eq (h1.trans (by linarith))
    have hx : q 0 = af := by
      rw [hq0, hl]
      ring
    rw [needleProfile_plane haf _ _ _ hx, hq1, hq2, hκ, hσ, hx]
    by_cases h2 : hill (deriv Z sT * (s - sT) / (2 * w)) = 0
    · rw [h2]
      ring
    · have h3 : |deriv Z sT * (s - sT) / (2 * w)| < 1 := by
        by_contra h3
        exact h2 (hill_of_one_le_abs (not_lt.1 h3))
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * w), div_lt_one (by linarith)] at h3
      have h4 : heightCut ((z₀ + Z s + τ - (z₀ + Z sT)) / (4 * w)) = 1 := by
        refine heightCut_of_abs_le_one ?_
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 4 * w), div_le_one (by linarith),
          (hT.affine s (h1.trans (by linarith))).2]
        have h5 : |deriv Z sT * (s - sT) + τ| ≤ |deriv Z sT * (s - sT)| + |τ| := abs_add_le _ _
        rw [show z₀ + (Z sT + deriv Z sT * (s - sT)) + τ - (z₀ + Z sT) =
          deriv Z sT * (s - sT) + τ by ring]
        linarith
      rw [h4]
      ring
  · -- off the flat piece the hill vanishes
    have h0 : hill (deriv Z sT * (s - sT) / (2 * w)) = 0 := by
      refine hill_of_one_le_abs ?_
      rw [abs_div, abs_mul, abs_of_pos hm, abs_of_pos (by linarith : (0 : ℝ) < 2 * w),
        le_div_iff₀ (by linarith)]
      nlinarith
    rw [h0, mul_zero, sub_zero]
    have hrm : rf * |deriv Y sT| ≤ m := by nlinarith [abs_nonneg (deriv Y sT)]
    rcases hT.le_abs_div_or hrm h1 with h2 | ⟨h2, h3⟩
    · refine needleProfile_of_amplitude_eq_zero _ ?_
      rw [hq1, hfar h2, zero_mul, zero_mul]
    · refine needleProfile_of_le_abs haf _ _ _ ?_
      have hl : bumpCut rf (2 * rf) (s - sT) = 0 :=
        bumpCut_of_le_abs hrf.le (by linarith) (hrρ.trans h2)
      rw [hq0, hl]
      have h4 : |X s - X sT| - |a₁| ≤ |X s - X sT + a₁| := by
        have := abs_sub_abs_le_abs_sub (X s - X sT) (-a₁)
        rwa [abs_neg, sub_neg_eq_add] at this
      rw [show (1 - 0) * (X s - X sT + a₁) + 0 * af = X s - X sT + a₁ by ring]
      linarith

/-- **The box of the needle.**  A point of the flattened curl in the box of the needle of size
`4 w` at the tip is a point of the flat piece. -/
theorem abs_sub_lt_of_mem_needleBox (hT : IsTip X Y Z sT ρ m) {rf a₁ af w : ℝ} (hrf : 0 < rf)
    (hrρ : 2 * rf ≤ ρ) (hvm : 2 * rf * |deriv Y sT| ≤ m) (hwr : 6 * w < deriv Z sT * rf)
    (ham : |a₁| + 3 * |af| ≤ m) {s : ℝ}
    (h0 : |flatFst X sT rf a₁ af s| ≤ 3 * |af|)
    (h1 : |Y s - Y sT| ≤ 6 * w * |deriv Y sT| / deriv Z sT) : |s - sT| < rf := by
  rw [flatFst] at h0
  have hm := hT.deriv_height_pos
  have hv : 0 < |deriv Y sT| := abs_pos.2 hT.deriv_snd_ne
  by_contra hs
  have hs : rf ≤ |s - sT| := not_lt.1 hs
  have h2 : rf * |deriv Y sT| ≤ |Y s - Y sT| := by
    rcases le_total |s - sT| ρ with h3 | h3
    · rw [(hT.affine s h3).1, add_sub_cancel_left, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hs hv.le
    · have hl : bumpCut rf (2 * rf) (s - sT) = 0 :=
        bumpCut_of_le_abs hrf.le (by linarith) (hrρ.trans h3)
      rw [hl, show (1 - 0) * (X s - X sT + a₁) + 0 * af = X s - X sT + a₁ by ring] at h0
      have h4 : |X s - X sT| - |a₁| ≤ |X s - X sT + a₁| := by
        have := abs_sub_abs_le_abs_sub (X s - X sT) (-a₁)
        rwa [abs_neg, sub_neg_eq_add] at this
      have h5 := hT.isolated s h3 (by linarith)
      nlinarith
  have h6 : rf * |deriv Y sT| ≤ 6 * w * |deriv Y sT| / deriv Z sT := h2.trans h1
  rw [le_div_iff₀ hm] at h6
  nlinarith

end IsTip

end Skein.KRel
