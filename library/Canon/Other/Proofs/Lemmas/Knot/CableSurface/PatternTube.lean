import Canon.Other.Proofs.Knot.Sphere.Cable
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Model

/-!
# The tube about the pattern of a cable

The map `(s, z) ↦ (s^q, s^p r(z) / 2)`, for the principal root `r(z) = (1 + σ z / 2)^(1/q)` and
`σ z = 2 z / √(3 + ‖z‖²)`, is an open embedding of `S¹ × ℂ` onto the points with `‖ζ - 1‖ < 1`. It
takes the closed disc to `‖ζ - 1‖ ≤ 1 / 2`, so its exterior in the solid torus is the cable space.
-/

noncomputable section

open Set Topology

namespace Canon.CableSurface

variable (p : ℤ) (q : ℕ)

/-- A squeeze of the plane onto the disc of radius `2` that fixes the unit circle. -/
def squeeze (z : ℂ) : ℂ := (2 / Real.sqrt (3 + ‖z‖ ^ 2) : ℝ) * z

/-- The inverse of the squeeze. -/
def unsqueeze (y : ℂ) : ℂ := (Real.sqrt 3 / Real.sqrt (4 - ‖y‖ ^ 2) : ℝ) * y

theorem continuous_squeeze : Continuous squeeze :=
  (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun z => by positivity)).mul
    continuous_id

theorem norm_squeeze_sq (z : ℂ) : ‖squeeze z‖ ^ 2 = 4 * ‖z‖ ^ 2 / (3 + ‖z‖ ^ 2) := by
  rw [squeeze, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
    Real.sq_sqrt (by positivity)]
  ring

theorem norm_squeeze_lt (z : ℂ) : ‖squeeze z‖ < 2 := by
  have h : ‖squeeze z‖ ^ 2 < 2 ^ 2 := by
    rw [norm_squeeze_sq, div_lt_iff₀ (by positivity)]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h

theorem squeeze_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : squeeze z = z := by
  have : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [squeeze, h, show (3 : ℝ) + 1 ^ 2 = 4 by norm_num, this]
  simp

theorem norm_squeeze_le_one_iff (z : ℂ) : ‖squeeze z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_squeeze_sq, ← sq_le_one_iff₀ (norm_nonneg z),
    div_le_one (by positivity)]
  constructor <;> intro <;> linarith

theorem norm_squeeze_lt_one_iff (z : ℂ) : ‖squeeze z‖ < 1 ↔ ‖z‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_squeeze_sq, ← sq_lt_one_iff₀ (norm_nonneg z),
    div_lt_one (by positivity)]
  constructor <;> intro <;> linarith

theorem unsqueeze_squeeze (z : ℂ) : unsqueeze (squeeze z) = z := by
  have h : (4 : ℝ) - ‖squeeze z‖ ^ 2 = 3 * 4 / (3 + ‖z‖ ^ 2) := by
    rw [norm_squeeze_sq]; field_simp; ring
  rw [unsqueeze, h, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), squeeze,
    ← mul_assoc, ← Complex.ofReal_mul]
  have : Real.sqrt 3 / (Real.sqrt 3 * 2 / Real.sqrt (3 + ‖z‖ ^ 2)) *
      (2 / Real.sqrt (3 + ‖z‖ ^ 2)) = 1 := by
    field_simp
  rw [this, Complex.ofReal_one, one_mul]

theorem squeeze_unsqueeze {y : ℂ} (hy : ‖y‖ < 2) : squeeze (unsqueeze y) = y := by
  have h4 : 0 < 4 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h : (3 : ℝ) + ‖unsqueeze y‖ ^ 2 = 3 * 4 / (4 - ‖y‖ ^ 2) := by
    rw [unsqueeze, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h4.le]
    field_simp
    ring
  rw [squeeze, h, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), unsqueeze,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← mul_assoc, ← Complex.ofReal_mul]
  have h0 : Real.sqrt (2 ^ 2 - ‖y‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have : 2 / (Real.sqrt 3 * 2 / Real.sqrt (2 ^ 2 - ‖y‖ ^ 2)) *
      (Real.sqrt 3 / Real.sqrt (2 ^ 2 - ‖y‖ ^ 2)) = 1 := by
    field_simp
  rw [this, Complex.ofReal_one, one_mul]

/-- The principal `q`-th root. -/
def root (ζ : ℂ) : ℂ := ζ ^ ((q : ℂ)⁻¹)

theorem mem_slitPlane_of_norm_sub_one {ζ : ℂ} (h : ‖ζ - 1‖ < 1) : ζ ∈ Complex.slitPlane := by
  have := Complex.mem_slitPlane_of_norm_lt_one h
  rwa [add_sub_cancel] at this

theorem root_pow (hq : 1 ≤ q) (ζ : ℂ) : root q ζ ^ q = ζ := by
  exact Complex.cpow_nat_inv_pow ζ (by omega)

/-- The tube about the pattern. -/
def tubeMap (x : Circle × ℂ) : Circle × ℂ :=
  (x.1 ^ (q : ℤ), ((x.1 ^ p : Circle) : ℂ) * root q (1 + squeeze x.2 / 2) / 2)

theorem orbitCoord_tubeMap (hq : 1 ≤ q) (x : Circle × ℂ) :
    orbitCoord p q (tubeMap p q x) = 1 + squeeze x.2 / 2 := by
  rw [orbitCoord, tubeMap, mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_pow, root_pow q hq,
    mul_comm, ← mul_assoc, ← Circle.coe_pow, ← Circle.coe_mul, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, ← zpow_add]
  rw [show (q : ℤ) * -p + p * (q : ℤ) = 0 by ring, zpow_zero, Circle.coe_one, one_mul]

theorem norm_orbitCoord_tubeMap_sub_one (hq : 1 ≤ q) (x : Circle × ℂ) :
    ‖orbitCoord p q (tubeMap p q x) - 1‖ = ‖squeeze x.2‖ / 2 := by
  rw [orbitCoord_tubeMap p q hq, add_sub_cancel_left, norm_div, Complex.norm_ofNat]

theorem continuous_tubeMap : Continuous (tubeMap p q) := by
  have h : Continuous fun x : Circle × ℂ => root q (1 + squeeze x.2 / 2) := by
    refine ((continuous_const.add ((continuous_squeeze.comp continuous_snd).div_const 2)).cpow
      continuous_const fun x => mem_slitPlane_of_norm_sub_one ?_)
    show ‖1 + squeeze x.2 / 2 - 1‖ < 1
    rw [add_sub_cancel_left, norm_div, Complex.norm_ofNat, div_lt_one two_pos]
    exact norm_squeeze_lt x.2
  exact (continuous_fst.zpow _).prodMk
    (((continuous_fst.zpow p : Continuous fun x : Circle × ℂ => x.1 ^ p).subtype_val.mul
      h).div_const 2)

/-- Every point near the pattern is in the tube, with the coordinates given. -/
theorem exists_tubeMap_eq (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) :
    ∃ g : {x : Circle × ℂ // ‖orbitCoord p q x - 1‖ < 1} → Circle × ℂ, Continuous g ∧
      (∀ x, tubeMap p q (g x) = x) ∧ ∀ y h, g ⟨tubeMap p q y, h⟩ = y := by
  obtain ⟨a, b, hab⟩ := hpq
  let O := {x : Circle × ℂ // ‖orbitCoord p q x - 1‖ < 1}
  have hne : ∀ x : O, root q (orbitCoord p q x.1) ≠ 0 := fun x h0 => by
    have := root_pow q hq (orbitCoord p q x.1)
    rw [h0, zero_pow (by omega)] at this
    exact Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one x.2) this.symm
  have hv : ∀ x : O, ‖2 * x.1.2 / root q (orbitCoord p q x.1)‖ = 1 := fun x => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := q) (by omega), ← norm_pow, div_pow,
      root_pow q hq, norm_div, norm_orbitCoord, norm_pow, norm_mul, Complex.norm_ofNat,
      div_self]
    rw [← norm_orbitCoord p, norm_ne_zero_iff]
    exact Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one x.2)
  let v : O → Circle := fun x => ⟨_, mem_sphere_zero_iff_norm.2 (hv x)⟩
  have hroot : Continuous fun x : O => root q (orbitCoord p q x.1) :=
    ((continuous_orbitCoord p q).comp continuous_subtype_val).cpow continuous_const fun x =>
      mem_slitPlane_of_norm_sub_one x.2
  have hvc : Continuous v :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val.snd).div hroot hne) _
  have hvq : ∀ x : O, v x ^ q = x.1.1 ^ p := fun x => by
    refine Circle.ext ?_
    have h0 : orbitCoord p q x.1 ≠ 0 :=
      Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one x.2)
    show (2 * x.1.2 / root q (orbitCoord p q x.1)) ^ q = _
    rw [div_pow, root_pow q hq, div_eq_iff h0, orbitCoord, mul_left_comm, ← Circle.coe_mul,
      ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one, mul_one]
  have hun : ∀ x : O, ‖2 * (orbitCoord p q x.1 - 1)‖ < 2 := fun x => by
    rw [norm_mul, Complex.norm_ofNat]; linarith [x.2]
  refine ⟨fun x => (v x ^ a * x.1.1 ^ b, unsqueeze (2 * (orbitCoord p q x.1 - 1))), ?_, ?_, ?_⟩
  · refine ((hvc.zpow a).mul ((continuous_subtype_val.fst).zpow b)).prodMk ?_
    have hc : Continuous fun x : O => 2 * (orbitCoord p q x.1 - 1) :=
      continuous_const.mul (((continuous_orbitCoord p q).comp continuous_subtype_val).sub
        continuous_const)
    refine (Complex.continuous_ofReal.comp (continuous_const.div
      (Real.continuous_sqrt.comp (continuous_const.sub (hc.norm.pow 2))) fun x => ?_)).mul hc
    show Real.sqrt (4 - ‖2 * (orbitCoord p q x.1 - 1)‖ ^ 2) ≠ 0
    exact (Real.sqrt_pos.2 (by nlinarith [hun x, norm_nonneg (2 * (orbitCoord p q x.1 - 1))])).ne'
  · intro x
    have hs : ∀ n : ℤ, (v x ^ a * x.1.1 ^ b) ^ n = v x ^ (a * n) * x.1.1 ^ (b * n) := fun n => by
      rw [mul_zpow, ← zpow_mul, ← zpow_mul]
    have hvz : v x ^ (q : ℤ) = x.1.1 ^ p := by rw [zpow_natCast, hvq]
    refine Prod.ext ?_ ?_
    · show (v x ^ a * x.1.1 ^ b) ^ (q : ℤ) = x.1.1
      rw [hs, mul_comm a, zpow_mul, hvz, ← zpow_mul, ← zpow_add, mul_comm p, hab, zpow_one]
    · show (((v x ^ a * x.1.1 ^ b) ^ p : Circle) : ℂ) * root q (1 + _ / 2) / 2 = x.1.2
      rw [squeeze_unsqueeze (hun x), mul_div_cancel_left₀ _ (two_ne_zero' ℂ), add_sub_cancel, hs,
        mul_comm b, zpow_mul x.1.1, ← hvz, ← zpow_mul, ← zpow_add, mul_comm (q : ℤ), hab,
        zpow_one]
      show 2 * x.1.2 / root q (orbitCoord p q x.1) * _ / 2 = _
      rw [div_mul_cancel₀ _ (hne x), mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]
  · intro y h
    have hz := orbitCoord_tubeMap p q hq y
    have hy : v ⟨tubeMap p q y, h⟩ = y.1 ^ p := by
      refine Circle.ext ?_
      show 2 * (_ * root q (1 + squeeze y.2 / 2) / 2) / root q _ = _
      rw [mul_div_cancel₀ _ (two_ne_zero' ℂ)]
      have := hne ⟨tubeMap p q y, h⟩
      rw [hz] at this ⊢
      rw [mul_div_assoc, div_self this, mul_one]
    refine Prod.ext ?_ ?_
    · show v ⟨tubeMap p q y, h⟩ ^ a * (y.1 ^ (q : ℤ)) ^ b = y.1
      rw [hy, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p, mul_comm (q : ℤ), hab, zpow_one]
    · show unsqueeze _ = y.2
      rw [hz, add_sub_cancel_left, mul_div_cancel₀ _ (two_ne_zero' ℂ), unsqueeze_squeeze]

/-- The tube map is an open embedding. -/
theorem isOpenEmbedding_tubeMap (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) :
    IsOpenEmbedding (tubeMap p q) := by
  obtain ⟨g, hg, hfg, hgf⟩ := exists_tubeMap_eq p q hq hpq
  have hO : IsOpen {x : Circle × ℂ | ‖orbitCoord p q x - 1‖ < 1} :=
    isOpen_lt ((continuous_orbitCoord p q).sub continuous_const).norm continuous_const
  have hmem : ∀ y, tubeMap p q y ∈ {x : Circle × ℂ | ‖orbitCoord p q x - 1‖ < 1} := fun y => by
    rw [mem_ofPred, norm_orbitCoord_tubeMap_sub_one p q hq]
    linarith [norm_squeeze_lt y.2]
  let e : Circle × ℂ ≃ₜ {x : Circle × ℂ // ‖orbitCoord p q x - 1‖ < 1} :=
    { toFun := fun y => ⟨tubeMap p q y, hmem y⟩
      invFun := g
      left_inv := fun y => hgf y (hmem y)
      right_inv := fun x => Subtype.ext (hfg x)
      continuous_toFun := (continuous_tubeMap p q).subtype_mk _
      continuous_invFun := hg }
  exact hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- The core of the tube is the pattern. -/
theorem tubeMap_core (z : Circle) : tubeMap p q (z, 0) =
    ((halfwayMap (torusCurve p q z)).1, ((halfwayMap (torusCurve p q z)).2 : ℂ)) := by
  refine Prod.ext rfl ?_
  simp [tubeMap, squeeze, root, halfwayMap, torusCurve, midpoint_eq_smul_add, div_eq_inv_mul]

/-- The solid torus less the open tube is the cable space. -/
theorem space_eq (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) :
    space p q = {x | ‖x.2‖ ≤ 1} \ tubeMap p q '' {y | ‖y.2‖ < 1} := by
  obtain ⟨g, -, hfg, -⟩ := exists_tubeMap_eq p q hq hpq
  ext x
  refine and_congr_right fun _ => ⟨?_, fun h => not_lt.1 fun hlt => h ?_⟩
  · rintro h ⟨y, hy, rfl⟩
    rw [norm_orbitCoord_tubeMap_sub_one p q hq] at h
    linarith [(norm_squeeze_lt_one_iff y.2).2 hy]
  · refine ⟨g ⟨x, by linarith⟩, (norm_squeeze_lt_one_iff _).1 ?_, hfg _⟩
    have := norm_orbitCoord_tubeMap_sub_one p q hq (g ⟨x, by linarith⟩)
    rw [hfg] at this
    linarith [this]

/-- Near the boundary of the tube the level function is linear. -/
theorem levelMap_near_inner (hq : 1 ≤ q) (k m : ℤ) (s : Circle) {z : ℂ} (z₁ : Circle)
    (hz : z = (‖z‖ : ℂ) * z₁) (hz3 : ‖squeeze z‖ ≤ 3 / 2) (h : tubeMap p q (s, z) ∈ space p q) :
    levelMap p q k m ⟨_, h⟩ = s ^ ((q : ℤ) * k) * z₁ ^ m := by
  have h1 : 1 / 2 ≤ ‖squeeze z‖ / 2 := by
    rw [← norm_orbitCoord_tubeMap_sub_one p q hq (s, z)]
    exact h.2
  have hn : ‖squeeze z / 2‖ = ‖squeeze z‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
  have hpos : ‖squeeze z‖ ≠ 0 := by linarith
  have hg : gapAngle p q ⟨_, h⟩ = z₁ := by
    refine Circle.ext ?_
    show gap (orbitCoord p q (tubeMap p q (s, z))) /
      (‖gap (orbitCoord p q (tubeMap p q (s, z)))‖ : ℂ) = _
    rw [orbitCoord_tubeMap p q hq, gap_of_middle, add_sub_cancel_left, hn]
    · have hzn : z ≠ 0 := fun h0 => hpos (by simp [h0, squeeze])
      have hs : squeeze z = (‖squeeze z‖ : ℂ) * z₁ := by
        rw [squeeze, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        conv_lhs => arg 2; rw [hz]
        push_cast
        ring
      conv_lhs => rw [hs]
      rw [norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one]
      have : (‖squeeze z‖ : ℂ) ≠ 0 := by exact_mod_cast hpos
      push_cast
      field_simp
    · have := norm_le_add_norm_add (1 : ℂ) (squeeze z / 2); rw [norm_one, hn] at this; linarith
    · have := norm_add_le (1 : ℂ) (squeeze z / 2); rw [norm_one, hn] at this; linarith
  show (s ^ (q : ℤ)) ^ k * gapAngle p q ⟨_, h⟩ ^ m = _
  rw [hg, ← zpow_mul]

end Canon.CableSurface

end
