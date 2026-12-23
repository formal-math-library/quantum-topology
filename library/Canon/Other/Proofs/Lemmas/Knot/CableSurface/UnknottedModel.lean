import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The exterior of the cable with one meridian of an unknot, in coordinates

In the boundary of the bidisc, with coordinates `(z₁, z₂)`, let `A = (2 z₂) ^ q` and
`B = ‖z₁‖ ^ (q - 1) z₁`. The region `‖B‖ ≤ 2 ‖A - B‖` is a solid torus. With `N = 4 A - 3 B` and
`η = 2 A / N` it is fibred by `η`, with one exceptional fibre over `η = 0`; on the boundary
`‖η‖ = 1` the angle of the core is that of `A - B`.

## Main results

* `Canon.CableSurface.UnknottedModel.region`
* `Canon.CableSurface.UnknottedModel.toSolidTorus`
-/

noncomputable section

open Set Topology Complex
open scoped ComplexConjugate

namespace Canon.CableSurface.UnknottedModel

/-- The direction of a complex number. -/
def dir (z : ℂ) : Circle := Circle.exp z.arg

/-- The direction of the principal root of order `q`. -/
def rootDir (q : ℕ) (z : ℂ) : Circle := Circle.exp (z.arg / q)

theorem coe_dir (z : ℂ) : (‖z‖ : ℂ) * dir z = z := norm_mul_exp_arg_mul_I z

theorem dir_eq {z : ℂ} {r : ℝ} (hr : 0 < r) {c : Circle} (h : z = r * c) : dir z = c := by
  rw [dir, h, arg_real_mul _ hr, Circle.exp_arg]

theorem coe_dir_eq_div {z : ℂ} (hz : z ≠ 0) : (dir z : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (by simpa using hz), mul_comm, coe_dir]

theorem continuousAt_dir {z : ℂ} (hz : z ≠ 0) : ContinuousAt dir z := by
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
  refine (continuousAt_id.div (continuous_norm.continuousAt.comp' continuousAt_id |> fun h =>
    continuous_ofReal.continuousAt.comp h) (by simpa using hz)).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact (coe_dir_eq_div hw).symm

theorem dir_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : dir (z * w) = dir z * dir w := by
  refine dir_eq (r := ‖z‖ * ‖w‖) (by positivity) ?_
  rw [Circle.coe_mul, ofReal_mul]
  conv_lhs => rw [← coe_dir z, ← coe_dir w]
  ring

theorem rootDir_pow {q : ℕ} (hq : q ≠ 0) (z : ℂ) : rootDir q z ^ q = dir z := by
  rw [rootDir, dir, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hq)]

theorem continuousAt_rootDir (q : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt (rootDir q) z :=
  Circle.exp.continuous.continuousAt.comp ((continuousAt_arg hz).div_const _)

theorem rootDir_real_mul (q : ℕ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    rootDir q (r * z) = rootDir q z := by
  rw [rootDir, rootDir, arg_real_mul _ hr]

theorem dir_conj {z : ℂ} (hz : z ∈ slitPlane) : dir (conj z) = (dir z)⁻¹ := by
  rw [dir, dir, arg_conj, if_neg (slitPlane_arg_ne_pi hz), Circle.exp_neg]

theorem rootDir_conj (q : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    rootDir q (conj z) = (rootDir q z)⁻¹ := by
  rw [rootDir, rootDir, arg_conj, if_neg (slitPlane_arg_ne_pi hz), neg_div, Circle.exp_neg]

variable (q : ℕ)

/-- The invariant of a point of the solid torus: `D ^ q` turned back by the angle of the core. -/
def coneCoord (y : SolidTorus) : ℂ := (y.2 : ℂ) ^ q * conj (y.1 : ℂ)

theorem norm_coneCoord_le (y : SolidTorus) : ‖coneCoord q y‖ ≤ 1 := by
  rw [coneCoord, norm_mul, norm_pow, RCLike.norm_conj, Circle.norm_coe, mul_one]
  exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 y.2.2)

variable {q}

theorem two_add_mem_slitPlane {c : ℝ} (hc : |c| = 1) {η : ℂ} (h : ‖η‖ ≤ 1) :
    (2 : ℂ) + c * η ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  have h1 : |((c : ℂ) * η).re| ≤ 1 := (abs_re_le_norm _).trans (by
    rwa [norm_mul, norm_real, Real.norm_eq_abs, hc, one_mul])
  have h2 : ((2 : ℂ) + c * η).re = 2 + ((c : ℂ) * η).re := by simp
  rw [h2]
  linarith [(abs_le.1 h1).1]

variable (q) in
/-- The homeomorphism of the solid torus that turns each circle of `η` by a Möbius map. -/
def turn (c : ℝ) (y : SolidTorus) : SolidTorus :=
  (y.1 * dir (2 + c * coneCoord q y),
    ⟨(y.2 : ℂ) * ((rootDir q (2 + c * coneCoord q y))⁻¹ : Circle), mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Circle.norm_coe, mul_one]
      exact mem_closedBall_zero_iff.1 y.2.2)⟩)

theorem continuous_turn {c : ℝ} (hc : |c| = 1) : Continuous (turn q c) := by
  have hη : Continuous fun y : SolidTorus => (2 : ℂ) + c * coneCoord q y := by
    unfold coneCoord; fun_prop
  have hs : ∀ y : SolidTorus, (2 : ℂ) + c * coneCoord q y ∈ slitPlane := fun y =>
    two_add_mem_slitPlane hc (norm_coneCoord_le q y)
  have h1 : Continuous fun y : SolidTorus => dir (2 + c * coneCoord q y) :=
    continuous_iff_continuousAt.2 fun y =>
      (continuousAt_dir (slitPlane_ne_zero (hs y))).comp
        (f := fun y : SolidTorus => (2 : ℂ) + c * coneCoord q y) hη.continuousAt
  have h2 : Continuous fun y : SolidTorus => rootDir q (2 + c * coneCoord q y) :=
    continuous_iff_continuousAt.2 fun y => (continuousAt_rootDir q (hs y)).comp
      (f := fun y : SolidTorus => (2 : ℂ) + c * coneCoord q y) hη.continuousAt
  exact (continuous_fst.mul h1).prodMk
    (((continuous_subtype_val.comp continuous_snd).mul h2.inv.subtype_val).subtype_mk _)

/-- Turning back undoes turning. -/
theorem turn_turn (hq : q ≠ 0) {c : ℝ} (hc : |c| = 1) (y : SolidTorus) :
    turn q (-c) (turn q c y) = y := by
  set η := coneCoord q y
  set x : ℂ := 2 + c * η
  have hx : x ∈ slitPlane := two_add_mem_slitPlane hc (norm_coneCoord_le q y)
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx
  have hη' : coneCoord q (turn q c y) =
      η * (((dir x)⁻¹ * (dir x)⁻¹ : Circle) : ℂ) := by
    show ((y.2 : ℂ) * ((rootDir q x)⁻¹ : Circle)) ^ q *
      conj ((y.1 * dir x : Circle) : ℂ) = _
    rw [mul_pow, ← Circle.coe_pow, inv_pow, rootDir_pow hq, Circle.coe_mul, map_mul,
      ← Circle.coe_inv_eq_conj (dir x), Circle.coe_mul]
    show _ = (y.2 : ℂ) ^ q * conj (y.1 : ℂ) * _
    ring
  obtain ⟨r, hr, hback⟩ : ∃ r : ℝ, 0 < r ∧
      (2 : ℂ) + ((-c : ℝ) : ℂ) * coneCoord q (turn q c y) = r * conj x := by
    refine ⟨(4 - normSq η) / normSq x, div_pos ?_ (normSq_pos.2 hx0), ?_⟩
    · rw [normSq_eq_norm_sq]
      nlinarith [norm_coneCoord_le q y, norm_nonneg η]
    have hd : (((dir x)⁻¹ : Circle) : ℂ) * ((dir x)⁻¹ : Circle) = conj x / x := by
      rw [Circle.coe_inv_eq_conj, coe_dir_eq_div hx0, map_div₀, conj_ofReal, div_mul_div_comm,
        ← ofReal_mul, norm_mul_self_eq_normSq, ← mul_conj]
      exact mul_div_mul_right _ _ ((map_ne_zero _).2 hx0)
    have hnum : 2 * x - c * η * conj x = ((4 - normSq η : ℝ) : ℂ) := by
      have hc2 : (c : ℂ) ^ 2 = 1 := by rw [← ofReal_pow, ← sq_abs, hc]; norm_num
      push_cast
      rw [← mul_conj]
      simp only [x, map_add, map_mul, conj_ofReal, map_ofNat]
      linear_combination (-(η * conj η)) * hc2
    rw [hη', Circle.coe_mul, hd, ofReal_div, normSq_eq_conj_mul_self, ← hnum]
    have hcx : conj x ≠ 0 := (map_ne_zero _).2 hx0
    field_simp
    push_cast
    ring
  have e1 : dir (2 + ((-c : ℝ) : ℂ) * coneCoord q (turn q c y)) = (dir x)⁻¹ := by
    rw [hback, ← dir_conj hx]
    exact dir_eq (r := r * ‖conj x‖) (mul_pos hr (norm_pos_iff.2 ((map_ne_zero _).2 hx0))) (by
      rw [ofReal_mul, mul_assoc, coe_dir])
  have e2 : rootDir q (2 + ((-c : ℝ) : ℂ) * coneCoord q (turn q c y)) = (rootDir q x)⁻¹ := by
    rw [hback, rootDir_real_mul q hr, rootDir_conj q hx]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show y.1 * dir x * dir _ = y.1
    rw [e1, mul_inv_cancel_right]
  · show (y.2 : ℂ) * ((rootDir q x)⁻¹ : Circle) * ((rootDir q _)⁻¹ : Circle) = y.2
    rw [e2, inv_inv, mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, mul_one]

variable (q) in
/-- `(2 z₂) ^ q`. -/
def axisPow (z : ℂ × ℂ) : ℂ := (2 * z.2) ^ q

variable (q) in
/-- `‖z₁‖ ^ (q - 1) z₁`. -/
def radialPow (z : ℂ × ℂ) : ℂ := (‖z.1‖ ^ (q - 1) : ℝ) * z.1

theorem norm_radialPow (hq : q ≠ 0) (z : ℂ × ℂ) : ‖radialPow q z‖ = ‖z.1‖ ^ q := by
  rw [radialPow, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), ← pow_succ,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq)]

variable (q) in
/-- The region: the boundary of the bidisc off the pattern. -/
def region : Set (ℂ × ℂ) :=
  {z | ‖z‖ = 1 ∧ ‖radialPow q z‖ ≤ 2 * ‖axisPow q z - radialPow q z‖}

theorem isCompact_region : IsCompact (region q) := by
  refine (isCompact_sphere (0 : ℂ × ℂ) 1).of_isClosed_subset ?_ fun z hz =>
    mem_sphere_zero_iff_norm.2 hz.1
  show IsClosed ({z : ℂ × ℂ | ‖z‖ = 1} ∩
    {z : ℂ × ℂ | ‖radialPow q z‖ ≤ 2 * ‖axisPow q z - radialPow q z‖})
  refine (isClosed_eq continuous_norm continuous_const).inter (isClosed_le ?_ ?_) <;>
  · simp only [radialPow, axisPow]; fun_prop

/-- The condition of the region in terms of `4 A - 3 B`. -/
theorem norm_le_iff (A B : ℂ) : 2 * ‖A‖ ≤ ‖4 * A - 3 * B‖ ↔ ‖B‖ ≤ 2 * ‖A - B‖ := by
  have h : ‖4 * A - 3 * B‖ ^ 2 - (2 * ‖A‖) ^ 2 = 3 * ((2 * ‖A - B‖) ^ 2 - ‖B‖ ^ 2) := by
    simp only [mul_pow, Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im,
      re_ofNat, im_ofNat]
    ring
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  constructor <;> intro <;> linarith

theorem mem_region_ne_zero (hq : q ≠ 0) (z : region q) :
    4 * axisPow q z.1 - 3 * radialPow q z.1 ≠ 0 := fun h => by
  have h1 : ‖axisPow q z.1‖ = 0 := by
    have := (norm_le_iff _ _).2 z.2.2
    rw [h, norm_zero] at this
    linarith [norm_nonneg (axisPow q z.1)]
  rw [norm_eq_zero.1 h1, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h
  have h2 : ‖radialPow q z.1‖ = 0 := by simp [h.resolve_left (by norm_num)]
  rw [norm_radialPow hq, pow_eq_zero_iff hq, norm_eq_zero] at h2
  have h3 : z.1.2 = 0 := by simpa [axisPow, hq] using h1
  have := z.2.1
  rw [show z.1 = 0 from Prod.ext h2 h3, norm_zero] at this
  norm_num at this

variable (q) in
/-- The scaling that makes `D ^ q = 2 A / ‖N‖`. -/
def scale (z : ℂ × ℂ) : ℝ :=
  ((2 : ℝ) / ‖4 * axisPow q z - 3 * radialPow q z‖) ^ ((q : ℝ)⁻¹)

theorem scale_pow (hq : q ≠ 0) (z : ℂ × ℂ) :
    scale q z ^ q = 2 / ‖4 * axisPow q z - 3 * radialPow q z‖ :=
  Real.rpow_inv_natCast_pow (by positivity) hq

/-- The fibred coordinates on the region. -/
def fibred (hq : q ≠ 0) (z : region q) : SolidTorus :=
  (dir (4 * axisPow q z.1 - 3 * radialPow q z.1),
    ⟨(scale q z.1 : ℂ) * (2 * z.1.2), mem_closedBall_zero_iff.2 (by
      have h0 := norm_pos_iff.2 (mem_region_ne_zero hq z)
      refine (pow_le_one_iff_of_nonneg (norm_nonneg _) hq).1 ?_
      rw [norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (by unfold scale; positivity),
        scale_pow hq, ← norm_pow, show (2 * z.1.2) ^ q = axisPow q z.1 from rfl,
        div_mul_eq_mul_div, div_le_one h0]
      exact (norm_le_iff _ _).2 z.2.2)⟩)

theorem coneCoord_fibred (hq : q ≠ 0) (z : region q) :
    coneCoord q (fibred hq z) = 2 * axisPow q z.1 / (4 * axisPow q z.1 - 3 * radialPow q z.1) := by
  set N := 4 * axisPow q z.1 - 3 * radialPow q z.1
  have hN : N ≠ 0 := mem_region_ne_zero hq z
  show ((scale q z.1 : ℂ) * (2 * z.1.2)) ^ q * conj (dir N : ℂ) = _
  rw [mul_pow, ← ofReal_pow, scale_pow hq, show (2 * z.1.2) ^ q = axisPow q z.1 from rfl,
    coe_dir_eq_div hN, map_div₀, conj_ofReal]
  push_cast
  have : conj N * N = (‖N‖ : ℂ) * ‖N‖ := by
    rw [← normSq_eq_conj_mul_self, ← norm_mul_self_eq_normSq, ofReal_mul]
  have h0 : (‖N‖ : ℂ) ≠ 0 := by simpa using hN
  rw [show (4 : ℂ) * axisPow q z.1 - 3 * radialPow q z.1 = N from rfl]
  clear_value N
  field_simp
  linear_combination axisPow q z.1 * this

theorem continuous_fibred (hq : q ≠ 0) : Continuous (fibred hq) := by
  have hN : Continuous fun z : region q => 4 * axisPow q z.1 - 3 * radialPow q z.1 := by
    unfold axisPow radialPow; fun_prop
  refine Continuous.prodMk (continuous_iff_continuousAt.2 fun z =>
    (continuousAt_dir (mem_region_ne_zero hq z)).comp
      (f := fun z : region q => 4 * axisPow q z.1 - 3 * radialPow q z.1) hN.continuousAt)
          (Continuous.subtype_mk ?_ _)
  refine (continuous_ofReal.comp ?_).mul (by fun_prop)
  exact (continuous_const.div hN.norm fun z => norm_ne_zero_iff.2 (mem_region_ne_zero hq z))
    |>.rpow_const fun _ => Or.inr (by positivity)

theorem bijective_fibred (hq : q ≠ 0) : Function.Bijective (fibred hq) := by
  constructor
  · intro z z' h
    have h0 := norm_pos_iff.2 (mem_region_ne_zero hq z)
    have h0' := norm_pos_iff.2 (mem_region_ne_zero hq z')
    have hs : ∀ z : region q, 0 < scale q z.1 := fun z =>
      Real.rpow_pos_of_pos (div_pos two_pos (norm_pos_iff.2 (mem_region_ne_zero hq z))) _
    set t := scale q z.1 / scale q z'.1 with ht
    have htpos : 0 < t := div_pos (hs z) (hs z')
    have e2 : z'.1.2 = t * z.1.2 := by
      have h2 := congrArg (fun y : SolidTorus => (y.2 : ℂ)) h
      simp only [fibred] at h2
      have : (scale q z'.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (hs z').ne'
      rw [ht, ofReal_div]
      field_simp
      linear_combination (-1 / 2 : ℂ) * h2
    have eA : axisPow q z'.1 = (t ^ q : ℝ) * axisPow q z.1 := by
      rw [axisPow, axisPow, e2, ofReal_pow, ← mul_pow]; ring_nf
    have eN : 4 * axisPow q z'.1 - 3 * radialPow q z'.1 =
        (t ^ q : ℝ) * (4 * axisPow q z.1 - 3 * radialPow q z.1) := by
      have h1 := congrArg (fun y : SolidTorus => y.1) h
      simp only [fibred] at h1
      conv_lhs => rw [← coe_dir (4 * axisPow q z'.1 - 3 * radialPow q z'.1), ← h1]
      conv_rhs => rw [← coe_dir (4 * axisPow q z.1 - 3 * radialPow q z.1)]
      rw [← mul_assoc, ← ofReal_mul]
      congr 2
      rw [ht, div_pow, scale_pow hq, scale_pow hq]
      field_simp
    have eB : radialPow q z'.1 = (t ^ q : ℝ) * radialPow q z.1 := by
      linear_combination (4 / 3 : ℂ) * eA - (1 / 3 : ℂ) * eN
    have n1 : ‖z'.1.1‖ = t * ‖z.1.1‖ := by
      refine (pow_left_inj₀ (norm_nonneg _) (by positivity) hq).1 ?_
      rw [← norm_radialPow hq, eB, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
        norm_radialPow hq, mul_pow]
    have e1 : z'.1.1 = t * z.1.1 := by
      by_cases hz : z.1.1 = 0
      · rw [hz, norm_zero, mul_zero, norm_eq_zero] at n1
        rw [hz, n1, mul_zero]
      · refine mul_left_cancel₀ (a := ((t * ‖z.1.1‖) ^ (q - 1) : ℂ))
          (pow_ne_zero _ (by simp [htpos.ne', hz])) ?_
        have eB' := eB
        simp only [radialPow, n1, ofReal_pow, ofReal_mul] at eB'
        have hq' : (t : ℂ) ^ q = (t : ℂ) ^ (q - 1) * t := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq)]
        rw [eB', hq', mul_pow]
        ring
    have hzz : z'.1 = (t : ℂ) • z.1 := Prod.ext e1 e2
    have h1 : t = 1 := by
      have := z'.2.1
      rwa [hzz, norm_smul, norm_real, z.2.1, mul_one, Real.norm_of_nonneg htpos.le] at this
    exact Subtype.ext (by rw [hzz, h1, ofReal_one, one_smul])
  · intro y
    set A : ℂ := (y.2 : ℂ) ^ q / 2
    set B : ℂ := (4 * A - y.1) / 3
    have hN : 4 * A - 3 * B = y.1 := by simp only [B]; ring
    set w₁ : ℂ := ((‖B‖ ^ ((q : ℝ)⁻¹) : ℝ) : ℂ) * dir B
    set w₂ : ℂ := (y.2 : ℂ) / (2 * ((2 : ℝ) ^ ((q : ℝ)⁻¹) : ℝ))
    have hrq : (((2 : ℝ) ^ ((q : ℝ)⁻¹) : ℝ) : ℂ) ^ q = 2 := by
      rw [← ofReal_pow, Real.rpow_inv_natCast_pow (by norm_num) hq, ofReal_ofNat]
    have hA : axisPow q (w₁, w₂) = A := by
      show (2 * w₂) ^ q = _
      have : (2 : ℂ) * w₂ = (y.2 : ℂ) / ((2 : ℝ) ^ ((q : ℝ)⁻¹) : ℝ) := by
        simp only [w₂]; field_simp
      rw [this, div_pow, hrq]
    have hn₁ : ‖w₁‖ = ‖B‖ ^ ((q : ℝ)⁻¹) := by
      rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    have hB : radialPow q (w₁, w₂) = B := by
      show ((‖w₁‖ ^ (q - 1) : ℝ) : ℂ) * w₁ = B
      rw [hn₁, show w₁ = ((‖B‖ ^ ((q : ℝ)⁻¹) : ℝ) : ℂ) * dir B from rfl, ← mul_assoc, ← ofReal_mul,
        ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq),
        Real.rpow_inv_natCast_pow (norm_nonneg _) hq, coe_dir]
    have hw : ((w₁, w₂) : ℂ × ℂ) ≠ 0 := fun h => by
      have h1 : axisPow q (w₁, w₂) = 0 := by rw [h]; simp [axisPow, hq]
      have h2 : radialPow q (w₁, w₂) = 0 := by rw [h]; simp [radialPow]
      rw [← hA, ← hB, h1, h2] at hN
      exact Circle.coe_ne_zero y.1 (by simpa using hN.symm)
    set m := ‖((w₁, w₂) : ℂ × ℂ)‖⁻¹
    have hm : 0 < m := inv_pos.2 (norm_pos_iff.2 hw)
    set z : ℂ × ℂ := (m * w₁, m * w₂)
    have hA' : axisPow q z = (m ^ q : ℝ) * A := by
      rw [← hA]
      show (2 * ((m : ℂ) * w₂)) ^ q = _ * (2 * w₂) ^ q
      rw [ofReal_pow, ← mul_pow]; ring_nf
    have hB' : radialPow q z = (m ^ q : ℝ) * B := by
      rw [← hB]
      show ((‖(m : ℂ) * w₁‖ ^ (q - 1) : ℝ) : ℂ) * (m * w₁) = _
      have hq' : (m : ℂ) ^ q = (m : ℂ) ^ (q - 1) * m := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq)]
      simp only [radialPow, norm_mul, norm_real, Real.norm_of_nonneg hm.le, mul_pow, ofReal_mul,
        ofReal_pow, hq']
      ring
    have hN' : 4 * axisPow q z - 3 * radialPow q z = (m ^ q : ℝ) * y.1 := by
      rw [hA', hB', ← hN]; ring
    have hmem : z ∈ region q := by
      refine ⟨?_, (norm_le_iff _ _).1 ?_⟩
      · rw [show z = (m : ℂ) • (w₁, w₂) from rfl, norm_smul, norm_real,
          Real.norm_of_nonneg hm.le, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
      · rw [hN', hA', norm_mul, norm_mul, Circle.norm_coe, mul_one]
        have : ‖A‖ ≤ 1 / 2 := by
          rw [norm_div, norm_pow, Complex.norm_ofNat]
          gcongr
          exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 y.2.2)
        nlinarith [norm_nonneg ((m ^ q : ℝ) : ℂ)]
    refine ⟨⟨z, hmem⟩, Prod.ext (dir_eq (pow_pos hm q) hN') (Subtype.ext ?_)⟩
    show (scale q z : ℂ) * (2 * ((m : ℂ) * w₂)) = y.2
    have hsc : scale q z = (2 : ℝ) ^ ((q : ℝ)⁻¹) / m := by
      rw [scale, hN', norm_mul, Circle.norm_coe, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity), Real.div_rpow (by norm_num) (by positivity),
        Real.pow_rpow_inv_natCast hm.le hq]
    rw [hsc, ofReal_div]
    have : (((2 : ℝ) ^ ((q : ℝ)⁻¹) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
    simp only [w₂]
    field_simp

/-- The region is a solid torus. -/
def toSolidTorus (hq : q ≠ 0) : region q ≃ₜ SolidTorus :=
  have : CompactSpace (region q) := isCompact_iff_compactSpace.1 isCompact_region
  Homeomorph.trans
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_fibred hq))
      (continuous_fibred hq))
    { toFun := turn q (-1)
      invFun := turn q 1
      left_inv := fun y => by simpa using turn_turn hq (c := -1) (by simp) y
      right_inv := fun y => by simpa using turn_turn hq (c := 1) (by simp) y
      continuous_toFun := continuous_turn (by simp)
      continuous_invFun := continuous_turn (by simp) }

theorem toSolidTorus_apply (hq : q ≠ 0) (z : region q) :
    toSolidTorus hq z = turn q (-1) (fibred hq z) := rfl

/-- On the boundary the angle of the core is that of `A - B`, and the disc coordinate that of
`z₂`, turned back by the root of `(A - B) / N`. -/
theorem toSolidTorus_eq (hq : q ≠ 0) (z : region q) :
    (toSolidTorus hq z).1 = dir (axisPow q z.1 - radialPow q z.1) ∧
      ((toSolidTorus hq z).2 : ℂ) = (scale q z.1 : ℂ) * (2 * z.1.2) *
        ((rootDir q ((axisPow q z.1 - radialPow q z.1) /
          (4 * axisPow q z.1 - 3 * radialPow q z.1)))⁻¹ : Circle) := by
  set A := axisPow q z.1
  set B := radialPow q z.1
  set N := 4 * A - 3 * B
  have hN : N ≠ 0 := mem_region_ne_zero hq z
  have e : (2 : ℂ) + ((-1 : ℝ) : ℂ) * coneCoord q (fibred hq z) = (6 : ℝ) * ((A - B) / N) := by
    rw [coneCoord_fibred, show axisPow q z.1 = A from rfl, show radialPow q z.1 = B from rfl,
      show 4 * A - 3 * B = N from rfl]
    field_simp
    push_cast
    simp only [N]
    ring
  have hs : (2 : ℂ) + ((-1 : ℝ) : ℂ) * coneCoord q (fibred hq z) ≠ 0 :=
    slitPlane_ne_zero (two_add_mem_slitPlane (by simp) (norm_coneCoord_le q _))
  have hAB : (A - B) / N ≠ 0 := fun h => hs (by rw [e, h, mul_zero])
  rw [toSolidTorus_apply]
  constructor
  · show dir N * dir _ = _
    rw [← dir_mul hN hs, e]
    refine dir_eq (r := 6 * ‖A - B‖)
      (mul_pos (by norm_num) (norm_pos_iff.2 (div_ne_zero_iff.1 hAB).1)) ?_
    rw [ofReal_mul, mul_assoc, coe_dir]
    field_simp
  · show (scale q z.1 : ℂ) * (2 * z.1.2) *
      ((rootDir q (2 + ((-1 : ℝ) : ℂ) * coneCoord q (fibred hq z)))⁻¹ : Circle) = _
    rw [e, rootDir_real_mul q (by norm_num)]

end Canon.CableSurface.UnknottedModel

end
