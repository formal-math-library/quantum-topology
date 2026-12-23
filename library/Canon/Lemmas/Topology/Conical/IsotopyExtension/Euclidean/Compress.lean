/-
Radial compression of a Euclidean space into a ball.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial compression into a ball

There is a smooth open embedding of `Fin n → ℝ` into a ball which is the identity on a smaller
concentric ball and contracts pairs at bounded distance far from the origin as much as desired.
It is radial for the Euclidean norm: on the squared radius it is the increasing function
`s ↦ s₀ + δ * T ((s - s₀) / δ)`, with `T y = y / (1 + y * expNegInvGlue y)`, the identity on
`y ≤ 0` and smaller than one everywhere.

## Main results

* `Topology.exists_ball_compression`.
-/

open Filter Function Set
open Topology ContDiff

noncomputable section

namespace Topology

namespace BallCompression

/-- The denominator of the bounded increasing function that is the identity on `y ≤ 0`. -/
def denom (y : ℝ) : ℝ := 1 + y * expNegInvGlue y

theorem one_le_denom (y : ℝ) : 1 ≤ denom y := by
  rcases le_total y 0 with hy | hy
  · simp [denom, expNegInvGlue.zero_of_nonpos hy]
  · have := mul_nonneg hy (expNegInvGlue.nonneg y)
    unfold denom
    linarith

theorem denom_pos (y : ℝ) : 0 < denom y := zero_lt_one.trans_le (one_le_denom y)

theorem expNegInvGlue_lt_one (y : ℝ) : expNegInvGlue y < 1 := by
  rcases le_or_gt y 0 with hy | hy
  · simp [expNegInvGlue.zero_of_nonpos hy]
  · rw [expNegInvGlue, if_neg hy.not_ge, Real.exp_lt_one_iff, neg_lt_zero]
    exact inv_pos.2 hy

/-- The squared radius of the image as a function of the squared radius: the identity up to `b`,
below `b + δ` everywhere. -/
def radial (b δ s : ℝ) : ℝ := b + (s - b) / denom ((s - b) / δ)

variable {b δ : ℝ}

theorem radial_of_le (hδ : 0 < δ) {s : ℝ} (hs : s ≤ b) : radial b δ s = s := by
  simp [radial, denom, expNegInvGlue.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) hδ.le)]

theorem radial_lt (hδ : 0 < δ) (s : ℝ) : radial b δ s < b + δ := by
  unfold radial
  gcongr
  rw [div_lt_iff₀ (denom_pos _)]
  obtain ⟨y, rfl⟩ : ∃ y, s = b + δ * y := ⟨(s - b) / δ, by field_simp; ring⟩
  have hy' : b + δ * y - b = δ * y := by ring
  rw [hy', mul_div_cancel_left₀ y hδ.ne']
  refine mul_lt_mul_of_pos_left ?_ hδ
  rcases le_or_gt y 0 with hy | hy
  · exact hy.trans_lt (denom_pos y)
  · have h := Real.add_one_lt_exp (x := -y⁻¹) (by simp [hy.ne'])
    have h' := mul_lt_mul_of_pos_left h hy
    rw [mul_add, mul_one, mul_neg, mul_inv_cancel₀ hy.ne'] at h'
    rw [denom, expNegInvGlue, if_neg hy.not_ge]
    linarith

theorem contDiff_radial : ContDiff ℝ ∞ (radial b δ) := by
  refine contDiff_const.add ((contDiff_id.sub contDiff_const).div ?_ fun s => (denom_pos _).ne')
  have hy : ContDiff ℝ ∞ fun s : ℝ => (s - b) / δ := (contDiff_id.sub contDiff_const).div_const δ
  exact contDiff_const.add (hy.mul (expNegInvGlue.contDiff.comp hy))

theorem exists_hasDerivAt_radial (hδ : 0 < δ) (s : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (radial b δ) d s := by
  obtain ⟨y, rfl⟩ : ∃ y, s = b + δ * y := ⟨(s - b) / δ, by field_simp; ring⟩
  have hE : HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have hy : (b + δ * y - b) / δ = y := by field_simp; ring
  have hs : HasDerivAt (fun s : ℝ => (s - b) / δ) (1 / δ) (b + δ * y) :=
    ((hasDerivAt_id _).sub_const b).div_const δ
  have hD : HasDerivAt (fun s : ℝ => denom ((s - b) / δ))
      ((expNegInvGlue y + y * ((y⁻¹) ^ 2 * expNegInvGlue y)) * (1 / δ)) (b + δ * y) :=
    HasDerivAt.comp (b + δ * y) (h₂ := denom) (by
      rw [hy]
      have := ((hasDerivAt_id y).mul hE).const_add 1
      simp only [id, one_mul] at this
      exact this) hs
  have h := (((hasDerivAt_id _).sub_const b).div hD (denom_pos _).ne').const_add b
  refine ⟨_, div_pos ?_ (pow_pos (denom_pos _) 2), h⟩
  simp only [id, add_sub_cancel_left]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [denom]
  · have := expNegInvGlue_lt_one y
    rw [denom]
    field_simp
    nlinarith

theorem strictMono_radial (hδ : 0 < δ) : StrictMono (radial b δ) :=
  strictMono_of_deriv_pos fun s => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_radial (b := b) hδ s
    rwa [h.deriv]

theorem radial_zero (hb : 0 ≤ b) (hδ : 0 < δ) : radial b δ 0 = 0 := radial_of_le hδ hb

theorem radial_nonneg (hb : 0 ≤ b) (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ radial b δ s :=
  (radial_zero hb hδ).ge.trans ((strictMono_radial hδ).monotone hs)

theorem isOpen_range_radial (hδ : 0 < δ) : IsOpen (range (radial b δ)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_radial (b := b) hδ s
  rw [← ((contDiff_radial.contDiffAt (x := s)).hasStrictDerivAt' h (by simp)).map_nhds_eq hd.ne']
  exact range_mem_map

theorem contDiffAt_invFun_radial (hδ : 0 < δ) (s : ℝ) :
    ContDiffAt ℝ ∞ (invFun (radial b δ)) (radial b δ s) := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_radial (b := b) hδ s
  have hf := h.hasFDerivAt_equiv hd.ne'
  have hc := (contDiff_radial (b := b) (δ := δ)).contDiffAt (x := s)
  refine (hc.to_localInverse hf (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [(hc.hasStrictFDerivAt' hf (by simp)).eventually_right_inverse] with p hp
  conv_lhs => rw [← hp]
  exact leftInverse_invFun (strictMono_radial hδ).injective _

/-- The factor by which a vector of squared radius `s` is scaled. -/
def factor (b δ s : ℝ) : ℝ := if s ≤ b then 1 else √(radial b δ s / s)

theorem factor_pos (hb : 0 ≤ b) (hδ : 0 < δ) (s : ℝ) : 0 < factor b δ s := by
  unfold factor
  split_ifs with hs
  · exact one_pos
  · have hs' : 0 < s := hb.trans_lt (not_le.1 hs)
    exact Real.sqrt_pos.2 (div_pos
      ((radial_zero hb hδ).ge.trans_lt (strictMono_radial hδ hs')) hs')

theorem factor_sq_mul (hb : 0 ≤ b) (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s) :
    factor b δ s ^ 2 * s = radial b δ s := by
  unfold factor
  split_ifs with hsb
  · simp [radial_of_le hδ hsb]
  · have hs' : 0 < s := hb.trans_lt (not_le.1 hsb)
    rw [Real.sq_sqrt (div_nonneg (radial_nonneg hb hδ hs) hs), div_mul_cancel₀ _ hs'.ne']

theorem contDiffAt_factor (hb : 0 < b) (hδ : 0 < δ) (s : ℝ) :
    ContDiffAt ℝ ∞ (factor b δ) s := by
  rcases lt_or_ge s b with hs | hs
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hs] with t ht
    exact if_pos ht.le
  · have hs' : 0 < s := hb.trans_le hs
    have hpos : 0 < radial b δ s / s :=
      div_pos ((radial_zero hb.le hδ).ge.trans_lt (strictMono_radial hδ hs')) hs'
    refine
      ((contDiff_radial.contDiffAt.div contDiffAt_id hs'.ne').sqrt hpos.ne').congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hs'] with t ht
    simp only [factor, Pi.div_apply, id_eq]
    split_ifs with htb
    · rw [radial_of_le hδ htb, div_self ht.ne', Real.sqrt_one]
    · rfl

variable {n : ℕ}

/-- The squared Euclidean distance to the centre. -/
def sqDist (a v : Fin n → ℝ) : ℝ := ‖WithLp.toLp 2 (v - a)‖ ^ 2

theorem sqDist_nonneg (a v : Fin n → ℝ) : 0 ≤ sqDist a v := sq_nonneg _

theorem sqrt_sqDist (a v : Fin n → ℝ) : √(sqDist a v) = ‖WithLp.toLp 2 (v - a)‖ :=
  Real.sqrt_sq (norm_nonneg _)

theorem sqDist_smul (a v : Fin n → ℝ) (c : ℝ) :
    sqDist a (a + c • (v - a)) = c ^ 2 * sqDist a v := by
  simp [sqDist, norm_smul, mul_pow]

theorem contDiff_sqDist (a : Fin n → ℝ) : ContDiff ℝ ∞ (sqDist a) :=
  (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm.contDiff.comp
    (contDiff_id.sub contDiff_const))).norm_sq ℝ

theorem norm_le_norm_toLp (u : Fin n → ℝ) : ‖u‖ ≤ ‖WithLp.toLp 2 u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (WithLp.toLp 2 u) i

theorem norm_toLp_le (u : Fin n → ℝ) : ‖WithLp.toLp 2 u‖ ≤ (n + 1) * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg u))
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin n, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm u i
    _ = n * ‖u‖ ^ 2 := by simp
    _ ≤ ((n + 1) * ‖u‖) ^ 2 := by
        rw [mul_pow]
        gcongr
        nlinarith [n.cast_nonneg (α := ℝ)]

/-- The radial compression. -/
def compress (b δ : ℝ) (a v : Fin n → ℝ) : Fin n → ℝ := a + factor b δ (sqDist a v) • (v - a)

theorem sqDist_compress (hb : 0 ≤ b) (hδ : 0 < δ) (a v : Fin n → ℝ) :
    sqDist a (compress b δ a v) = radial b δ (sqDist a v) := by
  rw [compress, sqDist_smul, factor_sq_mul hb hδ (sqDist_nonneg a v)]

/-- The inverse of the radial compression on its image. -/
def expand (b δ : ℝ) (a w : Fin n → ℝ) : Fin n → ℝ :=
  a + (factor b δ (invFun (radial b δ) (sqDist a w)))⁻¹ • (w - a)

theorem expand_compress (hb : 0 ≤ b) (hδ : 0 < δ) (a v : Fin n → ℝ) :
    expand b δ a (compress b δ a v) = v := by
  rw [expand, sqDist_compress hb hδ, leftInverse_invFun (strictMono_radial hδ).injective, compress,
    add_sub_cancel_left, inv_smul_smul₀ (factor_pos hb hδ _).ne', add_sub_cancel]

theorem range_compress (hb : 0 ≤ b) (hδ : 0 < δ) (a : Fin n → ℝ) :
    range (compress b δ a) = sqDist a ⁻¹' range (radial b δ) := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, (sqDist_compress hb hδ a v).symm⟩
  · rintro ⟨s, hs⟩
    have hs0 : 0 ≤ s := (strictMono_radial (b := b) hδ).le_iff_le.1 <| by
      rw [radial_zero hb hδ, hs]
      exact sqDist_nonneg a w
    have hc := factor_pos hb hδ s
    refine ⟨a + (factor b δ s)⁻¹ • (w - a), ?_⟩
    have hsq : sqDist a (a + (factor b δ s)⁻¹ • (w - a)) = s := by
      rw [sqDist_smul, ← hs, ← factor_sq_mul hb hδ hs0]
      field_simp
    rw [compress, hsq, add_sub_cancel_left, smul_inv_smul₀ hc.ne', add_sub_cancel]

theorem contDiff_compress (hb : 0 < b) (hδ : 0 < δ) (a : Fin n → ℝ) :
    ContDiff ℝ ∞ (compress b δ a) :=
  contDiff_const.add
    ((contDiff_iff_contDiffAt.2 fun v => (contDiffAt_factor hb hδ _).comp v
      (contDiff_sqDist a).contDiffAt).smul (contDiff_id.sub contDiff_const))

theorem contDiffOn_invFun_compress (hb : 0 < b) (hδ : 0 < δ) (a : Fin n → ℝ) :
    ContDiffOn ℝ ∞ (invFun (compress b δ a)) (range (compress b δ a)) := by
  refine ContDiffOn.congr (f := expand b δ a) ?_ ?_
  · rintro _ ⟨v, rfl⟩
    refine ContDiffAt.contDiffWithinAt ?_
    have h := contDiffAt_invFun_radial (b := b) hδ (sqDist a v)
    rw [← sqDist_compress hb.le hδ a v] at h
    exact contDiffAt_const.add ((((contDiffAt_factor hb hδ _).comp _
      (h.comp _ (contDiff_sqDist a).contDiffAt)).inv (factor_pos hb.le hδ _).ne').smul
        (contDiffAt_id.sub contDiffAt_const))
  · rintro _ ⟨v, rfl⟩
    rw [expand_compress hb.le hδ,
      leftInverse_invFun (LeftInverse.injective (expand_compress hb.le hδ a))]

theorem exists_dist_compress_lt (hb : 0 < b) (hδ : 0 < δ) (a : Fin n → ℝ) (L : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ M, ∀ v w, M ≤ ‖v‖ → dist v w ≤ L → dist (compress b δ a v) (compress b δ a w) < η := by
  set ρ : ℝ → ℝ := fun s => √(radial b δ s) with hρ
  have hmono : Monotone ρ := fun s t h => Real.sqrt_le_sqrt ((strictMono_radial hδ).monotone h)
  have hbdd : BddAbove (range ρ) :=
    ⟨√(b + δ), by rintro _ ⟨s, rfl⟩; exact Real.sqrt_le_sqrt (radial_lt hδ s).le⟩
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 (tendsto_atTop_ciSup hmono hbdd) (η / 4) (by linarith)
  set K := √(b + δ) * ((n + 2) * L) with hK
  refine ⟨L + ‖a‖ + max 1 (max S (2 * |K| / η + 1)), fun v w hv hvw => ?_⟩
  set m := max 1 (max S (2 * |K| / η + 1)) with hm
  have hL : 0 ≤ L := dist_nonneg.trans hvw
  have hvw' : ‖v - w‖ ≤ L := by rwa [← dist_eq_norm]
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmv : m ≤ ‖v - a‖ := by
    have := norm_sub_norm_le v a
    linarith
  have hmw : m ≤ ‖w - a‖ := by
    have := norm_sub_norm_le v a
    have := norm_sub_le_norm_sub_add_norm_sub v w a
    linarith
  have hbig : ∀ u : Fin n → ℝ, m ≤ ‖u - a‖ →
      m ≤ √(sqDist a u) ∧ S ≤ sqDist a u := fun u hu => by
    have h1 : m ≤ √(sqDist a u) := hu.trans ((sqrt_sqDist a u).symm ▸ norm_le_norm_toLp _)
    have h2 : m ≤ m ^ 2 := by nlinarith
    have h3 := pow_le_pow_left₀ (zero_le_one.trans hm1) h1 2
    rw [Real.sq_sqrt (sqDist_nonneg a u)] at h3
    exact ⟨h1, ((le_max_left _ _).trans (le_max_right _ _)).trans (h2.trans h3)⟩
  obtain ⟨hv1, hv2⟩ := hbig v hmv
  obtain ⟨hw1, hw2⟩ := hbig w hmw
  set cv := factor b δ (sqDist a v) with hcv
  set cw := factor b δ (sqDist a w) with hcw
  have hcv0 : 0 < cv := factor_pos hb.le hδ _
  have hrad : ∀ u, factor b δ (sqDist a u) * √(sqDist a u) = ρ (sqDist a u) := fun u => by
    rw [hρ]
    simp only
    rw [← factor_sq_mul hb.le hδ (sqDist_nonneg a u), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (factor_pos hb.le hδ _).le]
  have hcvle : cv * m ≤ √(b + δ) :=
    calc cv * m ≤ cv * √(sqDist a v) := mul_le_mul_of_nonneg_left hv1 hcv0.le
      _ = ρ (sqDist a v) := hrad v
      _ ≤ √(b + δ) := Real.sqrt_le_sqrt (radial_lt hδ _).le
  have hdiff : |√(sqDist a v) - √(sqDist a w)| ≤ (n + 1) * L := by
    rw [sqrt_sqDist, sqrt_sqDist]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← WithLp.toLp_sub, sub_sub_sub_cancel_right]
    exact (norm_toLp_le _).trans (mul_le_mul_of_nonneg_left hvw' (by positivity))
  have hρd : |ρ (sqDist a v) - ρ (sqDist a w)| ≤ η / 2 := by
    have h1 := hS _ hv2
    have h2 := hS _ hw2
    rw [Real.dist_eq] at h1 h2
    rw [abs_le]
    constructor <;> linarith [abs_lt.1 h1, abs_lt.1 h2, (abs_lt.1 h1).1, (abs_lt.1 h1).2,
      (abs_lt.1 h2).1, (abs_lt.1 h2).2]
  have hid : (cv - cw) * √(sqDist a w) =
      cv * (√(sqDist a w) - √(sqDist a v)) + (ρ (sqDist a v) - ρ (sqDist a w)) := by
    rw [← hrad v, ← hrad w]
    ring
  have hstep : |cv - cw| * ‖w - a‖ ≤ cv * ((n + 1) * L) + η / 2 :=
    calc |cv - cw| * ‖w - a‖ ≤ |cv - cw| * √(sqDist a w) := by
          rw [sqrt_sqDist]
          exact mul_le_mul_of_nonneg_left (norm_le_norm_toLp _) (abs_nonneg _)
      _ = |(cv - cw) * √(sqDist a w)| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ cv * ((n + 1) * L) + η / 2 := by
          rw [hid]
          refine (abs_add_le _ _).trans (add_le_add ?_ hρd)
          rw [abs_mul, abs_of_pos hcv0, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left hdiff hcv0.le
  have hsmall : cv * ((n + 2) * L) < η / 2 := by
    have h1 : 2 * |K| / η + 1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : cv * ((n + 2) * L) * m ≤ K := by
      rw [hK, mul_right_comm]
      exact mul_le_mul_of_nonneg_right hcvle (by positivity)
    have h3 : |K| < η / 2 * m := by
      rw [div_add_one hη.ne', div_le_iff₀ hη] at h1
      linarith
    exact lt_of_mul_lt_mul_right (h2.trans_lt ((le_abs_self K).trans_lt h3)) (zero_le_one.trans hm1)
  have heq : compress b δ a v - compress b δ a w = cv • (v - w) + (cv - cw) • (w - a) := by
    simp only [compress, ← hcv, ← hcw]
    module
  calc dist (compress b δ a v) (compress b δ a w)
      = ‖cv • (v - w) + (cv - cw) • (w - a)‖ := by rw [dist_eq_norm, heq]
    _ ≤ cv * L + (cv * ((n + 1) * L) + η / 2) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcv0]
          exact mul_le_mul_of_nonneg_left hvw' hcv0.le
        · rwa [norm_smul, Real.norm_eq_abs]
    _ = cv * ((n + 2) * L) + η / 2 := by ring
    _ < η := by linarith

end BallCompression

open BallCompression in
/-- Around every centre the space `Fin n → ℝ` is compressed into a ball by a smooth open embedding
which is the identity on a smaller ball, has a smooth inverse on its image, is uniformly
continuous, and makes pairs at bounded distance as near as desired far from the origin. -/
theorem exists_ball_compression {n : ℕ} (a : Fin n → ℝ) {r R : ℝ} (hr : 0 < r)
    (hR : (n + 1) * r < R) :
    ∃ ψ : (Fin n → ℝ) → Fin n → ℝ, ContDiff ℝ ∞ ψ ∧ Injective ψ ∧ IsOpen (range ψ) ∧
      ContDiffOn ℝ ∞ (invFun ψ) (range ψ) ∧ range ψ ⊆ Metric.ball a R ∧
      EqOn ψ id (Metric.ball a r) ∧ UniformContinuous ψ ∧
      ∀ L, ∀ η > (0 : ℝ), ∃ M, ∀ v w, M ≤ ‖v‖ → dist v w ≤ L → dist (ψ v) (ψ w) < η := by
  have hn : 0 < (n + 1 : ℝ) * r := by positivity
  set b := ((n + 1 : ℝ) * r) ^ 2 with hb'
  set δ := R ^ 2 - b with hδ'
  have hb : 0 < b := pow_pos hn 2
  have hδ : 0 < δ := sub_pos.2 (pow_lt_pow_left₀ hR hn.le two_ne_zero)
  have hfar : ∀ L, ∀ η > (0 : ℝ), ∃ M, ∀ v w, M ≤ ‖v‖ → dist v w ≤ L →
      dist (compress b δ a v) (compress b δ a w) < η :=
    fun L η hη => exists_dist_compress_lt hb hδ a L hη
  refine ⟨compress b δ a, contDiff_compress hb hδ a,
    LeftInverse.injective (expand_compress hb.le hδ a), ?_, contDiffOn_invFun_compress hb hδ a,
    ?_, ?_, ?_, hfar⟩
  · rw [range_compress hb.le hδ]
    exact (isOpen_range_radial hδ).preimage (contDiff_sqDist a).continuous
  · rintro _ ⟨v, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    refine (norm_le_norm_toLp _).trans_lt (lt_of_pow_lt_pow_left₀ 2 (hn.trans hR).le ?_)
    have := radial_lt (b := b) hδ (sqDist a v)
    rw [← sqDist_compress hb.le hδ a v] at this
    simpa [sqDist, hδ'] using this
  · intro v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have : sqDist a v ≤ b := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_toLp_le _).trans (mul_le_mul_of_nonneg_left hv.le (by positivity))) 2
    simp [compress, factor, if_pos this]
  · rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hfar 1 ε hε
    obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall (0 : Fin n → ℝ) (M + 1)).uniformContinuousOn_of_continuous
        (contDiff_compress hb hδ a).continuous.continuousOn) ε hε
    refine ⟨min d 1, lt_min hd one_pos, fun {v w} hvw => ?_⟩
    have h1 : dist v w ≤ 1 := hvw.le.trans (min_le_right _ _)
    rcases le_or_gt M ‖v‖ with h | h
    · exact hM v w h h1
    · refine hd' v ?_ w ?_ (hvw.trans_le (min_le_left _ _)) <;>
        rw [mem_closedBall_zero_iff]
      · linarith
      · have := norm_sub_norm_le w v
        rw [dist_comm, dist_eq_norm] at h1
        linarith

end Topology
