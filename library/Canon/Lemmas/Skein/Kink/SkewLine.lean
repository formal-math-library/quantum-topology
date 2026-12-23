/-
The kink and its two smoothings in the complement of a line through the crossing.
-/
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Topology.SqrtLoop

/-!
# The kink and a line through its crossing

The kink crosses itself over the point `(1, 0, 0)` of `ℝ³`.  The line through this point in the
direction `(1, 0, 1)` passes between the two strands of the crossing: it misses the kink and its
two smoothings, but it meets every ball in which the three differ by the standard pictures.  The
function `x - 1 - z + i y` vanishes exactly on the line.  It has no continuous square root on the
outer annulus of the `0`-smoothing, which runs once around the line, and it has one on the inner
annulus and on the `∞`-smoothing: the two smoothings have different signs for this function.

## Main definitions and results

* `Skein.Kink.skewLine`, `Skein.Kink.skewFun`: the line and the function.
* `Skein.Kink.disjoint_kink_skewLine`, `Skein.Kink.disjoint_kinkZero_skewLine`,
  `Skein.Kink.disjoint_kinkInfty_skewLine`: the line misses the kink and its smoothings.
* `Skein.Kink.sqrtSign_kinkZero_skewFun`, `Skein.Kink.sqrtSign_kinkInfty_skewFun`: the signs of
  the two smoothings are `-1` and `1`.
-/

open scoped Manifold ContDiff
open Set Real SqrtSection

noncomputable section

namespace Skein.Kink

/-- The line of `ℝ³` through the point `(1, 0, 0)`, over which the kink crosses itself, in the
direction `(1, 0, 1)`. -/
def skewLine : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 = 1 + q 2 ∧ q 1 = 0}

/-- The complex function `x - 1 - z + i y` of `ℝ³`, which vanishes exactly on the skew line. -/
def skewFun (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((q 0 - 1 - q 2 : ℝ) : ℂ) + ((q 1 : ℝ) : ℂ) * Complex.I

/-- The function `x - 1 - z + i y` vanishes exactly on the skew line. -/
theorem skewFun_eq_zero_iff {q : EuclideanSpace ℝ (Fin 3)} : skewFun q = 0 ↔ q ∈ skewLine := by
  rw [Complex.ext_iff]
  simp only [skewFun, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im, skewLine, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩

/-- The function `x - 1 - z + i y` is continuous. -/
theorem continuous_skewFun : Continuous skewFun := by
  have h : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  exact (Complex.continuous_ofReal.comp (((h 0).sub continuous_const).sub (h 2))).add
    ((Complex.continuous_ofReal.comp (h 1)).mul continuous_const)

/-- The skew line is closed. -/
theorem isClosed_skewLine : IsClosed skewLine := by
  have e : skewLine = skewFun ⁻¹' {0} := by
    ext q
    exact skewFun_eq_zero_iff.symm
  rw [e]
  exact isClosed_singleton.preimage continuous_skewFun

/-- The hill is at least `1/2` on the interval where `x² ≤ 1/2`. -/
theorem half_le_hill {x : ℝ} (h : x * x ≤ 1 / 2) : 1 / 2 ≤ hill x := by
  have h1 : Real.smoothTransition (1 / 2) = 1 / 2 := by
    have hpos := expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    unfold Real.smoothTransition
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  rw [← h1]
  exact Real.smoothTransition.monotone (by linarith)

/-- A point of the image of the exponential polar covering on the half-plane `y = 0`, `x > 0`
comes from the points whose angle coordinate `x + y` is an integer multiple of `192`; its first
coordinate is then its distance from the third axis. -/
theorem exists_int_of_cover {p : EuclideanSpace ℝ (Fin 3)} (h1 : cover p 1 = 0)
    (h0 : 0 < cover p 0) :
    (∃ k : ℤ, p 0 + p 1 = 192 * k) ∧ cover p 0 = exp (π / 96 * (p 0 - p 1)) := by
  rw [cover_apply_one] at h1
  rw [cover_apply_zero] at h0 ⊢
  have hE := exp_pos (π / 96 * (p 0 - p 1))
  have hsin : sin (π / 96 * (p 0 + p 1)) = 0 := (mul_eq_zero.1 h1).resolve_left hE.ne'
  have hcos : 0 < cos (π / 96 * (p 0 + p 1)) := by
    by_contra hc
    push Not at hc
    nlinarith
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
  rw [← hn, Real.cos_int_mul_pi] at hcos
  have hev : Even n := by
    rcases Int.even_or_odd n with hn' | hn'
    · exact hn'
    · rw [hn'.neg_one_zpow] at hcos
      norm_num at hcos
  obtain ⟨k, rfl⟩ := hev
  have hcos1 : cos (π / 96 * (p 0 + p 1)) = 1 := by
    rw [← hn, Real.cos_int_mul_pi, Even.neg_one_zpow ⟨k, rfl⟩]
  refine ⟨⟨k, ?_⟩, by rw [hcos1, mul_one]⟩
  have hpi := pi_pos
  push_cast at hn
  have : π * (p 0 + p 1) = π * (192 * k) := by linear_combination (-96 : ℝ) * hn
  exact mul_left_cancel₀ hpi.ne' this

/-- The zigzag vanishes at the integer multiples of `192`. -/
theorem zig_int (k : ℤ) : zig (192 * k) = 0 := by
  have h0 : zig 0 = 0 := zig_of_abs_le (by norm_num)
  have h := zig_add_int 0 k
  rw [zero_add, h0, mul_zero] at h
  exact h

/-- The skew line misses the kink: at the heights of the upper strand it has left the strand on
the outer side, and at the heights of the lower strand on the inner side. -/
theorem disjoint_kink_skewLine :
    Disjoint (kink : Set (EuclideanSpace ℝ (Fin 3))) skewLine := by
  rw [Set.disjoint_left, coe_kink]
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩ ⟨hq0, hq1⟩
  rw [cover_apply_two] at hq0
  have hhill0 := hill_nonneg ((p 0 - p 1 + zig (p 0 + p 1)) / 2)
  have hhill1 := hill_le_one ((p 0 - p 1 + zig (p 0 + p 1)) / 2)
  have hz : |p 2| ≤ 1 := by
    rw [h2, abs_mul, abs_of_nonneg hhill0]
    have := abs_sgn_le_one (p 0 + p 1)
    nlinarith [abs_nonneg (sgn (p 0 + p 1))]
  have hz' := abs_le.1 hz
  have hpos : 0 < cover p 0 := by
    rcases (by linarith : (0 : ℝ) ≤ cover p 0).lt_or_eq with h | h
    · exact h
    · exfalso
      have hE := exp_pos (π / 96 * (p 0 - p 1))
      have e0 := h.symm
      have e1 := hq1
      rw [cover_apply_zero] at e0
      rw [cover_apply_one] at e1
      have hc := (mul_eq_zero.1 e0).resolve_left hE.ne'
      have hs := (mul_eq_zero.1 e1).resolve_left hE.ne'
      have := Real.sin_sq_add_cos_sq (π / 96 * (p 0 + p 1))
      rw [hc, hs] at this
      norm_num at this
  obtain ⟨⟨k, hk⟩, hexp⟩ := exists_int_of_cover hq1 hpos
  rw [hk, zig_int, sub_zero] at h1
  have hsg : sgn (192 * (k : ℝ)) = (-1) ^ k := by
    have h0 : sgn 0 = 1 := sgn_of_abs_le (by norm_num)
    have h := sgn_add_int 0 k
    rw [zero_add, h0, mul_one] at h
    exact h
  rw [hk, zig_int, add_zero, hsg] at h2
  have hh : 1 / 2 ≤ hill ((p 0 - p 1) / 2) := by
    apply half_le_hill
    have := abs_le.1 h1
    nlinarith
  have habs : 1 / 2 ≤ |p 2| := by
    rw [h2, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_nonneg (by linarith)]
    exact hh
  have hpi := pi_pos
  have hpi4 := pi_le_four
  have hu := abs_le.1 h1
  have ha1 : π / 96 * (p 0 - p 1) ≤ 1 / 48 := by nlinarith
  have ha2 : -(1 / 48) ≤ π / 96 * (p 0 - p 1) := by nlinarith
  have hE := exp_pos (π / 96 * (p 0 - p 1))
  have hlow := add_one_le_exp (π / 96 * (p 0 - p 1))
  have hup := add_one_le_exp (-(π / 96 * (p 0 - p 1)))
  have hmul : exp (π / 96 * (p 0 - p 1)) * exp (-(π / 96 * (p 0 - p 1))) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hup' : exp (π / 96 * (p 0 - p 1)) ≤ 48 / 47 := by nlinarith
  rw [hexp] at hq0
  have : |p 2| < 1 / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  linarith

/-- The skew line misses the `0`-smoothing of the kink. -/
theorem disjoint_kinkZero_skewLine :
    Disjoint (kinkZero : Set (EuclideanSpace ℝ (Fin 3))) skewLine := by
  rw [Set.disjoint_left, coe_kinkZero]
  rintro _ ⟨p, ⟨h2, h⟩, rfl⟩ ⟨hq0, hq1⟩
  rw [cover_apply_two, h2, add_zero] at hq0
  obtain ⟨-, hexp⟩ := exists_int_of_cover hq1 (by rw [hq0]; exact one_pos)
  rw [hq0] at hexp
  have hpi := pi_pos
  have hu : p 0 - p 1 = 0 := by
    have h0 : π / 96 * (p 0 - p 1) = 0 := by
      rw [← exp_eq_one_iff]
      exact hexp.symm
    rcases mul_eq_zero.1 h0 with h' | h'
    · exact absurd h' (by positivity)
    · exact h'
  rw [hu, abs_zero, zero_sub, abs_neg] at h
  have := one_le_smoothAbs (zig (p 0 + p 1))
  rw [abs_of_nonneg (by linarith)] at h
  linarith

/-- The skew line misses the `∞`-smoothing of the kink. -/
theorem disjoint_kinkInfty_skewLine :
    Disjoint (kinkInfty : Set (EuclideanSpace ℝ (Fin 3))) skewLine := by
  rw [Set.disjoint_left, coe_kinkInfty]
  rintro _ ⟨p, ⟨h2, h, -⟩, rfl⟩ ⟨hq0, hq1⟩
  rw [cover_apply_two, h2, add_zero] at hq0
  obtain ⟨⟨k, hk⟩, -⟩ := exists_int_of_cover hq1 (by rw [hq0]; exact one_pos)
  rw [hk, zig_int, sub_zero] at h
  have := one_le_smoothAbs (p 0 - p 1)
  rw [abs_of_nonneg (by linarith)] at h
  linarith

/-! ### The signs of the two smoothings -/

/-- The function `x - 1 - z + i y` has a continuous square root on the `∞`-smoothing of the
kink, which does not meet the half-plane `y = 0`, `x > 0`. -/
theorem hasSqrtOn_skewFun_kinkInfty :
    HasSqrtOn skewFun (kinkInfty : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine hasSqrtOn_of_neg_mem_slitPlane continuous_skewFun.continuousOn fun q hq => ?_
  rw [coe_kinkInfty] at hq
  obtain ⟨p, ⟨h2, h, -⟩, rfl⟩ := hq
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨hre, him⟩ := hcon
  simp only [skewFun, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.neg_im, Complex.add_im, Complex.mul_im, zero_add, neg_eq_zero] at hre him
  rw [cover_apply_two, h2] at hre
  obtain ⟨⟨k, hk⟩, -⟩ := exists_int_of_cover him (by linarith)
  rw [hk, zig_int, sub_zero] at h
  have := one_le_smoothAbs (p 0 - p 1)
  rw [abs_of_nonneg (by linarith)] at h
  linarith

/-- The sign of the `∞`-smoothing of the kink for the function `x - 1 - z + i y` is `1`. -/
theorem sqrtSign_kinkInfty_skewFun : kinkInfty.sqrtSign skewFun = 1 := by
  have hb := isLatticeCover_cover.isBandFamily
    (isBandFamilyMod_ringBand (u := 0) ⟨le_rfl, zero_le_one⟩)
  have hL : (kinkInfty : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet (fun (_ : Fin 1) p => cover (ringBand 0 p)) := (bandSet_comp cover _).symm
  rw [kinkInfty.sqrtSign_eq_prod_band hb hL, Fin.prod_univ_one]
  refine pieceSign_of_hasSqrtOn (hasSqrtOn_skewFun_kinkInfty.mono ?_)
  rw [hL, bandSet_eq_iUnion]
  exact subset_iUnion _ 0

/-- The square root along the parameter line of the function `x - 1 - z + i y` on the core of
the outer annulus of the `0`-smoothing of the kink: the core is at the distance
`exp (π ridge (192 s) / 96) > 1` from the third axis at the angle `2 π s`. -/
def skewRoot (s : ℝ) : ℂ :=
  Complex.exp ((π * s : ℝ) * Complex.I) *
    Complex.exp (Complex.log ((exp (π / 96 * ridge (192 * s)) : ℝ) -
      Complex.exp (-((2 * π * s : ℝ) * Complex.I))) / 2)

/-- The point under the square root lies in the slit plane. -/
theorem skewRoot_mem_slitPlane (s : ℝ) :
    ((exp (π / 96 * ridge (192 * s)) : ℝ) : ℂ) - Complex.exp (-((2 * π * s : ℝ) * Complex.I)) ∈
      Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hr := one_le_ridge (192 * s)
  have hpi := pi_pos
  have h1 : 1 < exp (π / 96 * ridge (192 * s)) := by
    rw [Real.one_lt_exp_iff]
    positivity
  have e : Complex.exp (-((2 * π * s : ℝ) * Complex.I)) =
      Complex.exp (((-(2 * π * s) : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  rw [Complex.sub_re, Complex.ofReal_re, e, Complex.exp_ofReal_mul_I_re]
  have := Real.cos_le_one (-(2 * π * s))
  linarith

/-- The square root along the core is continuous. -/
theorem continuous_skewRoot : Continuous skewRoot := by
  unfold skewRoot
  have h1 : Continuous fun s : ℝ => ((π * s : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const
  have h2 : Continuous fun s : ℝ => ((exp (π / 96 * ridge (192 * s)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (contDiff_ridge.continuous.comp (continuous_const.mul continuous_id))))
  have h3 : Continuous fun s : ℝ => Complex.exp (-((2 * π * s : ℝ) * Complex.I)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
      continuous_const).neg.cexp
  exact h1.cexp.mul (((h2.sub h3).clog skewRoot_mem_slitPlane).div_const 2).cexp

/-- The square root along the core changes sign after one period. -/
theorem skewRoot_add_one (s : ℝ) : skewRoot (s + 1) = -skewRoot s := by
  unfold skewRoot
  have e1 : ((π * (s + 1) : ℝ) : ℂ) * Complex.I = (π * s : ℝ) * Complex.I + π * Complex.I := by
    push_cast
    ring
  have e2 : -(((2 * π * (s + 1) : ℝ) : ℂ) * Complex.I) =
      -((2 * π * s : ℝ) * Complex.I) - 2 * π * Complex.I := by
    push_cast
    ring
  have e3 : ridge (192 * (s + 1)) = ridge (192 * s) := by
    have := ridge_add_int (192 * s) 1
    rw [← this]
    congr 1
    push_cast
    ring
  rw [e1, e2, e3, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_sub,
    Complex.exp_two_pi_mul_I, div_one]
  ring

/-- On the core of the outer annulus of the `0`-smoothing of the kink, the square of the square
root along the core is the function `x - 1 - z + i y`. -/
theorem skewRoot_sq (s : ℝ) :
    skewRoot s ^ 2 = skewFun (cover (zeroBands zeroCentre zeroWidth 0 0 (s, 0))) := by
  have hsub := zeroBands_apply_sub zeroCentre zeroWidth 0 0 s 0
  have hadd := zeroBands_apply_add zeroCentre zeroWidth 0 0 s 0
  have htwo := zeroBands_apply_two zeroCentre zeroWidth 0 0 (s, 0)
  have hsub' : zeroBands zeroCentre zeroWidth 0 0 (s, 0) 0 -
      zeroBands zeroCentre zeroWidth 0 0 (s, 0) 1 = ridge (192 * s) := by
    rw [hsub]
    simp [zeroSign]
  have hne := Complex.slitPlane_ne_zero (skewRoot_mem_slitPlane s)
  have e : Complex.exp (Complex.log ((exp (π / 96 * ridge (192 * s)) : ℝ) -
      Complex.exp (-((2 * π * s : ℝ) * Complex.I))) / 2) ^ 2 =
      (exp (π / 96 * ridge (192 * s)) : ℝ) - Complex.exp (-((2 * π * s : ℝ) * Complex.I)) := by
    rw [← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (Complex.log ((exp (π / 96 * ridge (192 * s)) : ℝ) -
        Complex.exp (-((2 * π * s : ℝ) * Complex.I))) / 2) =
        Complex.log ((exp (π / 96 * ridge (192 * s)) : ℝ) -
          Complex.exp (-((2 * π * s : ℝ) * Complex.I))) := by
      push_cast
      ring
    rw [this, Complex.exp_log hne]
  have e' : Complex.exp ((π * s : ℝ) * Complex.I) ^ 2 =
      Complex.exp ((2 * π * s : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e'' : Complex.exp ((2 * π * s : ℝ) * Complex.I) *
      Complex.exp (-((2 * π * s : ℝ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  unfold skewRoot
  rw [mul_pow, e, e', mul_sub, e'']
  apply Complex.ext
  · simp only [skewFun, Complex.sub_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.one_re, Complex.add_re, Complex.I_re, Complex.I_im, mul_one, sub_self, add_zero]
    rw [cover_apply_zero, cover_apply_two, htwo, hsub', hadd]
    have : π / 96 * (192 * s) = 2 * π * s := by ring
    rw [this]
    ring
  · simp only [skewFun, Complex.sub_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, mul_zero,
      add_zero, Complex.one_im, sub_zero, Complex.add_im, Complex.I_re, Complex.I_im, mul_one,
      zero_add]
    rw [cover_apply_one, hsub', hadd]
    have : π / 96 * (192 * s) = 2 * π * s := by ring
    rw [this]
    ring

/-- The sign of the `0`-smoothing of the kink for the function `x - 1 - z + i y` is `-1`: the
outer annulus runs once around the skew line and the inner annulus does not. -/
theorem sqrtSign_kinkZero_skewFun : kinkZero.sqrtSign skewFun = -1 := by
  have hb := isLatticeCover_cover.isBandFamily
    (isBandFamilyMod_zeroBands zeroWidth_pos zeroCentre_sep (u := 0) ⟨le_rfl, zero_le_one⟩)
  have hL : (kinkZero : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet (fun i p => cover (zeroBands zeroCentre zeroWidth 0 i p)) :=
    (bandSet_comp cover _).symm
  have hband : ∀ i, band (fun i p => cover (zeroBands zeroCentre zeroWidth 0 i p)) i ⊆
      (kinkZero : Set (EuclideanSpace ℝ (Fin 3))) := fun i => by
    rw [hL, bandSet_eq_iUnion]
    exact subset_iUnion _ i
  rw [kinkZero.sqrtSign_eq_prod_band hb hL, Fin.prod_univ_two]
  have h0 : pieceSign skewFun
      (band (fun i p => cover (zeroBands zeroCentre zeroWidth 0 i p)) 0) = -1 := by
    have hmem : ∀ s : ℝ, cover (zeroBands zeroCentre zeroWidth 0 0 (s, 0)) ∈
        band (fun i p => cover (zeroBands zeroCentre zeroWidth 0 i p)) 0 := fun s =>
      ⟨(s, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
    refine pieceSign_of_not_hasSqrtOn (not_hasSqrtOn_of_antiperiodic
      (γ := fun s => cover (zeroBands zeroCentre zeroWidth 0 0 (s, 0))) (w := skewRoot)
      ((hb.continuous 0).comp (continuous_id.prodMk continuous_const)) hmem
      (fun s => hb.2.1 0 s 0) continuous_skewRoot skewRoot_sq skewRoot_add_one fun s h => ?_)
    exact Set.disjoint_left.1 disjoint_kinkZero_skewLine (hband 0 (hmem s))
      (skewFun_eq_zero_iff.1 h)
  have h1 : pieceSign skewFun
      (band (fun i p => cover (zeroBands zeroCentre zeroWidth 0 i p)) 1) = 1 := by
    refine pieceSign_of_hasSqrtOn
      (hasSqrtOn_of_neg_mem_slitPlane continuous_skewFun.continuousOn ?_)
    rintro _ ⟨⟨τ, s⟩, ⟨-, hs⟩, rfl⟩
    have hsub := zeroBands_apply_sub zeroCentre zeroWidth 0 1 τ s
    have htwo := zeroBands_apply_two zeroCentre zeroWidth 0 1 (τ, s)
    have hr := one_le_ridge (192 * τ)
    have hpi := pi_pos
    have hneg : zeroBands zeroCentre zeroWidth 0 1 (τ, s) 0 -
        zeroBands zeroCentre zeroWidth 0 1 (τ, s) 1 < 0 := by
      rw [hsub]
      simp only [zeroSign, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have := hs.2
      nlinarith
    have hlt : exp (π / 96 * (zeroBands zeroCentre zeroWidth 0 1 (τ, s) 0 -
        zeroBands zeroCentre zeroWidth 0 1 (τ, s) 1)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg (by positivity) hneg
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [skewFun, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [cover_apply_zero, cover_apply_two, htwo]
    have hE := exp_pos (π / 96 * (zeroBands zeroCentre zeroWidth 0 1 (τ, s) 0 -
        zeroBands zeroCentre zeroWidth 0 1 (τ, s) 1))
    have hc := Real.cos_le_one (π / 96 * (zeroBands zeroCentre zeroWidth 0 1 (τ, s) 0 +
        zeroBands zeroCentre zeroWidth 0 1 (τ, s) 1))
    nlinarith
  rw [h0, h1]
  norm_num

end Skein.Kink
