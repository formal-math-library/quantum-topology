import Canon.LambdaLattice.PrincipalGraph
import Mathlib.Tactic

/-!
# Overlaps at a quadruple point with branch weights 8, 10, 11

In a complex star-algebra with a positive trace let `a`, `b`, `c` be orthogonal minimal projections
and `x`, `y`, `T`, `E` minimal projections of the same trace with
`P (x + y + T + 11/8 E) P = P`, where `P = a + b + c`. These are the rows and columns of the square
at the branch point of a quadruple point with weights `8`, `10`, `11` behind a chain of modulus
`√5`, and with the overlaps forced there this is impossible: the vectors of `T` and `E` under `P`
pin the relative phase of their components along `a` and `b`, the columns `x` and `y` then have to
cancel between `a` and `b`, and their lengths differ.

## Main results

* `SmallIndexSubfactors.false_of_quadruple_overlaps`: there are no such projections.
-/

open LambdaLattice (IsMinimalProjection)
open Complex

namespace SmallIndexSubfactors

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {B : StarSubalgebra ℂ A}

/-- The compression of `q` by a minimal projection `p` is the quotient of `tr (p * q)` by `tr p`,
times `p`. -/
theorem mul_mul_eq_smul_of_tr (tr : A →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) {m : ℝ}
    (hm : m ≠ 0) {p q : A} (hp : IsMinimalProjection B p) (hpm : tr p = m) (hq : q ∈ B) {k : ℂ}
    (h : tr (p * q) = k * m) : p * q * p = k • p := by
  obtain ⟨c, hc⟩ := hp.2.2.2 q hq
  have h1 := congrArg tr hc
  rw [map_smul, smul_eq_mul, hpm, htr, ← mul_assoc, hp.2.1.isIdempotentElem.eq, h] at h1
  rw [hc, mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hm) h1]

/-- Between minimal projections `p`, `q` every element is a multiple of a given nonzero one. -/
theorem exists_mul_mul_eq_smul {p q u v : A} (hp : IsMinimalProjection B p) (hq : q ∈ B)
    (hqs : IsStarProjection q) (hu : u ∈ B) (hv : v ∈ B) {k : ℂ} (hk : k ≠ 0)
    (h : star (p * u * q) * (p * u * q) = k • q) : ∃ c : ℂ, p * v * q = c • (p * u * q) := by
  obtain ⟨c, hc⟩ := hp.2.2.2 (v * q * star u) (mul_mem (mul_mem hv hq) (star_mem hu))
  have h1 : k • (p * v * q) = c • (p * u * q) := by
    calc k • (p * v * q) = p * v * q * (star (p * u * q) * (p * u * q)) := by
          rw [h, mul_smul_comm, mul_assoc _ q q, hqs.isIdempotentElem.eq]
      _ = p * (v * q * star u) * p * (p * u * q) := by
          rw [star_mul, star_mul, hqs.isSelfAdjoint.star_eq, hp.2.1.isSelfAdjoint.star_eq]
          simp only [mul_assoc]
          rw [← mul_assoc q q, hqs.isIdempotentElem.eq]
      _ = c • (p * u * q) := by
          rw [hc, smul_mul_assoc, ← mul_assoc, ← mul_assoc, hp.2.1.isIdempotentElem.eq]
  refine ⟨k⁻¹ * c, ?_⟩
  rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hk, one_smul]

omit [StarModule ℂ A] in
/-- The squared length of `p * r * q` for minimal projections. -/
theorem star_mul_self_of_compress {p q r : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hr : IsStarProjection r) {k l : ℂ} (h : r * p * r = k • r) (h' : q * r * q = l • q) :
    star (p * r * q) * (p * r * q) = (k * l) • q := by
  rw [star_mul, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
    hr.isSelfAdjoint.star_eq]
  calc q * (r * p) * (p * r * q) = q * (r * (p * p) * r) * q := by noncomm_ring
    _ = (k * l) • q := by
      rw [hp.isIdempotentElem.eq, h, mul_smul_comm, smul_mul_assoc, h', smul_smul]

/-- **The phases at the quadruple point.** The bound `|1 + β + γ| ≤ 1 / 8` with `|β| = 5 / 4` and
`|γ| = 1 / 8` forces `β = -5 / 4`. -/
theorem eq_of_normSq_le {β γ : ℂ} (hβ : normSq β = 25 / 16) (hγ : normSq γ = 1 / 64)
    (h : normSq (1 + β + γ) ≤ 1 / 64) : β = -(5 / 4) := by
  simp only [normSq_apply, add_re, add_im, one_re, one_im, zero_add] at hβ hγ h
  have hre : β.re = -(5 / 4) := by
    refine le_antisymm ?_ ?_
    · nlinarith [mul_self_nonneg (1 + β.re + 2 * γ.re), mul_self_nonneg (β.im + 2 * γ.im)]
    · nlinarith [mul_self_nonneg β.im]
  rw [hre] at hβ
  have him : β.im = 0 := mul_self_eq_zero.1 (by linarith)
  refine Complex.ext ?_ ?_ <;> simp [hre, him]

/-- **No quadruple point with branch weights 8, 10, 11.** Let `a`, `b`, `c`, `x`, `y`, `T`, `E` be
minimal projections of trace `m`, with `a`, `b`, `c` orthogonal and
`P (x + y + T + 11/8 E) P = P` for `P = a + b + c`. Then the overlaps, in units of `m / 320`,
cannot be `88, 110, 1` of `T` and `64, 80, 88` of `E` with `a, b, c`, `64, 80` of `x` and `80, 20`
of `y` with `a, b`. -/
theorem false_of_quadruple_overlaps (tr : A →ₗ[ℂ] ℂ) (htr : ∀ u v, tr (u * v) = tr (v * u))
    (hpos : ∀ u, 0 ≤ (tr (star u * u)).re) {a b c x y T E : A}
    (ha : IsMinimalProjection B a) (hb : IsMinimalProjection B b) (hc : IsMinimalProjection B c)
    (hx : IsMinimalProjection B x) (hy : IsMinimalProjection B y)
    (hT : IsMinimalProjection B T) (hE : IsMinimalProjection B E)
    (hab : a * b = 0) (hac : a * c = 0) (hbc : b * c = 0) {m : ℝ} (hm : 0 < m)
    (ta : tr a = m) (tb : tr b = m) (tc : tr c = m) (tx : tr x = m) (ty : tr y = m)
    (tT : tr T = m) (tE : tr E = m)
    (aT : tr (a * T) = (88 / 320 : ℂ) * m) (bT : tr (b * T) = (110 / 320 : ℂ) * m)
    (cT : tr (c * T) = (1 / 320 : ℂ) * m) (aE : tr (a * E) = (64 / 320 : ℂ) * m)
    (bE : tr (b * E) = (80 / 320 : ℂ) * m) (cE : tr (c * E) = (88 / 320 : ℂ) * m)
    (ax : tr (a * x) = (64 / 320 : ℂ) * m) (bx : tr (b * x) = (80 / 320 : ℂ) * m)
    (ay : tr (a * y) = (80 / 320 : ℂ) * m) (bY : tr (b * y) = (20 / 320 : ℂ) * m)
    (hS : (a + b + c) * (x + y + T + (11 / 8 : ℂ) • E) * (a + b + c) = a + b + c) : False := by
  obtain ⟨haB, hap, ha0, -⟩ := id ha
  obtain ⟨hbB, hbp, -, -⟩ := id hb
  obtain ⟨hcB, hcp, -, -⟩ := id hc
  obtain ⟨hTB, hTp, -, -⟩ := id hT
  obtain ⟨hEB, hEp, hE0, -⟩ := id hE
  have inj : ∀ {u v : ℂ}, u • E = v • E → u = v := fun h => smul_left_injective ℂ hE0 h
  have sw : ∀ {u v : A} {k : ℂ}, tr (u * v) = k * m → tr (v * u) = k * m := fun h =>
    (htr _ _).trans h
  -- compressions
  have TaT := mul_mul_eq_smul_of_tr tr htr hm.ne' hT tT haB (sw aT)
  have TbT := mul_mul_eq_smul_of_tr tr htr hm.ne' hT tT hbB (sw bT)
  have TcT := mul_mul_eq_smul_of_tr tr htr hm.ne' hT tT hcB (sw cT)
  have EaE := mul_mul_eq_smul_of_tr tr htr hm.ne' hE tE haB (sw aE)
  have EbE := mul_mul_eq_smul_of_tr tr htr hm.ne' hE tE hbB (sw bE)
  have EcE := mul_mul_eq_smul_of_tr tr htr hm.ne' hE tE hcB (sw cE)
  have aTa := mul_mul_eq_smul_of_tr tr htr hm.ne' ha ta hTB aT
  have bTb := mul_mul_eq_smul_of_tr tr htr hm.ne' hb tb hTB bT
  have cTc := mul_mul_eq_smul_of_tr tr htr hm.ne' hc tc hTB cT
  have aEa := mul_mul_eq_smul_of_tr tr htr hm.ne' ha ta hEB aE
  -- the three components of `T P E` are multiples of the first
  have zz := star_mul_self_of_compress hTp hEp hap aTa EaE
  have hk : (88 / 320 * (64 / 320) : ℂ) ≠ 0 := by norm_num
  obtain ⟨β, hβ⟩ := exists_mul_mul_eq_smul hT hEB hEp haB hbB hk zz
  obtain ⟨γ, hγ⟩ := exists_mul_mul_eq_smul hT hEB hEp haB hcB hk zz
  have hsq : ∀ (z : A) (s k l : ℂ), star z * z = k • E → star (s • z) * (s • z) = l • E →
      (normSq s : ℂ) * k = l := by
    intro z s k l h h'
    rw [star_smul, smul_mul_smul_comm, h, smul_smul, Complex.star_def,
      ← normSq_eq_conj_mul_self] at h'
    exact inj h'
  have nβ : normSq β = 25 / 16 := by
    have h := hsq _ β _ _ zz (hβ ▸ star_mul_self_of_compress hTp hEp hbp bTb EbE)
    exact_mod_cast mul_right_cancel₀ hk (h.trans (by norm_num :
      (110 / 320 * (80 / 320) : ℂ) = ((25 / 16 : ℝ) : ℂ) * (88 / 320 * (64 / 320))))
  have nγ : normSq γ = 1 / 64 := by
    have h := hsq _ γ _ _ zz (hγ ▸ star_mul_self_of_compress hTp hEp hcp cTc EcE)
    exact_mod_cast mul_right_cancel₀ hk (h.trans (by norm_num :
      (1 / 320 * (88 / 320) : ℂ) = ((1 / 64 : ℝ) : ℂ) * (88 / 320 * (64 / 320))))
  set P : A := a + b + c with hP
  set w : A := T * P * E with hw
  set N : ℝ := normSq (1 + β + γ)
  have hw' : w = (1 + β + γ) • (T * a * E) := by
    rw [hw, hP, mul_add, mul_add, add_mul, add_mul, hβ, hγ, add_smul, add_smul, one_smul]
  have hww : star w * w = (((11 / 200 * N) : ℝ) : ℂ) • E := by
    rw [hw', star_smul, smul_mul_smul_comm, zz, smul_smul, Complex.star_def,
      ← normSq_eq_conj_mul_self]
    congr 1
    push_cast [N]
    ring
  have hPs : star P = P := by
    rw [hP, star_add, star_add, hap.isSelfAdjoint.star_eq, hbp.isSelfAdjoint.star_eq,
      hcp.isSelfAdjoint.star_eq]
  have hPP : P * P = P := by
    have hba : b * a = 0 := by
      have := congrArg star hab
      rwa [star_mul, hap.isSelfAdjoint.star_eq, hbp.isSelfAdjoint.star_eq, star_zero] at this
    have hca : c * a = 0 := by
      have := congrArg star hac
      rwa [star_mul, hap.isSelfAdjoint.star_eq, hcp.isSelfAdjoint.star_eq, star_zero] at this
    have hcb : c * b = 0 := by
      have := congrArg star hbc
      rwa [star_mul, hcp.isSelfAdjoint.star_eq, hbp.isSelfAdjoint.star_eq, star_zero] at this
    rw [hP]
    simp only [add_mul, mul_add, hap.isIdempotentElem.eq, hbp.isIdempotentElem.eq,
      hcp.isIdempotentElem.eq, hab, hac, hbc, hba, hca, hcb, add_zero, zero_add]
  have hTPT : T * P * T = (199 / 320 : ℂ) • T := by
    rw [hP, mul_add, mul_add, add_mul, add_mul, TaT, TbT, TcT, ← add_smul, ← add_smul]
    norm_num
  have hEPE : E * P * E = (232 / 320 : ℂ) • E := by
    rw [hP, mul_add, mul_add, add_mul, add_mul, EaE, EbE, EcE, ← add_smul, ← add_smul]
    norm_num
  have hws : star w = E * P * T := by
    rw [hw, star_mul, star_mul, hPs, hTp.isSelfAdjoint.star_eq, hEp.isSelfAdjoint.star_eq,
      mul_assoc]
  have hEPw : E * P * w = (((11 / 200 * N) : ℝ) : ℂ) • E := by
    rw [← hww, hws, hw]
    simp only [mul_assoc]
    rw [← mul_assoc T T, hTp.isIdempotentElem.eq]
  have hwPE : star w * P * E = (((11 / 200 * N) : ℝ) : ℂ) • E := by
    rw [← hEPw, hws, hw]
    simp only [mul_assoc]
  have hTPw : T * P * w = (199 / 320 : ℂ) • w := by
    rw [hw, ← mul_assoc, ← mul_assoc, hTPT, smul_mul_assoc, smul_mul_assoc]
  have hwPw : star w * P * w = (((199 / 320 * (11 / 200 * N)) : ℝ) : ℂ) • E := by
    calc star w * P * w = E * P * (T * P * w) := by rw [hws]; simp only [mul_assoc]
      _ = (199 / 320 : ℂ) • (E * P * w) := by rw [hTPw, mul_smul_comm]
      _ = _ := by
        rw [hEPw, smul_smul]
        push_cast
        ring_nf
  -- the test vector
  set W : A := (320 : ℂ) • w + (121 : ℂ) • E with hW
  set Y : A := P * W with hY
  have hYT : T * Y = (320 : ℂ) • w := by
    rw [hY, hW, ← mul_assoc, mul_add, mul_smul_comm, mul_smul_comm, hTPw, ← hw, smul_smul,
      ← add_smul]
    norm_num
  have hYE : E * Y = ((320 * (11 / 200 * N) + 121 * (232 / 320) : ℝ) : ℂ) • E := by
    rw [hY, hW, ← mul_assoc, mul_add, mul_smul_comm, mul_smul_comm, hEPw, hEPE, smul_smul,
      smul_smul, ← add_smul]
    push_cast
    ring_nf
  have hYY : star Y * Y = ((320 ^ 2 * (199 / 320 * (11 / 200 * N)) +
      2 * 320 * 121 * (11 / 200 * N) + 121 ^ 2 * (232 / 320) : ℝ) : ℂ) • E := by
    have h1 : star Y * Y = star W * P * W := by
      rw [hY, star_mul, hPs, mul_assoc, ← mul_assoc P P, hPP, mul_assoc]
    rw [h1, hW, star_add, star_smul, star_smul, hEp.isSelfAdjoint.star_eq, star_ofNat, star_ofNat]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [hwPw, hwPE, hEPw, hEPE]
    simp only [smul_smul, ← add_smul]
    push_cast
    ring_nf
  have hsum : star (x * Y) * (x * Y) + star (y * Y) * (y * Y) + star (T * Y) * (T * Y) +
      (11 / 8 : ℂ) • (star (E * Y) * (E * Y)) = star Y * Y := by
    have hsq' : ∀ {p : A}, IsStarProjection p → star (p * Y) * (p * Y) = star Y * p * Y := by
      intro p hp
      rw [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc p p,
        hp.isIdempotentElem.eq, mul_assoc]
    rw [hsq' hx.2.1, hsq' hy.2.1, hsq' hTp, hsq' hEp]
    have hPY : P * Y = Y := by rw [hY, ← mul_assoc, hPP]
    have hYP : star Y * P = star Y := by rw [hY, star_mul, hPs, mul_assoc, hPP]
    calc star Y * x * Y + star Y * y * Y + star Y * T * Y + (11 / 8 : ℂ) • (star Y * E * Y)
        = star Y * (x + y + T + (11 / 8 : ℂ) • E) * Y := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      _ = star Y * P * (x + y + T + (11 / 8 : ℂ) • E) * (P * Y) := by rw [hYP, hPY]
      _ = star Y * ((a + b + c) * (x + y + T + (11 / 8 : ℂ) • E) * (a + b + c)) * Y := by
          rw [hP]; simp only [mul_assoc]
      _ = star Y * Y := by rw [hS, hYP]
  have hN : N ≤ 1 / 64 := by
    have h := congrArg (fun u => (tr u).re) hsum
    rw [hYT, hYE, hYY] at h
    simp only [star_smul, smul_mul_smul_comm, hEp.isSelfAdjoint.star_eq, star_ofNat,
      hEp.isIdempotentElem.eq, hww, Complex.star_def, conj_ofReal, map_add, map_smul, tE,
      smul_eq_mul, add_re, mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat,
      div_ofNat_re, div_ofNat_im, mul_zero, zero_mul, sub_zero, add_zero, zero_div] at h
    have hxY := hpos (x * Y)
    have hyY := hpos (y * Y)
    have hle : (320 * 320) * (11 / 200 * N * m) +
        11 / 8 * ((320 * (11 / 200 * N) + 121 * (232 / 320)) *
          (320 * (11 / 200 * N) + 121 * (232 / 320)) * m) ≤
        (320 ^ 2 * (199 / 320 * (11 / 200 * N)) + 2 * 320 * 121 * (11 / 200 * N) +
          121 ^ 2 * (232 / 320)) * m := by linarith
    have h0 : 0 ≤ N := normSq_nonneg _
    have h2 := le_of_mul_le_mul_right (show
      ((320 * 320) * (11 / 200 * N) + 11 / 8 * ((320 * (11 / 200 * N) + 121 * (232 / 320)) *
        (320 * (11 / 200 * N) + 121 * (232 / 320)))) * m ≤
      (320 ^ 2 * (199 / 320 * (11 / 200 * N)) + 2 * 320 * 121 * (11 / 200 * N) +
        121 ^ 2 * (232 / 320)) * m by linarith) hm
    nlinarith
  have hβ' : β = -(5 / 4) := eq_of_normSq_le nβ nγ hN
  subst hβ'
  -- the entries between `a` and `b`
  have uu := star_mul_self_of_compress hap hbp hEp (r := E)
    (mul_mul_eq_smul_of_tr tr htr hm.ne' hE tE haB (sw aE))
    (mul_mul_eq_smul_of_tr tr htr hm.ne' hb tb hEB bE)
  obtain ⟨k, hk'⟩ := exists_mul_mul_eq_smul ha hbB hbp hEB hTB (by norm_num) uu
  have hk₁ : k = -(11 / 8) := by
    have h1 : E * (a * T * b) * E = (-(5 / 4) * (88 / 320 * (64 / 320)) : ℂ) • E := by
      calc E * (a * T * b) * E = E * a * (T * T) * b * E := by
            rw [hTp.isIdempotentElem.eq]; simp only [mul_assoc]
        _ = star (T * a * E) * (T * b * E) := by
          rw [star_mul, star_mul, hTp.isSelfAdjoint.star_eq, hEp.isSelfAdjoint.star_eq,
            hap.isSelfAdjoint.star_eq]
          simp only [mul_assoc]
        _ = _ := by rw [hβ, mul_smul_comm, zz, smul_smul]
    have h2 : E * (a * E * b) * E = ((64 / 320) * (80 / 320) : ℂ) • E := by
      calc E * (a * E * b) * E = (E * a * E) * (b * E) := by simp only [mul_assoc]
        _ = _ := by rw [EaE, smul_mul_assoc, ← mul_assoc, EbE, smul_smul]
    rw [hk', mul_smul_comm, smul_mul_assoc, h2, smul_smul] at h1
    linear_combination (20 : ℂ) * inj h1
  have hzero : a * x * b + a * y * b = 0 := by
    have h := congrArg (fun u => a * u * b) hS
    have haP : a * P = a := by
      rw [hP, mul_add, mul_add, hap.isIdempotentElem.eq, hab, hac, add_zero, add_zero]
    have hPb : P * b = b := by
      have hcb : c * b = 0 := by
        have := congrArg star hbc
        rwa [star_mul, hcp.isSelfAdjoint.star_eq, hbp.isSelfAdjoint.star_eq, star_zero] at this
      rw [hP, add_mul, add_mul, hbp.isIdempotentElem.eq, hab, hcb, zero_add, add_zero]
    simp only [← mul_assoc, haP] at h
    rw [mul_assoc _ P b, hPb, hab] at h
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at h
    rw [hk', hk₁, add_assoc (a * x * b + a * y * b), ← add_smul] at h
    norm_num at h
    exact h
  have hsq2 : ∀ p : A, IsMinimalProjection B p → tr p = m → ∀ k l : ℂ,
      tr (b * p) = k * m → tr (a * p) = l * m →
      a * p * b * star (a * p * b) = (k * l) • a := by
    intro p hp tp k l hkb hla
    have := star_mul_self_of_compress hbp hap hp.2.1
      (mul_mul_eq_smul_of_tr tr htr hm.ne' hp tp hbB (sw hkb))
      (mul_mul_eq_smul_of_tr tr htr hm.ne' ha ta hp.1 hla)
    rwa [show a * p * b = star (b * p * a) by
      rw [star_mul, star_mul, hbp.isSelfAdjoint.star_eq, hp.2.1.isSelfAdjoint.star_eq,
        hap.isSelfAdjoint.star_eq, mul_assoc], star_star]
  have e1 := hsq2 x hx tx _ _ bx ax
  rw [eq_neg_of_add_eq_zero_left hzero, star_neg, neg_mul_neg, hsq2 y hy ty _ _ bY ay] at e1
  have := smul_left_injective ℂ ha0 e1
  norm_num at this

end SmallIndexSubfactors
