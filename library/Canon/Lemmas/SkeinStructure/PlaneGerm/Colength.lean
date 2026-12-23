/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneGerm.Weierstrass
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Colengths in `ℂ{x, y}`

The colength over `ℂ` of the range of a square matrix over `ℂ{x}` is the order in `x` of its
determinant, and so is the colength of `(q, h)` when the matrix is that of the multiplication by
`h` on the classes of `1, y, …` modulo `q`.  Colengths of pairs are additive in each series.

## Main results

* `SkeinStructure.PlaneGerm.finrank_quotient_range_mulVecLin`: the colength of a range.
* `SkeinStructure.PlaneGerm.finrank_quotient_pair_eq`: the colength of a pair from the matrix of
  multiplication.
* `SkeinStructure.PlaneGerm.finrank_quotient_pair_mul`: additivity.
-/

open MvPowerSeries Finset PlaneCurve Module

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneGerm

/-- The first `k` coefficients of a series in `x`. -/
def lowCoeffs (k : ℕ) : xSeries →ₗ[ℂ] Fin k → ℂ :=
  LinearMap.pi fun i => (coeff (Finsupp.single 0 (i : ℕ))).comp
    (convergentSeries.val.toLinearMap.comp xSeries.val.toLinearMap |>.restrictScalars ℂ)

/-- The low coefficients of a series in `x`. -/
theorem lowCoeffs_apply (k : ℕ) (a : xSeries) (i : Fin k) :
    lowCoeffs k a i = coeff (Finsupp.single 0 (i : ℕ)) a.1.1 := rfl

/-- The coefficients of a multiple of a power of `x`. -/
theorem coeff_xVar_pow_mul (k : ℕ) (a : xSeries) (j : ℕ) :
    coeff (Finsupp.single 0 j) (xVar ^ k * a).1.1 =
      if k ≤ j then coeff (Finsupp.single 0 (j - k)) a.1.1 else 0 := by
  classical
  show coeff _ ((((PlaneCurve.X 0 : convergentSeries) ^ k) : convergentSeries).1 * a.1.1) = _
  rw [coe_X_pow, coeff_monomial_mul, one_mul]
  simp [Finsupp.single_tsub]

/-- The kernel of the low coefficients is the ideal of that power of `x`. -/
theorem ker_lowCoeffs (k : ℕ) :
    LinearMap.ker (lowCoeffs k) = (Ideal.span {xVar ^ k}).restrictScalars ℂ := by
  ext a
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
  refine ⟨fun h => ?_, fun ⟨b, hb⟩ => funext fun i => ?_⟩
  · rcases eq_or_ne a 0 with rfl | ha
    · exact dvd_zero _
    obtain ⟨l, u, rfl⟩ := exists_pow_mul_unit ha
    refine dvd_mul_of_dvd_left (pow_dvd_pow _ (not_lt.1 fun hl => ?_)) _
    have h0 := congrFun h ⟨l, hl⟩
    rw [lowCoeffs_apply, coeff_xVar_pow_mul, if_pos le_rfl, Nat.sub_self, Finsupp.single_zero,
      coeff_zero_eq_constantCoeff_apply] at h0
    exact (u.isUnit.map (constantCoeff.comp
      (convergentSeries.val.toRingHom.comp xSeries.val.toRingHom))).ne_zero h0
  · rw [hb, lowCoeffs_apply, coeff_xVar_pow_mul, if_neg (not_le.2 i.2)]
    rfl

/-- Every list of low coefficients occurs. -/
theorem lowCoeffs_surjective (k : ℕ) : Function.Surjective (lowCoeffs k) := fun c => by
  refine ⟨∑ j : Fin k, c j • xVar ^ (j : ℕ), funext fun i => ?_⟩
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [map_smul, Pi.smul_apply, lowCoeffs_apply, ← mul_one (xVar ^ (i : ℕ)), coeff_xVar_pow_mul,
      if_pos le_rfl]
    simp
  · intro j _ hji
    rw [map_smul, Pi.smul_apply, lowCoeffs_apply, ← mul_one (xVar ^ (j : ℕ)), coeff_xVar_pow_mul]
    split_ifs with h
    · have : Finsupp.single (0 : Fin 2) ((i : ℕ) - j) ≠ 0 := by
        rw [ne_eq, Finsupp.single_eq_zero]
        exact fun h' => hji (Fin.ext (by omega))
      classical
      show c j • coeff (Finsupp.single 0 ((i : ℕ) - j)) (1 : MvPowerSeries (Fin 2) ℂ) = 0
      rw [MvPowerSeries.coeff_one, if_neg this, smul_zero]
    · simp
  · simp

/-- `ℂ{x}/(a)` has the order of `a` as its dimension. -/
theorem finrank_quotient_span_pow_mul (k : ℕ) (u : xSeriesˣ) :
    Module.Finite ℂ (xSeries ⧸ Ideal.span {xVar ^ k * (u : xSeries)}) ∧
      finrank ℂ (xSeries ⧸ Ideal.span {xVar ^ k * (u : xSeries)}) = k := by
  rw [Ideal.span_singleton_mul_right_unit u.isUnit]
  let e := ((Submodule.quotEquivOfEq _ _ (ker_lowCoeffs k)).symm.trans
    (LinearMap.quotKerEquivOfSurjective _ (lowCoeffs_surjective k)))
  let e' := (Submodule.Quotient.restrictScalarsEquiv ℂ (Ideal.span {xVar ^ k})).symm.trans e
  exact ⟨Module.Finite.equiv e'.symm, by rw [e'.finrank_eq, finrank_fin_fun]⟩

/-- Over a discrete valuation algebra in which `A/(ϖ ^ k)` has dimension `k`, the colength of
the range of a matrix is the order of its determinant. -/
theorem finrank_quotient_range_mulVecLin {F A : Type*} [Field F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra F A] {ϖ : A} (hϖ : Irreducible ϖ)
    (hlen : ∀ (k : ℕ) (u : Aˣ), Module.Finite F (A ⧸ Ideal.span {ϖ ^ k * (u : A)}) ∧
      finrank F (A ⧸ Ideal.span {ϖ ^ k * (u : A)}) = k)
    {m K : ℕ} {u : Aˣ} (M : Matrix (Fin m) (Fin m) A) (hdet : M.det = ϖ ^ K * u) :
    Module.Finite F ((Fin m → A) ⧸ LinearMap.range M.mulVecLin) ∧
      finrank F ((Fin m → A) ⧸ LinearMap.range M.mulVecLin) = K := by
  classical
  have hinj : Function.Injective M.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero
    (by rw [hdet]; exact mul_ne_zero (pow_ne_zero _ hϖ.ne_zero) u.ne_zero)
  set N := LinearMap.range M.mulVecLin
  set f : (Fin m → A) ≃ₗ[A] N := LinearEquiv.ofInjective _ hinj
  set b := Pi.basisFun A (Fin m)
  have hr : finrank A N = finrank A (Fin m → A) := f.finrank_eq.symm
  set top := Submodule.smithNormalFormTopBasis b hr
  set bot := Submodule.smithNormalFormBotBasis b hr
  set a := Submodule.smithNormalFormCoeffs b hr
  set e₀ : (Fin m → A) ≃ₗ[A] N := top.equiv bot (Equiv.refl _)
  have hD : N.subtype.comp e₀.toLinearMap = Matrix.toLin top top (Matrix.diagonal a) :=
    top.ext fun i => by
      rw [Matrix.toLin_self, Finset.sum_eq_single i (fun j _ hji => by
        rw [Matrix.diagonal_apply_ne _ hji, zero_smul]) (by simp), Matrix.diagonal_apply_eq]
      show ((e₀ (top i) : N) : Fin m → A) = _
      rw [show e₀ (top i) = bot i from Basis.equiv_apply top i bot (Equiv.refl _)]
      exact Submodule.smithNormalFormBotBasis_def b hr i
  have hMD : M.mulVecLin = (N.subtype.comp e₀.toLinearMap).comp (f.trans e₀.symm).toLinearMap :=
    LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply]
      rfl
  have hassoc : (∏ i, a i) * LinearMap.det (f.trans e₀.symm).toLinearMap = M.det := by
    have h := congrArg LinearMap.det hMD
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin', LinearMap.det_comp, hD,
      LinearMap.det_toLin, Matrix.det_diagonal] at h
    exact h.symm
  choose k v hk using fun i => IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (Submodule.smithNormalFormCoeffs_ne_zero b hr i) hϖ
  have hsum : ∑ i, k i = K := by
    have hprod : ∏ i, a i = ((∏ i, v i : Aˣ) : A) * ϖ ^ (∑ i, k i) := by
      rw [Units.coe_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hk i
    obtain ⟨w, hw⟩ := LinearEquiv.isUnit_det' (f.trans e₀.symm)
    rw [hprod, hdet, ← hw, mul_comm (ϖ ^ K), mul_right_comm, ← Units.val_mul] at hassoc
    exact IsDiscreteValuationRing.unit_mul_pow_congr_pow hϖ hϖ _ _ _ _ hassoc
  have hfin : ∀ i, Module.Finite F (A ⧸ Ideal.span {a i}) ∧
      finrank F (A ⧸ Ideal.span {a i}) = k i := fun i => by
    rw [show a i = ϖ ^ k i * (v i : A) by rw [mul_comm]; exact hk i]
    exact hlen _ _
  have : ∀ i, Module.Finite F (A ⧸ Ideal.span {a i}) := fun i => (hfin i).1
  let e := (N.quotientEquivPiSpan b hr).restrictScalars F
  exact ⟨Module.Finite.equiv e.symm, by
    rw [e.finrank_eq, finrank_pi_fintype, ← hsum]
    exact Finset.sum_congr rfl fun i _ => (hfin i).2⟩

/-- A polynomial of degree less than `m` as a combination of powers of `y`. -/
theorem toSeries_eq_sum_smul {m : ℕ} {p : Polynomial xSeries} (hp : p.degree < m) :
    toSeries p = ∑ i : Fin m, p.coeff i • PlaneCurve.X 1 ^ (i : ℕ) := by
  rw [toSeries, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    Finset.sum_subset (s₂ := range m) (fun j hj => mem_range.2 (WithBot.coe_lt_coe.1
      ((Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.1 hj)).trans_lt hp)))
      (fun j _ hj => by simp [Polynomial.notMem_support_iff.1 hj]), ← Fin.sum_univ_eq_sum_range]
  simp only [Algebra.smul_def]

/-- **The colength of a pair from a matrix of multiplication.**  If the classes of `y^i`, `i < m`,
are independent modulo a series `q` regular of order `m` in `y` and `M` is the matrix of the
multiplication by `h` on them, the colength of `(q, h)` is the order of `det M`. -/
theorem finrank_quotient_pair_eq {m K : ℕ} {u : xSeriesˣ} {q h : convergentSeries}
    (hq : IsYRegular m q)
    (hindep : ∀ c : Fin m → xSeries, q ∣ ∑ i, c i • PlaneCurve.X 1 ^ (i : ℕ) → c = 0)
    (M : Matrix (Fin m) (Fin m) xSeries)
    (hM : ∀ j : Fin m, q ∣ h * PlaneCurve.X 1 ^ (j : ℕ) - ∑ i, M i j • PlaneCurve.X 1 ^ (i : ℕ))
    (hdet : M.det = xVar ^ K * u) :
    Module.Finite ℂ (convergentSeries ⧸ Ideal.span {q, h}) ∧
      finrank ℂ (convergentSeries ⧸ Ideal.span {q, h}) = K := by
  classical
  set I := Ideal.span {q, h}
  set L : (Fin m → xSeries) →ₗ[xSeries] convergentSeries :=
    Fintype.linearCombination xSeries fun i : Fin m => PlaneCurve.X 1 ^ (i : ℕ)
  set φ := (Ideal.Quotient.mkₐ xSeries I).toLinearMap.comp L
  have hL : ∀ c, L c = ∑ i, c i • PlaneCurve.X 1 ^ (i : ℕ) := fun c =>
    Fintype.linearCombination_apply _ _ _
  have hpoly : ∀ z, ∃ c, q ∣ z - L c := fun z => by
    obtain ⟨p, s, hp, rfl⟩ := exists_toSeries_add_mul hq z
    refine ⟨fun i => p.coeff i, ⟨s, ?_⟩⟩
    rw [hL, ← toSeries_eq_sum_smul hp]
    ring
  have hsurj : Function.Surjective φ := fun t => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨c, hc⟩ := hpoly z
    exact ⟨c, (Ideal.Quotient.eq.2 (Ideal.mem_span_pair.2 ⟨hc.choose, 0, by
      rw [zero_mul, add_zero, mul_comm]; exact hc.choose_spec.symm⟩)).symm⟩
  have hmul : ∀ d, q ∣ h * L d - L (M.mulVec d) := fun d => by
    have e : h * L d - L (M.mulVec d) = ∑ j, d j •
        (h * PlaneCurve.X 1 ^ (j : ℕ) - ∑ i, M i j • PlaneCurve.X 1 ^ (i : ℕ)) := by
      simp only [hL, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_sub, Finset.smul_sum,
        mul_sum, mul_smul_comm, smul_smul, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i j => (M i j * d j) • PlaneCurve.X 1 ^ (i : ℕ))]
      simp only [mul_comm (M _ _)]
    rw [e]
    exact Finset.dvd_sum fun j _ => by rw [Algebra.smul_def]; exact dvd_mul_of_dvd_right (hM j) _
  have hker : LinearMap.ker φ = LinearMap.range M.mulVecLin := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    show Ideal.Quotient.mk I (L c) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
    refine ⟨fun ⟨s, t, hst⟩ => ?_, ?_⟩
    · obtain ⟨d, hd⟩ := hpoly t
      refine ⟨d, sub_eq_zero.1 (hindep _ ?_)⟩
      rw [← hL, map_sub, Matrix.mulVecLin_apply]
      have e : L (M.mulVec d) - L c =
          -(h * L d - L (M.mulVec d)) - (t - L d) * h - s * q := by
        rw [← hst]; ring
      rw [e]
      exact dvd_sub (dvd_sub (hmul d).neg_right (hd.mul_right h)) (dvd_mul_left q s)
    · rintro ⟨d, rfl⟩
      obtain ⟨s, hs⟩ := hmul d
      refine ⟨-s, L d, ?_⟩
      rw [Matrix.mulVecLin_apply]
      linear_combination hs
  obtain ⟨hfin, hK⟩ :=
    finrank_quotient_range_mulVecLin irreducible_xVar finrank_quotient_span_pow_mul M hdet
  let e := ((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)).restrictScalars ℂ
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans hK⟩

/-- **Additivity of the colength**: if `h` is not a zero divisor modulo `q`, the colength of
`(h, q b)` is the sum of those of `(h, q)` and `(h, b)`. -/
theorem finrank_quotient_pair_mul {h q b : convergentSeries} (hq : q ≠ 0)
    (hinj : ∀ t, q ∣ t * h → q ∣ t)
    [Module.Finite ℂ (convergentSeries ⧸ Ideal.span {h, q})]
    [Module.Finite ℂ (convergentSeries ⧸ Ideal.span {h, b})] :
    Module.Finite ℂ (convergentSeries ⧸ Ideal.span {h, q * b}) ∧
      finrank ℂ (convergentSeries ⧸ Ideal.span {h, q * b}) =
        finrank ℂ (convergentSeries ⧸ Ideal.span {h, q}) +
          finrank ℂ (convergentSeries ⧸ Ideal.span {h, b}) := by
  have : IsDomain (MvPowerSeries (Fin 2) ℂ) := NoZeroDivisors.to_isDomain _
  set μ : convergentSeries →ₗ[ℂ] convergentSeries := LinearMap.mulLeft ℂ q
  set α : (convergentSeries ⧸ Ideal.span {h, b}) →ₗ[ℂ]
      (convergentSeries ⧸ Ideal.span {h, q * b}) :=
    ((Ideal.span {h, b}).restrictScalars ℂ).mapQ ((Ideal.span {h, q * b}).restrictScalars ℂ) μ
      (fun z hz => by
        obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.1 hz
        exact Ideal.mem_span_pair.2 ⟨q * s, t, by simp [μ]; ring⟩)
  set β : (convergentSeries ⧸ Ideal.span {h, q * b}) →ₗ[ℂ]
      (convergentSeries ⧸ Ideal.span {h, q}) :=
    ((Ideal.span {h, q * b}).restrictScalars ℂ).mapQ ((Ideal.span {h, q}).restrictScalars ℂ)
      LinearMap.id (fun z hz => by
        obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.1 hz
        exact Ideal.mem_span_pair.2 ⟨s, t * b, by simp; ring⟩)
  have hα : ∀ z, α (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (q * z) := fun z => rfl
  have hβ : ∀ z, β (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ z := fun z => rfl
  have hαinj : LinearMap.ker α = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun t ht => ?_
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [hα, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at ht
    obtain ⟨s, v, hsv⟩ := ht
    obtain ⟨s', rfl⟩ := hinj s ⟨z - v * b, by linear_combination hsv⟩
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_pair.2 ⟨s', v, ?_⟩)
    exact mul_left_cancel₀ hq (by linear_combination hsv)
  have hβsurj : Function.Surjective β := fun t => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨_, hβ z⟩
  have hexact : LinearMap.ker β = LinearMap.range α := by
    ext t
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [LinearMap.mem_ker, hβ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair,
      LinearMap.mem_range]
    refine ⟨fun ⟨s, v, hsv⟩ => ⟨Ideal.Quotient.mk _ v, ?_⟩, fun ⟨t', ht'⟩ => ?_⟩
    · rw [hα, Ideal.Quotient.eq, Ideal.mem_span_pair]
      exact ⟨-s, 0, by linear_combination -hsv⟩
    · obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective t'
      rw [hα, Ideal.Quotient.eq, Ideal.mem_span_pair] at ht'
      obtain ⟨s, c, hsc⟩ := ht'
      exact ⟨-s, v - c * b, by linear_combination -hsc⟩
  have hfin : Module.Finite ℂ (convergentSeries ⧸ Ideal.span {h, q * b}) :=
    Module.Finite.of_exact (LinearMap.exact_iff.2 hexact) hβsurj
  refine ⟨hfin, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker β
  rw [hexact, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hαinj),
    LinearMap.range_eq_top.2 hβsurj, finrank_top] at h1
  exact h1.symm

end SkeinStructure.PlaneGerm
