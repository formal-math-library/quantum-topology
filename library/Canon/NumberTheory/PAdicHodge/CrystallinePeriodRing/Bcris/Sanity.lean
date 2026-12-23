import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.Bcris
import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule.Sanity
import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing.Sanity
import Mathlib.LinearAlgebra.Basis.VectorSpace

open Polynomial TensorProduct PAdicHodge

noncomputable section

namespace BcrisSanity

section BCris

universe u

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- The period `t` is invertible in `B_cris = B⁺_cris[1/t]`.
Catalogue: nt-con-the-ring-b-cris. -/
theorem bCris_isUnit_t (t : ACrys O p) :
    IsUnit (algebraMap (ACrysRat O p) (ACrys.BCris O p t)
      (algebraMap (ACrys O p) (ACrysRat O p) t)) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- Degenerate case `ε = 1`, so `t = 0`: `B_cris` is the zero ring.
Catalogue: nt-con-the-ring-b-cris. -/
theorem bCris_zero_subsingleton : Subsingleton (ACrys.BCris O p 0) :=
  IsLocalization.subsingleton (M := Submonoid.powers (algebraMap (ACrys O p) (ACrysRat O p) 0))
    ((Submonoid.mem_powers_iff _ _).mpr ⟨1, by rw [pow_one, map_zero]⟩)

end BCris

variable (p : ℕ) [Fact p.Prime]

section Frobenius

variable {B : Type*} [CommRing B] [Algebra ℚ_[p] B] (φ : B →ₐ[ℚ_[p]] B)

/-- `B⁰_cris ⊆ Fil⁰ B_cris` (the condition at `n = 0`).
Catalogue: nt-con-the-ring-b-cris. -/
theorem frobeniusFilZero_le (fil0 : Subalgebra ℚ_[p] B) : frobeniusFilZero p φ fil0 ≤ fil0 :=
  fun x hx ↦ by
    simpa only [pow_zero, Subalgebra.mem_comap, AlgHom.one_apply] using Algebra.mem_iInf.mp hx 0

/-- `φ(B⁰_cris) ⊆ B⁰_cris`.
Catalogue: nt-con-the-ring-b-cris. -/
theorem frobeniusFilZero_map_mem (fil0 : Subalgebra ℚ_[p] B) {x : B}
    (hx : x ∈ frobeniusFilZero p φ fil0) : φ x ∈ frobeniusFilZero p φ fil0 := by
  refine Algebra.mem_iInf.mpr fun n ↦ ?_
  have h := Algebra.mem_iInf.mp hx (n + 1)
  simpa only [Subalgebra.mem_comap, AlgHom.coe_pow, Function.iterate_succ_apply] using h

/-- The toy Frobenius `φ(a, b, c) = (c, a, b)` of `ℚ_p³`. -/
def rot : ℚ_[p] × ℚ_[p] × ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p] × ℚ_[p] × ℚ_[p] :=
  ((AlgHom.snd ℚ_[p] _ _).comp (AlgHom.snd ℚ_[p] _ _)).prod
    ((AlgHom.fst ℚ_[p] _ _).prod ((AlgHom.fst ℚ_[p] _ _).comp (AlgHom.snd ℚ_[p] _ _)))

/-- The toy `Fil⁰ = {(a, b, c) | a = b}` of `ℚ_p³`. -/
def diag : Subalgebra ℚ_[p] (ℚ_[p] × ℚ_[p] × ℚ_[p]) :=
  AlgHom.equalizer (AlgHom.fst ℚ_[p] _ _) ((AlgHom.fst ℚ_[p] _ _).comp (AlgHom.snd ℚ_[p] _ _))

/-- `(0, 0, 1) ∈ Fil⁰` but `(0, 0, 1) ∉ B⁰`, as `φ(0, 0, 1) = (1, 0, 0) ∉ Fil⁰`.
Catalogue: nt-con-the-ring-b-cris. -/
theorem frobeniusFilZero_toy :
    ((0, 0, 1) : ℚ_[p] × ℚ_[p] × ℚ_[p]) ∈ diag p ∧
      ((0, 0, 1) : ℚ_[p] × ℚ_[p] × ℚ_[p]) ∉ frobeniusFilZero p (rot p) (diag p) := by
  refine ⟨by simp only [diag, AlgHom.mem_equalizer, AlgHom.fst_apply, AlgHom.coe_comp,
    Function.comp_apply, AlgHom.snd_apply], fun h ↦ ?_⟩
  have h1 := Algebra.mem_iInf.mp h 1
  simp only [rot, pow_one, diag, Subalgebra.mem_comap, AlgHom.prod_apply, AlgHom.coe_comp,
    Function.comp_apply, AlgHom.snd_apply, AlgHom.fst_apply, AlgHom.mem_equalizer,
    one_ne_zero] at h1

/-- Test: `φ u = p u`, `φ t = p t`, `t` invertible give `u/t ∈ B_e`.
Catalogue: nt-con-fontaine-s-ring-b-e. -/
theorem div_mem_frobeniusFixed (t : Bˣ) (ht : φ t = p * t) {u : B} (hu : φ u = p * u) :
    u * ↑t⁻¹ ∈ frobeniusFixed p φ := by
  have h1 : φ ↑t⁻¹ * (p * t) = 1 := by rw [← ht, ← map_mul, Units.inv_mul, map_one]
  have h2 : (p : B) * φ ↑t⁻¹ = ↑t⁻¹ := by
    linear_combination (↑t⁻¹ : B) * h1 - ((p : B) * φ ↑t⁻¹) * t.mul_inv
  rw [frobeniusFixed, AlgHom.mem_equalizer, map_mul, hu, AlgHom.id_apply, mul_comm (p : B) u,
    mul_assoc, h2]

/-- Degenerate case `φ = id`: every element is fixed, `B_e = B`.
Catalogue: nt-con-fontaine-s-ring-b-e. -/
theorem frobeniusFixed_id : frobeniusFixed p (AlgHom.id ℚ_[p] B) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ (AlgHom.mem_equalizer _ _ x).mpr rfl

/-- A nonzero period `t` (`φ t = p t`) is not in `B_e`.
Catalogue: nt-con-fontaine-s-ring-b-e. -/
theorem period_notMem_frobeniusFixed {t : B} (ht0 : t ≠ 0) (ht : φ t = p * t) :
    t ∉ frobeniusFixed p φ := by
  intro h
  rw [frobeniusFixed, AlgHom.mem_equalizer, AlgHom.id_apply, ht] at h
  have hp : (p : ℚ_[p]) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')
  have h2 : ((p : ℚ_[p]) - 1) • t = 0 := by
    rw [sub_smul, one_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, h, sub_self]
  have h3 := congrArg (((p : ℚ_[p]) - 1)⁻¹ • ·) h2
  simp only [inv_smul_smul₀ hp, smul_zero] at h3
  exact ht0 h3

/-- `U = B⁺_cris ∩ {φ u = p u}`: membership in `U`.
Catalogue: nt-con-tate-twist-of-u-by-a-period-element-t. -/
theorem mem_frobeniusEigenP (Bplus : Subalgebra ℚ_[p] B) {u : B} :
    u ∈ frobeniusEigenP p φ Bplus ↔ u ∈ Bplus ∧ φ u = p * u := by
  simp only [frobeniusEigenP, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Submodule.mem_inf,
    Subalgebra.mem_toSubmodule, LinearMap.mem_eqLocus, AlgHom.toLinearMap_apply,
    Module.End.mul_apply, LinearMap.id_coe, id_eq, Module.End.natCast_apply]

/-- A period `t ∈ B⁺_cris` with `φ t = p t` lies in `U`.
Catalogue: nt-con-tate-twist-of-u-by-a-period-element-t. -/
theorem period_mem_frobeniusEigenP (Bplus : Subalgebra ℚ_[p] B) {t : B} (htB : t ∈ Bplus)
    (ht : φ t = p * t) : t ∈ frobeniusEigenP p φ Bplus :=
  (mem_frobeniusEigenP p φ Bplus).mpr ⟨htB, ht⟩

/-- `1 ∉ U` (`φ 1 = 1 ≠ p`) when `B_cris ≠ 0`.
Catalogue: nt-con-tate-twist-of-u-by-a-period-element-t. -/
theorem one_notMem_frobeniusEigenP [Nontrivial B] (Bplus : Subalgebra ℚ_[p] B) :
    (1 : B) ∉ frobeniusEigenP p φ Bplus := by
  rw [mem_frobeniusEigenP, map_one]
  rintro ⟨-, h⟩
  have hp : (p : ℚ_[p]) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')
  have h2 : algebraMap ℚ_[p] B ((p : ℚ_[p]) - 1) = 0 := by
    rw [map_sub, map_natCast, map_one, ← mul_one (p : B), ← h, sub_self]
  exact hp ((map_eq_zero_iff _ (algebraMap ℚ_[p] B).injective).mp h2)

/-- `ℚ_p ⊆ U(-1)`: `1 = t/t` (the first map of `0 → ℚ_p → U(-1) → C(-1) → 0`).
Catalogue: nt-con-tate-twist-of-u-by-a-period-element-t. -/
theorem one_mem_tateTwistNeg (Bplus : Subalgebra ℚ_[p] B) (t : Bˣ) (htB : (t : B) ∈ Bplus)
    (ht : φ t = p * t) : (1 : B) ∈ tateTwistNeg p φ Bplus t :=
  ⟨t, (mem_frobeniusEigenP p φ Bplus).mpr ⟨htB, ht⟩, by
    simp only [LinearMap.mulLeft_apply, Units.inv_mul]⟩

/-- `U(-1) ⊆ B_e`.
Catalogue: nt-con-tate-twist-of-u-by-a-period-element-t. -/
theorem tateTwistNeg_le_frobeniusFixed (Bplus : Subalgebra ℚ_[p] B) (t : Bˣ) (ht : φ t = p * t) :
    tateTwistNeg p φ Bplus t ≤ Subalgebra.toSubmodule (frobeniusFixed p φ) := by
  rintro _ ⟨u, hu, rfl⟩
  rw [LinearMap.mulLeft_apply, mul_comm]
  exact div_mem_frobeniusFixed p φ t ht ((mem_frobeniusEigenP p φ Bplus).mp hu).2

end Frobenius

section Lambda

/-- `p^{q(n)} q(n)! ≠ 0` in `ℚ_p`. -/
theorem cast_ne_zero (n : ℕ) :
    ((p ^ (n / (p - 1)) * (n / (p - 1)).factorial : ℕ) : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (Nat.factorial_ne_zero _))

omit [Fact p.Prime] in
/-- Degenerate case `n = 0`: `t⟨0⟩ = 1 ∈ Λ_ε` (`q(0) = 0`; `a_0 = 1`, `a_n = 0` for `n ≥ 1`),
for any `W → K₀`.
Catalogue: nt-con-the-ring-k-0-t. -/
theorem one_mem_lambdaEps (W K₀ : Type*) [CommRing W] [CommRing K₀] [Algebra W K₀] :
    (1 : PowerSeries K₀) ∈ lambdaEps p W K₀ := by
  refine ⟨fun n ↦ if n = 0 then 1 else 0,
    fun m ↦ Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · dsimp only
    rw [if_neg (show n ≠ 0 by omega)]
    exact dvd_zero _
  · dsimp only
    rw [PowerSeries.coeff_one]
    split_ifs with h
    · subst h
      simp only [Nat.zero_div, pow_zero, Nat.factorial_zero, mul_one, Nat.cast_one, map_one]
    · rw [mul_zero, map_zero]

/-- `t⟨p-1⟩ = t^{p-1}/p ∈ Λ_ε` (`W = ℤ_p`, `K₀ = ℚ_p`).
Catalogue: nt-con-the-ring-k-0-t. -/
theorem tBracket_mem_lambdaEps :
    PowerSeries.monomial (p - 1) (p : ℚ_[p])⁻¹ ∈ lambdaEps p ℤ_[p] ℚ_[p] := by
  have hp := (Fact.out : p.Prime).one_lt
  refine ⟨fun n ↦ if n = p - 1 then 1 else 0,
    fun m ↦ Filter.eventually_atTop.mpr ⟨p, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · dsimp only
    rw [if_neg (show n ≠ p - 1 by omega)]
    exact dvd_zero _
  · dsimp only
    rw [PowerSeries.coeff_monomial]
    split_ifs with h
    · subst h
      rw [Nat.div_self (by omega), pow_one, Nat.factorial_one, mul_one, map_one,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
    · rw [mul_zero, map_zero]

/-- `Σ_n t⟨n⟩` (all `a_n = 1`, not tending to `0`) is not in `Λ_ε`.
Catalogue: nt-con-the-ring-k-0-t. -/
theorem sum_tBracket_notMem_lambdaEps :
    PowerSeries.mk (fun n ↦ (((p ^ (n / (p - 1)) * (n / (p - 1)).factorial : ℕ) : ℚ_[p]))⁻¹) ∉
      lambdaEps p ℤ_[p] ℚ_[p] := by
  rintro ⟨a, ha, hc⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ha 1)
  have h1 := hc N
  rw [PowerSeries.coeff_mk, mul_inv_cancel₀ (cast_ne_zero p N), PadicInt.algebraMap_apply] at h1
  have h2 : a N = 1 := PadicInt.ext (by rw [← h1, PadicInt.coe_one])
  have h3 := hN N le_rfl
  rw [h2, pow_one] at h3
  have h4 := PadicInt.isUnit_iff.mp (isUnit_of_dvd_one h3)
  rw [PadicInt.norm_p, inv_eq_one] at h4
  exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h4)

/-- `p = 3`: `t ∉ Λ`, since `ζ = -1 ∈ μ_2(ℤ_3)` sends `t ↦ -t`.
Catalogue: nt-con-the-ring-the-subring-of-fixed-by-k-0. -/
theorem X_notMem_lambdaEpsFixed_three :
    (PowerSeries.X : PowerSeries ℚ_[3]) ∉ lambdaEpsFixed 3 ℤ_[3] ℚ_[3] := by
  rintro ⟨-, h⟩
  have h1 := congrArg (PowerSeries.coeff 1) (h (-1) (by
    simp only [Nat.succ_ne_self, ↓reduceIte, Nat.add_one_sub_one, even_two, Even.neg_pow,
      one_pow]))
  simp only [PowerSeries.rescale_X, map_neg, map_one, neg_mul, one_mul, PowerSeries.coeff_X,
    ↓reduceIte, neg_eq_self, one_ne_zero] at h1

/-- `p = 2`: `Δ_{ℚ_2} = {±1}`, so `t ∉ Λ` (the exception `p = 2` of the source).
Catalogue: nt-con-the-ring-the-subring-of-fixed-by-k-0. -/
theorem X_notMem_lambdaEpsFixed_two :
    (PowerSeries.X : PowerSeries ℚ_[2]) ∉ lambdaEpsFixed 2 ℤ_[2] ℚ_[2] := by
  rintro ⟨-, h⟩
  have h1 := congrArg (PowerSeries.coeff 1) (h (-1) (by
    simp only [↓reduceIte, even_two, Even.neg_pow, one_pow]))
  simp only [PowerSeries.rescale_X, map_neg, map_one, neg_mul, one_mul, PowerSeries.coeff_X,
    ↓reduceIte, neg_eq_self, one_ne_zero] at h1

/-- For `p ≠ 2`, `t⟨p-1⟩ = t^{p-1}/p ∈ Λ`.
Catalogue: nt-con-the-ring-the-subring-of-fixed-by-k-0. -/
theorem tBracket_mem_lambdaEpsFixed (hp2 : p ≠ 2) :
    PowerSeries.monomial (p - 1) (p : ℚ_[p])⁻¹ ∈ lambdaEpsFixed p ℤ_[p] ℚ_[p] := by
  refine ⟨tBracket_mem_lambdaEps p, fun ζ hζ ↦ ?_⟩
  rw [if_neg hp2] at hζ
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_monomial]
  split_ifs with h
  · rw [h, ← map_pow, hζ, map_one, one_mul]
  · rw [mul_zero]

end Lambda

section Fractions

variable {Bcris : Type*} [CommRing Bcris] [IsDomain Bcris]

/-- `C_st = Frac(B_st)` is a field (`log[ϖ]` is invertible in it).
Catalogue: nt-con-the-fraction-fields-c-cris-and-c-st. -/
theorem isField_cSt : IsField (CSt Bcris) := Field.toIsField _

/-- `log[ϖ] = X` is invertible in `C_st = Frac(B_cris[X])` (it is not in `B_st`).
Catalogue: nt-con-the-fraction-fields-c-cris-and-c-st. -/
theorem isUnit_X_cSt : IsUnit (algebraMap (Bst Bcris) (CSt Bcris) X) :=
  IsLocalization.map_units (CSt Bcris)
    (⟨X, mem_nonZeroDivisors_of_ne_zero X_ne_zero⟩ : nonZeroDivisors (Bst Bcris))

/-- `C_cris` is a field.
Catalogue: nt-con-the-fraction-fields-c-cris-and-c-st. -/
theorem isField_cCris : IsField (CCris Bcris) := Field.toIsField _

/-- The Frobenius of `C_cris` extends that of `B_cris`.
Catalogue: nt-con-the-fraction-fields-c-cris-and-c-st. -/
theorem cCris_frobenius_algebraMap [Algebra ℚ_[p] Bcris] (φ : Bcris →ₐ[ℚ_[p]] Bcris)
    (hφ : Function.Injective φ) (b : Bcris) :
    CCris.frobenius p φ hφ (algebraMap Bcris (CCris Bcris) b) =
      algebraMap Bcris (CCris Bcris) (φ b) :=
  IsLocalization.map_eq _ _

/-- Degenerate case `φ = id`: its extension to `C_cris` is the identity.
Catalogue: nt-con-the-fraction-fields-c-cris-and-c-st. -/
theorem cCris_frobenius_id [Algebra ℚ_[p] Bcris] :
    CCris.frobenius p (AlgHom.id ℚ_[p] Bcris) (fun _ _ h ↦ h) = RingHom.id (CCris Bcris) :=
  IsLocalization.ringHom_ext (nonZeroDivisors Bcris) <| RingHom.ext fun b ↦
    cCris_frobenius_algebraMap p (AlgHom.id ℚ_[p] Bcris) (fun _ _ h ↦ h) b

end Fractions

section Fundamental

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {G : Type} [Group G]
  [MulSemiringAction G Kbar] {Bcris BdR K₀ K : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris]
  [Field BdR] [Field K₀] [Field K] [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K₀ Bcris]
  [Algebra K BdR] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] {Γ : Type*} [Group Γ] [MulSemiringAction Γ K₀]
  [MulSemiringAction Γ K] {hΓ : ∀ (g : Γ) (a : K₀), algebraMap K₀ K (g • a) = g • algebraMap K₀ K a}
  {D : Type*} [AddCommGroup D] [Module K₀ D] (P : PeriodData p K₀ K Kbar G Bcris BdR)
  (M : FilteredPhiNModule p P.sigma Γ K hΓ D)

omit [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR] in
/-- `1 ⊗ d ∈ V⁰_st(D)` for `d ∈ D` with `φ d = d`, `N d = 0`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem one_tmul_mem_vSt0 (v : KbarValuation p Kbar) {d : D} (hφ : M.phi d = d)
    (hN : M.monodromy d = 0) : (1 : Bst Bcris) ⊗ₜ[K₀] d ∈ P.vSt0 p M v := by
  refine ⟨?_, ?_⟩
  · simp only [Bst.monodromy, LinearMap.restrictScalars_smul, Submodule.coe_toAddSubmonoid,
      SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.smul_apply, LinearMap.coe_restrictScalars, derivative_one, smul_zero, zero_tmul,
      LinearMap.lTensor_tmul, hN, tmul_zero, add_zero]
  · change _ = _
    simp only [AlgHom.addHomMk_coe, LinearMap.toAddMonoidHom_coe, map_tmul, LinearMap.coe_mk,
      AddHom.coe_coe, map_one, hφ, AddMonoidHom.id_apply]

omit [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR] in
/-- `1 ⊗ d ∉ V⁰_st(D)` when `N d ≠ 0` (`N = N_v ⊗ 1 + 1 ⊗ N`, `N_v 1 = 0`).
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem one_tmul_notMem_vSt0 [Nontrivial Bcris] (v : KbarValuation p Kbar) {d : D}
    (hN : M.monodromy d ≠ 0) : (1 : Bst Bcris) ⊗ₜ[K₀] d ∉ P.vSt0 p M v := by
  rintro ⟨h, -⟩
  have h1 : (1 : Bst Bcris) ⊗ₜ[K₀] M.monodromy d = 0 := by
    simpa only [Bst.monodromy, LinearMap.restrictScalars_smul, Submodule.coe_toAddSubmonoid,
      SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.smul_apply, LinearMap.coe_restrictScalars, derivative_one, smul_zero, zero_tmul,
      LinearMap.lTensor_tmul, zero_add] using h
  apply hN
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := D)
    (Algebra.linearMap K₀ (Bst Bcris)) (algebraMap K₀ (Bst Bcris)).injective
  have h2 : (Algebra.linearMap K₀ (Bst Bcris)).rTensor D ((1 : K₀) ⊗ₜ M.monodromy d) =
      (Algebra.linearMap K₀ (Bst Bcris)).rTensor D 0 := by
    simpa only [LinearMap.rTensor_tmul, Algebra.linearMap_apply, algebraMap_apply, map_one,
      map_zero] using h1
  simpa only [lid_tmul, one_smul, map_zero] using congrArg (TensorProduct.lid K₀ D) (hinj h2)

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- `b ⊗ d ↦ 0` in `V¹_st(D)` when `ι b ∈ Fil^a B_dR` and `1 ⊗ d ∈ Fil^{-a} D_K`, for any
`B_cris`-algebra embedding `ι : B_st → B_dR` (the source's is `ι_log`).
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem fundamentalMap_tmul_eq_zero (ι : Bst Bcris →ₐ[Bcris] BdR) (a : ℤ) {b : Bst Bcris}
    {d : D} (hb : ι b ∈ P.fil a)
    (hd : (1 : K) ⊗ₜ[K₀] d ∈ M.fil (-a)) : P.fundamentalMap p M ι (b ⊗ₜ d) = 0 := by
  simp only [PeriodData.fundamentalMap, AddMonoidHom.coe_comp, Function.comp_apply,
    LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    AlgHom.coe_restrictScalars', LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact le_iSup (fun i : ℤ ↦ Submodule.map₂ (TensorProduct.mk K BdR (K ⊗[K₀] D)) (P.fil i)
    (M.fil (0 - i))) a (Submodule.apply_mem_map₂ _ hb (by simpa only [zero_sub] using hd))

/-- At the source's `ι = ι_log`: `log[ϖ] ⊗ d ↦ (ℓ + log p) ⊗ d`, as `ι_log` sends
`u ↦ log([p̃]/p) + log p`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem fundamentalMap_X_tmul (log : GaloisLogarithm p Kbar G) (d : D) :
    P.fundamentalMap p M (Bst.logEmbedding p log P.logQuot) (X ⊗ₜ d) = Submodule.Quotient.mk
      ((P.logQuot + algebraMap Kbar BdR (log.toFun p)) ⊗ₜ[K] ((1 : K) ⊗ₜ[K₀] d)) := by
  simp only [PeriodData.fundamentalMap, AddMonoidHom.coe_comp, Function.comp_apply,
    LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    AlgHom.coe_restrictScalars', LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, Submodule.mkQ_apply, Bst.logEmbedding,
    aeval_X]

/-- `V_st(D) ⊊ V⁰_st(D)` in general: `1 ⊗ d ∈ V⁰_st(D)` (`φ d = d`, `N d = 0`) but `1 ⊗ d ∉ V_st(D)`
when `1 ⊗ (1 ⊗ d) ∉ Fil⁰(B_dR ⊗_K D_K)`, since the map sends `1 ⊗ d` to its class; for any
`B_cris`-algebra embedding `ι : B_st → B_dR`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem one_tmul_notMem_vSt (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) {d : D}
    (hφ : M.phi d = d) (hN : M.monodromy d = 0)
    (hd : (1 : BdR) ⊗ₜ[K] ((1 : K) ⊗ₜ[K₀] d) ∉ FilteredPhiNModule.tensorFil P.fil M.fil 0) :
    (1 : Bst Bcris) ⊗ₜ[K₀] d ∈ P.vSt0 p M v ∧ (1 : Bst Bcris) ⊗ₜ[K₀] d ∉ P.vSt p M v ι := by
  refine ⟨one_tmul_mem_vSt0 p P M v hφ hN, fun h ↦ hd ?_⟩
  have h2 := AddMonoidHom.mem_ker.mp h.2
  simp only [PeriodData.fundamentalMap, AddMonoidHom.coe_comp, Function.comp_apply,
    LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    LinearMap.id_coe, id_eq, LinearEquiv.coe_coe, AlgebraTensorModule.cancelBaseChange_symm_tmul,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, map_one] at h2
  exact h2

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] in
/-- Degenerate case `D = 0`: `V¹_st(D) = 0`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem vSt1_subsingleton [Subsingleton D] : Subsingleton (P.VSt1 p M) :=
  inferInstance

omit [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR] in
/-- Degenerate case `D = 0`: `V⁰_st(D) = 0`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem vSt0_eq_bot [Subsingleton D] (v : KbarValuation p Kbar) : P.vSt0 p M v = ⊥ :=
  eq_bot_iff.mpr fun x _ ↦ AddSubgroup.mem_bot.mpr (Subsingleton.elim x 0)

/-- `1 ⊗ d ∈ V_st(D)` when `φ d = d`, `N d = 0` and `1 ⊗ d ∈ Fil⁰ D_K`, for any `B_cris`-algebra
embedding `ι : B_st → B_dR`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem one_tmul_mem_vSt (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) {d : D}
    (hφ : M.phi d = d) (hN : M.monodromy d = 0)
    (hd : (1 : K) ⊗ₜ[K₀] d ∈ M.fil 0) : (1 : Bst Bcris) ⊗ₜ[K₀] d ∈ P.vSt p M v ι :=
  ⟨one_tmul_mem_vSt0 p P M v hφ hN, AddMonoidHom.mem_ker.mpr
    (fundamentalMap_tmul_eq_zero p P M ι 0 (by rw [map_one]; exact P.one_mem_fil_zero)
      (by simpa only [neg_zero] using hd))⟩

end Fundamental

section Concrete

open ComplementaryLemmas.PeriodExample (Cris DR)

open SemistablePeriodRingSanity in
attribute [local instance] affTopology affTrivAction

/-- The cast `ℤ ∪ {∞} → ℚ ∪ {∞}`. -/
def withTopIntCast : WithTop ℤ →+ WithTop ℚ := (Int.castAddHom ℚ).withTopMap

/-- The cast `ℤ ∪ {∞} → ℚ ∪ {∞}` sends `∞` to `∞`. -/
theorem withTopIntCast_top : withTopIntCast ⊤ = ⊤ := rfl

/-- The cast `ℤ ∪ {∞} → ℚ ∪ {∞}` is monotone. -/
theorem withTopIntCast_monotone : Monotone withTopIntCast :=
  WithTop.monotone_map_iff.mpr Int.cast_mono

/-- The `2`-adic valuation of `K̄ = ℚ_2` with values in `ℚ ∪ {∞}` (`v(2) = 1`), from
`Padic.addValuation`. -/
def padicKbarValuation : KbarValuation 2 ℚ_[2] where
  toAddValuation := Padic.addValuation.map withTopIntCast withTopIntCast_top
    withTopIntCast_monotone
  nonneg_iff x := by
    change 0 ≤ withTopIntCast (Padic.addValuation x) ↔ _
    rcases eq_or_ne x 0 with rfl | hx
    · rw [AddValuation.map_zero, withTopIntCast_top, norm_zero]
      exact iff_of_true le_top zero_le_one
    · rw [Padic.addValuation.apply hx, Padic.norm_le_one_iff_val_nonneg]
      change 0 ≤ ((x.valuation : ℚ) : WithTop ℚ) ↔ _
      rw [WithTop.coe_nonneg, Int.cast_nonneg_iff]

/-- At `toyData 2` and `D = ℚ_2` with `φ = 1`, `N = 0`: `1 ⊗ 1 ∈ V⁰_st(D)`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem one_tmul_mem_vSt0_toyData : (1 : Bst (Cris 2)) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) ∈
    (SemistablePeriodRingSanity.toyData 2).vSt0 2
      (FilteredPhiNModuleSanity.rankOne 1 one_ne_zero 0) padicKbarValuation :=
  one_tmul_mem_vSt0 2 (SemistablePeriodRingSanity.toyData 2)
    (FilteredPhiNModuleSanity.rankOne 1 one_ne_zero 0) padicKbarValuation
    (one_smul ℚ_[2] (1 : ℚ_[2])) rfl

/-- At `toyData 2` and `D = ℚ_2` with `φ = 2`, `N = 0`: `1 ⊗ 1 ∉ V⁰_st(D)`, as
`(φ ⊗ φ)(1 ⊗ 1) = 1 ⊗ 2`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem one_tmul_notMem_vSt0_toyData : (1 : Bst (Cris 2)) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) ∉
    (SemistablePeriodRingSanity.toyData 2).vSt0 2
      (FilteredPhiNModuleSanity.rankOne 2 two_ne_zero 0) padicKbarValuation := by
  rintro ⟨-, h⟩
  change _ = _ at h
  rw [AddMonoidHom.id_apply, LinearMap.toAddMonoidHom_coe, map_tmul] at h
  change PeriodData.bstFrobenius 2 (SemistablePeriodRingSanity.toyData 2) 1 ⊗ₜ[ℚ_[2]]
    ((2 : ℚ_[2]) • (1 : ℚ_[2])) = _ at h
  have h2 := congrArg (TensorProduct.rid ℚ_[2] (Bst (Cris 2))) h
  simp only [map_one, rid_tmul, smul_eq_mul, mul_one, one_smul] at h2
  exact OfNat.ofNat_ne_one 2 (smul_left_injective ℚ_[2] (one_ne_zero (α := Bst (Cris 2)))
    (h2.trans (one_smul ℚ_[2] (1 : Bst (Cris 2))).symm))

/-- At `toyData 2` and `D = ℚ_2` with Hodge jump `h`, `Fil⁰(B_dR ⊗ D_K) = Fil^{-h} B_dR ⊗ D_K`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem tmul_mem_tensorFil_toyData_iff (h : ℤ) (b : DR 2) :
    b ⊗ₜ[ℚ_[2]] ((1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2])) ∈ FilteredPhiNModule.tensorFil
      (SemistablePeriodRingSanity.toyData 2).fil
      (FilteredPhiNModuleSanity.rankOne 1 one_ne_zero h).fil 0 ↔
    b ∈ (SemistablePeriodRingSanity.toyData 2).fil (-h) := by
  constructor
  · intro hb
    let Ψ : DR 2 ⊗[ℚ_[2]] (ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]) →ₗ[ℚ_[2]] DR 2 :=
      (TensorProduct.rid ℚ_[2] (DR 2)).toLinearMap ∘ₗ
        (TensorProduct.lid ℚ_[2] ℚ_[2]).toLinearMap.lTensor (DR 2)
    have hle : FilteredPhiNModule.tensorFil (SemistablePeriodRingSanity.toyData 2).fil
        (FilteredPhiNModuleSanity.rankOne 1 one_ne_zero h).fil 0 ≤
          ((SemistablePeriodRingSanity.toyData 2).fil (-h)).comap Ψ := by
      refine iSup_le fun i ↦ Submodule.map₂_le.2 fun m hm n hn ↦ ?_
      change n ∈ FilteredPhiNModuleSanity.jumpFil h (0 - i) at hn
      rw [FilteredPhiNModuleSanity.jumpFil] at hn
      split_ifs at hn with hi
      · exact Submodule.smul_mem _ _
          ((SemistablePeriodRingSanity.toyData 2).fil_antitone (by omega : -h ≤ i) hm)
      · rw [(Submodule.mem_bot _).1 hn, map_zero]
        exact zero_mem _
    simpa [Ψ] using hle hb
  · intro hb
    refine Submodule.mem_iSup_of_mem (-h) (Submodule.apply_mem_map₂ _ hb ?_)
    change _ ∈ FilteredPhiNModuleSanity.jumpFil h (0 - -h)
    rw [FilteredPhiNModuleSanity.jumpFil, if_pos (by omega)]
    exact Submodule.mem_top

/-- `1 ∈ Fil^i B_dR` if and only if `i ≤ 0`. -/
theorem one_mem_fil_toyData_iff (i : ℤ) :
    (1 : DR 2) ∈ (SemistablePeriodRingSanity.toyData 2).fil i ↔ i ≤ 0 := by
  rw [PeriodData.mem_fil, AddValuation.map_one, ← WithTop.coe_zero, WithTop.coe_le_coe]

/-- At `toyData 2` and `D = ℚ_2` with Hodge jump `-1`: `V¹_st(D) = B_dR / Fil^1 B_dR ≠ 0`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem vSt1_toyData_nontrivial : Nontrivial ((SemistablePeriodRingSanity.toyData 2).VSt1 2
    (FilteredPhiNModuleSanity.rankOne 1 one_ne_zero (-1))) := by
  refine Submodule.Quotient.nontrivial_iff.2 fun h ↦ ?_
  have h1 := (one_mem_fil_toyData_iff _).1
    ((tmul_mem_tensorFil_toyData_iff (-1) 1).1 (h ▸ Submodule.mem_top))
  omega

/-- The `B_cris`-algebra embedding `ι : B_st → B_dR` at `toyData 2` (`B_cris = ℚ_2((t))`,
`B_dR = ℚ_2(s)((t))`), sending `log[ϖ]` to `s t`. -/
abbrev toyEmbedding : Bst (Cris 2) →ₐ[Cris 2] DR 2 :=
  aeval (SemistablePeriodRingSanity.toyData 2).logQuot

/-- At `toyData 2` and `D = ℚ_2` with Hodge jump `h`: the fundamental map kills `f ⊗ 1` if and only
if `ι(f) ∈ Fil^{-h} B_dR`; the map goes through `ι` on the `B_st` factor.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem fundamentalMap_toyData_eq_zero_iff (h : ℤ) (f : Bst (Cris 2)) :
    (SemistablePeriodRingSanity.toyData 2).fundamentalMap 2
        (FilteredPhiNModuleSanity.rankOne 1 one_ne_zero h) toyEmbedding
        (f ⊗ₜ[ℚ_[2]] (1 : ℚ_[2])) = 0 ↔
      toyEmbedding f ∈ (SemistablePeriodRingSanity.toyData 2).fil (-h) := by
  rw [← tmul_mem_tensorFil_toyData_iff]
  simp only [PeriodData.fundamentalMap, AddMonoidHom.coe_comp, Function.comp_apply,
    LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    LinearMap.id_coe, id_eq, LinearEquiv.coe_coe, AlgebraTensorModule.cancelBaseChange_symm_tmul,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, AlgHom.restrictScalars_apply]

/-- At `toyData 2` and `D = ℚ_2` with `φ = 1`, `N = 0`, Hodge jump `-1`: `1 ⊗ 1 ∈ V⁰_st(D)` but its
image in `V¹_st(D)` is nonzero, so `1 ⊗ 1 ∉ V_st(D)`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem one_tmul_notMem_vSt_toyData : (1 : Bst (Cris 2)) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) ∉
    (SemistablePeriodRingSanity.toyData 2).vSt 2
      (FilteredPhiNModuleSanity.rankOne 1 one_ne_zero (-1)) padicKbarValuation toyEmbedding := by
  intro h
  have h1 := (fundamentalMap_toyData_eq_zero_iff _ _).1 (AddMonoidHom.mem_ker.mp h.2)
  rw [map_one, one_mem_fil_toyData_iff] at h1
  omega

/-- At `toyData 2` and `D = ℚ_2` with `φ = 1`, `N = 0`, Hodge jump `0`: `1 ⊗ 1 ∈ V_st(D)`.
Catalogue: nt-con-fundamental-complex-fontaine. -/
theorem one_tmul_mem_vSt_toyData : (1 : Bst (Cris 2)) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) ∈
    (SemistablePeriodRingSanity.toyData 2).vSt 2
      (FilteredPhiNModuleSanity.rankOne 1 one_ne_zero 0) padicKbarValuation toyEmbedding :=
  ⟨one_tmul_mem_vSt0_toyData, AddMonoidHom.mem_ker.mpr
    ((fundamentalMap_toyData_eq_zero_iff _ _).2 (by
      rw [map_one, one_mem_fil_toyData_iff]
      exact neg_zero.le))⟩

end Concrete

end BcrisSanity
