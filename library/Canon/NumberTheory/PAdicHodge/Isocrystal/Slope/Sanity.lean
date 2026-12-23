import Canon.NumberTheory.PAdicHodge.Isocrystal.Sanity
import Canon.NumberTheory.PAdicHodge.Isocrystal.Slope
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module WittVector IsDedekindDomain Polynomial
open scoped Isocrystal TensorProduct

noncomputable section

namespace IsocrystalSlopeSanity

open ComplementaryLemmas.Isocrystal

attribute [local instance] FractionRing.algebraAlgebraicClosure

set_option hygiene false in
/-- The adic valuation of `W(k)` on `K₀ = K(p, k)`. -/
local notation "vK" => (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)

variable (p : ℕ) [Fact p.Prime]

section Helpers

variable (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

lemma val_p : (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
    (p : K(p, k)) = WithZero.exp (-1 : ℤ) := by
  rw [show (p : K(p, k)) = algebraMap (WittVector p k) K(p, k) (p : WittVector p k) from
    (map_natCast _ _).symm, HeightOneSpectrum.valuation_of_algebraMap]
  exact (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).intValuation_singleton
    (WittVector.irreducible p).ne_zero
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (WittVector.irreducible p))

lemma val_p_zpow (n : ℤ) : (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation
    K(p, k) ((p : K(p, k)) ^ n) = WithZero.exp (-n) := by
  rw [map_zpow₀, val_p, ← WithZero.exp_zsmul]
  congr 1
  simp only [Int.reduceNeg, Int.zsmul_eq_mul, mul_neg, mul_one]

/-- The vector `1` of the standard one-dimensional isocrystal. -/
def oneVec (m : ℤ) : StandardOneDimIsocrystal p k m := (1 : K(p, k))

omit [CharP k p] [PerfectRing k p] in
lemma eq_smul_oneVec (m : ℤ) (x : StandardOneDimIsocrystal p k m) :
    x = (show K(p, k) from x) • oneVec p k m :=
  (mul_one (show K(p, k) from x)).symm

lemma frob_oneVec (m : ℤ) :
    Isocrystal.frobenius p k (oneVec p k m) = (p : K(p, k)) ^ m • oneVec p k m := by
  rw [StandardOneDimIsocrystal.frobenius_apply, oneVec, map_one]

/-- The basis `{1}` of the standard one-dimensional isocrystal. -/
def oneBasis (m : ℤ) : Basis Unit K(p, k) (StandardOneDimIsocrystal p k m) :=
  Basis.singleton Unit K(p, k)

omit [CharP k p] [PerfectRing k p] in
lemma oneBasis_apply (m : ℤ) (i : Unit) : oneBasis p k m i = oneVec p k m :=
  Basis.singleton_apply Unit K(p, k) i

omit [CharP k p] [PerfectRing k p] in
lemma oneBasis_repr (m : ℤ) (x : StandardOneDimIsocrystal p k m) (i : Unit) :
    (oneBasis p k m).repr x i = x :=
  Basis.singleton_repr Unit K(p, k) x i

instance (m : ℤ) : FiniteDimensional K(p, k) (StandardOneDimIsocrystal p k m) :=
  Module.Finite.self K(p, k)

/-- The zero isocrystal. -/
instance : Isocrystal p k PUnit.{1} where
  frob :=
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

lemma frob_baseChange_tmul (D : Type*) [AddCommGroup D] [Isocrystal p k D]
    (c : K(p, AlgebraicClosure k)) (d : D) :
    Isocrystal.frobenius p (AlgebraicClosure k) (V := Isocrystal.BaseChange p k D)
      (show Isocrystal.BaseChange p k D from c ⊗ₜ[K(p, k)] d) =
      (show Isocrystal.BaseChange p k D from
        φ(p, AlgebraicClosure k) c ⊗ₜ[K(p, k)] Isocrystal.frobenius p k d) := rfl

/-- `K(p, k̄) ⊗_{K₀} K₀ ≃ K(p, k̄)`. -/
def ridStd (m : ℤ) :
    Isocrystal.BaseChange p k (StandardOneDimIsocrystal p k m) ≃ₗ[K(p, AlgebraicClosure k)]
      K(p, AlgebraicClosure k) :=
  TensorProduct.AlgebraTensorModule.rid K(p, k) K(p, AlgebraicClosure k) K(p, AlgebraicClosure k)

/-- `D̂ = D̂(m)` for the standard isocrystal of slope `m`. -/
lemma slopePart_baseChange_standard (m : ℤ) :
    Isocrystal.slopePart p (AlgebraicClosure k)
      (Isocrystal.BaseChange p k (StandardOneDimIsocrystal p k m)) m = ⊤ := by
  let u : Isocrystal.BaseChange p k (StandardOneDimIsocrystal p k m) :=
    (1 : K(p, AlgebraicClosure k)) ⊗ₜ[K(p, k)] oneVec p k m
  have hu : u ∈ Isocrystal.slopePart p (AlgebraicClosure k)
      (Isocrystal.BaseChange p k (StandardOneDimIsocrystal p k m)) m := by
    refine IsocrystalSanity.mem_slopePart p ?_
    change (⇑(Isocrystal.frobenius p (AlgebraicClosure k)
      (V := Isocrystal.BaseChange p k (StandardOneDimIsocrystal p k m))))^[(m : ℚ).den] u =
        (p : K(p, AlgebraicClosure k)) ^ (m : ℚ).num • u
    rw [Rat.den_intCast, Rat.num_intCast, Function.iterate_one, frob_baseChange_tmul, map_one,
      frob_oneVec]
    change (1 : K(p, AlgebraicClosure k)) ⊗ₜ[K(p, k)] ((p : K(p, k)) ^ m • oneVec p k m) =
      ((p : K(p, AlgebraicClosure k)) ^ m • (1 : K(p, AlgebraicClosure k))) ⊗ₜ[K(p, k)]
        oneVec p k m
    rw [← TensorProduct.smul_tmul, smul_eq_mul, Algebra.smul_def, map_zpow₀, map_natCast]
  have hru : ridStd p k m u = 1 := by
    change (1 : K(p, k)) • (1 : K(p, AlgebraicClosure k)) = 1
    exact one_smul _ _
  refine Submodule.eq_top_iff'.2 fun t => ?_
  have ht : t = ridStd p k m t • u :=
    (ridStd p k m).injective (by rw [map_smul, hru, smul_eq_mul, mul_one])
  rw [ht]
  exact Submodule.smul_mem _ _ hu

/-- The exponent `e_i` of `p` in the Frobenius of `Δ_α`: `e_0 = α.num`, `e_i = 0` otherwise. -/
def simpleExp (α : ℚ) (i : Fin α.den) : ℤ := if (i : ℕ) = 0 then α.num else 0

omit [CharP k p] [PerfectRing k p] in
lemma sum_simpleExp (α : ℚ) : ∑ i, simpleExp α i = α.num := by
  rw [Finset.sum_eq_single_of_mem (⟨0, α.den_pos⟩ : Fin α.den) (Finset.mem_univ _)]
  · exact if_pos rfl
  · intro i _ hi
    exact if_neg fun h => hi (Fin.ext h)

lemma frob_simple_apply (α : ℚ) (x : SimpleIsocrystal p k α) (i : Fin α.den) :
    Isocrystal.frobenius p k (V := SimpleIsocrystal p k α) x i =
      (p : K(p, k)) ^ simpleExp α i * φ(p, k) (x ((finRotate _).symm i)) :=
  rfl

lemma frob_simple_single (α : ℚ) (j : Fin α.den) (c : K(p, k)) :
    Isocrystal.frobenius p k (V := SimpleIsocrystal p k α)
        (show SimpleIsocrystal p k α from Pi.single j c) =
      Pi.single (finRotate _ j) ((p : K(p, k)) ^ simpleExp α (finRotate _ j) * φ(p, k) c) := by
  funext i
  rw [frob_simple_apply]
  by_cases h : i = finRotate _ j
  · subst h
    rw [Equiv.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h ((Equiv.symm_apply_eq _).1 h'),
      map_zero, mul_zero]

lemma frob_simple_iterate (α : ℚ) (j : Fin α.den) (t : ℕ) :
    (⇑(Isocrystal.frobenius p k (V := SimpleIsocrystal p k α)))^[t]
        (show SimpleIsocrystal p k α from Pi.single j 1) =
      Pi.single ((finRotate _ ^ t) j)
        ((p : K(p, k)) ^ ∑ u ∈ Finset.range t, simpleExp α ((finRotate _ ^ (u + 1)) j)) := by
  induction t with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, Equiv.Perm.one_apply, Finset.sum_range_zero,
      zpow_zero]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, frob_simple_single, map_zpow₀, map_natCast,
      ← zpow_add₀ (FractionRing.p_nonzero p k), Finset.sum_range_succ, add_comm, pow_succ',
      Equiv.Perm.mul_apply]

open Fin.NatCast in
omit [Fact p.Prime] in
lemma finRotate_pow_apply (m t : ℕ) (i : Fin (m + 1)) :
    (finRotate (m + 1) ^ t) i = i + (t : Fin (m + 1)) := by
  induction t with
  | zero => rw [pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, add_zero]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]

open Fin.NatCast in
omit [Fact p.Prime] in
lemma finRotate_pow_self (n : ℕ) : finRotate n ^ n = 1 := by
  rcases n with _ | m
  · exact Subsingleton.elim _ _
  · ext i
    rw [finRotate_pow_apply, Fin.natCast_self, add_zero, Equiv.Perm.one_apply]

open Fin.NatCast in
omit [Fact p.Prime] in
lemma sum_finRotate_pow (n : ℕ) (g : Fin n → ℤ) (j : Fin n) :
    ∑ u ∈ Finset.range n, g ((finRotate n ^ (u + 1)) j) = ∑ i, g i := by
  rcases n with _ | m
  · exact j.elim0
  · rw [← Fin.sum_univ_eq_sum_range (fun u => g ((finRotate (m + 1) ^ (u + 1)) j))]
    refine Fintype.sum_equiv (Equiv.addRight (j + 1)) _ _ fun u => ?_
    rw [finRotate_pow_apply, Equiv.coe_addRight, Nat.cast_succ, Fin.cast_val_eq_self]
    exact congrArg g (add_left_comm _ _ _)

omit [Fact p.Prime] in
lemma finRotate_val_of_two {n : ℕ} (h : n = 2) (x : Fin n) : (finRotate n x : ℕ) = 1 - x := by
  subst h
  fin_cases x <;> rfl

/-- The standard basis `e_i` of `Δ_α = K₀^{α.den}`. -/
def simpleBasis (α : ℚ) : Basis (Fin α.den) K(p, k) (SimpleIsocrystal p k α) :=
  Pi.basisFun K(p, k) (Fin α.den)

omit [CharP k p] [PerfectRing k p] in
lemma simpleBasis_repr (α : ℚ) (x : SimpleIsocrystal p k α) (i : Fin α.den) :
    (simpleBasis p k α).repr x i = x i :=
  rfl

omit [CharP k p] [PerfectRing k p] in
lemma simpleBasis_apply (α : ℚ) (j : Fin α.den) :
    simpleBasis p k α j = (show SimpleIsocrystal p k α from Pi.single j 1) :=
  Pi.basisFun_apply _ _ _

/-- `K(p, k̄) ⊗_{K₀} K₀ ≃ K(p, k̄)`, for the unit twist. -/
def ridTwist :
    Isocrystal.BaseChange p k (UnitTwist p k) ≃ₗ[K(p, AlgebraicClosure k)]
      K(p, AlgebraicClosure k) :=
  TensorProduct.AlgebraTensorModule.rid K(p, k) K(p, AlgebraicClosure k) K(p, AlgebraicClosure k)

/-- Over `k̄`, `D̂ = D̂(0)` for the unit twist: a vector `b ≠ 0` with `φ b = b` in `K(p, k̄)` gives
`b ⊗ 1`, which spans `D̂`. -/
lemma slopePart_baseChange_unitTwist :
    Isocrystal.slopePart p (AlgebraicClosure k) (Isocrystal.BaseChange p k (UnitTwist p k)) 0 =
      ⊤ := by
  obtain ⟨b, hb, hbm⟩ := exists_frobenius_unitTwist_eq p (AlgebraicClosure k)
  let d : Isocrystal.BaseChange p k (UnitTwist p k) :=
    b ⊗ₜ[K(p, k)] (show UnitTwist p k from (1 : K(p, k)))
  have hd : d ∈ Isocrystal.slopePart p (AlgebraicClosure k)
      (Isocrystal.BaseChange p k (UnitTwist p k)) 0 := by
    refine IsocrystalSanity.mem_slopePart p ?_
    change (⇑(Isocrystal.frobenius p (AlgebraicClosure k)
      (V := Isocrystal.BaseChange p k (UnitTwist p k))))^[(0 : ℚ).den] d =
        (p : K(p, AlgebraicClosure k)) ^ (0 : ℚ).num • d
    rw [Rat.den_zero, Rat.num_zero, Function.iterate_one, zpow_zero, one_smul,
      frob_baseChange_tmul]
    change φ(p, AlgebraicClosure k) b ⊗ₜ[K(p, k)] (((p + 1 : ℕ) : K(p, k)) •
      (show UnitTwist p k from φ(p, k) (1 : K(p, k)))) = b ⊗ₜ[K(p, k)] _
    rw [map_one, ← TensorProduct.smul_tmul, Algebra.smul_def, map_natCast, mul_comm, hbm]
  have hrd : ridTwist p k d = b := by
    change (1 : K(p, k)) • b = b
    exact one_smul _ _
  refine Submodule.eq_top_iff'.2 fun t => ?_
  have ht : t = (ridTwist p k t * b⁻¹) • d :=
    (ridTwist p k).injective (by rw [map_smul, hrd, smul_eq_mul, inv_mul_cancel_right₀ hb])
  rw [ht]
  exact Submodule.smul_mem _ _ hd

end Helpers

/-- Test (dimension one, any finite `k` with `#k = p^r`): the standard isocrystal of slope `m`
(`φ = p^m σ`, so `φ^r = p^{mr}`) has eigenvalue slopes `{ord_p(p^{mr})/r} = {m}`. -/
theorem eigenvalueSlopes_standard (k : Type*) [Field k] [CharP k p] [PerfectRing k p] [Fintype k]
    (r : ℕ) (hr : Fintype.card k = p ^ r) (m : ℤ) :
    Isocrystal.eigenvalueSlopes (StandardOneDimIsocrystal p k m) r hr = {(m : ℚ)} := by
  have hiter : ∀ n : ℕ, (⇑(Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k m)))^[n]
      (oneVec p k m) = ((p : K(p, k)) ^ m) ^ n • oneVec p k m := by
    intro n
    induction n with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_smul]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, LinearEquiv.map_smulₛₗ, frob_oneVec, smul_smul,
        map_pow, map_zpow₀, map_natCast, pow_succ]
  have hf : Isocrystal.frobeniusPowLinear (StandardOneDimIsocrystal p k m) r hr =
      ((p : K(p, k)) ^ m) ^ r • LinearMap.id := by
    have happ : ∀ y, Isocrystal.frobeniusPowLinear (StandardOneDimIsocrystal p k m) r hr y =
        (⇑(Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k m)))^[r] y := fun _ => rfl
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.smul_apply, LinearMap.id_apply, eq_smul_oneVec p k m x, map_smul, happ, hiter,
      smul_comm]
  have hM : LinearMap.toMatrix (oneBasis p k m) (oneBasis p k m)
      (((p : K(p, k)) ^ m) ^ r • LinearMap.id) =
        Matrix.diagonal fun _ => ((p : K(p, k)) ^ m) ^ r := by
    ext i j
    rw [LinearMap.toMatrix_apply, oneBasis_repr, Subsingleton.elim i j, Matrix.diagonal_apply_eq,
      LinearMap.smul_apply, LinearMap.id_apply, oneBasis_apply]
    exact mul_one _
  have hr0 : (r : ℚ) ≠ 0 := by
    rintro h
    have h1 : Fintype.card k = 1 := by rw [hr, Nat.cast_eq_zero.1 h, pow_zero]
    exact absurd h1 (Fintype.one_lt_card (α := k)).ne'
  rw [Isocrystal.eigenvalueSlopes, hf, ← LinearMap.charpoly_toMatrix _ (oneBasis p k m), hM,
    Matrix.charpoly_diagonal, Fintype.prod_unique, aroots_X_sub_C, Multiset.map_singleton,
    FractionRing.padicOrdinal, minpoly.eq_X_sub_C, natDegree_X_sub_C]
  simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, Valuation.map_neg]
  rw [← zpow_natCast, ← zpow_mul, val_p_zpow, WithZero.log_exp]
  congr 1
  push_cast
  field_simp

/-- Degenerate: the zero isocrystal has no slopes, for any finite `k` with `#k = p^r`. -/
theorem eigenvalueSlopes_punit (k : Type*) [Field k] [CharP k p] [PerfectRing k p] [Fintype k]
    (r : ℕ) (hr : Fintype.card k = p ^ r) :
    Isocrystal.eigenvalueSlopes (k := k) PUnit.{1} r hr = 0 := by
  have h : (Isocrystal.frobeniusPowLinear (k := k) PUnit.{1} r hr).charpoly = 1 :=
    eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
      (by rw [LinearMap.charpoly_natDegree, finrank_zero_of_subsingleton])
  rw [Isocrystal.eigenvalueSlopes, h, aroots_one, Multiset.map_zero]

/-- Example with an eigenvalue of degree `2`: over `𝔽_p` (`r = 1`), `Δ_{1/2}` has `φ` with matrix
`[[0, p], [1, 0]]`, characteristic polynomial `X² - p` (irreducible over `K₀`: `v_p(p) = 1` is
odd), and both roots `±√p` have `ord_p = v_p(N(√p))/[K₀(√p) : K₀] = 1/2`. -/
theorem eigenvalueSlopes_simpleIsocrystal_half (hk : Fintype.card (ZMod p) = p ^ 1) :
    Isocrystal.eigenvalueSlopes (SimpleIsocrystal p (ZMod p) (1 / 2)) 1 hk = {1 / 2, 1 / 2} := by
  have hden : (1 / 2 : ℚ).den = 2 := by norm_num
  have hnum : (1 / 2 : ℚ).num = 1 := by norm_num
  let b := simpleBasis p (ZMod p) (1 / 2)
  let f := Isocrystal.frobeniusPowLinear (SimpleIsocrystal p (ZMod p) (1 / 2)) 1 hk
  have hentry : ∀ i j, LinearMap.toMatrix b b f i j =
      if i = finRotate _ j then (p : K(p, ZMod p)) ^ simpleExp (1 / 2) i else 0 := fun i j => by
    rw [LinearMap.toMatrix_apply, simpleBasis_repr, simpleBasis_apply]
    change (⇑(Isocrystal.frobenius p (ZMod p) (V := SimpleIsocrystal p (ZMod p) (1 / 2))))^[1]
      (show SimpleIsocrystal p (ZMod p) (1 / 2) from Pi.single j 1) i = _
    rw [Function.iterate_one, frob_simple_single, map_one, mul_one, Pi.single_apply]
    split_ifs with h
    · rw [h]
    · rfl
  have hM : Matrix.reindex (finCongr hden) (finCongr hden) (LinearMap.toMatrix b b f) =
      !![0, (p : K(p, ZMod p)); 1, 0] := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hentry]
    simp only [Fin.ext_iff, finCongr_symm, finCongr_apply, Fin.val_cast,
      finRotate_val_of_two hden, simpleExp, hnum]
    fin_cases i <;> fin_cases j <;> norm_num
  have hchar : f.charpoly = X ^ 2 - C (p : K(p, ZMod p)) := by
    rw [← LinearMap.charpoly_toMatrix f b, ← Matrix.charpoly_reindex (finCongr hden), hM,
      Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    simp only [add_zero, map_zero, zero_mul, sub_zero, mul_one, zero_sub, map_neg]
    ring
  have hsq : ∀ c : K(p, ZMod p), c ^ 2 ≠ p := fun c hc => by
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact FractionRing.p_nonzero p (ZMod p) (by rw [← hc, zero_pow two_ne_zero])
    have h := congrArg ((IsDiscreteValuationRing.maximalIdeal (WittVector p (ZMod p))).valuation
      K(p, ZMod p)) hc
    obtain ⟨n, hn⟩ : ∃ n, (IsDiscreteValuationRing.maximalIdeal (WittVector p (ZMod p))).valuation
        K(p, ZMod p) c = WithZero.exp n :=
      ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hc0)).symm⟩
    rw [val_p, map_pow, hn, ← WithZero.exp_nsmul] at h
    have := WithZero.exp_injective h
    rw [nsmul_eq_mul, Nat.cast_ofNat] at this
    omega
  have hirr : Irreducible (X ^ 2 - C (p : K(p, ZMod p))) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two hsq
  have hmon : (X ^ 2 - C (p : K(p, ZMod p))).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hval : ∀ x ∈ (X ^ 2 - C (p : K(p, ZMod p))).aroots (AlgebraicClosure K(p, ZMod p)),
      FractionRing.padicOrdinal p (ZMod p) x / (1 : ℕ) = 1 / 2 := fun x hx => by
    rw [FractionRing.padicOrdinal,
      ← minpoly.eq_of_irreducible_of_monic hirr (mem_aroots.1 hx).2 hmon, natDegree_X_pow_sub_C,
      coeff_sub, coeff_X_pow, coeff_C_zero, if_neg two_ne_zero.symm,
      zero_sub, Valuation.map_neg, val_p, WithZero.log_exp]
    norm_num
  rw [Isocrystal.eigenvalueSlopes, hchar, Multiset.map_congr rfl hval, Multiset.map_const',
    IsAlgClosed.card_aroots_eq_natDegree, natDegree_X_pow_sub_C]
  rfl

/-- `Δ_α = D_{r,s}` has dimension `r = α.den` (e.g. `Δ_{1/2}` is a plane). -/
theorem finrank_simpleIsocrystal (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (α : ℚ) :
    finrank K(p, k) (SimpleIsocrystal p k α) = α.den :=
  Module.finrank_fin_fun K(p, k)

/-- `Δ_m` (`m ∈ ℤ`, `r = 1`, `φ = p^m σ`) is pure of slope `m`: its slope-`m` part is everything. -/
theorem slopePart_simpleIsocrystal_intCast (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    (m : ℤ) : Isocrystal.slopePart p k (SimpleIsocrystal p k m) m = ⊤ := by
  have hlt : ∀ i : Fin (m : ℚ).den, (i : ℕ) = 0 := fun i => by
    have := i.isLt
    have h1 : (m : ℚ).den = 1 := Rat.den_intCast m
    omega
  let e : SimpleIsocrystal p k m := fun _ => (1 : K(p, k))
  have he : e ∈ Isocrystal.slopePart p k (SimpleIsocrystal p k m) m := by
    refine IsocrystalSanity.mem_slopePart p ?_
    change (⇑(Isocrystal.frobenius p k (V := SimpleIsocrystal p k m)))^[(m : ℚ).den] e =
      (p : K(p, k)) ^ (m : ℚ).num • e
    rw [Rat.den_intCast, Function.iterate_one]
    funext i
    change (p : K(p, k)) ^ (if (i : ℕ) = 0 then (m : ℚ).num else 0) * φ(p, k) (1 : K(p, k)) =
      (p : K(p, k)) ^ (m : ℚ).num * 1
    rw [if_pos (hlt i), map_one]
  refine Submodule.eq_top_iff'.2 fun x => ?_
  have hx : x = x ⟨0, Nat.pos_of_ne_zero (m : ℚ).den_nz⟩ • e := by
    funext i
    change x i = x ⟨0, _⟩ * 1
    rw [mul_one]
    exact congrArg x (Fin.ext (hlt i))
  rw [hx]
  exact Submodule.smul_mem _ _ he

/-- `Δ_α` is pure of slope `α` for every `α ∈ ℚ`: each standard basis vector `e_j` satisfies
`φ^r e_j = p^s e_j` (`r = α.den`, `s = α.num`), since `φ` moves `e_j` to `e_{j+1}` and picks up
`p^s` exactly once in `r` steps. At `α = 1/2` this sees the rotation and the position of `p^s`. -/
theorem slopePart_simpleIsocrystal (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (α : ℚ) :
    Isocrystal.slopePart p k (SimpleIsocrystal p k α) α = ⊤ := by
  have hmem : ∀ j : Fin α.den, (show SimpleIsocrystal p k α from Pi.single j 1) ∈
      Isocrystal.slopePart p k (SimpleIsocrystal p k α) α := fun j => by
    refine IsocrystalSanity.mem_slopePart p ?_
    change (⇑(Isocrystal.frobenius p k (V := SimpleIsocrystal p k α)))^[α.den]
      (show SimpleIsocrystal p k α from Pi.single j 1) =
        (p : K(p, k)) ^ α.num • (show SimpleIsocrystal p k α from Pi.single j 1)
    rw [frob_simple_iterate, finRotate_pow_self, Equiv.Perm.one_apply, sum_finRotate_pow,
      sum_simpleExp]
    have h := Pi.single_smul' (I := Fin α.den) j ((p : K(p, k)) ^ α.num) (1 : K(p, k))
    rw [smul_eq_mul, mul_one] at h
    exact h
  refine Submodule.eq_top_iff'.2 fun x => ?_
  have hx : x = ∑ j, x j • (show SimpleIsocrystal p k α from Pi.single j 1) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hx]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)

/-- Degenerate: the zero isocrystal is isoclinic of no slope (`D ≠ 0` is part of the definition). -/
theorem not_isIsoclinic_punit (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (α : ℚ) :
    ¬ Isocrystal.IsIsoclinic p k PUnit.{1} α :=
  fun h => not_nontrivial PUnit.{1} h.1

/-- The standard isocrystal of slope `m` is isoclinic of slope `m`. -/
theorem isIsoclinic_standard (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (m : ℤ) :
    Isocrystal.IsIsoclinic p k (StandardOneDimIsocrystal p k m) m :=
  ⟨inferInstanceAs (Nontrivial K(p, k)), slopePart_baseChange_standard p k m⟩

/-- The slope `m` of the standard isocrystal of slope `m` has multiplicity `1` (its dimension). -/
theorem slopeMultiplicity_standard (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (m : ℤ) :
    Isocrystal.slopeMultiplicity p k (StandardOneDimIsocrystal p k m) m = 1 := by
  rw [Isocrystal.slopeMultiplicity, slopePart_baseChange_standard, finrank_top,
    (ridStd p k m).finrank_eq, Module.finrank_self]

/-- The multiplicity is counted over `k̄`: over `𝔽_p`, `K₀` with `φ = (1 + p) σ` has slope `0` with
multiplicity `1`, while no vector of it but zero satisfies `φ d = d`. -/
theorem slopeMultiplicity_unitTwist_zmod :
    Isocrystal.slopeMultiplicity p (ZMod p) (UnitTwist p (ZMod p)) 0 = 1 ∧
      ∀ d : UnitTwist p (ZMod p), Isocrystal.frobenius p (ZMod p) d = d → d = 0 := by
  refine ⟨?_, eq_zero_of_frobenius_unitTwist_eq p⟩
  rw [Isocrystal.slopeMultiplicity, slopePart_baseChange_unitTwist, finrank_top,
    (ridTwist p (ZMod p)).finrank_eq, Module.finrank_self]

/-- An isocrystal `D` that is isoclinic of slope `α` is its own part of slope `α`. -/
theorem slopePart_eq_top_of_isIsoclinic {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    {D : Type*} [AddCommGroup D] [Isocrystal p k D] {α : ℚ} (h : Isocrystal.IsIsoclinic p k D α) :
    Isocrystal.slopePart p k D α = ⊤ := by
  have h2 := h.2
  rw [IsocrystalSanity.slopePart_eq_span] at h2
  exact Submodule.eq_top_iff'.2 fun d => (Submodule.eq_top_iff'.1 h2 :
    ∀ x : Isocrystal.BaseChange p k D, x ∈ _) ((1 : K(p, AlgebraicClosure k)) ⊗ₜ[K(p, k)] d)

/-- The rank-one isocrystal `φ(e) = e` (slope `0`) is power-bounded, witnessed by
`Λ = W(k) e` itself. -/
theorem isPowerBounded_standard_zero (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    Isocrystal.IsPowerBounded p k (StandardOneDimIsocrystal p k 0) := by
  refine ⟨Unit, inferInstance, oneBasis p k 0, oneBasis p k 0, fun n x hx i => ?_⟩
  have hx0 := hx ()
  rw [oneBasis_repr] at hx0
  rw [oneBasis_repr]
  induction n with
  | zero => exact hx0
  | succ n ih =>
    rw [Function.iterate_succ_apply', StandardOneDimIsocrystal.frobenius_apply, zpow_zero,
      one_smul]
    obtain ⟨w, hw⟩ := RingHom.mem_range.1 ih
    refine RingHom.mem_range.2 ⟨WittVector.frobenius w, ?_⟩
    rw [← hw]
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K(p, k)) (L := K(p, k))
      (WittVector.frobeniusEquiv p k) w).symm

/-- The rank-one isocrystal `φ(e) = p^{-1} e` (slope `-1`) is not power-bounded:
`v(φ^n(x)) = e^n v(x)` is unbounded, while a `W(k)`-lattice has bounded valuation. -/
theorem not_isPowerBounded_standard_neg_one (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    ¬ Isocrystal.IsPowerBounded p k (StandardOneDimIsocrystal p k (-1)) := by
  rintro ⟨ι, _, b, b', H⟩
  have : Nontrivial (StandardOneDimIsocrystal p k (-1)) := inferInstanceAs (Nontrivial K(p, k))
  obtain ⟨i0⟩ := b.index_nonempty
  have hbound : ∀ y : StandardOneDimIsocrystal p k (-1),
      (∀ i, b'.repr y i ∈ (algebraMap (WittVector p k) K(p, k)).range) →
        vK y ≤ Finset.univ.sup fun i => vK (b' i) := by
    intro y hy
    rw [← b'.sum_repr y]
    refine Valuation.map_sum_le _ fun i _ => ?_
    obtain ⟨w, hw⟩ := RingHom.mem_range.1 (hy i)
    change vK (b'.repr y i * (show K(p, k) from b' i)) ≤ _
    rw [map_mul, ← hw, HeightOneSpectrum.valuation_of_algebraMap]
    exact (mul_le_of_le_one_left' (HeightOneSpectrum.intValuation_le_one _ _)).trans
      (Finset.le_sup (f := fun i => vK (b' i)) (Finset.mem_univ i))
  have hx : ∀ i, b.repr (b i0) i ∈ (algebraMap (WittVector p k) K(p, k)).range := fun i => by
    classical
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs
    exacts [RingHom.mem_range.2 ⟨1, map_one _⟩, RingHom.mem_range.2 ⟨0, map_zero _⟩]
  have hstep : ∀ y : StandardOneDimIsocrystal p k (-1),
      vK (Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k (-1)) y) =
        WithZero.exp 1 * vK y := fun y => by
    rw [StandardOneDimIsocrystal.frobenius_apply]
    change vK ((p : K(p, k)) ^ (-1 : ℤ) * φ(p, k) y) = _
    rw [map_mul, val_p_zpow, valuation_frobenius, neg_neg]
  have hiter : ∀ n : ℕ, vK ((⇑(Isocrystal.frobenius p k
      (V := StandardOneDimIsocrystal p k (-1))))^[n] (b i0)) =
        WithZero.exp (n : ℤ) * vK (b i0) := by
    intro n
    induction n with
    | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, WithZero.exp_zero, one_mul]
    | succ n ih =>
      rw [Function.iterate_succ_apply', hstep, ih, ← mul_assoc, ← WithZero.exp_add, Nat.cast_succ,
        add_comm]
  have hb := fun n => hbound _ (H n (b i0) hx)
  have hx0 : vK (b i0) ≠ 0 := (Valuation.ne_zero_iff _).2 (b.ne_zero i0)
  have hM : (Finset.univ.sup fun i => vK (b' i)) ≠ 0 :=
    fun h => hx0 (le_antisymm ((hb 0).trans h.le) zero_le)
  obtain ⟨a, ha⟩ : ∃ a, vK (b i0) = WithZero.exp a := ⟨_, (WithZero.exp_log hx0).symm⟩
  obtain ⟨B, hB⟩ : ∃ B, (Finset.univ.sup fun i => vK (b' i)) = WithZero.exp B :=
    ⟨_, (WithZero.exp_log hM).symm⟩
  have h1 := hb (B - a + 1).toNat
  rw [hiter, ha, hB, ← WithZero.exp_add, WithZero.exp_le_exp] at h1
  omega

/-- Degenerate case: the zero isocrystal `PUnit` is power-bounded (empty basis), the zero case
decided as true. -/
theorem isPowerBounded_punit (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    Isocrystal.IsPowerBounded p k PUnit.{1} :=
  ⟨Empty, inferInstance, Basis.empty _, Basis.empty _, fun _ _ _ i => i.elim⟩

end IsocrystalSlopeSanity
