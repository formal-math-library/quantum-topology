import Canon.NumberTheory.ClassFieldTheory.HilbertSymbol
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

noncomputable section

open Module WithZero
open scoped Quaternion

namespace HilbertSymbolSanity

universe u

variable {K : Type u} [Field K]

/-- `K` as a central simple algebra over itself, the representative of `[K]`. -/
private abbrev selfCSA (K : Type u) [Field K] : CSA.{u, u} K := ⟨AlgCat.of K K⟩

/-- `M₂(K)` as a central simple `K`-algebra. -/
private abbrev matrixCSA (K : Type u) [Field K] : CSA.{u, u} K :=
  ⟨AlgCat.of K (Matrix (Fin 2) (Fin 2) K)⟩

/-- A division algebra of `K`-dimension `1` has Hasse invariant `0`. -/
private lemma hasseInvariant_eq_zero_of_finrank_eq_one (v : Valuation K ℤᵐ⁰) (D : Type*)
    [DivisionRing D] [Algebra K D] (hD : finrank K D = 1) : v.hasseInvariant D = 0 := by
  unfold Valuation.hasseInvariant
  split_ifs with h
  · rw [QuotientAddGroup.eq_zero_iff, Valuation.extendAddVal, hD, Nat.cast_one, div_one]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-log (v (Algebra.norm K (h.2.some.γ : D))),
      by simp only [neg_smul, zsmul_eq_mul, mul_one]⟩
  · rfl

/-- The trivial class `[K]` has local invariant `0`. -/
private lemma localInvariant_trivial (v : Valuation K ℤᵐ⁰) :
    BrauerGroup.localInvariant v (Quotient.mk _ (selfCSA K)) = 0 := by
  classical
  have hK : ∀ a : selfCSA K, IsUnit a ∨ a = 0 := by
    show ∀ a : K, IsUnit a ∨ a = 0
    intro a
    by_cases ha : a = 0
    · exact Or.inr ha
    · exact Or.inl (isUnit_iff_ne_zero.2 ha)
  have hK1 : finrank K (selfCSA K) = 1 := finrank_self K
  have h : ∃ n : ℕ, ∃ D : CSA.{u, u} K,
      (∀ a : D, IsUnit a ∨ a = 0) ∧
        Quotient.mk _ D = (Quotient.mk _ (selfCSA K) : BrauerGroup.{u, u} K) ∧
        finrank K D = n := ⟨1, selfCSA K, hK, rfl, hK1⟩
  rw [BrauerGroup.localInvariant, dif_pos h]
  have hle : Nat.find h ≤ 1 := Nat.find_min' h ⟨selfCSA K, hK, rfl, hK1⟩
  have hn := (Nat.find_spec h).choose_spec.2.2
  have hpos : 0 < finrank K (Nat.find_spec h).choose := Module.finrank_pos
  let _ := DivisionRing.ofIsUnitOrEqZero (Nat.find_spec h).choose_spec.1
  exact hasseInvariant_eq_zero_of_finrank_eq_one v _ (by omega)

/-- `A(a,b;-1) ≅ ℍ[k,a,b]`. -/
private lemma symbolAlgebra_two_neg_one_equiv {k : Type*} [CommRing k] (a b : k) :
    Nonempty (SymbolAlgebra k 2 a b (-1) ≃ₐ[k] ℍ[k,a,b]) := by
  have hi : (SymbolAlgebra.i : SymbolAlgebra k 2 a b (-1)) * SymbolAlgebra.i =
      a • 1 + (0 : k) • SymbolAlgebra.i := by
    rw [zero_smul, add_zero, ← pow_two, ← Algebra.algebraMap_eq_smul_one]
    unfold SymbolAlgebra.i
    rw [← map_pow, RingQuot.mkAlgHom_rel k SymbolAlgebra.Rel.pow_i, AlgHom.commutes]
  have hj : (SymbolAlgebra.j : SymbolAlgebra k 2 a b (-1)) * SymbolAlgebra.j = b • 1 := by
    rw [← pow_two, ← Algebra.algebraMap_eq_smul_one]
    unfold SymbolAlgebra.j
    rw [← map_pow, RingQuot.mkAlgHom_rel k SymbolAlgebra.Rel.pow_j, AlgHom.commutes]
  have hji : (SymbolAlgebra.j : SymbolAlgebra k 2 a b (-1)) * SymbolAlgebra.i =
      (0 : k) • SymbolAlgebra.j - SymbolAlgebra.i * SymbolAlgebra.j := by
    have h : (SymbolAlgebra.i : SymbolAlgebra k 2 a b (-1)) * SymbolAlgebra.j =
        (-1 : k) • (SymbolAlgebra.j * SymbolAlgebra.i) := by
      unfold SymbolAlgebra.i SymbolAlgebra.j
      rw [← map_mul, ← map_mul, ← map_smul]
      exact RingQuot.mkAlgHom_rel k SymbolAlgebra.Rel.mul_comm
    rw [h]
    module
  let q : QuaternionAlgebra.Basis (SymbolAlgebra k 2 a b (-1)) a 0 b :=
    { i := SymbolAlgebra.i, i_mul_i := hi, j := SymbolAlgebra.j, j_mul_j := hj,
      k := SymbolAlgebra.i * SymbolAlgebra.j, i_mul_j := rfl, j_mul_i := hji }
  let e : QuaternionAlgebra.Basis ℍ[k,a,b] a 0 b := QuaternionAlgebra.Basis.self k
  let f : SymbolAlgebra k 2 a b (-1) →ₐ[k] ℍ[k,a,b] :=
    RingQuot.liftAlgHom k (s := SymbolAlgebra.Rel 2 a b (-1))
      ⟨FreeAlgebra.lift k ![e.i, e.j], fun x y h => by
        cases h <;> (ext <;> simp only [QuaternionAlgebra.Basis.i_self,
          QuaternionAlgebra.Basis.j_self, Fin.isValue, pow_two, map_mul, map_neg,
          FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.neg_mk, mul_zero,
          mul_one, zero_add, add_zero, zero_mul, sub_zero, sub_self, zero_sub, neg_zero, neg_neg,
          neg_smul, one_smul, AlgHom.commutes, QuaternionAlgebra.algebraMap_eq, e])⟩
  refine ⟨AlgEquiv.ofAlgHom f (QuaternionAlgebra.lift q) ?_ ?_⟩
  · ext <;> simp only [QuaternionAlgebra.Basis.i_self, QuaternionAlgebra.Basis.j_self,
      SymbolAlgebra.i, SymbolAlgebra.j, Fin.isValue, QuaternionAlgebra.lift_apply,
      AlgHom.coe_comp, Function.comp_apply, QuaternionAlgebra.Basis.liftHom_apply,
      QuaternionAlgebra.Basis.lift, map_zero, one_smul, zero_add, zero_smul, add_zero,
      RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, AlgHom.coe_id, id_eq, f, e, q]
  · apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext t
    fin_cases t <;> simp only [SymbolAlgebra.i, SymbolAlgebra.j, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, QuaternionAlgebra.lift_apply, QuaternionAlgebra.Basis.i_self,
      QuaternionAlgebra.Basis.j_self, AlgHom.coe_comp, Function.comp_apply,
      RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, QuaternionAlgebra.Basis.liftHom_apply,
      QuaternionAlgebra.Basis.lift, map_zero, one_smul, zero_add, zero_smul, add_zero,
      AlgHom.id_comp, q, f, e]

/-- `ζ^{n·0} = 1`. -/
private lemma invariantPow_zero {n : ℕ} (ζ : rootsOfUnity n K) :
    rootsOfUnity.invariantPow ζ 0 = 1 := by
  rw [← QuotientAddGroup.mk_zero, rootsOfUnity.invariantPow_mk, Int.fract_zero, mul_zero,
    Int.floor_zero, zpow_zero]

/-- Agreement: the class `brauerClass K n a b ζ` is the Brauer class `[B]` of any central simple
algebra `B` isomorphic to the symbol algebra `A(a,b;ζ)`.
Catalogue: nt-def-hilbert-symbol-2. -/
theorem brauerClass_eq_mk (n : ℕ) (a b ζ : K) (B : CSA.{u, u} K)
    (e : B ≃ₐ[K] SymbolAlgebra K n a b ζ) :
    SymbolAlgebra.brauerClass K n a b ζ = Quotient.mk _ B := by
  have h : ∃ B : CSA.{u, u} K, Nonempty (B ≃ₐ[K] SymbolAlgebra K n a b ζ) := ⟨B, ⟨e⟩⟩
  rw [SymbolAlgebra.brauerClass, dif_pos h]
  exact Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero,
    ⟨(h.choose_spec.some.trans e.symm).mapMatrix⟩⟩

/-- Characterisation: for `n > 1` the map `x ↦ ζ^{n·x}` sends `1/n ∈ ℚ/ℤ` to `ζ` itself.
Catalogue: nt-def-hilbert-symbol-2. -/
theorem invariantPow_inv_natCast {n : ℕ} (ζ : rootsOfUnity n K) (hn : 1 < n) :
    rootsOfUnity.invariantPow ζ (((n : ℚ)⁻¹ : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = ζ := by
  have hn' : (1 : ℚ) < n := by exact_mod_cast hn
  have hpos : (0 : ℚ) < n := zero_lt_one.trans hn'
  rw [rootsOfUnity.invariantPow_mk,
    Int.fract_eq_self.2 ⟨inv_nonneg.2 hpos.le, inv_lt_one_of_one_lt₀ hn'⟩,
    mul_inv_cancel₀ hpos.ne', Int.floor_one, zpow_one]

/-- Test (one direction): for `n = 2`, `ζ = -1`, if the quaternion algebra `ℍ[K,a,b]` splits
(`≅ M₂(K)`) then `(a,b)_v = 1` at a nonarchimedean place.
Catalogue: nt-def-hilbert-symbol-2. -/
theorem hilbertSymbol_eq_one_of_split (v : Valuation K ℤᵐ⁰) (ζ : rootsOfUnity 2 K)
    (hζ : ((ζ : Kˣ) : K) = -1) (a b : Kˣ)
    (hs : Nonempty (ℍ[K,(a : K),(b : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K)) :
    hilbertSymbol v ζ a b = 1 := by
  obtain ⟨e⟩ := symbolAlgebra_two_neg_one_equiv (a : K) (b : K)
  obtain ⟨s⟩ := hs
  have hc : SymbolAlgebra.brauerClass K 2 a b ((ζ : Kˣ) : K) = Quotient.mk _ (selfCSA K) := by
    rw [hζ, brauerClass_eq_mk 2 _ _ _ (matrixCSA K) (s.symm.trans e.symm)]
    exact Quotient.sound ⟨1, 2, one_ne_zero, two_ne_zero,
      ⟨(Matrix.compAlgEquiv (I := Fin 1) (J := Fin 2) (R := K) (K := K)).trans
        (Matrix.reindexAlgEquiv K K (finProdFinEquiv.trans (finCongr (one_mul 2))))⟩⟩
  rw [hilbertSymbol, hc, localInvariant_trivial, invariantPow_zero]

/-- Test (archimedean, `n = 2`, `ζ = -1`, characteristic `≠ 2`): `(a,b)_v = 1` if and only if
the symbol algebra `A(a,b;-1) ≅ ℍ[K,a,b]` has trivial Brauer class.
Catalogue: nt-def-hilbert-symbol-2. -/
theorem hilbertSymbolArchimedean_eq_one_iff (h2 : (2 : K) ≠ 0) (ζ : rootsOfUnity 2 K)
    (hζ : ((ζ : Kˣ) : K) = -1) (a b : Kˣ) :
    hilbertSymbolArchimedean ζ a b = 1 ↔
      SymbolAlgebra.brauerClass K 2 a b (-1) = Quotient.mk _ (selfCSA K) := by
  rw [hilbertSymbolArchimedean, hζ, BrauerGroup.archimedeanInvariant]
  split_ifs with h
  · exact iff_of_true (invariantPow_zero ζ) h
  · refine iff_of_false ?_ h
    have hf : Int.fract ((2 : ℚ)⁻¹) = 2⁻¹ := Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
    rw [rootsOfUnity.invariantPow_mk, hf, Nat.cast_ofNat,
      mul_inv_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0), Int.floor_one, zpow_one]
    intro h1
    have h1' : ((ζ : Kˣ) : K) = 1 := by rw [h1]; rfl
    rw [hζ] at h1'
    exact h2 (by linear_combination -h1')

end HilbertSymbolSanity
