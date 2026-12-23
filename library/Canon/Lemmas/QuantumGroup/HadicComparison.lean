/-
The exponential parameter of the h-adic quantum group in the field of fractions, and matrix
entries of the vector representation of rank one on the extension of scalars.
-/
import Canon.Lemmas.Hadic.Fraction
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.HadicPBW.Family
import Canon.Lemmas.QuantumGroup.UhTriangularClosure
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Tools for the comparison of `U_q(𝔤)` with `U_h(𝔤)`

* `QuantumGroup.UhB.qFrac_one_val`, `QuantumGroup.UhB.qFrac_one_inv_val`: the image of
  `q = e^h` in the field of fractions of `k⟦h⟧` is the exponential series, and its inverse is
  `e^{-h}`.
* `QuantumGroup.UhB.exists_qFrac_one_sub_inv`: `e^h - e^{-h}` is a nonzero power series without
  constant term.
* `QuantumGroup.UhB.ratFuncX_sub_inv_ne_zero`: `q - q⁻¹ ≠ 0` in `ℚ(q)`.
* `QuantumGroup.UhB.fracEntry`: for a Cartan datum of rank one, a matrix entry of the vector
  representation of `U_h(𝔤)`, extended to the field of fractions.
* `QuantumGroup.UhB.one_tmul_E_ne_zero`, `QuantumGroup.UhB.one_tmul_E_ne_one_tmul_F`,
  `QuantumGroup.UhB.one_tmul_K_ne_one_tmul_K_inv`: in rank one `1 ⊗ E ≠ 0`, `1 ⊗ E ≠ 1 ⊗ F` and
  `1 ⊗ K ≠ 1 ⊗ K⁻¹`.
* `QuantumGroup.UhB.not_exists_inv_smul_one_tmul_eq`: an element of `U_h(𝔤)` with a matrix
  entry `1`, divided by a nonzero power series without constant term, is not in `1 ⊗ U_h(𝔤)`.
* `QuantumGroup.UhB.baseChange_antipode_mul`, `QuantumGroup.UhB.baseChange_antipode_one`: the
  antipode of `U_h(𝔤)`, extended to the field of fractions, reverses products and fixes `1`.
-/

namespace QuantumGroup

open PowerSeries TensorProduct

namespace UhB

section Parameter

variable (k : Type*) [Field k] [Algebra ℚ k]

/-- The image of `q = e^h` in the field of fractions of `k⟦h⟧` is the exponential series. -/
theorem qFrac_one_val :
    ((qFrac k 1 : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (PowerSeries.exp k) := by
  have h : ((UhB.q k 1 : (k⟦X⟧)ˣ) : k⟦X⟧) = PowerSeries.exp k := by simp [UhB.q]
  rw [← h]
  rfl

/-- The inverse of the image of `q = e^h` in the field of fractions of `k⟦h⟧` is `e^{-h}`. -/
theorem qFrac_one_inv_val :
    (((qFrac k 1)⁻¹ : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (PowerSeries.evalNegHom (PowerSeries.exp k)) := by
  rw [Units.val_inv_eq_inv_val, qFrac_one_val]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← map_mul, PowerSeries.exp_mul_exp_neg_eq_one, map_one]

/-- The difference `e^h - e^{-h}` is a nonzero power series without constant term. -/
theorem exists_qFrac_one_sub_inv :
    ∃ s : k⟦X⟧, constantCoeff s = 0 ∧ s ≠ 0 ∧
      ((qFrac k 1 : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) -
        (((qFrac k 1)⁻¹ : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) s := by
  have h : ((qFrac k 1 : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) -
      (((qFrac k 1)⁻¹ : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
        (PowerSeries.exp k - PowerSeries.evalNegHom (PowerSeries.exp k)) := by
    rw [map_sub, qFrac_one_val, qFrac_one_inv_val]
  refine ⟨PowerSeries.exp k - PowerSeries.evalNegHom (PowerSeries.exp k), ?_, fun h0 => ?_, h⟩
  · rw [map_sub, PowerSeries.evalNegHom, PowerSeries.rescale]
    simp
  · rw [h0, map_zero, sub_eq_zero] at h
    have h1 : qFrac k 1 ^ 2 = 1 := by
      rw [pow_two]
      nth_rewrite 2 [Units.ext h]
      exact mul_inv_cancel _
    exact qFrac_pow_ne_one k 1 (by rw [map_one]; exact one_ne_zero) 2 two_ne_zero h1

/-- In the field `ℚ(q)` of rational functions `q - q⁻¹` is not zero. -/
theorem ratFuncX_sub_inv_ne_zero : (RatFunc.X - (RatFunc.X)⁻¹ : RatFunc ℚ) ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h1 : (RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) = 1 := by
    have h2 : (RatFunc.X : RatFunc ℚ) = (RatFunc.X)⁻¹ := sub_eq_zero.mp h
    rw [zpow_ofNat, pow_two]
    nth_rewrite 2 [h2]
    exact mul_inv_cancel₀ hX
  have h3 : Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (2 : ℤ) = 1 :=
    Units.ext (by rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, h1, Units.val_one])
  exact absurd (ratFuncX_zpow_eq_one (F := ℚ) 2 h3) (by norm_num)

end Parameter

section RankOne

variable (k : Type*) [Field k] [Algebra ℚ k] {I : Type*} [Subsingleton I] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- For a Cartan datum of rank one, the entry `(a, b)` of the vector representation of
`U_h(𝔤)`, extended to the field of fractions of `k⟦h⟧`: the linear functional on the extension
of scalars with `c ⊗ u ↦ c ρ(u)_(a b)`. -/
noncomputable def fracEntry (a b : Fin 2) :
    FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t →ₗ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ :=
  (Algebra.TensorProduct.rid k⟦X⟧ (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)).toLinearMap ∘ₗ
    (rankOneEntry k C t a b).baseChange (FractionRing k⟦X⟧)

/-- The extended matrix entry on a pure tensor. -/
theorem fracEntry_tmul (a b : Fin 2) (c : FractionRing k⟦X⟧) (u : UhB k C t) :
    fracEntry k C t a b (c ⊗ₜ[k⟦X⟧] u) =
      c * algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (rankOneRep k C t u a b) := by
  rw [fracEntry, LinearMap.comp_apply, LinearMap.baseChange_tmul, AlgEquiv.toLinearMap_apply,
    Algebra.TensorProduct.rid_tmul, rankOneEntry_apply, Algebra.smul_def, mul_comm]

/-- In rank one `1 ⊗ E` is not zero in the extension of scalars of `U_h(𝔤)`. -/
theorem one_tmul_E_ne_zero (i : I) :
    (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] E k C t i ≠ 0 := by
  intro h
  have h1 := congrArg (fracEntry k C t 0 1) h
  rw [fracEntry_tmul, rankOneRep_E, map_zero] at h1
  simp at h1

/-- In rank one `1 ⊗ E` and `1 ⊗ F` are different. -/
theorem one_tmul_E_ne_one_tmul_F (i : I) :
    (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] E k C t i ≠ (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] F k C t i := by
  intro h
  have h1 := congrArg (fracEntry k C t 0 1) h
  rw [fracEntry_tmul, fracEntry_tmul, rankOneRep_E, rankOneRep_F] at h1
  simp at h1

/-- In rank one, for `q = e^{t h}` with `t` of nonzero constant term, `1 ⊗ K` and `1 ⊗ K⁻¹` are
different. -/
theorem one_tmul_K_ne_one_tmul_K_inv (ht : constantCoeff t ≠ 0) (i : I) :
    (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (K k C t i : UhB k C t) ≠
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  intro h
  have h1 := congrArg (fracEntry k C t 0 0) h
  rw [fracEntry_tmul, fracEntry_tmul, rankOneRep_K, rankOneRep_K_inv, one_mul, one_mul] at h1
  have h2 : ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) = (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) := by
    apply IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)
    simpa using h1
  have h3 : (q k t ^ C.d i) ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [Units.ext h2]
    exact mul_inv_cancel _
  have h4 : qFrac k t ^ (C.d i * 2) = 1 := by
    rw [qFrac, ← map_pow, pow_mul, h3, map_one]
  exact qFrac_pow_ne_one k t ht (C.d i * 2) (Nat.mul_ne_zero (C.d_pos i).ne' two_ne_zero) h4

/-- In rank one, an element `x` of `U_h(𝔤)` with a matrix entry `1` in the vector
representation, divided by a nonzero power series without constant term, is not in
`1 ⊗ U_h(𝔤)`. -/
theorem not_exists_inv_smul_one_tmul_eq {s : k⟦X⟧} (hs : constantCoeff s = 0) (hs0 : s ≠ 0)
    {x : UhB k C t} {a b : Fin 2} (hx : rankOneRep k C t x a b = 1) :
    ¬ ∃ u : UhB k C t, (algebraMap k⟦X⟧ (FractionRing k⟦X⟧) s)⁻¹ •
      ((1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] x) = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] u := by
  rintro ⟨u, hu⟩
  have h1 := congrArg (fracEntry k C t a b) hu
  rw [map_smul, fracEntry_tmul, fracEntry_tmul, hx, map_one, mul_one, one_mul, smul_eq_mul,
    mul_one] at h1
  have hs1 : algebraMap k⟦X⟧ (FractionRing k⟦X⟧) s ≠ 0 := fun h0 =>
    hs0 (IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧) (by rw [h0, map_zero]))
  have h2 : (1 : k⟦X⟧) = s * rankOneRep k C t u a b := by
    apply IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)
    rw [map_one, map_mul, ← h1, mul_inv_cancel₀ hs1]
  have h3 := congrArg constantCoeff h2
  rw [map_one, map_mul, hs, zero_mul] at h3
  exact one_ne_zero h3

end RankOne

section Antipode

variable {I : Type*} (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The antipode of `U_h(𝔤)`, extended to the field of fractions, reverses products. -/
theorem baseChange_antipode_mul (a b : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) :
    (antipode k C t).baseChange (FractionRing k⟦X⟧) (a * b) =
      (antipode k C t).baseChange (FractionRing k⟦X⟧) b *
        (antipode k C t).baseChange (FractionRing k⟦X⟧) a := by
  induction a using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, mul_zero]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, mul_add]
  | tmul c u =>
    induction b using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, zero_mul]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, add_mul]
    | tmul d v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, antipode_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_comm c d]

/-- The antipode of `U_h(𝔤)`, extended to the field of fractions, fixes `1`. -/
theorem baseChange_antipode_one :
    (antipode k C t).baseChange (FractionRing k⟦X⟧)
      (1 : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t) = 1 := by
  rw [Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul, antipode_one]

end Antipode

end UhB

end QuantumGroup
