/-
The two constructions of the h-adic quantum group of `𝔰𝔩₂` agree.
-/
import Canon.Lemmas.SharedLemmasB.HadicRescale
import Canon.Lemmas.QuantumSl2.TensorPowerLift
import Canon.QuantumGroup.UhLift
import Canon.QuantumGroup.UhSlTwo

/-!
# The h-adic quantum group of `𝔰𝔩₂`

The algebra `U_h(𝔰𝔩₂)` at `v = exp (h / 2)` is built in the library from series in three letters,
as a completed tensor power with one factor, and as the member of rank one of the family of
`h`-adic quantum groups of Cartan data.  Both are quotients of a ring of power series over a free
algebra by a closed ideal, and the relation between `E` and `F` is written with two different
series.  This file identifies the algebras.

## Main results

* `SharedLemmasB.exists_algEquiv_uhSlTwo`: the isomorphism, which matches `E`, `F`, `H` and `K`.
-/

open PowerSeries QuantumGroup

noncomputable section

namespace SharedLemmasB

namespace HadicSlTwo

open HadicRescale

/-- The substitution of the letter `H` in a polynomial. -/
abbrev letterH : Polynomial ℚ →+* QuantumSl2.Words 1 :=
  (Polynomial.aeval (FreeAlgebra.ι ℚ ((0 : Fin 1), QuantumSl2.Generator.H))).toRingHom

/-- The series `exp (h H / 2)`. -/
theorem wordExpH_half :
    QuantumSl2.wordExpH (0 : Fin 1) (1 / 2) = PowerSeries.map letterH
      ((exp (Polynomial ℚ)).subst (UhB.cartanArg ℚ (C (1 / 2)))) := by
  ext n
  rw [subst_cartanArg_C, coeff_map, coeff_rescale, coeff_exp, QuantumSl2.wordExpH, coeff_mk,
    mul_pow, ← map_pow, map_mul, map_mul]
  simp only [letterH, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
    Polynomial.aeval_X, map_pow, Polynomial.algebraMap_eq, ← Algebra.commutes]
  rw [← mul_assoc, ← map_pow, ← map_mul, ← Algebra.smul_def]
  congr 1
  ring

/-- The scalar series `(v - v⁻¹) / h`. -/
theorem mk_coeff_vDiff : (PowerSeries.mk fun n => coeff (n + 1) QuantumSl2.vDiff) =
    (UhB.sinhc ℚ).subst (X * C (1 / 2 : ℚ)) := by
  ext n
  rw [subst_X_mul_C, coeff_mk, coeff_rescale, QuantumSl2.vDiff, coeff_mk, UhB.sinhc, coeff_mk,
    neg_div]
  split_ifs with h
  · rw [h.add_one.neg_pow, sub_neg_eq_add, Algebra.algebraMap_self_apply, div_eq_mul_inv]
    ring
  · rw [(Nat.not_even_iff_odd.1 h).add_one.neg_pow, sub_self, zero_div, mul_zero]

/-- The series `(K - K⁻¹) / h`. -/
theorem mk_coeff_wordExpH : (PowerSeries.mk fun n => coeff (n + 1)
      (QuantumSl2.wordExpH (0 : Fin 1) (1 / 2) - QuantumSl2.wordExpH 0 (-1 / 2))) =
    PowerSeries.map letterH (PowerSeries.C Polynomial.X *
      rescale (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) (UhB.sinhc (Polynomial ℚ))) := by
  ext n
  rw [coeff_mk, map_sub, QuantumSl2.wordExpH, QuantumSl2.wordExpH, coeff_mk, coeff_mk, ← sub_smul,
    coeff_map, coeff_C_mul, coeff_rescale, UhB.sinhc, coeff_mk, neg_div]
  split_ifs with h
  · rw [h.add_one.neg_pow, mul_pow, map_mul, map_mul, map_mul]
    simp only [letterH, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
      Polynomial.aeval_X, map_pow, Polynomial.algebraMap_eq]
    rw [← Algebra.commutes (_ : ℚ) (_ * _), ← map_pow, ← Algebra.smul_def, ← Algebra.smul_def,
      mul_smul_comm, mul_smul_comm, ← pow_succ', smul_smul]
    congr 1
    ring
  · rw [(Nat.not_even_iff_odd.1 h).add_one.neg_pow, sub_self, zero_smul, mul_zero, mul_zero,
      map_zero]

/-- The two forms of the right-hand side of the relation between `E` and `F`. -/
theorem cartanQuotient_eq :
    QuantumSl2.cartanQuotient (0 : Fin 1) =
      PowerSeries.map letterH (UhB.cartanSeries ℚ (C (1 / 2))) := by
  have h : letterH.comp Polynomial.C = algebraMap ℚ (QuantumSl2.Words 1) :=
    RingHom.ext fun c => Polynomial.aeval_C _ c
  rw [UhB.cartanSeries, subst_cartanArg_C, QuantumSl2.cartanQuotient, mk_coeff_vDiff,
    mk_coeff_wordExpH, map_mul _ _ (PowerSeries.map Polynomial.C _),
    ← RingHom.comp_apply _ (PowerSeries.map Polynomial.C), ← map_comp, h,
    invOfUnit_eq' _ 1 (by
      rw [subst_X_mul_C, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, UhB.sinhc, coeff_mk]
      simp), Algebra.smul_def, Algebra.commutes]
  rfl

section Eval

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B]

/-- The value of a series in the letter `H`. -/
theorem evalSeries_map_letterH (b : Fin 1 × QuantumSl2.Generator → B) (P : (Polynomial ℚ)⟦X⟧) :
    QuantumSl2.TensorPower.evalSeries b (PowerSeries.map letterH P) =
      UhB.cartanEval ℚ (b (0, .H)) P := by
  have h : (QuantumSl2.TensorPower.wordHom b).comp letterH = UhB.polyHom ℚ (b (0, .H)) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · rw [UhB.polyHom_C, ← QuantumSl2.TensorPower.wordHom_algebraMap b c]
      exact congrArg (QuantumSl2.TensorPower.wordHom b) (Polynomial.aeval_C
        (FreeAlgebra.ι ℚ ((0 : Fin 1), QuantumSl2.Generator.H)) c)
    · rw [UhB.polyHom_X, ← QuantumSl2.TensorPower.wordHom_ι b]
      exact congrArg (QuantumSl2.TensorPower.wordHom b) (Polynomial.aeval_X
        (FreeAlgebra.ι ℚ ((0 : Fin 1), QuantumSl2.Generator.H)))
  rw [QuantumSl2.TensorPower.evalSeries, Hadic.seriesEval_map, UhB.cartanEval, h]

end Eval

/-- The generators of the member of rank one of the family of `h`-adic quantum groups. -/
def value : Fin 1 × QuantumSl2.Generator → UhB ℚ (CartanDatum.typeA 1) (C (1 / 2))
  | (i, .H) => UhB.H ℚ _ _ i
  | (i, .E) => UhB.E ℚ _ _ i
  | (i, .F) => UhB.F ℚ _ _ i

/-- The generators of the member of rank one satisfy the relations between the three letters. -/
theorem evalSeries_value : ∀ r ∈ QuantumSl2.relations 1,
    QuantumSl2.TensorPower.evalSeries value r = 0 := by
  have h2 : (CartanDatum.typeA 1).cartan 0 0 = 2 := (CartanDatum.typeA 1).cartan_diag 0
  rintro r (⟨i, hr⟩ | ⟨i, j, g, g', hij, rfl⟩)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rcases hr with rfl | rfl | rfl
    · rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_ofNat,
        QuantumSl2.TensorPower.evalSeries_wordGen, QuantumSl2.TensorPower.evalSeries_wordGen]
      change UhB.H ℚ _ _ 0 * UhB.E ℚ _ _ 0 - UhB.E ℚ _ _ 0 * UhB.H ℚ _ _ 0 - 2 * UhB.E ℚ _ _ 0 = 0
      rw [UhB.H_mul_E_sub, h2, ofNat_zsmul, nsmul_eq_mul, Nat.cast_ofNat, sub_self]
    · rw [map_add, map_sub, map_mul, map_mul, map_mul, map_ofNat,
        QuantumSl2.TensorPower.evalSeries_wordGen, QuantumSl2.TensorPower.evalSeries_wordGen]
      change UhB.H ℚ _ _ 0 * UhB.F ℚ _ _ 0 - UhB.F ℚ _ _ 0 * UhB.H ℚ _ _ 0 + 2 * UhB.F ℚ _ _ 0 = 0
      rw [UhB.H_mul_F_sub, h2, ofNat_zsmul, nsmul_eq_mul, Nat.cast_ofNat, neg_add_cancel]
    · rw [map_sub, map_sub, map_mul, map_mul, cartanQuotient_eq, evalSeries_map_letterH,
        QuantumSl2.TensorPower.evalSeries_wordGen, QuantumSl2.TensorPower.evalSeries_wordGen]
      have h := UhB.E_mul_F_sub ℚ (CartanDatum.typeA 1) (C (1 / 2)) 0
      rw [UhB.cartan_eq_cartanEval, show (CartanDatum.typeA 1).d 0 = 1 from rfl, one_smul] at h
      exact sub_eq_zero.2 h
  · exact absurd (Subsingleton.elim i j) hij

/-- The three letters satisfy the defining relations of the member of rank one. -/
theorem preEval_gen : ∀ r ∈ UhB.relators ℚ (C (1 / 2)) (CartanDatum.typeA 1),
    UhB.preEval ℚ (fun i => QuantumSl2.gen i .E) (fun i => QuantumSl2.gen i .F)
      (fun i => QuantumSl2.gen i .H) r = 0 := by
  have h2 : (CartanDatum.typeA 1).cartan 0 0 = 2 := (CartanDatum.typeA 1).cartan_diag 0
  have hg (g : QuantumSl2.Generator) : QuantumSl2.TensorPower.mk 1 (QuantumSl2.wordGen 0 g) =
    QuantumSl2.gen 0 g := rfl
  refine UhB.preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  · rw [Subsingleton.elim i j]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h := QuantumSl2.TensorPower.mk_eq_zero_of_mem_relations (n := 1) (Or.inl ⟨0, Or.inl rfl⟩)
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_ofNat, hg, hg, sub_eq_zero] at h
    rw [h2, h, ofNat_zsmul, nsmul_eq_mul, Nat.cast_ofNat]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h := QuantumSl2.TensorPower.mk_eq_zero_of_mem_relations (n := 1)
      (Or.inl ⟨0, Or.inr (Or.inl rfl)⟩)
    rw [map_add, map_sub, map_mul, map_mul, map_mul, map_ofNat, hg, hg, add_eq_zero_iff_eq_neg] at h
    rw [h2, h, ofNat_zsmul, nsmul_eq_mul, Nat.cast_ofNat]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have h := QuantumSl2.TensorPower.mk_eq_zero_of_mem_relations (n := 1)
      (Or.inl ⟨0, Or.inr (Or.inr rfl)⟩)
    rw [map_sub, map_sub, map_mul, map_mul, hg, hg, sub_eq_zero, cartanQuotient_eq] at h
    rw [h, show (CartanDatum.typeA 1).d 0 = 1 from rfl, one_smul, ← evalSeries_map_letterH
      (fun x => QuantumSl2.gen x.1 x.2)]
    exact QuantumSl2.TensorPower.algHom_mk (AlgHom.id ℚ⟦X⟧ _) _

/-- The isomorphism with the member of rank one of the family of `h`-adic quantum groups. -/
def algEquiv : QuantumSl2.Uh ≃ₐ[ℚ⟦X⟧] UhB ℚ (CartanDatum.typeA 1) (C (1 / 2)) :=
  AlgEquiv.ofAlgHom (QuantumSl2.TensorPower.lift value evalSeries_value)
    (UhB.lift ℚ _ _ _ _ _ preEval_gen)
    (UhB.hom_ext
      (fun i => by
        rw [AlgHom.comp_apply, UhB.lift_E, QuantumSl2.TensorPower.lift_gen]
        rfl)
      (fun i => by
        rw [AlgHom.comp_apply, UhB.lift_F, QuantumSl2.TensorPower.lift_gen]
        rfl)
      fun i => by
        rw [AlgHom.comp_apply, UhB.lift_H, QuantumSl2.TensorPower.lift_gen]
        rfl)
    (QuantumSl2.TensorPower.hom_ext fun i g => by
      rw [AlgHom.comp_apply, QuantumSl2.TensorPower.lift_gen]
      cases g
      · exact UhB.lift_H _ _ _ preEval_gen i
      · exact UhB.lift_E _ _ _ preEval_gen i
      · exact UhB.lift_F _ _ _ preEval_gen i)

end HadicSlTwo

open HadicSlTwo

/-- **The two constructions of `U_h(𝔰𝔩₂)` agree.**  The two algebras over `ℚ⟦h⟧` are isomorphic by a
map that matches the generators `E`, `F`, `H` and the element `K = exp (h H / 2)`. -/
theorem exists_algEquiv_uhSlTwo : ∃ e : QuantumSl2.Uh ≃ₐ[ℚ⟦X⟧] UhSlTwo,
    e (QuantumSl2.gen 0 .E) = UhSlTwo.E ∧ e (QuantumSl2.gen 0 .F) = UhSlTwo.F ∧
      e (QuantumSl2.gen 0 .H) = UhSlTwo.H ∧ e (QuantumSl2.K 0) = UhSlTwo.K := by
  refine ⟨algEquiv, QuantumSl2.TensorPower.lift_gen _ evalSeries_value 0 _,
    QuantumSl2.TensorPower.lift_gen _ evalSeries_value 0 _,
    QuantumSl2.TensorPower.lift_gen _ evalSeries_value 0 _, ?_⟩
  refine (QuantumSl2.TensorPower.lift_mk _ evalSeries_value _).trans ?_
  rw [wordExpH_half, evalSeries_map_letterH]
  refine Eq.trans ?_ (UhB.K_val ℚ (CartanDatum.typeA 1) (C (1 / 2)) 0).symm
  rw [UhB.cartan_eq_cartanEval, show (CartanDatum.typeA 1).d 0 = 1 from rfl, one_smul]
  rfl

end SharedLemmasB
