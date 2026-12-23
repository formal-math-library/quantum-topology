/-
The matrices of the invariant of a framed link in the normalisation of the Killing form.
-/
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.QuantumInvariant.KillingWordValue
import Canon.Lemmas.QuantumInvariant.FirstOrderTrace
import Canon.Lemmas.Hadic.ModuleAction
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# The matrices of `QuantumInvariant.IsKillingWordValue`

Through an isomorphism of the h-adic quantum group onto `U(g)⟦h⟧` that lifts Chevalley
generators, elements of the quantum group and of its completed tensor square act on a module
`V⟦h⟧` by matrices of power series.  The actions of `K_{-2ρ}` and of the braiding are the identity
and the exchange of the factors modulo `h`; hence the braiding is invertible over the power
series and the trace of a braid word is a power series.

## Main results

* `QuantumInvariant.IsKillingWordValue.exists_ofPowerSeries_trace_eq`: the trace of a braid word
  is a power series.
* `QuantumInvariant.IsKillingWordValue.constantCoeff_pairMatrix_eq`: modulo `h` the action of the
  completed tensor square does not depend on the lift.
-/

open scoped Manifold Kronecker TensorProduct

open PowerSeries

noncomputable section

namespace QuantumInvariant

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsKillingWordValue

open QuantumGroup IsKillingLinkValue

section Series

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A formal series of square matrices, read as a square matrix of power series. -/
def seriesMatrix : Hadic.FormalSeries (Matrix κ κ ℂ) →+* Matrix κ κ ℂ⟦X⟧ where
  toFun P := Matrix.of fun a b => mk fun d => coeff d (Hadic.FormalSeries.toPowerSeries P) a b
  map_one' := by
    ext a b d
    rw [Matrix.of_apply, coeff_mk, map_one, coeff_one]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, coeff_one]
      split_ifs <;> simp
    · rw [Matrix.one_apply_ne hab, map_zero]
      split_ifs <;> simp [hab]
  map_mul' P Q := by
    ext a b d
    simp only [Matrix.of_apply, coeff_mk, map_mul, Matrix.mul_apply, map_sum, coeff_mul,
      Matrix.sum_apply]
    exact Finset.sum_comm
  map_zero' := by ext a b d; simp
  map_add' P Q := by ext a b d; simp

/-- The coefficient of `h ^ d` of an entry of `seriesMatrix P`. -/
theorem coeff_seriesMatrix (P : Hadic.FormalSeries (Matrix κ κ ℂ)) (d : ℕ) (a b : κ) :
    coeff d (seriesMatrix P a b) = coeff d (Hadic.FormalSeries.toPowerSeries P) a b := by
  simp [seriesMatrix]

/-- The constant terms of the entries of `seriesMatrix P` form its constant term. -/
theorem map_constantCoeff_seriesMatrix (P : Hadic.FormalSeries (Matrix κ κ ℂ)) :
    (seriesMatrix P).map constantCoeff =
      constantCoeff (Hadic.FormalSeries.toPowerSeries P) := by
  ext a b
  rw [Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_seriesMatrix,
    coeff_zero_eq_constantCoeff_apply]

/-- The coefficients of `h` of the entries of `seriesMatrix P` form its coefficient of `h`. -/
theorem map_coeff_one_seriesMatrix (P : Hadic.FormalSeries (Matrix κ κ ℂ)) :
    (seriesMatrix P).map (coeff 1) = coeff 1 (Hadic.FormalSeries.toPowerSeries P) := by
  ext a b
  rw [Matrix.map_apply, coeff_seriesMatrix]

/-- A multiple of `X` has constant term `0`. -/
theorem constantCoeff_toPowerSeries_X_smul {S : Type*} [Ring S] [Algebra ℂ S]
    (P : Hadic.FormalSeries S) :
    constantCoeff (Hadic.FormalSeries.toPowerSeries ((X : ℂ⟦X⟧) • P)) = 0 := by
  rw [Algebra.smul_def, map_mul, map_mul]
  change constantCoeff (PowerSeries.map (algebraMap ℂ S) X) * _ = 0
  rw [map_X, constantCoeff_X, zero_mul]

/-- The coefficient of `h` of a multiple of `X`. -/
theorem coeff_one_toPowerSeries_X_smul {S : Type*} [Ring S] [Algebra ℂ S]
    (P : Hadic.FormalSeries S) :
    coeff 1 (Hadic.FormalSeries.toPowerSeries ((X : ℂ⟦X⟧) • P)) =
      constantCoeff (Hadic.FormalSeries.toPowerSeries P) := by
  rw [Algebra.smul_def, map_mul]
  change coeff 1 (PowerSeries.map (algebraMap ℂ S) X * _) = _
  rw [map_X, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]

/-- The constant term of a multiple by a constant series. -/
theorem constantCoeff_toPowerSeries_C_smul {S : Type*} [Ring S] [Algebra ℂ S] (c : ℂ)
    (P : Hadic.FormalSeries S) :
    constantCoeff (Hadic.FormalSeries.toPowerSeries ((PowerSeries.C c : ℂ⟦X⟧) • P)) =
      c • constantCoeff (Hadic.FormalSeries.toPowerSeries P) := by
  rw [Algebra.smul_def, map_mul, map_mul, Algebra.smul_def c]
  change constantCoeff (PowerSeries.map (algebraMap ℂ S) (PowerSeries.C c)) * _ = _
  rw [map_C, constantCoeff_C]

/-- A matrix of Laurent series read from formal series is a matrix of power series. -/
theorem laurentMatrix_eq (P : Hadic.FormalSeries (Matrix κ κ ℂ)) :
    laurentMatrix P = (HahnSeries.ofPowerSeries ℤ ℂ).mapMatrix (seriesMatrix P) :=
  rfl

end Series

section Word

variable {R : Type*} [CommRing R] {K : Type*} [Field K] (φ : R →+* K) {ι : Type*} [Fintype ι]
  [DecidableEq ι] {n : ℕ}

/-- A ring map to a field carries the trace of a word for a matrix and its inverse to that of the
link invariant. -/
theorem map_trace_wordProd (G : Matrix ι ι R) (u : (Matrix (ι × ι) (ι × ι) R)ˣ)
    (w : List (Fin (n - 1) × Bool)) :
    φ ((Matrix.of fun f g : Fin n → ι => ∏ j, G (f j) (g j)) *
        wordProd (u : Matrix (ι × ι) (ι × ι) R) ((u⁻¹ : (Matrix (ι × ι) (ι × ι) R)ˣ) :
          Matrix (ι × ι) (ι × ι) R) w).trace =
      (IsLinkValue.powOp (G.map φ) *
        IsLinkValue.wordOp ((u : Matrix (ι × ι) (ι × ι) R).map φ) w :
        Matrix (Fin n → ι) (Fin n → ι) K).trace := by
  have hinv : ((u : Matrix (ι × ι) (ι × ι) R).map φ)⁻¹ =
      ((u⁻¹ : (Matrix (ι × ι) (ι × ι) R)ˣ) : Matrix (ι × ι) (ι × ι) R).map φ :=
    Matrix.inv_eq_right_inv (by rw [← Matrix.map_mul, Units.mul_inv]; simp)
  have hP : (Matrix.of fun f g : Fin n → ι => ∏ j, G (f j) (g j)).map φ =
      IsLinkValue.powOp (G.map φ) := by
    ext f g
    simp [IsLinkValue.powOp]
  rw [AddMonoidHom.map_trace, Matrix.map_mul, hP, map_wordProd, wordOp_eq_wordProd, hinv]

end Word

section Lift

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ g] {I : Type} [Fintype I] [DecidableEq I]
  {𝔥 : LieSubalgebra ℂ g} {C : CartanDatum I} {t : ℂ⟦X⟧}
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {b : LieAlgebra.Basis I 𝔥}
  {ψ ψ' : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)}

omit [FiniteDimensional ℂ g] in
/-- The action on constant terms of an isomorphism of `U(g)⟦h⟧`. -/
theorem constantCoeff_algHom_eq
    (φ : Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ⟦X⟧]
      Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    (s : Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)) :
    constantCoeff (Hadic.FormalSeries.toPowerSeries (φ s)) =
      constantCoeff (Hadic.FormalSeries.toPowerSeries (φ (Hadic.FormalSeries.toPowerSeries.symm
        (PowerSeries.C (constantCoeff (Hadic.FormalSeries.toPowerSeries s)))))) := by
  have hX : Hadic.FormalSeries.toPowerSeries.symm
      (X : (UniversalEnvelopingAlgebra ℂ g)⟦X⟧) = algebraMap ℂ⟦X⟧ _ X := by
    apply Hadic.FormalSeries.toPowerSeries.injective
    rw [RingEquiv.apply_symm_apply]
    exact (map_X (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g))).symm
  have hs : s = Hadic.FormalSeries.toPowerSeries.symm
      (X * (mk fun p => coeff (p + 1) (Hadic.FormalSeries.toPowerSeries s)) +
        PowerSeries.C (constantCoeff (Hadic.FormalSeries.toPowerSeries s))) := by
    rw [← eq_X_mul_shift_add_const, RingEquiv.symm_apply_apply]
  conv_lhs => rw [hs]
  rw [map_add, map_mul, hX, map_add, map_mul, AlgHom.commutes, map_add, map_mul, map_add, map_mul]
  have h0 : constantCoeff (Hadic.FormalSeries.toPowerSeries
      (algebraMap ℂ⟦X⟧ (Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)) X)) = 0 := by
    change constantCoeff (PowerSeries.map (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g)) X) = 0
    rw [map_X, constantCoeff_X]
  rw [h0, zero_mul, zero_add]

omit [FiniteDimensional ℂ g] [DecidableEq I] in
/-- Two lifts of the Chevalley generators agree modulo `h`. -/
theorem constantCoeff_eq_of_isLift (hψ : IsLift b ψ) (hψ' : IsLift b ψ') (u : UhB ℂ C t) :
    constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ' u)) =
      constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ u)) := by
  let φ : Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ⟦X⟧]
      Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g) :=
    ψ'.toAlgHom.comp ψ.symm.toAlgHom
  let F : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ g :=
    { ((constantCoeff (R := UniversalEnvelopingAlgebra ℂ g)).comp
          (Hadic.FormalSeries.toPowerSeries.toRingHom.comp φ.toRingHom)).comp
        ((Hadic.FormalSeries.toPowerSeries
            (S := UniversalEnvelopingAlgebra ℂ g)).symm.toRingHom.comp
          (PowerSeries.C (R := UniversalEnvelopingAlgebra ℂ g))) with
      commutes' := fun c => by
        have hc : Hadic.FormalSeries.toPowerSeries.symm
            (PowerSeries.C (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) c)) =
            algebraMap ℂ⟦X⟧ _ (PowerSeries.C c) := by
          apply Hadic.FormalSeries.toPowerSeries.injective
          rw [RingEquiv.apply_symm_apply]
          exact (map_C (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g)) c).symm
        change constantCoeff (Hadic.FormalSeries.toPowerSeries (φ
          ((Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra ℂ g)).symm
            (PowerSeries.C (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) c))))) = _
        rw [hc, AlgHom.commutes]
        change constantCoeff (PowerSeries.map
          (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g)) (PowerSeries.C c)) = _
        rw [map_C, constantCoeff_C] }
  have hF : ∀ v, F (constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ v))) =
      constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ' v)) := fun v => by
    have h := constantCoeff_algHom_eq φ (ψ v)
    have h2 : φ (ψ v) = ψ' v := congrArg ψ' (ψ.symm_apply_apply v)
    rw [h2] at h
    exact h.symm
  have hid : ∀ x : g, F (UniversalEnvelopingAlgebra.ι ℂ x) = UniversalEnvelopingAlgebra.ι ℂ x := by
    let S : LieSubalgebra ℂ g :=
      { LinearMap.ker (F.toLinearMap.comp (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap -
          (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap) with
        lie_mem' := fun {x y} hx hy => by
          simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
            Submodule.mem_toAddSubmonoid, LinearMap.mem_ker, LinearMap.sub_apply,
            LinearMap.comp_apply, AlgHom.toLinearMap_apply, sub_eq_zero] at hx hy ⊢
          change F (UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆) = UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆
          rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
          exact congr($hx * $hy - $hy * $hx) }
    intro x
    have hx : x ∈ S := by
      refine (LieSubalgebra.lieSpan_le.mpr ?_) (b.span_ef.symm ▸ LieSubalgebra.mem_top x)
      rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · refine sub_eq_zero.mpr ?_
        have h := hF (UhB.E ℂ C t j)
        rwa [hψ.1, hψ'.1] at h
      · refine sub_eq_zero.mpr ?_
        have h := hF (UhB.F ℂ C t j)
        rwa [hψ.2.1, hψ'.2.1] at h
    exact sub_eq_zero.mp hx
  have hFid : F = AlgHom.id ℂ _ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    exact hid x
  rw [← hF, hFid, AlgHom.id_apply]

omit [FiniteDimensional ℂ g] [Fintype I] [DecidableEq I] in
/-- The action of a pure tensor on `V ⊗ V`, modulo `h`. -/
theorem constantCoeff_pairMatrix_tmul (x y : UhB ℂ C t) :
    constantCoeff (Hadic.FormalSeries.toPowerSeries
        (pairMatrix ρ (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom (Hadic.tmul ℂ x y)))) =
      envelopingMatrix ρ (constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ x))) ⊗ₖ
        envelopingMatrix ρ (constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ y))) := by
  rw [Hadic.completedTensorMap_tmul, pairMatrix]
  refine (congrArg (fun z => constantCoeff (Hadic.FormalSeries.toPowerSeries z))
    (Hadic.FormalSeries.tensorLift_tmul _ _ _ _ _)).trans ?_
  rw [map_mul, map_mul, Hadic.FormalSeries.toPowerSeries_map, Hadic.FormalSeries.toPowerSeries_map]
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact kroneckerLinearEquiv_tmul _ _

omit [FiniteDimensional ℂ g] [DecidableEq I] in
/-- Modulo `h` the action of the completed tensor square does not depend on the lift. -/
theorem constantCoeff_pairMatrix_eq (hψ : IsLift b ψ) (hψ' : IsLift b ψ')
    (z : Hadic.completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t)) :
    constantCoeff (Hadic.FormalSeries.toPowerSeries
        (pairMatrix ρ (Hadic.completedTensorMap ℂ ψ'.toAlgHom ψ'.toAlgHom z))) =
      constantCoeff (Hadic.FormalSeries.toPowerSeries
        (pairMatrix ρ (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom z))) := by
  obtain ⟨s, y, rfl⟩ := Hadic.exists_eq_toCompletion_add_smul ℂ
    (UhB ℂ C t ⊗[ℂ⟦X⟧] UhB ℂ C t) z 1
  simp only [map_add, map_smul, pow_one, constantCoeff_toPowerSeries_X_smul, add_zero]
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    change constantCoeff (Hadic.FormalSeries.toPowerSeries (pairMatrix ρ
      (Hadic.completedTensorMap ℂ ψ'.toAlgHom ψ'.toAlgHom (Hadic.tmul ℂ p q)))) =
      constantCoeff (Hadic.FormalSeries.toPowerSeries (pairMatrix ρ
      (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom (Hadic.tmul ℂ p q))))
    rw [constantCoeff_pairMatrix_tmul, constantCoeff_pairMatrix_tmul,
      constantCoeff_eq_of_isLift hψ hψ', constantCoeff_eq_of_isLift hψ hψ']
  | add p q hp hq => simp only [map_add, hp, hq]

variable (ψ)

omit [FiniteDimensional ℂ g] in
/-- The braiding is a matrix of power series, invertible as such, and the exchange of the two
factors modulo `h`. -/
theorem exists_braidingMatrix_eq (hC : C.IsFiniteType) (w : List I) :
    ∃ M : Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
        (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ⟦X⟧,
      IsUnit M ∧ M.map (HahnSeries.ofPowerSeries ℤ ℂ) =
        braidingMatrix ρ ψ (UhB.rMatrixOp ℂ C t hC w) ∧
      M.map constantCoeff = (1 : Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
        (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ).submatrix Prod.swap id := by
  obtain ⟨Y, hY⟩ := UhB.exists_rMatrixOp_eq_one_add_X_smul ℂ C t hC w
  refine ⟨(seriesMatrix (pairMatrix ρ (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom
    (UhB.rMatrixOp ℂ C t hC w)))).submatrix Prod.swap id, ?_, ?_, ?_⟩
  on_goal 2 => rfl
  all_goals
    have h0 : (seriesMatrix (pairMatrix ρ (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom
        (UhB.rMatrixOp ℂ C t hC w)))).map constantCoeff = 1 := by
      rw [map_constantCoeff_seriesMatrix, hY]
      simp only [map_add, map_one, map_smul, constantCoeff_toPowerSeries_X_smul, add_zero]
  · rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
      RingHom.mapMatrix_apply, ← Matrix.submatrix_map, h0]
    refine Matrix.isUnit_det_of_right_inverse (B := (1 : Matrix _ _ ℂ).submatrix id Prod.swap) ?_
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, one_mul]
    exact Matrix.submatrix_one _ Prod.swap_injective
  · rw [← Matrix.submatrix_map, h0]

omit [FiniteDimensional ℂ g] in
/-- The trace of a braid word is a power series. -/
theorem exists_ofPowerSeries_trace_eq (hC : C.IsFiniteType) (w₀ : List I) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (u : UhB ℂ C t) :
    ∃ x : ℂ⟦X⟧, HahnSeries.ofPowerSeries ℤ ℂ x =
      (IsLinkValue.powOp (actionMatrix ρ ψ u) *
        IsLinkValue.wordOp (braidingMatrix ρ ψ (UhB.rMatrixOp ℂ C t hC w₀)) w :
        Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
          (LaurentSeries ℂ)).trace := by
  obtain ⟨M, ⟨v, rfl⟩, hMe, -⟩ := exists_braidingMatrix_eq ρ ψ hC w₀
  rw [← hMe, actionMatrix, laurentMatrix_eq, RingHom.mapMatrix_apply]
  exact ⟨_, map_trace_wordProd _ _ v w⟩

end Lift

section FirstOrder

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {I : Type} [Fintype I] [DecidableEq I]
  {𝔥 : LieSubalgebra ℂ g} {C : CartanDatum I} {t : ℂ⟦X⟧}
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {b : LieAlgebra.Basis I 𝔥}
  {ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)}

omit [Fintype I] [DecidableEq I] in
/-- Modulo `h²` the element `K_γ` is `1 + h t H_γ`. -/
theorem exists_rootK_eq_one_add (γ : I →₀ ℤ) : ∃ z : UhB ℂ C t,
    (UhB.rootK ℂ C t γ : UhB ℂ C t) = 1 + (X : ℂ⟦X⟧) •
      ((PowerSeries.C (constantCoeff t) : ℂ⟦X⟧) • UhB.rootH ℂ C t γ + (X : ℂ⟦X⟧) • z) := by
  rw [UhB.rootK_eq_cartanEval, UhB.cartanEval_apply, Hadic.hsum_eq_sum_add_smul _ _ 2]
  refine ⟨Hadic.hsum (X : ℂ⟦X⟧) fun j => UhB.polyHom ℂ (UhB.rootH ℂ C t γ)
    (coeff (2 + j) ((exp (Polynomial ℂ)).subst (UhB.cartanArg ℂ t))), ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one, pow_two,
    mul_smul, smul_add, add_assoc]
  congr 1
  · rw [coeff_zero_eq_constantCoeff_apply,
      constantCoeff_exp_subst (UhB.constantCoeff_cartanArg ℂ t)]
    simp
  congr 2
  rw [UhB.coeff_one_exp_subst (UhB.constantCoeff_cartanArg ℂ t), UhB.cartanArg, mul_assoc,
    coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_C,
    ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, map_mul,
    UhB.polyHom_X, UhB.polyHom_C]
  rw [← Algebra.commutes, Algebra.smul_def]

omit [DecidableEq I] in
/-- The first-order term of the action of `K_γ` has trace zero. -/
theorem trace_coeff_one_map_rootK (hψ : IsLift b ψ) (γ : I →₀ ℤ) :
    (coeff 1 (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.map (envelopingMatrix ρ)
      (ψ (UhB.rootK ℂ C t γ : UhB ℂ C t))))).trace = 0 := by
  obtain ⟨z, hz⟩ := exists_rootK_eq_one_add (C := C) (t := t) γ
  have hh : ∀ j, (envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ (b.h j))).trace = 0 := by
    intro j
    rw [← (b.sl2 j).lie_e_f, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub,
      map_mul, map_mul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  rw [hz]
  simp only [map_add, map_one, map_smul]
  rw [coeff_one, if_neg one_ne_zero, zero_add, coeff_one_toPowerSeries_X_smul, map_add, map_add,
    constantCoeff_toPowerSeries_X_smul, add_zero, constantCoeff_toPowerSeries_C_smul,
    UhB.rootH_eq_sum_zsmul_H, Finsupp.sum, map_sum, map_sum, map_sum, map_sum,
    Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_zero, smul_zero]
  intro j _
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, Matrix.trace_smul]
  rw [Hadic.FormalSeries.toPowerSeries_map]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hψ.2.2 j]
  exact (congrArg _ (hh j)).trans (smul_zero _)

end FirstOrder

section Killing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The actions of `U(g)` on the first and on the second factor of `V ⊗ V`, in matrices. -/
def legMatrix (i : Fin 2) : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ]
    Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
      (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ :=
  if i = 0 then
    (Matrix.kroneckerAlgEquiv (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V))
      ℂ).toAlgHom.comp (Algebra.TensorProduct.includeLeft.comp (envelopingMatrix ρ))
  else
    (Matrix.kroneckerAlgEquiv (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V))
      ℂ).toAlgHom.comp (Algebra.TensorProduct.includeRight.comp (envelopingMatrix ρ))

/-- The two factors act by `x ⊗ 1` and `1 ⊗ y`. -/
theorem legMatrix_apply (x y : UniversalEnvelopingAlgebra ℂ g) :
    legMatrix ρ 0 x = envelopingMatrix ρ x ⊗ₖ (1 : Matrix (Fin (Module.finrank ℂ V))
        (Fin (Module.finrank ℂ V)) ℂ) ∧
      legMatrix ρ 1 y = (1 : Matrix (Fin (Module.finrank ℂ V))
        (Fin (Module.finrank ℂ V)) ℂ) ⊗ₖ envelopingMatrix ρ y := by
  constructor
  · rw [legMatrix, if_pos rfl, AlgHom.comp_apply, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply]
    exact kroneckerLinearEquiv_tmul _ _
  · rw [legMatrix, if_neg one_ne_zero, AlgHom.comp_apply, AlgHom.comp_apply,
      Algebra.TensorProduct.includeRight_apply]
    exact kroneckerLinearEquiv_tmul _ _

/-- The actions on different factors commute. -/
theorem legMatrix_commute :
    Pairwise fun i j => ∀ x y, Commute (legMatrix ρ i x) (legMatrix ρ j y) := by
  intro i j hij x y
  have key : ∀ a c, Commute (legMatrix ρ 0 a) (legMatrix ρ 1 c) := fun a c => by
    rw [(legMatrix_apply ρ a c).1, (legMatrix_apply ρ a c).2, commute_iff_eq,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  exacts [absurd rfl hij, key x y, (key y x).symm, absurd rfl hij]

/-- The action of `U(g) ⊗ U(g)` on `V ⊗ V` in matrices. -/
def squareMatrix :
    (⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ]
      Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
        (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ :=
  PiTensorProduct.liftCommute (legMatrix ρ) (legMatrix_commute ρ)

/-- `squareMatrix` on the tensor `x ⊗ y` in the two factors. -/
theorem squareMatrix_legPair (x y : g) :
    squareMatrix ρ (UniversalEnvelopingAlgebra.legPair ℂ g 2 0 1 (x ⊗ₜ[ℂ] y)) =
      envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ x) ⊗ₖ
        envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ y) := by
  rw [UniversalEnvelopingAlgebra.legPair_tmul, map_mul, UniversalEnvelopingAlgebra.legι_apply,
    UniversalEnvelopingAlgebra.legι_apply, squareMatrix, PiTensorProduct.liftCommute_single,
    PiTensorProduct.liftCommute_single]
  rw [(legMatrix_apply ρ _ (UniversalEnvelopingAlgebra.ι ℂ y)).1,
    (legMatrix_apply ρ (UniversalEnvelopingAlgebra.ι ℂ x) _).2, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one]

/-- The action on `V⟦h⟧ ⊗ V⟦h⟧` is that of the series over `U(g) ⊗ U(g)`. -/
theorem pairMatrix_eq_map_tensorSquare
    (z : Hadic.completedTensor ℂ (Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))) :
    pairMatrix ρ z = Hadic.FormalSeries.map (squareMatrix ρ)
      (Hadic.FormalSeries.tensorSquare ℂ (UniversalEnvelopingAlgebra ℂ g) z) := by
  have e : ∀ i, (squareMatrix ρ).comp (PiTensorProduct.singleAlgHom (R := ℂ)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra ℂ g) i) = legMatrix ρ i := fun i =>
    AlgHom.ext fun v => PiTensorProduct.liftCommute_single (legMatrix ρ) (legMatrix_commute ρ) i v
  have e0 := e 0
  have e1 := e 1
  rw [legMatrix, if_pos rfl] at e0
  rw [legMatrix, if_neg one_ne_zero] at e1
  have h : pairMatrix ρ = (Hadic.FormalSeries.map (squareMatrix ρ)).comp
      (Hadic.FormalSeries.tensorSquare ℂ (UniversalEnvelopingAlgebra ℂ g)) := by
    refine Hadic.completedTensor_algHom_ext ℂ (fun a => ?_) fun a => ?_ <;>
    · first | rw [Hadic.inl_apply] | rw [Hadic.inr_apply]
      rw [pairMatrix, AlgHom.comp_apply, Hadic.FormalSeries.tensorSquare]
      refine (Hadic.FormalSeries.tensorLift_tmul _ _ _ _ _).trans ?_
      rw [Hadic.FormalSeries.tensorLift_tmul, map_mul (Hadic.FormalSeries.map (squareMatrix ρ)),
        Hadic.FormalSeries.map_map, Hadic.FormalSeries.map_map, e0, e1]
  exact AlgHom.congr_fun h z

variable {I : Type} [Fintype I] [DecidableEq I] {𝔥 : LieSubalgebra ℂ g} {C : CartanDatum I}
  {t : ℂ⟦X⟧} (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))

omit [Fintype I] [DecidableEq I] in
/-- The flip exchanges the factors of `V⟦h⟧ ⊗ V⟦h⟧`. -/
theorem pairMatrix_completedTensorComm
    (z : Hadic.completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t)) :
    pairMatrix ρ (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom
        (Hadic.completedTensorComm ℂ _ _ z)) =
      Hadic.FormalSeries.map (Matrix.reindexAlgEquiv ℂ ℂ
          (Equiv.prodComm (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)))).toAlgHom
        (pairMatrix ρ (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom z)) := by
  have e0 : (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm (Fin (Module.finrank ℂ V))
      (Fin (Module.finrank ℂ V)))).toAlgHom.comp (legMatrix ρ 0) = legMatrix ρ 1 := by
    refine AlgHom.ext fun v => Matrix.ext fun p q => ?_
    rw [AlgHom.comp_apply, (legMatrix_apply ρ v v).1, (legMatrix_apply ρ v v).2]
    simp [Matrix.kroneckerMap_apply, mul_comm, Prod.swap]
  have e1 : (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm (Fin (Module.finrank ℂ V))
      (Fin (Module.finrank ℂ V)))).toAlgHom.comp (legMatrix ρ 1) = legMatrix ρ 0 := by
    refine AlgHom.ext fun v => Matrix.ext fun p q => ?_
    rw [AlgHom.comp_apply, (legMatrix_apply ρ v v).1, (legMatrix_apply ρ v v).2]
    simp [Matrix.kroneckerMap_apply, mul_comm, Prod.swap]
  rw [legMatrix, if_pos rfl] at e0
  conv_rhs at e0 => rw [legMatrix, if_neg one_ne_zero]
  rw [legMatrix, if_neg one_ne_zero] at e1
  conv_rhs at e1 => rw [legMatrix, if_pos rfl]
  have h : (pairMatrix ρ).comp ((Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom).comp
        (Hadic.completedTensorComm ℂ _ _)) =
      (Hadic.FormalSeries.map (Matrix.reindexAlgEquiv ℂ ℂ
          (Equiv.prodComm (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)))).toAlgHom).comp
        ((pairMatrix ρ).comp (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom)) := by
    refine Hadic.completedTensor_algHom_ext ℂ (fun a => ?_) fun a => ?_ <;>
    · first | rw [Hadic.inl_apply] | rw [Hadic.inr_apply]
      simp only [AlgHom.comp_apply, Hadic.completedTensorComm_tmul,
        Hadic.completedTensorMap_tmul]
      rw [pairMatrix]
      refine (Hadic.FormalSeries.tensorLift_tmul _ _ _ _ _).trans (Eq.trans ?_
        (congrArg _ (Hadic.FormalSeries.tensorLift_tmul _ _ _ _ _)).symm)
      rw [map_mul, Hadic.FormalSeries.map_map, Hadic.FormalSeries.map_map, e0, e1]
      simp only [map_one, mul_one, one_mul]
  exact AlgHom.congr_fun h z

end Killing

section Normalisation

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {I : Type} [Fintype I] [DecidableEq I]
  {C : CartanDatum I}

omit [Fintype I] [DecidableEq I] in
/-- An element `1 + h Y` acts by the identity modulo `h`, with coefficient of `h` the action of
`Y` modulo `h`. -/
theorem coeff_pairMatrix_one_add {t : ℂ⟦X⟧}
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    (Y : Hadic.completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t)) :
    constantCoeff (Hadic.FormalSeries.toPowerSeries (pairMatrix ρ
        (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom (1 + (X : ℂ⟦X⟧) • Y)))) = 1 ∧
      coeff 1 (Hadic.FormalSeries.toPowerSeries (pairMatrix ρ
        (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom (1 + (X : ℂ⟦X⟧) • Y)))) =
        constantCoeff (Hadic.FormalSeries.toPowerSeries (pairMatrix ρ
          (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom Y))) := by
  simp only [map_add, map_one, map_smul]
  constructor
  · rw [constantCoeff_toPowerSeries_X_smul, add_zero]
  · rw [coeff_one, if_neg one_ne_zero, zero_add, coeff_one_toPowerSeries_X_smul]

omit [Fintype I] [DecidableEq I] in
/-- If `R₂₁ R` is `1 + h τ` modulo `h²` for `R = 1 + h Y`, then `Y` and its flip act, modulo `h`,
by matrices with sum the action of `τ`. -/
theorem submatrix_swap_add_eq_squareMatrix {t : ℂ⟦X⟧}
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    (Y : Hadic.completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t))
    (τ : ⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g)
    (Z : PowerSeries (⨂[ℂ] (_ : Fin 2), UniversalEnvelopingAlgebra ℂ g))
    (hZ : Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare ℂ (UniversalEnvelopingAlgebra ℂ g)
          (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom
            (Hadic.completedTensorComm ℂ _ _ (1 + (X : ℂ⟦X⟧) • Y) * (1 + (X : ℂ⟦X⟧) • Y)))) =
      1 + X * (PowerSeries.C τ + X * Z)) :
    (constantCoeff (Hadic.FormalSeries.toPowerSeries (pairMatrix ρ
          (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom Y)))).submatrix Prod.swap Prod.swap +
        constantCoeff (Hadic.FormalSeries.toPowerSeries (pairMatrix ρ
          (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom Y))) =
      squareMatrix ρ τ := by
  have h := congrArg (fun s => coeff 1 (PowerSeries.map (squareMatrix ρ).toRingHom s)) hZ
  rw [← Hadic.FormalSeries.toPowerSeries_map, ← pairMatrix_eq_map_tensorSquare, map_mul,
    map_mul, pairMatrix_completedTensorComm, map_mul, coeff_one_mul_of_ring,
    Hadic.FormalSeries.toPowerSeries_map] at h
  simp only [coeff_map, ← coeff_zero_eq_constantCoeff_apply] at h
  simp only [coeff_zero_eq_constantCoeff_apply, (coeff_pairMatrix_one_add ρ ψ Y).1,
    (coeff_pairMatrix_one_add ρ ψ Y).2, map_one, one_mul, mul_one] at h
  rw [map_add, coeff_one, if_neg one_ne_zero, zero_add, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply, map_add, constantCoeff_C, map_mul, constantCoeff_X,
    zero_mul, add_zero] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [← h, add_comm]
  rfl

omit [FiniteDimensional ℂ V] [Fintype I] [DecidableEq I] in
/-- The trace of `A ⊗ B` followed by the exchange of the factors is the trace of `A B`. -/
theorem trace_submatrix_swap_kronecker {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix κ κ ℂ) : ((A ⊗ₖ B).submatrix Prod.swap id).trace = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, id_eq, Prod.swap_prod_mk, Matrix.kroneckerMap_apply]
  exact Finset.sum_comm

variable [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g]
  {𝔥 : LieSubalgebra ℂ g} {b : LieAlgebra.Basis I 𝔥}
  (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (hC' : C.IsIndecomposable)
  {w₀ : List I} (hw₀ : C.IsLongestWord w₀) (i : I)
  {ψ : UhB ℂ C (UhB.killingParameter b C i) ≃ₐ[ℂ⟦X⟧]
    Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)}

/-- The coefficient of `h` of the action of the R-matrix and its flip have sum the action of the
Casimir tensor of the Killing form. -/
theorem submatrix_swap_coeff_one_add_eq (hψ : IsLift b ψ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis κ ℂ g) (e' : κ → g)
    (he : ∀ a a', killingForm ℂ g (e' a) (e a') = if a = a' then 1 else 0) :
    (coeff 1 (Hadic.FormalSeries.toPowerSeries (pairMatrix ρ
        (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom
          (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1)))).submatrix Prod.swap Prod.swap +
      coeff 1 (Hadic.FormalSeries.toPowerSeries (pairMatrix ρ
        (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom
          (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1))) =
      ∑ a, envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ (e' a)) ⊗ₖ
        envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ (e a)) := by
  obtain ⟨-, -, ψ₀, Z, hZ, hE, hF, hH⟩ := (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2
  obtain ⟨Y, hY⟩ : ∃ Y, (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1 =
      1 + (X : ℂ⟦X⟧) • Y := UhB.exists_rMatrixOp_eq_one_add_X_smul ℂ C _ hC w₀
  rw [hY] at hZ ⊢
  rw [(coeff_pairMatrix_one_add ρ ψ Y).2, constantCoeff_pairMatrix_eq ρ ⟨hE, hF, hH⟩ hψ]
  have hκ : Function.Bijective (killingForm ℂ g) :=
    LieAlgebra.bijective_of_nondegenerate (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g)
  have h3 := submatrix_swap_add_eq_squareMatrix ρ ψ₀ Y _ Z hZ
  rw [LieAlgebra.casimirTensor_eq_sum_tmul _ hκ e e' he, map_sum, map_sum] at h3
  simpa only [squareMatrix_legPair] using h3

/-- **The normalisation seen by a crossing.**  Twice the trace of the coefficient of `h` of the
braiding is the sum of the traces `tr (ρ e'ₐ ρ eₐ)` over dual families of the Killing form. -/
theorem two_mul_trace_coeff_one_eq (hψ : IsLift b ψ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis κ ℂ g) (e' : κ → g)
    (he : ∀ a a', killingForm ℂ g (e' a) (e a') = if a = a' then 1 else 0) :
    2 * ((coeff 1 (Hadic.FormalSeries.toPowerSeries (pairMatrix ρ
        (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom
          (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1)))).submatrix Prod.swap id).trace =
      ∑ a, (envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ (e' a)) *
        envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ (e a))).trace := by
  have h3 := congrArg (fun M => (Matrix.submatrix M Prod.swap id).trace)
    (submatrix_swap_coeff_one_add_eq ρ hb hC hC' hw₀ i hψ e e' he)
  rw [Finset.sum_congr rfl fun a _ => (trace_submatrix_swap_kronecker _ _).symm, two_mul]
  refine (Eq.trans ?_ h3).trans ?_
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Finset.sum_add_distrib]
    congr 1
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => by simp
  · simp [Matrix.trace, Matrix.sum_apply]
    exact Finset.sum_comm

end Normalisation

section Value

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The signed count of the crossings of components with themselves is the sum of the framings. -/
theorem weightedExponent_eq_sum_framing {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (hw : Braid.IsFramedClosure w L e) :
    Braid.weightedExponent (fun x y => if x = y then 1 else 0) w
        (ReshetikhinTuraev.Component.mk w) = ∑ c, L.framing c := by
  have h : ∀ (l : List (Fin (n - 1) × Bool)) (lab : Fin n → ReshetikhinTuraev.Component w),
      Braid.weightedExponent (fun x y => if x = y then 1 else 0) l lab =
        ∑ μ, Braid.weightedExponent (fun x y => if x = μ ∧ y = μ then 1 else 0) l lab := by
    intro l
    induction l with
    | nil => intro lab; simp [Braid.weightedExponent_nil]
    | cons a l ih =>
      intro lab
      simp only [Braid.weightedExponent_cons, Finset.sum_add_distrib, ← ih]
      congr 1
      by_cases ha : a.2 <;> simp [ha, ite_and, Finset.sum_neg_distrib, eq_comm]
  have hd : ∀ μ, Braid.weightedExponent (fun x y => if x = μ ∧ y = μ then 1 else 0) w
      (ReshetikhinTuraev.Component.mk w) = ReshetikhinTuraev.linkingMatrix w μ μ := by
    intro μ
    have h2 := ReshetikhinTuraev.weightedExponent_eq_sum_linkingMatrix μ w id
    rw [Function.id_comp] at h2
    rw [h2, Finset.sum_eq_single μ (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [hc])
      (by simp), Finset.sum_eq_single μ (fun d _ hd => by simp [hd]) (by simp)]
    simp
  obtain ⟨f, L₀, h1, h2, h3, h4⟩ := hw
  rw [h, Finset.sum_congr rfl fun μ _ => hd μ]
  exact (Fintype.sum_bijective e (Braid.IsFramedClosure.bijective
    ⟨f, L₀, h1, h2, h3, h4⟩) _ _ h4).symm

/-- **Every value to first order.**  A value of the invariant of a framed link of `m` components is
`(dim V) ^ m` modulo `h`, and `dim V` times its coefficient of `h` is half of
`∑ₐ tr (ρ e'ₐ ρ eₐ)`, for dual families of the Killing form, times the sum of the framings times
`(dim V) ^ m`. -/
theorem constantCoeff_coeff_one {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {x : ℂ⟦X⟧}
    (hx : IsKillingWordValue ρ L x) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis κ ℂ g) (e' : κ → g)
    (he : ∀ a a', killingForm ℂ g (e' a) (e a') = if a = a' then 1 else 0) :
    constantCoeff x = (Module.finrank ℂ V : ℂ) ^ m ∧
      2 * (Module.finrank ℂ V : ℂ) * coeff 1 x =
        ((∑ c, L.framing c : ℤ) : ℂ) * (∑ a, LinearMap.trace ℂ V (ρ (e' a) * ρ (e a))) *
          (Module.finrank ℂ V : ℂ) ^ m := by
  obtain ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, ψ, hψ, n, w, ew, hw, hxw⟩ := hx
  have htr : ∀ y z : g, (envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ y) *
      envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ z)).trace =
        LinearMap.trace ℂ V (ρ y * ρ z) := by
    intro y z
    rw [← map_mul, envelopingMatrix, AlgHom.comp_apply, map_mul,
      UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact (LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ V) _).symm
  have hz : ∀ y : g, (envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ y)).trace = 0 := by
    intro y
    let S : LieSubalgebra ℂ g :=
      { LinearMap.ker ((Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ (envelopingMatrix ρ).toLinearMap ∘ₗ
          (UniversalEnvelopingAlgebra.ι ℂ (L := g)).toLinearMap) with
        lie_mem' := fun {p q} _ _ => by
          change (envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ ⁅p, q⁆)).trace = 0
          rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul,
            Matrix.trace_sub, Matrix.trace_mul_comm, sub_self] }
    suffices hy : y ∈ S from hy
    refine (LieSubalgebra.lieSpan_le (K := S)).mpr ?_ (b.span_ef.symm ▸ LieSubalgebra.mem_top y :
      y ∈ LieSubalgebra.lieSpan ℂ g _)
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · have h := congrArg (fun u => (envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ u)).trace)
        (b.sl2 j).lie_h_e_nsmul
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul,
        Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, map_nsmul, map_nsmul,
        Matrix.trace_smul] at h
      simpa [S] using h.symm
    · have h := congrArg (fun u => (envelopingMatrix ρ (UniversalEnvelopingAlgebra.ι ℂ u)).trace)
        (b.sl2 j).lie_h_f_nsmul
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul,
        Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, map_neg, map_neg, map_nsmul, map_nsmul,
        Matrix.trace_neg, Matrix.trace_smul] at h
      simpa [S] using h.symm
  set R := (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1 with hR
  set P := pairMatrix ρ (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom R) with hP
  set G := seriesMatrix (Hadic.FormalSeries.map (envelopingMatrix ρ)
    (ψ (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) :
      UhB ℂ C (UhB.killingParameter b C i)))) with hGdef
  obtain ⟨M, ⟨v, rfl⟩, hMe, hMc⟩ := exists_braidingMatrix_eq ρ ψ hC w₀
  have hflip : (1 : Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
      (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ).submatrix Prod.swap id =
        flipMatrix (Fin (Module.finrank ℂ V)) ℂ := by
    ext p q
    rw [flipMatrix_apply]
    simp [Matrix.one_apply, Prod.ext_iff, and_comm]
  have hv : v.val = (seriesMatrix P).submatrix Prod.swap id :=
    Matrix.map_injective HahnSeries.ofPowerSeries_injective hMe
  have hflipmul : ∀ A : Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
      (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ,
      A.submatrix Prod.swap id = flipMatrix (Fin (Module.finrank ℂ V)) ℂ * A := fun A => by
    rw [← hflip]
    ext p q
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hv0 : v.val.map constantCoeff = flipMatrix _ ℂ := hMc.trans hflip
  have hv1 : v.val.map (coeff 1) =
      flipMatrix _ ℂ * coeff 1 (Hadic.FormalSeries.toPowerSeries P) := by
    rw [hv, ← Matrix.submatrix_map, map_coeff_one_seriesMatrix, hflipmul]
  have hmul := congrArg (fun A => A.map constantCoeff) v.mul_inv
  rw [Matrix.map_mul, hv0, Matrix.map_one _ (map_zero _) (map_one _)] at hmul
  have hv0' : (v⁻¹).val.map constantCoeff =
      flipMatrix _ ℂ := by
    have h := congrArg (fun A => flipMatrix _ ℂ * A) hmul
    simpa only [← Matrix.mul_assoc, flipMatrix_mul_self, one_mul, mul_one] using h
  have hv1' : (v⁻¹).val.map (coeff 1) =
      -(coeff 1 (Hadic.FormalSeries.toPowerSeries P) * flipMatrix _ ℂ) := by
    have h := congrArg (fun A => flipMatrix _ ℂ * A.map (coeff 1)) v.mul_inv
    rw [map_coeff_one_mul, hv0, hv0', hv1, Matrix.mul_add, ← Matrix.mul_assoc,
      flipMatrix_mul_self, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, flipMatrix_mul_self,
      one_mul] at h
    refine eq_neg_of_add_eq_zero_left (h.trans ?_)
    ext p q
    simp [Matrix.mul_apply, Matrix.one_apply, apply_ite (coeff 1)]
  have hA := two_mul_trace_coeff_one_eq ρ hb hC hC' hw₀ i hψ e e' he
  have hA0 : (coeff 1 (Hadic.FormalSeries.toPowerSeries P)).trace = 0 := by
    have h := congrArg Matrix.trace (submatrix_swap_coeff_one_add_eq ρ hb hC hC' hw₀ i hψ e e' he)
    rw [Matrix.trace_add, Matrix.trace_sum, Finset.sum_eq_zero fun a _ => by
      rw [Matrix.trace_kronecker, hz, zero_mul]] at h
    have h2 : ∀ A : Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
        (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ,
        (A.submatrix Prod.swap Prod.swap).trace = A.trace := fun A =>
      Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => by simp
    rw [h2, ← two_mul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  have hG1 : (G.map (coeff 1)).trace = 0 := by
    rw [hGdef, map_coeff_one_seriesMatrix]
    exact trace_coeff_one_map_rootK ρ hψ _
  have hG0 : G.map constantCoeff = 1 := by
    obtain ⟨z, hzK⟩ := exists_rootK_eq_one_add (C := C) (t := UhB.killingParameter b C i)
      (-C.twoRho)
    rw [hGdef, map_constantCoeff_seriesMatrix, hzK]
    simp only [map_add, map_one, map_smul, constantCoeff_toPowerSeries_X_smul, add_zero]
  obtain ⟨h0, h1⟩ := coeff_trace_wordProd hG0 hG1 hv0 hv0' hv1 hv1' hA0 w
  have hxe : x = ((Matrix.of fun f g : Fin n → Fin (Module.finrank ℂ V) =>
      ∏ j, G (f j) (g j)) * wordProd v.val
        (v⁻¹).val w).trace := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [hxw, map_trace_wordProd, hMe]
    rfl
  have hm : Fintype.card (ReshetikhinTuraev.Component w) = m := by
    rw [← Fintype.card_of_bijective hw.bijective, Fintype.card_fin]
  have hd : ((Fintype.card (Fin (Module.finrank ℂ V)) : ℕ) : ℂ) = Module.finrank ℂ V := by
    rw [Fintype.card_fin]
  rw [← hxe, hd, hm] at h0 h1
  refine ⟨h0, ?_⟩
  rw [mul_assoc, h1, weightedExponent_eq_sum_framing hw, ← Finset.sum_congr rfl fun a _ => htr _ _,
    ← hA]
  simp only [hP, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, id_eq]
  rw [show ∀ A : Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
    (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ, ∑ p, A p p.swap = ∑ p, A p.swap p from
      fun A => Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => by simp]
  ring

end Value

end IsKillingWordValue

end QuantumInvariant

end
