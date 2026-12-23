/-
The traces of braids on the module that a representation of a simple Lie algebra gives.
-/
import Canon.Lemmas.QuantumInvariant.KillingLinkValue
import Canon.Lemmas.QuantumInvariant.RibbonModuleTrace

/-!
# Traces of braids on the module of a representation

Let `ρ` be a representation of finite dimension of a Lie algebra `g` on `V` and `ψ` an isomorphism
of the h-adic quantum group of `g` onto `U(g)⟦h⟧`. They make `V⟦h⟧` an object of the ribbon
category of the modules of finite rank over the quantum group, and the trace of a braid on the
powers of this object is the trace of the matrices
`QuantumInvariant.IsKillingWordValue.actionMatrix` and
`QuantumInvariant.IsKillingWordValue.braidingMatrix` along the word.

## Main results

* `QuantumInvariant.IsKillingWordValue.ofPowerSeries_scalar_ribbonTrace_rep`: the trace of a braid.
* `QuantumInvariant.IsKillingWordValue.rootK_neg_twoRho_laws`: for the Drinfeld–Jimbo quantum group
  the element `u v⁻¹` is `K_{-2ρ}`, which is group-like.
-/

open CategoryTheory MonoidalCategory PowerSeries
open scoped TensorProduct Kronecker

namespace QuantumInvariant.IsKillingWordValue

open QuantumGroup Hadic RibbonModule FormalHom TopologicallyFreeModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {r : ℕ} {C : CartanDatum (Fin r)} {t : ℂ⟦X⟧}
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra ℂ g))

omit [FiniteDimensional ℂ V] in
/-- The matrix of a series of endomorphisms, with the coefficients of the series as matrices. -/
theorem map_toMatrix_ofSeries {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ V)
    (a : FormalSeries (Module.End ℂ V)) :
    (toMatrix b b (ofSeries (FormalSeries.toPowerSeries a))).map (HahnSeries.ofPowerSeries ℤ ℂ) =
      laurentMatrix (FormalSeries.map (LinearMap.toMatrixAlgEquiv b).toAlgHom a) := by
  refine Matrix.ext fun i j => congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.ext fun n => ?_)
  rw [coeff_toMatrix, coeff_mk, FormalSeries.toPowerSeries_map, coeff_map, ofSeries_apply]
  exact (LinearMap.toMatrixAlgEquiv_apply b _ i j).symm

/-- The action of an element of the quantum group on the module `V⟦h⟧`. -/
theorem map_toMatrix_ρ (u : UhB ℂ C t) :
    (toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) (ofSeries (FormalSeries.toPowerSeries
      (FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ ρ) (ψ u))))).map
        (HahnSeries.ofPowerSeries ℤ ℂ) = actionMatrix ρ ψ u := by
  rw [map_toMatrix_ofSeries, FormalSeries.map_map]
  rfl

/-- The action of two factors of the quantum group on `V⟦h⟧ ⊗ V⟦h⟧`, in matrices. -/
theorem map_tensorLift (z : completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t)) :
    FormalSeries.map (LinearMap.toMatrixAlgEquiv
      ((Module.finBasis ℂ V).tensorProduct (Module.finBasis ℂ V))).toAlgHom
        (FormalSeries.tensorLift (Module.End.rTensorAlgHom ℂ V V) (Module.End.lTensorAlgHom ℂ V V)
          commute_rTensor_lTensor (completedTensorMap ℂ
            ((FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ ρ)).comp ψ.toAlgHom)
            ((FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ ρ)).comp ψ.toAlgHom) z)) =
      pairMatrix ρ (completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom z) := by
  set b := Module.finBasis ℂ V
  have e0 : ((LinearMap.toMatrixAlgEquiv (b.tensorProduct b)).toAlgHom.comp
      (Module.End.rTensorAlgHom ℂ V V)).comp (UniversalEnvelopingAlgebra.lift ℂ ρ) =
        (Matrix.kroneckerAlgEquiv (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V))
          ℂ).toAlgHom.comp (Algebra.TensorProduct.includeLeft.comp (envelopingMatrix ρ)) := by
    refine AlgHom.ext fun x => ?_
    refine (TensorProduct.toMatrix_map b b b b (UniversalEnvelopingAlgebra.lift ℂ ρ x)
      LinearMap.id).trans ?_
    rw [LinearMap.toMatrix_id]
    exact (kroneckerLinearEquiv_tmul _ _).symm
  have e1 : ((LinearMap.toMatrixAlgEquiv (b.tensorProduct b)).toAlgHom.comp
      (Module.End.lTensorAlgHom ℂ V V)).comp (UniversalEnvelopingAlgebra.lift ℂ ρ) =
        (Matrix.kroneckerAlgEquiv (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V))
          ℂ).toAlgHom.comp (Algebra.TensorProduct.includeRight.comp (envelopingMatrix ρ)) := by
    refine AlgHom.ext fun x => ?_
    refine (TensorProduct.toMatrix_map b b b b LinearMap.id
      (UniversalEnvelopingAlgebra.lift ℂ ρ x)).trans ?_
    rw [LinearMap.toMatrix_id]
    exact (kroneckerLinearEquiv_tmul _ _).symm
  have h : ((FormalSeries.map (LinearMap.toMatrixAlgEquiv (b.tensorProduct b)).toAlgHom).comp
      (FormalSeries.tensorLift (Module.End.rTensorAlgHom ℂ V V) (Module.End.lTensorAlgHom ℂ V V)
          commute_rTensor_lTensor)).comp (completedTensorMap ℂ
            ((FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ ρ)).comp ψ.toAlgHom)
            ((FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ ρ)).comp ψ.toAlgHom)) =
      (pairMatrix ρ).comp (completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom) := by
    refine Hadic.completedTensor_algHom_ext ℂ (fun a => ?_) fun a => ?_ <;>
    · first | rw [Hadic.inl_apply] | rw [Hadic.inr_apply]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, completedTensorMap_tmul,
        completedTensorMap_tmul, FormalSeries.tensorLift_tmul, pairMatrix, map_mul]
      refine Eq.trans ?_ (Hadic.FormalSeries.tensorLift_tmul _ _ _ _ _).symm
      rw [AlgHom.comp_apply, AlgHom.comp_apply, FormalSeries.map_map, FormalSeries.map_map,
        FormalSeries.map_map, FormalSeries.map_map, e0, e1]
  exact AlgHom.congr_fun h z

variable {Δ : UhB ℂ C t →ₐ[ℂ⟦X⟧] completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t)}
  {ε : UhB ℂ C t →ₐ[ℂ⟦X⟧] ℂ⟦X⟧} {S : UhB ℂ C t →ₗ[ℂ⟦X⟧] UhB ℂ C t}
  {R : completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t)} {v : UhB ℂ C t}
  (hS : IsAntipode ℂ Δ ε S) (hv : IsRibbonElement ℂ Δ ε S R v)

/-- The module `V⟦h⟧` of a representation `ρ` of `g` on `V`, on which an element `a` of the quantum
group acts by the formal series `ψ a`, in the ribbon category of the modules of finite rank. -/
noncomputable def wordModule : RibbonModule hS hv where
  obj :=
    { V := V
      ρ := (FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ ρ)).comp ψ.toAlgHom }
  property := ‹FiniteDimensional ℂ V›

/-- The action of an element of the quantum group on the module, in matrices. -/
theorem map_actMatrix (u : UhB ℂ C t) :
    (actMatrix (M := wordModule ρ ψ hS hv) (Module.finBasis ℂ V) u).map
      (HahnSeries.ofPowerSeries ℤ ℂ) = actionMatrix ρ ψ u :=
  map_toMatrix_ρ ρ ψ u

/-- The braiding of `V⟦h⟧` with itself in matrices. -/
theorem map_braidMatrix :
    (braidMatrix (M := wordModule ρ ψ hS hv) (Module.finBasis ℂ V)).map
      (HahnSeries.ofPowerSeries ℤ ℂ) = braidingMatrix ρ ψ R := by
  have h : laurentMatrix (pairMatrix ρ (completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom R)) =
      (toMatrix ((Module.finBasis ℂ V).tensorProduct (Module.finBasis ℂ V))
        ((Module.finBasis ℂ V).tensorProduct (Module.finBasis ℂ V)) (ofSeries
          (FormalSeries.toPowerSeries (tensorAction (wordModule ρ ψ hS hv).obj
            (wordModule ρ ψ hS hv).obj (braidElement Δ R))))).map
              (HahnSeries.ofPowerSeries ℤ ℂ) := by
    rw [braidElement_of_forall Δ hv.mul_comul, ← map_tensorLift]
    exact (map_toMatrix_ofSeries _ _).symm
  rw [braidingMatrix, h]
  refine Matrix.ext fun x y => congrArg (HahnSeries.ofPowerSeries ℤ ℂ) ?_
  exact toMatrix_comm_comp (Module.finBasis ℂ V) (Module.finBasis ℂ V) _ _ x y

/-- The trace of a braid on the module of a representation is the trace of the matrices of its word,
read backwards. -/
theorem ofPowerSeries_scalar_ribbonTrace_rep {a : UhB ℂ C t} (ha : Δ a = tmul ℂ a a) (hε : ε a = 1)
    (hav : drinfeldElement ℂ S R * Ring.inverse v = a) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    HahnSeries.ofPowerSeries ℤ ℂ (scalar hS hv (TensorCat.ribbonTrace (twist hS hv)
        (BraidRep.rep (wordModule ρ ψ hS hv) n
          (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))).hom)) =
      (IsLinkValue.powOp (actionMatrix ρ ψ a) * IsLinkValue.wordOp (braidingMatrix ρ ψ R) w :
        Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
          (LaurentSeries ℂ)).trace := by
  rw [← map_actMatrix ρ ψ hS hv, ← map_braidMatrix ρ ψ hS hv]
  exact map_scalar_ribbonTrace_rep (M := wordModule ρ ψ hS hv) (Module.finBasis ℂ V)
    (HahnSeries.ofPowerSeries ℤ ℂ) ha hε hav w

section Ribbon

variable [FiniteDimensional ℂ g] {𝔥 : LieSubalgebra ℂ g} (b : LieAlgebra.Basis (Fin r) 𝔥)
  (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) {w₀ : List (Fin r)}
  (hw₀ : C.IsLongestWord w₀) {c : ℂ} (hc : c ≠ 0)

include b hb hw₀ hc in
/-- The balanced element `u v⁻¹` of the Drinfeld–Jimbo quantum group is `K_{-2ρ}`. -/
theorem drinfeldElement_mul_inverse_ribbonFormula :
    drinfeldElement ℂ (UhB.antipode ℂ C (PowerSeries.C c))
        (UhB.rMatrixOp ℂ C (PowerSeries.C c) hC w₀) *
      Ring.inverse (ribbonFormula ℂ (UhB.antipode ℂ C (PowerSeries.C c))
        (UhB.rMatrixOp ℂ C (PowerSeries.C c) hC w₀)
        (UhB.rootK ℂ C (PowerSeries.C c) (-C.twoRho))) =
        UhB.rootK ℂ C (PowerSeries.C c) (-C.twoRho) := by
  have hR : IsUniversalRMatrix ℂ (UhB.comul ℂ C (PowerSeries.C c))
      (UhB.rMatrixOp ℂ C (PowerSeries.C c) hC w₀) :=
    UhB.isUniversalRMatrix_rMatrixOp_C ℂ C hC (isUnit_iff_ne_zero.mpr hc) hw₀
  have ht : constantCoeff (PowerSeries.C c : ℂ⟦X⟧) ≠ 0 := by
    rw [constantCoeff_C]
    exact hc
  have hS := UhB.isAntipode_antipode ℂ C (PowerSeries.C c)
  have hbal := UhB.KillingRibbon.rootK_neg_twoRho_mul ℂ C (PowerSeries.C c) hC
  have hsq := UhB.mul_mul_antipode_drinfeldElement ℂ C _ b hC ht w₀ hw₀ hb hR
    (UhB.exists_rMatrixOp_eq_one_add_X_smul ℂ C _ hC w₀) (UhB.comul_rootK ℂ C _ _) hbal
    (UhB.KillingRibbon.exists_rootK_neg_twoRho_eq ℂ C _)
  have hv := RibbonInverse.isUnit hS
    (UhB.KillingRibbon.isRibbonElement_ribbonElement_rMatrixOp b C hb hC hw₀ hc)
  rw [ribbonFormula, hS.completionLinearLift_antipode_mul_mul ℂ hbal] at hv ⊢
  refine (congrArg (· * Ring.inverse _)
    (hR.mul_antipode_drinfeldElement_mul ℂ hS hbal hsq).symm).trans ?_
  exact (mul_assoc _ _ _).trans ((congrArg _ (Ring.mul_inverse_cancel _ hv)).trans (mul_one _))

end Ribbon

section Trace

variable [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] {𝔥 : LieSubalgebra ℂ g}
  (b : LieAlgebra.Basis (Fin r) 𝔥) (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType)
  (hC' : C.IsIndecomposable) (w₀ : List (Fin r)) (hw₀ : C.IsLongestWord w₀) (i : Fin r)

/-- The laws of the balanced element `K_{-2ρ}` of the Drinfeld–Jimbo quantum group. -/
theorem rootK_neg_twoRho_laws :
    UhB.comul ℂ C (UhB.killingParameter b C i)
        (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho)) =
      tmul ℂ (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) : UhB ℂ C _)
        (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) : UhB ℂ C _) ∧
      UhB.counit ℂ C (UhB.killingParameter b C i)
        (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho)) = 1 ∧
      drinfeldElement ℂ (UhB.antipode ℂ C (UhB.killingParameter b C i))
          (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1 *
        Ring.inverse (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.2 =
          UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) :=
  ⟨UhB.comul_rootK ℂ C _ _,
    (UhB.isAntipode_antipode ℂ C _).isBialgebra.counit_eq_one_of_comul_eq_tmul ℂ
      (Units.isUnit _) (UhB.comul_rootK ℂ C _ _),
    drinfeldElement_mul_inverse_ribbonFormula b hb hC hw₀
      (UhB.KillingRibbon.inv_d_mul_killingForm_ne_zero b C i)⟩

end Trace

end QuantumInvariant.IsKillingWordValue
