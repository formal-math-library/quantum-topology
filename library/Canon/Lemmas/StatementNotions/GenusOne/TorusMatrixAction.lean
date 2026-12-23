/-
The R-matrix with one leg in the quantum group, with that leg on a second object.
-/
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLegs
import Canon.Lemmas.StatementNotions.GenusOne.TorusMatrix
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# The R-matrix with its leg in the quantum group on an object

The quantum group acts on the objects, with the torus through the form of a ribbon datum.  The
matrices of `R` and `R₂₁` on an object, with the other leg on a second object, are the R-matrix of
the two objects and its flip.

## Main results

* `HalfRMatrix.IsQuasi.act_lowerMatrix`, `HalfRMatrix.IsQuasi.act_upperMatrix`.
-/

open CategoryTheory MonoidalCategory TensorProduct Finset
open QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace StatementNotions.GenusOne

open Uq (latticeSpecialization)

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) (V W : FreeLusztigRep G ℂ q)

/-- The matrices on `V` with their second leg on `W`, as endomorphisms of `V ⊗ W`. -/
def secondAction : Module.End ℂ V.obj.V ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ]
    Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) :=
  (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)).comp (secondLeg _ (weightAction D W.obj))

/-- The second leg of a pure tensor acts. -/
theorem secondAction_tmul (a : Module.End ℂ V.obj.V) (b : latticeSpecialization ℂ G.weightDatum q) :
    secondAction D V W (a ⊗ₜ b) = TensorProduct.map a (weightAction D W.obj b) :=
  rfl

/-- The torus part with its second leg on `W`. -/
theorem secondAction_torusMatrix : secondAction D V W (torusMatrix V) =
    diagonalOperator (fun x y => (D.bicharacter x y)⁻¹) V W := by
  refine tensor_ext_homogeneous fun x v hv y w hw => ?_
  have h := congrArg (secondAction D V W) (torusMatrix_mul_proj V x)
  rw [map_mul] at h
  have h1 := LinearMap.congr_fun h (v ⊗ₜ w)
  rw [Module.End.mul_apply, secondAction_tmul, secondAction_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul, V.obj.proj_of_mem hv, map_one, Module.End.one_apply, weightAction_K,
    W.obj.scale_apply_of_mem _ hw] at h1
  rw [h1, diagonalOperator_tmul _ V W hv hw, TensorProduct.tmul_smul]
  congr 2
  rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, map_neg, AddMonoidHom.neg_apply, zpow_neg]

/-- The two legs act one after the other. -/
theorem secondAction_map (t : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q ⊗[ℂ]
      latticeSpecialization ℂ G.weightDatum q) :
    secondAction D V W (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) t) =
      Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
        (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _)
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) (weightAction D W.obj) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

/-- The action of the tensor square, one leg after the other. -/
theorem endTensorEnd_map (t : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q ⊗[ℂ]
    RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q) :
    Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
        (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _)
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) (rootRep W.obj) t)) =
      legAction V.obj W.obj t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

namespace HalfRMatrix.IsQuasi

variable {P : HalfRMatrix G q} (hP : P.IsQuasi)

include hP

/-- The part of degree `s` of the quasi-R-matrix on two objects. -/
theorem act_lowerOn (s : Multiset I) : secondAction D V W (P.lowerOn V s) =
    legAction V.obj W.obj (quasiFamily G q (Uq.multisetRoot G.cartan s)) := by
  rw [lowerOn, secondAction_map, hP.lower_act W _ (weightAction_E D W.obj), endTensorEnd_map]

/-- The part of degree `s` of the flipped quasi-R-matrix on two objects. -/
theorem act_upperOn (s : Multiset I) : secondAction D V W (P.upperOn V s) =
    (TensorProduct.comm ℂ W.obj.V V.obj.V).conjAlgEquiv ℂ
      (legAction W.obj V.obj (quasiFamily G q (Uq.multisetRoot G.cartan s))) := by
  rw [upperOn, secondAction_map, hP.upper_act W _ (weightAction_F D W.obj), endTensorEnd_map]
  generalize quasiFamily G q (Uq.multisetRoot G.cartan s) = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => exact TensorProduct.ext' fun v w => rfl

/-- **The matrix of `R` on a second object** is the R-matrix of the two objects. -/
theorem act_lowerMatrix : Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (secondLeg _ (weightAction D W.obj) (P.lowerMatrix V)) = rMatrix D V W := by
  classical
  change secondAction D V W _ = _
  obtain ⟨N, h0, hN⟩ := P.exists_lowerMatrix_eq V
  rw [hN N le_rfl, map_mul, secondAction_torusMatrix, rMatrix,
    quasiOperator_eq_sum_level V W N fun s hs => not_le.1 fun h => hs (by
      rw [← hP.act_lowerOn D V W, h0 s h, map_zero])]
  simp only [map_sum, hP.act_lowerOn]

/-- **The matrix of `R₂₁` on a second object** is the flipped R-matrix of the two objects. -/
theorem act_upperMatrix : Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (secondLeg _ (weightAction D W.obj) (P.upperMatrix V)) = rMatrixOp D V W := by
  classical
  change secondAction D V W _ = _
  obtain ⟨N, h0, hN⟩ := P.exists_upperMatrix_eq V
  let c := (TensorProduct.comm ℂ W.obj.V V.obj.V).conjAlgEquiv ℂ
  have hc : c (diagonalOperator (fun x y => (D.bicharacter x y)⁻¹) W V) =
      diagonalOperator (fun x y => (D.bicharacter x y)⁻¹) V W := by
    refine tensor_ext_homogeneous fun x v hv y w hw => ?_
    rw [diagonalOperator_tmul _ V W hv hw, LinearEquiv.conjAlgEquiv_apply_apply,
      TensorProduct.comm_symm_tmul, diagonalOperator_tmul _ W V hw hv, map_smul,
      TensorProduct.comm_tmul, RibbonDatum.bicharacter, RibbonDatum.bicharacter, D.form_symm]
  have h : c (rMatrix D W V) = rMatrixOp D V W := rfl
  rw [hN N le_rfl, map_mul, secondAction_torusMatrix, ← h, rMatrix,
    quasiOperator_eq_sum_level W V N fun s hs => not_le.1 fun h => hs (c.injective (by
      rw [← hP.act_upperOn D V W, h0 s h, map_zero, map_zero])), map_mul, hc]
  simp only [map_sum, hP.act_upperOn, c]

end HalfRMatrix.IsQuasi

end StatementNotions.GenusOne

end
