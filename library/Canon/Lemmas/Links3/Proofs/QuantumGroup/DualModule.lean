import Canon.Bridge.Proofs.QuantumLie.DualModule
import Canon.Hopf.Representation
import Canon.Lemmas.QuantumGroup.HopfAlgebra

/-!
# The transposed module of the quantum group and the dual representation

A module `W` with a basis over the quantum group of the proofs is a representation of the official
quantum group.  The matrix module that the proofs make of it, by transposing the matrices of the
antipode, is the official dual `Hopf.dualRep` of this representation, written in the dual basis.
-/

noncomputable section

open QuantumGroup Canon.LusztigSpecialisation
open Canon (evalLaurent LusztigSpecialisation)

namespace Published3.Links.DualModule

section Antipode

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- The antihomomorphism of the proofs is the official antipode, followed by the map that matches
the generators. -/
theorem antiOther_eq (x : Uq k q (RootDatum.rootLattice C)) :
    Uq.antiOther C q x = Uq.toOther C q (HopfAlgebra.antipode k x) := by
  let f : Uq k q (RootDatum.rootLattice C) →ₐ[k]
      (Canon.QuantumGroup C.toOther.rootLattice q)ᵐᵒᵖ :=
    AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ Uq.antiOther C q)
      (by simp) fun x y => by simp [Uq.antiOther_mul]
  have h : f = (AlgHom.op (Uq.toOther C q)).comp (Uq.antipode k q (RootDatum.rootLattice C)) := by
    refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
    · refine congrArg MulOpposite.op ?_
      rw [Uq.antiOther_E]
      simp [Uq.antipode_E]
    · refine congrArg MulOpposite.op ?_
      rw [Uq.antiOther_F]
      simp [Uq.antipode_F]
    · refine congrArg MulOpposite.op ?_
      rw [Uq.antiOther_K]
      simp [Uq.antipode_K]
  exact congrArg MulOpposite.unop (DFunLike.congr_fun h x)

end Antipode

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  [CharZero K] (s : Kˣ) (hs : Function.Injective (evalLaurent (s ^ C.index)))
  {W : Type*} [AddCommGroup W] [Module K W]
  [Module (LusztigSpecialisation C.toOther (s ^ C.index)) W]
  [IsScalarTower K (LusztigSpecialisation C.toOther (s ^ C.index)) W]

/-- The representation of the official quantum group on a module of the proofs. -/
def representation :
    Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Module.End K W :=
  (Algebra.lsmul K K W).comp ((fieldHom C.toOther hs).comp (Uq.toOther C (s ^ C.index)))

/-- **The action on the dual.** The action of the proofs through the antipode is transposed to the
official dual representation. -/
theorem transpose_dualAction (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    Module.Dual.transpose (R := K) (dualAction C s hs (W := W) u) =
      Hopf.dualRep (representation C s hs) u := by
  rw [dualAction, LinearMap.comp_apply, LinearMap.comp_apply, antiOther_eq]
  rfl

/-- **The dual module.** The matrices of the transposed module of the proofs are those of the
official dual representation in the dual basis. -/
theorem dualRep_eq_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K W)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    dualRep C s hs b u =
      LinearMap.toMatrix b.dualBasis b.dualBasis (Hopf.dualRep (representation C s hs) u) := by
  rw [← transpose_dualAction, LinearMap.toMatrix_transpose, dualRep_apply]

end Published3.Links.DualModule
