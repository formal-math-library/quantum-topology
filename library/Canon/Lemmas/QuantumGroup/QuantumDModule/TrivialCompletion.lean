/-
The ribbon completion of a cocommutative Hopf algebra with trivial R-matrix.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.OfRibbonElement

/-!
# The trivial completion

For a cocommutative Hopf algebra `R = 1` is a universal R-matrix with ribbon element `1`; in
its completion `R₁₂`, `R₂₁` and the ribbon element act as the identity, and if it is
finite-dimensional it has L-operators.
-/

noncomputable section

namespace Hopf.RibbonCompletion.Sanity

universe u v

open TensorProduct

/-- A cocommutative Hopf algebra with `R = 1` and ribbon element `1`. -/
def trivialCompletion (k : Type u) (U : Type v) [Field k] [Ring U] [HopfAlgebra k U]
    [Coalgebra.IsCocomm k U] : RibbonCompletion k U :=
  ofRibbonElement (isRibbonElement_one_iff.2
    { toIsUniversalRMatrix := isUniversalRMatrix_one_iff.2 fun x => Coalgebra.comm_comul k x
      flip_mul := by simp [Algebra.TensorProduct.one_def] })

/-- In the trivial completion `R₁₂`, `R₂₁` and the ribbon element are `1`. -/
theorem trivialCompletion_values {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    [Coalgebra.IsCocomm k U] (V W : FDRep k U) :
    ((trivialCompletion k U).rMatrix V W trivial trivial : Module.End k (V.V ⊗[k] W.V)) = 1 ∧
      ((trivialCompletion k U).rMatrixSwap V W trivial trivial : Module.End k (V.V ⊗[k] W.V)) = 1 ∧
      ((trivialCompletion k U).ribbon V trivial : Module.End k V.V) = 1 := by
  obtain ⟨h₁, h₂⟩ := rMatrix_ofRibbonElement_eq (R := (1 : U ⊗[k] U)) (v := 1)
    (isRibbonElement_one_iff.2
      { toIsUniversalRMatrix := isUniversalRMatrix_one_iff.2 fun x => Coalgebra.comm_comul k x
        flip_mul := by simp [Algebra.TensorProduct.one_def] }) V W
  refine ⟨h₁.trans (map_one _), h₂.trans ?_, map_one V.ρ⟩
  rw [show TensorProduct.comm k U U (1 : U ⊗[k] U) = 1 by simp [Algebra.TensorProduct.one_def],
    map_one]

/-- With `R = 1` and a finite-dimensional `U` the L-operators are `1`. -/
instance trivialCompletion_lOperators (k U : Type u) [Field k] [Ring U] [HopfAlgebra k U]
    [Coalgebra.IsCocomm k U] [Module.Finite k U] : (trivialCompletion k U).LOperators :=
  Supplements.lOperatorsOfActing (ofRibbonElement.hasEnoughModules _) (fun _ _ => 1)
    (fun _ _ => 1)
    (fun V W _ _ => (map_one _).trans (trivialCompletion_values V W).1.symm)
    fun V W _ _ => (map_one _).trans (trivialCompletion_values V W).2.1.symm

end Hopf.RibbonCompletion.Sanity

end
