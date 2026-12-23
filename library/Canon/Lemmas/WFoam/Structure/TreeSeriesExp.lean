import Canon.Lemmas.WFoam.Structure.TreeSeries
import Canon.Lemmas.RingTheory.GradedCompletionConj

/-!
# Exponentials of trees and wheels

Conjugation by the exponential of trees is the tangential automorphism on the wheels, and the
exponential of lowered trees is the exponential of the trees times the exponential of the wheels
of the cocycle `j` (Bar-Natan–Dancso II, Proposition 3.27).

## Main results

* `WFoamB.StrandWords.exp_treeSeries_mul_wheelSum`: conjugation of wheels.
* `WFoamB.StrandWords.exp_treeSeries_add_wheelSum`: trees plus wheels, split.
* `WFoamB.StrandWords.exp_lowerSeries`: the exponential of lowered trees.
-/

open GradedCompletion (component degreeGE exp expOp adLeft sumSeq)
open FreeAlgebra (gradedPart)

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

theorem treeSeries_mem_degreeGE_one {a : Fin n → KV.Ass K (Fin n)}
    (ha : ∀ k, a k ∈ KV.lie K (Fin n)) :
    treeSeries a ∈ degreeGE (ArrowAlgebra.degreePart K n) 1 := by
  refine GradedCompletion.mem_degreeGE.2 fun d hd => ?_
  obtain rfl : d = 0 := by omega
  rw [component_treeSeries]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(KV.Ass.component_zero_eq_zero_iff (f := a j)).2 (KV.coeff_nil_of_mem_lie (ha j)), map_zero]

variable [CharZero K]

theorem wheelSum_mk_mem_degreeGE {f : KV.Ass K (Fin n)} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) m) :
    ArrowAlgebra.wheelsOfTr (KV.tr.mk f) ∈ degreeGE (ArrowAlgebra.degreePart K n) m :=
  GradedCompletion.mem_degreeGE.2 fun d hd => by
    rw [component_wheelSum, GradedCompletion.mem_degreeGE.1 hf d hd, map_zero]

theorem wheelSum_mem_degreeGE_one (b : KV.tr K (Fin n)) :
    ArrowAlgebra.wheelsOfTr b ∈ degreeGE (ArrowAlgebra.degreePart K n) 1 := by
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective b
  refine GradedCompletion.mem_degreeGE.2 fun d hd => ?_
  obtain rfl : d = 0 := by omega
  rw [component_wheelSum, map_eq_sum_repr _ (KV.Ass.component_mem 0 f)]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [wheelMap_basis, List.ofFn_zero]
  simp [wheelClass, StrandDiagram.wheelTerms]

/-- The wheels intertwine the derivation with the bracket with the trees. -/
theorem wheelSum_tupleDer {a : Fin n → KV.Ass K (Fin n)} (ha : ∀ k, a k ∈ KV.lie K (Fin n))
    (f : KV.Ass K (Fin n)) : ArrowAlgebra.wheelsOfTr (KV.tr.mk (KV.tupleDer a f)) =
      adLeft (treeSeries a) (ArrowAlgebra.wheelsOfTr (KV.tr.mk f)) := by
  rw [← lie_treeSeries_wheelSum ha]
  rfl

/-- The iterates of the derivation go to the iterated brackets with the trees. -/
theorem wheelSum_tupleDer_pow {a : Fin n → KV.Ass K (Fin n)} (ha : ∀ k, a k ∈ KV.lie K (Fin n))
    (m : ℕ) (f : KV.Ass K (Fin n)) :
    ArrowAlgebra.wheelsOfTr (KV.tr.mk ((KV.tupleDer a ^ m) f)) =
      (adLeft (treeSeries a) ^ m) (ArrowAlgebra.wheelsOfTr (KV.tr.mk f)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, wheelSum_tupleDer ha, ih]

/-- Conjugation by the exponential of trees acts on wheels by the tangential automorphism. -/
theorem exp_treeSeries_mul_wheelSum {a : Fin n → KV.Ass K (Fin n)}
    (ha : ∀ k, a k ∈ KV.lie K (Fin n)) (f : KV.Ass K (Fin n)) :
    exp (treeSeries a) * ArrowAlgebra.wheelsOfTr (KV.tr.mk f) =
      ArrowAlgebra.wheelsOfTr (KV.tr.mk (KV.tanExp a f)) * exp (treeSeries a) := by
  rw [GradedCompletion.exp_mul_eq_expOp_adLeft_mul_exp (treeSeries_mem_degreeGE_one ha),
    KV.tanExp_eq_expOp]
  congr 1
  exact (GradedCompletion.map_expOp (T := ArrowAlgebra.wheelsOfTr ∘ₗ KV.tr.mk)
    (fun _ _ h => wheelSum_mk_mem_degreeGE h) (KV.raisesDegree_tupleDer_completion a)
    (fun g => wheelSum_tupleDer ha g) f).symm

/-- The exponential of trees plus wheels. -/
theorem exp_treeSeries_add_wheelSum {a : Fin n → KV.Ass K (Fin n)}
    (ha : ∀ k, a k ∈ KV.lie K (Fin n)) (f : KV.Ass K (Fin n)) :
    exp (treeSeries a + ArrowAlgebra.wheelsOfTr (KV.tr.mk f)) =
      exp (ArrowAlgebra.wheelsOfTr (KV.tr.mk (KV.Ass.sum fun m =>
        ((m + 1).factorial : K)⁻¹ • (KV.tupleDer a ^ m) f))) * exp (treeSeries a) := by
  have hu := treeSeries_mem_degreeGE_one ha
  have hcomm : ∀ i j, Commute
      ((adLeft (treeSeries a) ^ i) (ArrowAlgebra.wheelsOfTr (KV.tr.mk f)))
      ((adLeft (treeSeries a) ^ j) (ArrowAlgebra.wheelsOfTr (KV.tr.mk f))) := fun i j => by
    rw [← wheelSum_tupleDer_pow ha, ← wheelSum_tupleDer_pow ha, commute_iff_eq, ← sub_eq_zero,
      ← Ring.lie_def, lie_wheelSum_wheelSum]
  rw [GradedCompletion.exp_add_eq_exp_mul_exp hu (wheelSum_mem_degreeGE_one _) hcomm,
    KV.Ass.sum_eq_sumSeq]
  congr 2
  refine ((GradedCompletion.map_sumSeq (T := ArrowAlgebra.wheelsOfTr ∘ₗ KV.tr.mk)
    (fun _ _ h => wheelSum_mk_mem_degreeGE h)
    (s := fun m => ((m + 1).factorial : K)⁻¹ • (KV.tupleDer a ^ m) f) fun m =>
      Submodule.smul_mem _ _
        ((KV.raisesDegree_tupleDer_completion a).pow_apply_mem_self m f)).trans ?_).symm
  congr 1
  funext m
  rw [map_smul]
  exact congrArg _ (wheelSum_tupleDer_pow ha m f)

/-- The exponential of lowered trees is the exponential of the trees times the wheels of `j`. -/
theorem exp_lowerSeries {a : Fin n → KV.Ass K (Fin n)} (ha : ∀ k, a k ∈ KV.lie K (Fin n)) :
    exp (lowerSeries a) =
      exp (ArrowAlgebra.wheelsOfTr (KV.jac a)) * exp (treeSeries a) := by
  rw [lowerSeries_eq ha, KV.div_apply, exp_treeSeries_add_wheelSum ha]
  rfl

end StrandWords

end WFoamB
