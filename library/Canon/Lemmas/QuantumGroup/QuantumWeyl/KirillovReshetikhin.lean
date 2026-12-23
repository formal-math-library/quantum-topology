import Canon.Lemmas.FurtherTheory.QuantumWeyl.LusztigOperator
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.Operator

/-!
# The elements of Kirillov and Reshetikhin and Lusztig's operators

## Main results

* `QuantumGroup.Uq.isKirillovReshetikhinOperator_iff_apply_quantumWeylT`: the element `w_i` of the
  completion is `q_i^(H_i²/4) T_i⁻¹`, for Lusztig's operator `T_i = T''_{i,-1}`.
-/

namespace QuantumGroup.Uq

variable {I : Type*} [Fintype I] {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}

/-- **The elements of Kirillov and Reshetikhin in terms of Lusztig's operators.**  An element `W` of
the completion is `w_i` if and only if `W T_i` multiplies the vectors of weight `m` for the index
`i` by `q_i^(m²/4)`, in every simple module. -/
theorem isKirillovReshetikhinOperator_iff_apply_quantumWeylT (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) (i : I) (W : Completion K (s ^ 4) C) :
    IsKirillovReshetikhinOperator s i W ↔
      ∀ (z : {x : I → ℤ // C.IsDominant x}) (x : I → ℤ),
        ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
            (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) (C.weight x),
          W z (quantumWeylT (s ^ 4) (RootDatum.rootLattice C)
              (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) i v) =
            ((s ^ ((C.d i : ℤ) * x i ^ 2) : Kˣ) : K) • v := by
  classical
  refine forall_congr' fun z => ?_
  have := finiteDimensional_simpleModule (k := K) (q := s ^ 4) hC hs z.2
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := K) (q := s ^ 4) (C := C) z.1)
  exact (isStringReversal_iff hs hsup i (W z)).trans
    (FurtherTheory.QuantumWeyl.isStringReversal_iff_apply_quantumWeylT hs hsup i (W z))

end QuantumGroup.Uq
