/-
The diagonal triple of SU(2).
-/
import Canon.Gauge.PrincipalTriple
import Canon.Lemmas.StatementNotions.NahmPole.SU2Knot

/-!
# The diagonal triple of `SU(2)`

## Main results

* `KapustinWitten.KnotPoleWitnesses.isPrincipalTriple_diagonalTriple`: the triple is principal.
-/

noncomputable section

namespace KapustinWitten.KnotPoleWitnesses

open Module SU2Rep SU2Knot
open scoped Matrix Matrix.Norms.Frobenius

/-- The complexified Lie algebra of `SU(2)` has trace zero. -/
theorem trace_eq_zero {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ Submodule.span ℂ (Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))) :
    X.trace = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ))).2
    (fun Y hY => ?_) hX
  exact ((Gauge.mem_lieAlgebra_specialUnitaryGroup_iff Y).1 hY).2

/-- The diagonal triple is principal: `t₀ + i t₁` has a centraliser of dimension one, and none is
smaller. -/
theorem isPrincipalTriple_diagonalTriple :
    Gauge.IsPrincipalTriple (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple := by
  have hmem : ∀ a, diagonalTriple a ∈ Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
    intro a; fin_cases a <;> exact Gauge.su2Mat_mem_lieAlgebra _ _ _
  set N := diagonalTriple 0 + Complex.I • diagonalTriple 1 with hN
  have hNC : N ∈ Submodule.span ℂ (Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    Submodule.add_mem _
    (Submodule.subset_span (hmem 0)) (Submodule.smul_mem _ _ (Submodule.subset_span (hmem 1)))
  refine ⟨hmem, diagonalTriple_rel, fun x hx => ?_⟩
  calc finrank ℂ (Gauge.complexCentralizer (Matrix.specialUnitaryGroup (Fin 2) ℂ) N)
      ≤ finrank ℂ (Submodule.span ℂ {(!![1, 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℂ)}) := by
        refine Submodule.finrank_mono fun X hX => ?_
        obtain ⟨hX, hc⟩ := hX
        have ht := trace_eq_zero hX
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hc
        have h00 := congrFun (congrFun hc 0) 0
        have h01 := congrFun (congrFun hc 0) 1
        simp [hN, diagonalTriple, su2Mat, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
        rw [Matrix.trace_fin_two] at ht
        refine Submodule.mem_span_singleton.2 ⟨X 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> grind [Complex.I_sq, Complex.I_ne_zero]
    _ = 1 := finrank_span_singleton fun h => by simpa using congrFun (congrFun h 0) 0
    _ ≤ _ := by
        refine Submodule.one_le_finrank_iff.2 fun hbot => ?_
        rcases eq_or_ne x 0 with rfl | hx0
        · have h : N ∈ Gauge.complexCentralizer (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0 :=
            ⟨hNC, by simp⟩
          rw [hbot, Submodule.mem_bot] at h
          simpa [hN, diagonalTriple, su2Mat] using congrFun (congrFun h 0) 0
        · have h : x ∈ Gauge.complexCentralizer (Matrix.specialUnitaryGroup (Fin 2) ℂ) x :=
            ⟨hx, by simp⟩
          rw [hbot, Submodule.mem_bot] at h
          exact hx0 h

end KapustinWitten.KnotPoleWitnesses

end
