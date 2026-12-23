import Canon.Lemmas.KashiwaraVergne.EvenSolution
import Canon.Lemmas.WFoam.Translate.Solution
import Canon.Lemmas.WFoam.Structure.Adjoint

/-!
# The series of the conjugate solution

The conjugate of a solution `L` of the Kashiwara–Vergne problem by `x ↦ -y`, `y ↦ -x` is a
solution with the Duflo function `a (-x)`. On arrow diagrams the series of its cap is the series
of the cap of `L` with the sign `-1` for every tail. So for every cap series of a solution the
conjugate cap series has a vertex series of its own; the two are needed together to evaluate
diagrams that are obtained from each other by wenjugation.

## Main results

* `WFoamB.ArrowAlgebra.tailSign_true_apply_of_mem`: on the part of degree `d` the tails of all
  strands give the sign `(-1) ^ d`.
* `WFoamB.ArrowAlgebra.tailSignSeries_capExp`: the conjugate series of a cap.
* `WFoamB.ArrowAlgebra.exists_isCapSeries_conjugate`: a solution gives vertex series for the cap
  series and for its conjugate.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

namespace ArrowAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- On diagrams with `d` arrows the tails of all strands give the sign `(-1) ^ d`. -/
theorem tailSign_true_apply_of_mem {d : ℕ} {x : ArrowAlgebra K n} (hx : x ∈ degreePart K n d) :
    tailSign K (fun _ => true) x = (-1 : K) ^ d • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [tailSign_of]
    congr 2
    rw [StrandDiagram.tailsOn, List.filter_eq_self.2 fun i _ => rfl, ← hD]
    exact StrandWords.countP_isLeft_ends D
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

variable [CharZero K]

/-- The series of a cap of a solution, with a sign for every tail, is that of the conjugate
solution. -/
theorem tailSignSeries_capExp (a : PowerSeries K) :
    tailSignSeries K (fun _ => true)
        (exp (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • a) (Ass.gen (0 : Fin 1)))))) =
      exp (wheelsOfTr (tr.mk
        (evalSeries ((2 : K)⁻¹ • PowerSeries.evalNegHom a) (Ass.gen (0 : Fin 1))))) := by
  unfold tailSignSeries
  refine (GradedCompletion.map_exp _ _ _).trans (congrArg exp (GradedCompletion.ext fun d => ?_))
  rw [GradedCompletion.component_map, tailSign_true_apply_of_mem (GradedCompletion.component_mem
    d _), StrandWords.component_wheelSum, StrandWords.component_wheelSum, component_evalSeries_gen,
    component_evalSeries_gen, map_smul, map_smul, smul_smul, PowerSeries.evalNegHom]
  simp only [map_smul, PowerSeries.coeff_rescale, smul_eq_mul]
  congr 1
  ring

/-- A solution with Duflo function `a` and its conjugate give vertex series `V`, `V'` whose cap
series are `exp ι(a / 2)` and its conjugate. -/
theorem exists_isCapSeries_conjugate {L : tder K 2} (hL : IsSolution L) {a : PowerSeries K}
    (ha : IsDufloFunction L a) :
    ∃ V' : Series K 2, IsVertexSeries V' ∧ StrandWords.IsGroupLike V' ∧
      IsCapSeries V' (tailSignSeries K (fun _ => true)
        (exp (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • a) (Ass.gen (0 : Fin 1))))))) := by
  set u : Fin 2 → Ass K (Fin 2) := (L : Fin 2 → Ass K (Fin 2)) with hu
  have h1 : tanExp (conjTuple u) (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 0) (Ass.gen 1) :=
    tanExp_conjTuple_add hL.1
  have hmem : conjTuple u ∈ tder K 2 := conjTuple_mem_tder L.2
  have h2 : IsDufloFunction (⟨conjTuple u, hmem⟩ : tder K 2)
      (PowerSeries.evalNegHom a) := by
    refine ⟨?_, jac_conjTuple (u := u) ha.2⟩
    have hca := PowerSeries.X_pow_dvd_iff.mp ha.1
    refine PowerSeries.X_pow_dvd_iff.mpr fun m hm => ?_
    rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, hca m hm, mul_zero]
  obtain ⟨D, b, -, hV, hC⟩ :=
    exists_isVertexSeries_of_isDufloFunction (L := ⟨conjTuple u, hmem⟩) ⟨h1, _, h2⟩ h2
  rw [tailSignSeries_capExp]
  refine ⟨_, hV, ?_, hC⟩
  obtain ⟨b', e⟩ := exists_exp_wheelSum_mul_exp_treeSeries D b
  rw [e, StrandWords.treeSeries_coe]
  exact (StrandWords.isGroupLike_exp_wheelSum b').mul (StrandWords.isGroupLike_exp_upper D 0)

end ArrowAlgebra

end WFoamB
