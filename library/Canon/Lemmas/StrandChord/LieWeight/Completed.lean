/-
The weight of formal sums of chord diagrams on strands.
-/
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.StrandChord.LieWeight.Pull

/-!
# The weight of formal sums of chord diagrams

The weight of chord diagrams on strands is applied term by term, the number of chords becoming
the exponent of the parameter: `CompletedChordAlgebra.lieWeightSeries` is an algebra map to the
series with coefficients in the tensor power.  It commutes with cabling
(`CompletedChordAlgebra.lieWeightSeries_pull`) and sends `R = exp (u / 2)` to `exp (ℏ t / 2)` for
the tensor `t` of the labels (`CompletedChordAlgebra.lieWeightSeries_rMatrix`).
-/

open scoped TensorProduct

noncomputable section

namespace StrandChord

namespace CompletedChordAlgebra

section General

variable {ι : Type*} [DecidableEq ι] (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
  {n : ℕ} {x : Fin n → A}

/-- The weight of a formal sum of chord diagrams for an invariant family: the weight of the term
with `d` chords is the coefficient of degree `d`. -/
def lieWeightSeries (hx : Raw.IsInvariantFamily R x) :
    CompletedChordAlgebra R ι →ₐ[R] PowerSeries (⨂[R] _ : ι, A) :=
  (PowerSeries.mapAlgHom (ChordAlgebra.lieWeight R hx)).comp
    (GradedCompletion (ChordAlgebra.degreePart R ι)).val

/-- The coefficients of the weight of a formal sum are the weights of its terms. -/
theorem coeff_lieWeightSeries (hx : Raw.IsInvariantFamily R x) (X : CompletedChordAlgebra R ι)
    (d : ℕ) :
    PowerSeries.coeff d (lieWeightSeries R hx X) =
      ChordAlgebra.lieWeight R hx
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) d X) := by
  rw [lieWeightSeries, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

end General

section Enveloping

open UniversalEnvelopingAlgebra

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
  {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {n : ℕ} {b : Fin n → g}
  (hx : Raw.IsInvariantFamily k fun a => UniversalEnvelopingAlgebra.ι k (b a))

/-- The weight of a cabled formal sum is the cabled weight. -/
theorem lieWeightSeries_pull (f : κ → Option ι) (X : CompletedChordAlgebra k ι) :
    lieWeightSeries k hx (pull k f X) =
      PowerSeries.map (UniversalEnvelopingAlgebra.pull k g f).toRingHom
        (lieWeightSeries k hx X) := by
  ext d
  rw [coeff_lieWeightSeries, PowerSeries.coeff_map, coeff_lieWeightSeries, pull,
    GradedCompletion.component_map]
  exact ChordAlgebra.lieWeight_pull f hx _

/-- The weight of `exp (u / 2)` on two strands is `exp (ℏ t / 2)`, for `t` the sum of the labels
tensored with themselves. -/
theorem lieWeightSeries_rMatrix [Algebra ℚ k] :
    lieWeightSeries k hx (rMatrix k (0 : Fin 2) 1).val =
      expHalf k g (∑ a, b a ⊗ₜ[k] b a) := by
  ext d
  have hmem : algebraMap ℚ k 2⁻¹ • ChordAlgebra.of k (Fin 2) (Diagram.chord 0 1) ∈
      ChordAlgebra.degreePart k (Fin 2) 1 :=
    Submodule.smul_mem _ _ (ChordAlgebra.of_chord_mem_degreePart k _ _)
  have e : halfChord k (0 : Fin 2) 1 =
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart k (Fin 2)) 1 ⟨_, hmem⟩ := by
    apply GradedCompletion.ext
    intro d
    rw [component_halfChord, GradedCompletion.component_ofHomogeneous]
  rw [coeff_lieWeightSeries, coeff_expHalf,
    show (rMatrix k (0 : Fin 2) 1).val = GradedCompletion.exp (halfChord k (0 : Fin 2) 1) from rfl,
    e, GradedCompletion.component_exp_ofHomogeneous_one]
  rw [map_smul, smul_pow, map_smul, map_pow, smul_smul, ← map_pow, ← map_mul,
    ChordAlgebra.lieWeight_chord hx (by decide : (0 : Fin 2) ≠ 1), map_sum]
  congr 1
  · rw [inv_pow, mul_inv, mul_comm]
  · refine congrArg (· ^ d) (Finset.sum_congr rfl fun a _ => ?_)
    rw [legPair_tmul, ← legAt_fin, ← legAt_fin, legAt_apply, legAt_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp

end Enveloping

end CompletedChordAlgebra

end StrandChord

end
