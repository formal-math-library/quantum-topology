/-
The first order parts of the elements of the `ℓ`-centre.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Derivative
import Canon.QuantumGroup.DualPoissonGroup.Proofs.PoissonGeneration
import Canon.QuantumGroup.QuantumQuiver.Proofs.GlFrobenius

/-!
# The first order parts of the elements of the `ℓ`-centre

The `ℓ`-centre is generated under products and Poisson brackets by the `E_i ^ ℓ`, `F_i ^ ℓ` and
`K_(ℓ ν)`, so every element of the `ℓ`-centre has a lift with a first order part in the image of
Serre's Lie algebra.

## Main definition

* `StatementNotions.AzumayaFibre.serreMap`: the map of Serre's Lie algebra to the Lie algebra.

## Main result

* `StatementNotions.AzumayaFibre.exists_hasDerivative_of_mem_lCenter`: the first order parts.
-/

open QuantumGroup ReductiveDatum Canon.SerreAlgebra

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

variable (G) in
/-- The map of Serre's Lie algebra to the Lie algebra of a reductive group. -/
def serreMap : Matrix.ToLieAlgebra ℂ G.cartan.cartan →ₗ⁅ℂ⁆ G.lieAlgebra ℂ :=
  Canon.SerreAlgebra.lift G.isSerreFamily_lieAlgebra

variable (G) in
/-- The elements `h_ν` of the root lattice are in the image of Serre's Lie algebra. -/
theorem h_rootSum_mem_range (ν : I →₀ ℤ) :
    lieAlgebra.h G ℂ (Uq.rootSum G.latticeDatum ν) ∈ (serreMap G).range := by
  induction ν using Finsupp.induction_linear with
  | zero => rw [map_zero, lieAlgebra.h_zero]; exact zero_mem _
  | add ν ν' h h' => rw [map_add, lieAlgebra.h_add]; exact add_mem h h'
  | single i n =>
    have h : Uq.rootSum G.latticeDatum (Finsupp.single i n) = (n * G.cartan.d i) • G.coroot i := by
      rw [Uq.rootSum, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, latticeDatum_root,
        mul_smul]
    rw [h, lieAlgebra.h_zsmul]
    exact (serreMap G).range.smul_mem _ ⟨_, (lift_gen (k := ℂ) G.isSerreFamily_lieAlgebra i).1⟩

/-- **Every element of the `ℓ`-centre has a lift with a first order part** in the image of Serre's
Lie algebra. -/
theorem exists_hasDerivative_of_mem_lCenter (hq : G.IsFrobeniusOrder q) {w : List I}
    (hw : G.cartan.IsLongestWord w) {a : Uq.deConciniKacSpecialization ℂ G.cartan q}
    (ha : a ∈ Uq.deConciniKacSpecialization.lCenter ℂ G.cartan q w (orderOf q)) :
    ∃ u x, Uq.dckLocalMk ℂ G.cartan q u = a ∧ HasDerivative hq u (serreMap G x) := by
  have hgen (i : I) := lift_gen (k := ℂ) G.isSerreFamily_lieAlgebra i
  suffices h : a ∈ derivativeSubalgebra hq (serreMap G).range.toSubmodule by
    obtain ⟨u, _, ⟨x, rfl⟩, hu, h⟩ := h
    exact ⟨u, x, hu, h⟩
  refine Uq.lCenter_le_of_centreBracket_closed G.isFiniteType hq.one_lt hq.odd hq.coprime
    (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)) hw _
    (fun a ha b hb => centreBracket_mem_derivativeSubalgebra ha hb) (fun i => ?_) (fun i => ?_)
    (fun ν => ?_) ha
  · obtain ⟨c, -, h⟩ := exists_hasDerivative_E hq i
    exact ⟨_, _, (serreMap G).range.smul_mem c ⟨_, (hgen i).2.1⟩,
      by rw [map_pow, Uq.dckLocalMk_localE], h⟩
  · obtain ⟨c, -, h⟩ := exists_hasDerivative_F hq i
    exact ⟨_, _, (serreMap G).range.smul_mem c ⟨_, (hgen i).2.2⟩,
      by rw [map_pow, Uq.dckLocalMk_localF], h⟩
  · exact ⟨_, _, (serreMap G).range.smul_mem _ (h_rootSum_mem_range G ν), Uq.dckLocalMk_localK _,
      hasDerivative_K hq ν⟩

end StatementNotions.AzumayaFibre

end
