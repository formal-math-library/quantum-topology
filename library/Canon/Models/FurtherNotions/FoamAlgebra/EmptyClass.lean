/-
The class of the empty foam.
-/
import Canon.Lemmas.FoamCategories.CrossinglessChains
import Canon.Lemmas.FoamCategories.Lasagna.FoamChains
import Canon.LinkPoly.FoamEvaluation.StateSpace.Sanity

/-!
# The class of the empty foam

The empty foam has a class in the homology of the empty diagram.  It is not zero, and the product of
its multiples, put side by side, is the product of the factors times it.

## Main result

* `FurtherNotions.FoamAlgebra.exists_emptyClass`: this class.
-/

open GlFoam FoamCat

noncomputable section

namespace FurtherNotions.FoamAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A web that is empty has a foam into it without triangles, whose class has degree `0` and is
not lost at zero. -/
private theorem exists_emptyFoam (N : ℕ) {Γ : PlaneWeb} (h : Γ = PlaneWeb.empty) :
    ∃ W : FoamBetween PlaneWeb.empty Γ, W.numTriangles = 0 ∧
      StateSpace.foamClass N ℤ W ∈ StateSpace.part N ℤ Γ 0 ∧
      ∃ φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] SymPoly N ℤ, φ (StateSpace.foamClass N ℤ W) = 1 := by
  subst h
  refine ⟨Witness.emptyBetween, rfl, ?_, StateSpace.emptyPairing N ℤ,
    StateSpace.emptyPairing_empty N ℤ⟩
  simpa using StateSpaceTest.smul_mem_part N ℤ 1 0 (MvPolynomial.isHomogeneous_one _ _)

/-- **The class of the empty foam** is not zero, and the product of its multiples is the product of
the factors times it. -/
theorem exists_emptyClass (N : ℕ) (k : Type) [CommRing k] [Nontrivial k] :
    ∃ u ∈ KhR.part N k Witness.emptyDiagram (0, 0), u ≠ 0 ∧
      ∀ a b : k, IsSplitProduct N k (a • u) (b • u) ((a * b) • u) := by
  classical
  let r : {r : Witness.emptyDiagram.State // Witness.emptyDiagram.stateDegree r = 0} :=
    ⟨fun c => c.elim0, by simp [DrawnDiagram.stateDegree]⟩
  obtain ⟨W, hW, hpart, φ, hφ⟩ := exists_emptyFoam N (Crossingless.emptyDiagram_resolution r.1)
  have h0 : Witness.emptyDiagram.stateShift N r.1 = 0 := by simp [DrawnDiagram.stateShift]
  have h1 := foamChain_mem_specialPart (k := k) (j := 0) r W (by rw [h0, sub_zero]; exact hpart)
  have hd := Crossingless.specialDifferential_of_crossingless N ℤ Witness.emptyDiagram k rfl
  have h2 : foamChain N k r W ∈
      LinearMap.ker (Witness.emptyDiagram.specialDifferential N ℤ k 0 (0 + 1)) := by
    rw [LinearMap.mem_ker, hd]; rfl
  have : IsEmpty (Fin W.numTriangles) := by rw [hW]; exact Fin.isEmpty'
  refine ⟨KhR.of N k Witness.emptyDiagram 0 0 (Submodule.Quotient.mk ⟨_, h1, h2⟩), ⟨_, rfl⟩,
    fun h => ?_, fun a b => ?_⟩
  · have h' := KhR.of_injective 0 0 (h.trans (map_zero _).symm)
    obtain ⟨y, -, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h'
    rw [hd] at hy
    exact foamChain_ne_zero r W φ hφ hy.symm
  · exact isSplitProduct_smul (i := 0) (i' := 0) (j := 0) (j' := 0) r r r
      W W W (fun _ c => c.elim0)
      ⟨Equiv.equivOfIsEmpty _ _, fun s => isEmptyElim s, fun s => isEmptyElim s⟩
      ⟨_, h1, h2⟩ ⟨_, h1, h2⟩ ⟨_, h1, h2⟩ rfl rfl rfl a b

end FurtherNotions.FoamAlgebra

end
