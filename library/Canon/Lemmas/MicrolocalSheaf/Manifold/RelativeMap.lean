import Canon.Lemmas.MicrolocalSheaf.Generators

/-!
# Restriction maps between the sheaves `k_{V ∖ Ω}`

The projection `k_V ⟶ k_{V ∖ Ω}` and its compatibility with restriction.
-/

universe u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace MicrolocalSheaf

variable (k : Type u) [Ring k] {X : TopCat.{u}} (Ω : Opens X)

/-- The projection `k_V ⟶ k_{V ∖ Ω}`. -/
def relativeπ (V : Opens X) : (openSheafFunctor k).obj V ⟶ relativeOpenSheaf k Ω V :=
  cokernel.π ((openSheafFunctor k).map (homOfLE (inf_le_left : V ⊓ Ω ≤ V)))

instance relativeπ_epi (V : Opens X) : Epi (relativeπ k Ω V) := by
  unfold relativeπ relativeOpenSheaf
  infer_instance

variable {k}

/-- The projections commute with restriction. -/
@[reassoc]
theorem relativeπ_comp_map {W V : Opens X} (h : W ≤ V) :
    relativeπ k Ω W ≫ relativeOpenSheafMap k Ω h =
      (openSheafFunctor k).map (homOfLE h) ≫ relativeπ k Ω V :=
  π_comp_relativeOpenSheafMap Ω h

/-- Restricting twice is restricting once. -/
theorem relativeOpenSheafMap_comp {U W V : Opens X} (h : U ≤ W) (h' : W ≤ V) :
    relativeOpenSheafMap k Ω h ≫ relativeOpenSheafMap k Ω h' =
      relativeOpenSheafMap k Ω (h.trans h') := by
  rw [← cancel_epi (relativeπ k Ω U), relativeπ_comp_map_assoc, relativeπ_comp_map,
    relativeπ_comp_map, ← Functor.map_comp_assoc, homOfLE_comp]

end MicrolocalSheaf
