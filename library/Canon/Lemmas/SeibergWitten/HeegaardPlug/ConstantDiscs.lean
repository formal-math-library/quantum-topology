/-
Constant discs in a symmetric product.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueLabel

/-!
# Constant discs

The constant disc at a common point of the two tori of a Heegaard diagram is a Whitney disc. It does
not meet the points off the curves.

## Main result

* `SeibergWitten.HeegaardPlug.hasClassMultiplicity_constDisc`
-/

open HeegaardFloer Set SymmetricProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {a b : Fin g → Circle → S}
  {x : SymmetricProductSpace S g}

/-- Constant discs are Whitney discs. -/
theorem isWhitneyDisk_constDisc
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) :
    IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x x (.const _ x) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩

/-- **Constant discs** do not meet points off the curves. -/
theorem hasClassMultiplicity_constDisc [ChartedSpace ℂ S]
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {z : S}
    (hz : z ∉ Manifold3.circleSet a) :
    HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j)) z
      (Quot.mk _ ⟨_, isWhitneyDisk_constDisc hx⟩) 0 := by
  refine ⟨_, _, rfl, ∅, 0, fun ζ hζ => iff_of_false ?_ (Finset.notMem_empty _), by simp, by simp⟩
  rintro ⟨p, hp, k, rfl⟩
  refine hz (mem_circleSet_of_mem_points hx ?_).1
  rw [show x = SymmetricProductSpace.mk p by simpa [diskExtension] using hp.symm]
  exact mem_points_mk.2 ⟨k, rfl⟩

end SeibergWitten.HeegaardPlug
