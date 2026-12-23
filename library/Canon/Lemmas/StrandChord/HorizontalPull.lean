/-
Cabling maps on the completed algebra of horizontal chord diagrams.
-/
import Canon.Lemmas.StrandChord.Horizontal

/-!
# Cabling maps on horizontal chord diagrams

A map `f` from the strands `κ` to the strands `ι`, defined on a part of `κ`, replaces every
strand of a chord diagram on `ι` by the strands over it, and sums over the ways of lifting the
end points of the chords.  A chord between two different strands lifts to chords between
different strands, so the cabling map of the completed algebra of chord diagrams restricts to the
completed algebras of horizontal chord diagrams.

## Main definitions

* `StrandChord.CompletedHorizontalAlgebra.pull R f`: the cabling map along `f` on the completed
  algebras of horizontal chord diagrams.
-/

namespace StrandChord

namespace CompletedHorizontalAlgebra

open GradedCompletion

variable (R : Type*) [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  [Fintype κ] [Fintype μ]

/-- The cabling map along `f` on the completed algebras of horizontal chord diagrams: in every
term, each strand `i` of a diagram on the strands `ι` is replaced by the strands of `κ` that `f`
sends to `i`, and the end points of the chords are lifted to these strands in all ways. -/
noncomputable def pull (f : κ → Option ι) :
    CompletedHorizontalAlgebra R ι →ₐ[R] CompletedHorizontalAlgebra R κ :=
  GradedCompletion.map (ChordAlgebra.pull R f) (ChordAlgebra.pull_mem_horizontalPart R f)

/-- The terms of the image of an element under a cabling map. -/
theorem component_pull (f : κ → Option ι) (d : ℕ) (x : CompletedHorizontalAlgebra R ι) :
    component (ChordAlgebra.horizontalPart R κ) d (pull R f x) =
      ChordAlgebra.pull R f (component (ChordAlgebra.horizontalPart R ι) d x) :=
  component_map _ _ d x

/-- The inclusion into the completed algebra of all chord diagrams commutes with the cabling
maps. -/
theorem toCompleted_pull (f : κ → Option ι) (x : CompletedHorizontalAlgebra R ι) :
    toCompleted R κ (pull R f x) = CompletedChordAlgebra.pull R f (toCompleted R ι x) := by
  refine GradedCompletion.ext fun d => ?_
  unfold CompletedChordAlgebra.pull
  rw [component_toCompleted, component_map, component_pull, component_toCompleted]

/-- Cabling along `f` and then along `g` is cabling along the composite map of strands. -/
theorem pull_pull (f : κ → Option ι) (g : μ → Option κ) (x : CompletedHorizontalAlgebra R ι) :
    pull R g (pull R f x) = pull R (fun c => (g c).bind f) x := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_pull, component_pull, component_pull, ChordAlgebra.pull_pull]

/-- Cabling along the identity map of strands is the identity. -/
theorem pull_some [Fintype ι] (x : CompletedHorizontalAlgebra R ι) :
    pull R (some : ι → Option ι) x = x := by
  apply toCompleted_injective
  rw [toCompleted_pull, CompletedChordAlgebra.pull_some]

end CompletedHorizontalAlgebra

end StrandChord
