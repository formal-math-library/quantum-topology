/-
Shrinkings of conically smooth stratified spaces around finitely many centres.
-/
import Canon.Topology.Stratified.Conical.Family

/-!
# Shrinkings around centres

A shrinking of a space around a finite set of centres is a family over the line of open embeddings
of the space into itself which starts at the identity, fixes the centres and at some times has
image in any given neighbourhood of them.  Disks have shrinkings; spaces with a shrinking are
weakly modelled by their centres in spaces of embeddings.

## Main definitions

* `Topology.IsShrinking D C s`: `s` shrinks `D` around `C`.
-/

open Set

noncomputable section

namespace Topology

/-- The family `s` over the line shrinks `D` around the finite set `C`. -/
structure IsShrinking (D : ConicallySmoothStratifiedSpace) (C : Set D.carrier)
    (s : ℝ × D.carrier → D.carrier) : Prop where
  /-- There are finitely many centres. -/
  finite : C.Finite
  /-- The maps form a family of open embeddings. -/
  family : IsOpenEmbeddingFamily ℝ s
  /-- The family starts at the identity. -/
  zero : ∀ p, s (0, p) = p
  /-- The centres stay fixed. -/
  fix : ∀ r, ∀ c ∈ C, s (r, c) = c
  /-- The images get into every neighbourhood of the centres. -/
  exists_subset : ∀ W : Set D.carrier, IsOpen W → C ⊆ W → ∃ r, ∀ p, s (r, p) ∈ W

end Topology
