/-
The component counts of a connected surface with marked points.
-/
import Canon.Geometry.Manifold.Bordism.DisjointUnion

/-!
# Component counts of a connected surface

A stable curve without nodes is a connected surface with marked points.  For such a surface the
sum of the genera of the components is the genus, there is one component, and that component
carries all the marked points.  So the conditions on the components of a stable curve become the
one inequality `2 < 2 g + n`.

## Main results

* `Surface.sum_genus_eq`: the sum of the genera, and the number of components.
* `Surface.le_card_marks`: the one component has `3 - 2 g` special points or more.
-/

open Set

namespace Surface

variable {X : Type*} [TopologicalSpace X] [ConnectedSpace X]

/-- A subset that is everything has the genus of the space. -/
theorem genus_of_forall_mem {X : Type*} [TopologicalSpace X] {s : Set X} (h : ∀ x, x ∈ s) :
    genus s = genus X := by
  have e : s ≃ₜ X := (Homeomorph.setCongr (eq_univ_of_forall h)).trans (Homeomorph.Set.univ X)
  unfold genus HasGenus
  congr 1
  ext g
  exact ⟨fun ⟨B, hB, ⟨f⟩⟩ => ⟨B, hB, ⟨e.symm.trans f⟩⟩, fun ⟨B, hB, ⟨f⟩⟩ => ⟨B, hB, ⟨e.trans f⟩⟩⟩

/-- The component of a point of a connected surface has the genus of the surface. -/
theorem genus_connectedComponent (x : X) : genus (connectedComponent x) = genus X :=
  genus_of_forall_mem fun y => by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ y

variable (X) in
/-- On a connected surface the genera of the components add up to the genus, and there is one
component. -/
theorem sum_genus_eq :
    (∑ᶠ K : ConnectedComponents X, genus {x // ConnectedComponents.mk x = K}) = genus X ∧
      Nat.card (ConnectedComponents X) = 1 := by
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  have : Subsingleton (ConnectedComponents X) := inferInstance
  refine ⟨?_, Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨ConnectedComponents.mk x⟩⟩⟩
  rw [finsum_eq_single _ (ConnectedComponents.mk x) fun K hK => absurd (Subsingleton.elim _ _) hK]
  exact genus_of_forall_mem (s := {y | ConnectedComponents.mk y = ConnectedComponents.mk x})
    fun y => Subsingleton.elim _ _

/-- On a connected surface with `n` marked points and `2 < 2 g + n`, where `g` is the genus, the
component of a point has at least `3 - 2 g` marked points. -/
theorem le_card_marks {n : ℕ} (h : 2 < 2 * genus X + n) (m : Fin n → X) (x : X) :
    3 - 2 * genus (connectedComponent x) ≤ Nat.card {i // m i ∈ connectedComponent x} := by
  have hc : Nat.card {i // m i ∈ connectedComponent x} = n := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i => by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _), Nat.card_fin]
  rw [genus_connectedComponent, hc]
  omega

end Surface
