import Canon.Lemmas.SingularHomology.EulerUnion

/-!
# The Euler characteristic of a union of two open sets and of a disjoint union

Inclusion–exclusion for the Euler characteristic `AlgebraicTopology.eulerCharacteristic`, in the
form met for subsets of a space: two open sets and their union, and the two summands of a
disjoint union.

## Main results

* `AlgebraicTopology.IsHomologyFinite.of_homeomorph`,
  `AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph`: homeomorphic spaces have homology
  of the same finite type and the same Euler characteristic.
* `AlgebraicTopology.IsHomologyFinite.union_of_isOpen`: the union of two open sets of finite
  type with intersection of finite type is of finite type, and
  `χ(A ∪ B) = χ(A) + χ(B) - χ(A ∩ B)`.
* `AlgebraicTopology.IsHomologyFinite.sum`: the disjoint union of two spaces of finite type is
  of finite type, and `χ(X ⊔ Y) = χ(X) + χ(Y)`.
-/

universe u

open Set Topology

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Finite type of the homology passes along homeomorphisms. -/
theorem IsHomologyFinite.of_homeomorph {N : ℕ} (h : IsHomologyFinite X N) (e : X ≃ₜ Y) :
    IsHomologyFinite Y N :=
  h.of_homotopyEquiv e.symm.toHomotopyEquiv

/-- Homeomorphic spaces have the same Euler characteristic. -/
theorem eulerCharacteristic_eq_of_homeomorph (e : X ≃ₜ Y) :
    eulerCharacteristic X = eulerCharacteristic Y :=
  eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv

/-- **Inclusion–exclusion for two open sets.**  If two open subsets `A` and `B` of a space and
their intersection have homology of finite type, then so has their union, and
`χ(A ∪ B) = χ(A) + χ(B) - χ(A ∩ B)`. -/
theorem IsHomologyFinite.union_of_isOpen {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B) {N : ℕ}
    (fA : IsHomologyFinite A N) (fB : IsHomologyFinite B N)
    (fI : IsHomologyFinite ↥(A ∩ B) N) :
    IsHomologyFinite ↥(A ∪ B) (N + 1) ∧ eulerCharacteristic ↥(A ∪ B) =
      eulerCharacteristic A + eulerCharacteristic B - eulerCharacteristic ↥(A ∩ B) := by
  let eA : ↥(Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ≃ₜ ↥A :=
    SingularHomology.subspaceHomeomorph _ subset_union_left fun _ => Iff.rfl
  let eB : ↥(Subtype.val ⁻¹' B : Set ↥(A ∪ B)) ≃ₜ ↥B :=
    SingularHomology.subspaceHomeomorph _ subset_union_right fun _ => Iff.rfl
  let eI : ↥((Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ∩ Subtype.val ⁻¹' B) ≃ₜ ↥(A ∩ B) :=
    SingularHomology.subspaceHomeomorph _ (inter_subset_left.trans subset_union_left)
      fun _ => Iff.rfl
  obtain ⟨h1, h2⟩ := IsHomologyFinite.of_cover (Subtype.val ⁻¹' A : Set ↥(A ∪ B))
    (Subtype.val ⁻¹' B) (SingularHomology.interior_preimage_union_eq_univ A B hA hB)
    (fA.of_homeomorph eA.symm) (fB.of_homeomorph eB.symm) (fI.of_homeomorph eI.symm)
  exact ⟨h1, by
    rw [h2, eulerCharacteristic_eq_of_homeomorph eA, eulerCharacteristic_eq_of_homeomorph eB,
      eulerCharacteristic_eq_of_homeomorph eI]⟩

/-- **The Euler characteristic of a disjoint union.**  If two spaces have homology of finite
type, then so has their disjoint union, and `χ(X ⊔ Y) = χ(X) + χ(Y)`. -/
theorem IsHomologyFinite.sum {N : ℕ} (fX : IsHomologyFinite X N) (fY : IsHomologyFinite Y N) :
    IsHomologyFinite (X ⊕ Y) (N + 1) ∧
      eulerCharacteristic (X ⊕ Y) = eulerCharacteristic X + eulerCharacteristic Y := by
  let eX : X ≃ₜ ↥(range (Sum.inl : X → X ⊕ Y)) := IsEmbedding.inl.toHomeomorph
  let eY : Y ≃ₜ ↥(range (Sum.inr : Y → X ⊕ Y)) := IsEmbedding.inr.toHomeomorph
  have hempty : IsEmpty ↥(range (Sum.inl : X → X ⊕ Y) ∩ range (Sum.inr : Y → X ⊕ Y)) :=
    ⟨fun z => by
      obtain ⟨⟨x, hx⟩, y, hy⟩ := z.2
      exact Sum.inl_ne_inr (hx.trans hy.symm)⟩
  obtain ⟨h1, h2⟩ := IsHomologyFinite.union_of_isOpen isOpen_range_inl isOpen_range_inr
    (fX.of_homeomorph eX) (fY.of_homeomorph eY)
    (isHomologyFinite_of_isEmpty.mono (Nat.zero_le N))
  have hu : range (Sum.inl : X → X ⊕ Y) ∪ range (Sum.inr : Y → X ⊕ Y) = univ :=
    range_inl_union_range_inr
  rw [hu] at h1 h2
  refine ⟨h1.of_homeomorph (Homeomorph.Set.univ (X ⊕ Y)), ?_⟩
  rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ (X ⊕ Y)), h2,
    eulerCharacteristic_of_isEmpty
      (X := ↥(range (Sum.inl : X → X ⊕ Y) ∩ range (Sum.inr : Y → X ⊕ Y))),
    sub_zero, ← eulerCharacteristic_eq_of_homeomorph eX,
    ← eulerCharacteristic_eq_of_homeomorph eY]

end AlgebraicTopology
