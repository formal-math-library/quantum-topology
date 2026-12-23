/-
Products of pairs of spaces: the subsets of the product, and maps between products.
-/
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# Products of pairs

For subsets `A ⊆ X` and `B ⊆ Y` the product of the pairs `(X, A)` and `(Y, B)` is the pair
`(X × Y, A × Y ∪ X × B)`.  This file records when `A × Y` and `X × B` are open in their union,
and the maps of such pairs induced by maps of the factors.

* `AlgebraicTopology.isOpen_preimage_fst_of_isOpen`,
  `AlgebraicTopology.isOpen_preimage_snd_of_isOpen`:
  for open `A` and `B`.
* `AlgebraicTopology.isOpen_preimage_fst_of_right_eq_empty` and its three companions: when one of
  `A`, `B` is empty.
* `AlgebraicTopology.mapsTo_prodMap_preimage_fst`, `AlgebraicTopology.mapsTo_prodMap_preimage_snd`:
  a product of maps of pairs is a map of pairs.
-/

universe u

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- For an open subset `A` of `X`, the subset `A × Y` is open in `A × Y ∪ X × B`. -/
theorem isOpen_preimage_fst_of_isOpen {A : Set X} (hA : IsOpen A) (B : Set Y) :
    IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A) :
      Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) :=
  isOpen_preimage_val_of_isOpen (hA.preimage continuous_fst) _

/-- For an open subset `B` of `Y`, the subset `X × B` is open in `A × Y ∪ X × B`. -/
theorem isOpen_preimage_snd_of_isOpen (A : Set X) {B : Set Y} (hB : IsOpen B) :
    IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
      Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) :=
  isOpen_preimage_val_of_isOpen (hB.preimage continuous_snd) _

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The subset `X × B` of the product is empty when `B` is. -/
theorem preimage_snd_eq_empty {B : Set Y} (hB : B = ∅) :
    (Prod.snd ⁻¹' B : Set (X × Y)) = ∅ := by
  rw [hB, Set.preimage_empty]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The subset `A × Y` of the product is empty when `A` is. -/
theorem preimage_fst_eq_empty {A : Set X} (hA : A = ∅) :
    (Prod.fst ⁻¹' A : Set (X × Y)) = ∅ := by
  rw [hA, Set.preimage_empty]

/-- For `B` empty and any subset `A` of `X`, the subset `A × Y` is open in `A × Y ∪ X × B`. -/
theorem isOpen_preimage_fst_of_right_eq_empty (A : Set X) {B : Set Y} (hB : B = ∅) :
    IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A) :
      Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) :=
  isOpen_preimage_val_union_empty_left _ (preimage_snd_eq_empty hB)

/-- For `B` empty and any subset `A` of `X`, the subset `X × B` is open in `A × Y ∪ X × B`. -/
theorem isOpen_preimage_snd_of_right_eq_empty (A : Set X) {B : Set Y} (hB : B = ∅) :
    IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
      Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) :=
  isOpen_preimage_val_union_empty_right _ (preimage_snd_eq_empty hB)

/-- For `A` empty and any subset `B` of `Y`, the subset `A × Y` is open in `A × Y ∪ X × B`. -/
theorem isOpen_preimage_fst_of_left_eq_empty {A : Set X} (hA : A = ∅) (B : Set Y) :
    IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A) :
      Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) := by
  rw [preimage_fst_eq_empty hA, Set.preimage_empty]
  exact isOpen_empty

/-- For `A` empty and any subset `B` of `Y`, the subset `X × B` is open in `A × Y ∪ X × B`. -/
theorem isOpen_preimage_snd_of_left_eq_empty {A : Set X} (hA : A = ∅) (B : Set Y) :
    IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
      Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) := by
  have h : (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
      Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))) = Set.univ :=
    Set.eq_univ_of_forall fun x => x.2.elim
      (fun hx => absurd hx (Set.eq_empty_iff_forall_notMem.1 (preimage_fst_eq_empty hA) _)) id
  rw [h]
  exact isOpen_univ

variable {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y']

/-- A product of maps sends `A' × Y'` into `A × Y` when the first map sends `A'` into `A`. -/
theorem mapsTo_prodMap_preimage_fst (f : C(X', X)) (g : C(Y', Y)) {A' : Set X'} {A : Set X}
    (hf : Set.MapsTo f A' A) :
    Set.MapsTo (ContinuousMap.prodMap f g) (Prod.fst ⁻¹' A') (Prod.fst ⁻¹' A) :=
  fun _ hx => hf hx

/-- A product of maps sends `X' × B'` into `X × B` when the second map sends `B'` into `B`. -/
theorem mapsTo_prodMap_preimage_snd (f : C(X', X)) (g : C(Y', Y)) {B' : Set Y'} {B : Set Y}
    (hg : Set.MapsTo g B' B) :
    Set.MapsTo (ContinuousMap.prodMap f g) (Prod.snd ⁻¹' B') (Prod.snd ⁻¹' B) :=
  fun _ hx => hg hx

/-- The projection to `X` maps `A × Y ∪ X × B` into `A` when `B` is empty. -/
theorem mapsTo_fst_union_of_right_eq_empty (A : Set X) {B : Set Y} (hB : B = ∅) :
    Set.MapsTo (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))
      (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) A := fun x hx => by
  rw [preimage_snd_eq_empty hB, Set.union_empty] at hx
  exact hx

/-- The projection to `Y` maps `A × Y ∪ X × B` into `B` when `A` is empty. -/
theorem mapsTo_snd_union_of_left_eq_empty {A : Set X} (hA : A = ∅) (B : Set Y) :
    Set.MapsTo (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y))
      (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) B := fun x hx => by
  rw [preimage_fst_eq_empty hA, Set.empty_union] at hx
  exact hx

end AlgebraicTopology
