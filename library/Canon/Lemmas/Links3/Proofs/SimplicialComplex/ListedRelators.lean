import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Words
import Canon.Published2.SimplicialPath

/-!
# The triangle relators of a listed complex

The proofs give a finite simplicial complex by a bound and a list of lists of labels, number the
pairs of labels, and write the relators of the edge-path group as words in these numbers.  With the
numbers in place of the oriented edges the official relators of the triangles are these words.

## Main definition and results

* `Published3.Links.ListedRelators.listComplex`: the simplicial complex of a list.
* `Published3.Links.ListedRelators.image_relators`,
  `Published3.Links.ListedRelators.relators_eq_preimage`: the relators of its triangles.
-/

open LowDimensionalTopology.ListedGroup NormalSurfaces.Conjugacy Published2.SimplicialPath

namespace Published3.Links.ListedRelators

/-- The simplicial complex of a list: its simplices are the sets of labels up to the bound that lie
in one member. -/
def listComplex (c : ℕ × List (List ℕ)) : PreAbstractSimplicialComplex ℕ where
  faces := {s | s.Nonempty ∧ (∀ v ∈ s, v ≤ c.1) ∧ ∃ m ∈ c.2, ∀ v ∈ s, v ∈ m}
  isRelLowerSet_faces := fun _ ⟨hs, hb, m, hm, h⟩ => ⟨hs, fun _ hts ht =>
    ⟨ht, fun v hv => hb v (hts hv), m, hm, fun v hv => h v (hts hv)⟩⟩

/-- Two labels form an edge of the complex of a list exactly when they lie in one member. -/
theorem exists_mem_listComplex_iff (c : ℕ × List (List ℕ)) (a b : ℕ) :
    (∃ s ∈ listComplex c, a ∈ s ∧ b ∈ s) ↔ SameMember c a b := by
  constructor
  · rintro ⟨s, ⟨-, hb, m, hm, h⟩, has, hbs⟩
    exact ⟨hb a has, hb b hbs, m, hm, h a has, h b hbs⟩
  · rintro ⟨ha, hb, m, hm, ham, hbm⟩
    exact ⟨{a, b}, ⟨by simp, by simp [ha, hb], m, hm, by simp [ham, hbm]⟩, by simp, by simp⟩

/-- The number of an edge: that of the pair of its ends. -/
def edgeNumber {K : PreAbstractSimplicialComplex ℕ} (e : OrientedEdge K) : ℕ :=
  Nat.pair e.source e.target

/-- Different edges have different numbers. -/
theorem edgeNumber_injective {K : PreAbstractSimplicialComplex ℕ} :
    Function.Injective (edgeNumber (K := K)) := fun _ _ h =>
  OrientedEdge.ext (Nat.pair_eq_pair.1 h).1 (Nat.pair_eq_pair.1 h).2

/-- The word of a triangle in the numbers of its edges. -/
theorem map_edgeNumber {K : PreAbstractSimplicialComplex ℕ} {a b e : ℕ} (hab hbe hae) :
    FreeGroup.map edgeNumber (.of ⟨a, b, hab⟩ * .of ⟨b, e, hbe⟩ *
      (.of (⟨a, e, hae⟩ : OrientedEdge K))⁻¹) = .mk (faceWord a b e) := by
  simp [edgeNumber, faceWord, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.invRev]

/-- **The triangle relators of a listed complex**: in the numbers of the edges the official relators
are the words in the list of the proofs and the edges of the tree. -/
theorem image_relators (c : ℕ × List (List ℕ)) (T : SimpleGraph ℕ) :
    FreeGroup.map edgeNumber '' relators (listComplex c) T =
      {r | ∃ a b, SameMember c a b ∧ T.Adj a b ∧ r = .of (Nat.pair a b)} ∪
        FreeGroup.mk '' {w | w ∈ faceWords c} := by
  ext r
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩ | ⟨s, hs, a, b, e, ha, hb, he, rfl⟩, rfl⟩
    · exact .inl ⟨_, _, (exists_mem_listComplex_iff c _ _).1 e.exists_mem, he, by simp [edgeNumber]⟩
    · obtain ⟨-, h0, m, hm, h⟩ := hs
      exact .inr ⟨_, mem_faceWords.2 ⟨m, hm, a, h a ha, b, h b hb, e, h e he,
        ⟨h0 a ha, h0 b hb, h0 e he⟩, rfl⟩, (map_edgeNumber _ _ _).symm⟩
  · rintro (⟨a, b, hab, h, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨_, .inl ⟨⟨a, b, (exists_mem_listComplex_iff c _ _).2 hab⟩, h, rfl⟩,
        by simp [edgeNumber]⟩
    · obtain ⟨m, hm, a, ha, b, hb, e, he, ⟨h₁, h₂, h₃⟩, rfl⟩ := mem_faceWords.1 hw
      exact ⟨_, .inr ⟨{a, b, e}, ⟨by simp, by simp [h₁, h₂, h₃], m, hm, by simp [ha, hb, he]⟩, a, b,
        e, by simp, by simp, by simp, rfl⟩, map_edgeNumber _ _ _⟩

/-- The words of the proofs and the edges of the tree determine the official relators. -/
theorem relators_eq_preimage (c : ℕ × List (List ℕ)) (T : SimpleGraph ℕ) :
    relators (listComplex c) T = FreeGroup.map edgeNumber ⁻¹'
      ({r | ∃ a b, SameMember c a b ∧ T.Adj a b ∧ r = .of (Nat.pair a b)} ∪
        FreeGroup.mk '' {w | w ∈ faceWords c}) := by
  rw [← image_relators, (FreeGroup.map_injective edgeNumber_injective).preimage_image]

end Published3.Links.ListedRelators
