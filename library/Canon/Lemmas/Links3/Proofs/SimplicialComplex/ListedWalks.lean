import Canon.Lemmas.Links3.Proofs.SimplicialComplex.ListedRelators
import Canon.Published3.SimplicialComplex.EdgePath

/-!
# The walks of a listed complex

The proofs test with `LowDimensionalTopology.ListedGroup.isWalk` whether a list of labels is a walk along the
edges of a complex that is given by a list. The walks are the official edge paths in this complex.
-/

open LowDimensionalTopology.ListedGroup

namespace Published3.Links.ListedWalks

open SimplicialComplex ListedRelators

/-- Consecutive labels of a list lie in one member exactly when they are the ends of an edge. -/
theorem all_zip_tail_iff (c : ℕ × List (List ℕ)) (l : List ℕ) :
    ((l.zip l.tail).all fun p => decide (SameMember c p.1 p.2)) ↔
      l.IsChain fun a b => ∃ s ∈ listComplex c, a ∈ s ∧ b ∈ s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.isChain_cons_cons, ← ih, exists_mem_listComplex_iff]
      simp

/-- **The walks from `a` to `b`** are the edge paths from `a` to `b`. -/
theorem isWalk_iff_isEdgePath (c : ℕ × List (List ℕ)) (a b : ℕ) (l : List ℕ) :
    isWalk c a b l ↔ IsEdgePath (listComplex c) a b l := by
  have h : SameMember c a a ↔ {a} ∈ (listComplex c).faces := by
    rw [← exists_mem_listComplex_iff]
    exact ⟨fun ⟨s, hs, ha, _⟩ => (listComplex c).isRelLowerSet_faces hs |>.2
      (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a),
      fun h => ⟨{a}, h, Finset.mem_singleton_self a, Finset.mem_singleton_self a⟩⟩
  change _ ↔ _ ∧ _ ∧ _ ∧ l.IsChain fun a b => ∃ s ∈ listComplex c, a ∈ s ∧ b ∈ s
  rw [← all_zip_tail_iff, ← h]
  simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq]
  tauto

end Published3.Links.ListedWalks
