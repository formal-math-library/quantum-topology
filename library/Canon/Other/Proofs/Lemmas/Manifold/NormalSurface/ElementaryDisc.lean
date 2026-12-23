import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Manifold.NormalSurface
import Mathlib.Analysis.Convex.PathConnected

/-!
# Elementary discs

An elementary disc is compact, connected, leaves at most one arc on each face, and crosses
exactly the edges whose ends its type separates.
-/

open Set Topology

namespace Canon.Triangulation

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}

/-- A simplex of dimension `k` has `k + 1` vertices. -/
theorem card_of_mem_simplicesOfDim {k : ℕ} {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.simplicesOfDim k) : s.card = k + 1 := by
  classical
  simpa using ((Finset.mem_filter.1 hs).2).2

/-- An elementary disc lies in its tetrahedron. -/
theorem IsElementaryDisc.subset {d : T.NormalDiscType} {E : Set (Fin T.numVertices → ℝ)}
    (hE : T.IsElementaryDisc d E) : E ⊆ closedSimplex d.tetrahedron := by
  obtain ⟨h, -, rfl⟩ := hE
  rintro - ⟨x, -, rfl⟩
  exact (h x).2

/-- An elementary disc is closed. -/
theorem IsElementaryDisc.isClosed {d : T.NormalDiscType} {E : Set (Fin T.numVertices → ℝ)}
    (hE : T.IsElementaryDisc d E) : IsClosed E := by
  obtain ⟨h, -, rfl⟩ := hE
  have := isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ
    (Fin T.numVertices)).of_isClosed_subset (isClosed_closedSimplex d.tetrahedron) fun _ hx ↦ hx.1)
  exact ((isClosed_eq (continuous_finsetSum _ fun v _ ↦ (continuous_apply v).comp
    continuous_subtype_val) continuous_const).isCompact.image
    (continuous_subtype_val.comp h.continuous)).isClosed

/-- An elementary disc crosses an edge exactly when its type separates the two ends. -/
theorem IsElementaryDisc.meets_edge_iff {d : T.NormalDiscType} {E : Set (Fin T.numVertices → ℝ)}
    (hE : T.IsElementaryDisc d E) {a b : Fin T.numVertices} (hab : a ≠ b)
    (ha : a ∈ d.tetrahedron) (hb : b ∈ d.tetrahedron) :
    (E ∩ closedSimplex {a, b}).Nonempty ↔ ¬ (a ∈ d.part ↔ b ∈ d.part) := by
  classical
  have hsub : ({a, b} : Finset _) ⊆ d.tetrahedron :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)
  obtain ⟨h, hh, rfl⟩ := hE
  have hsum : ∀ y : Fin T.numVertices → ℝ, (∀ v ∉ ({a, b} : Finset _), y v = 0) →
      ∀ A : Finset (Fin T.numVertices),
        ∑ v ∈ A, y v = (if a ∈ A then y a else 0) + (if b ∈ A then y b else 0) := by
    intro y hy A
    have : ∀ v, y v = (if v = a then y a else 0) + (if v = b then y b else 0) := fun v ↦ by
      by_cases hva : v = a
      · subst hva
        simp [hab]
      · by_cases hvb : v = b
        · subst hvb
          simp [hva]
        · simp [hva, hvb, hy v]
    rw [Finset.sum_congr rfl fun v _ ↦ this v, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
  constructor
  · rintro ⟨-, ⟨y, hy, rfl⟩, hye⟩
    have hy' := (hh _ hsub y).1 hye
    have h1 := hy'.1.2
    rw [hsum y.1 hy'.2] at h1
    have h2 : ∑ v ∈ d.part, y.1 v = 1 / 2 := hy
    rw [hsum y.1 hy'.2] at h2
    simp only [Finset.mem_univ, if_true] at h1
    intro hiff
    by_cases hA : a ∈ d.part
    · rw [if_pos hA, if_pos (hiff.1 hA)] at h2
      linarith
    · rw [if_neg hA, if_neg (mt hiff.2 hA)] at h2
      norm_num at h2
  · intro hne
    let y : Fin T.numVertices → ℝ := fun v ↦ if v ∈ ({a, b} : Finset _) then 1 / 2 else 0
    have hy0 : ∀ v ∉ ({a, b} : Finset _), y v = 0 := fun v hv ↦ if_neg hv
    have hys : y ∈ closedSimplex ({a, b} : Finset _) :=
      ⟨⟨fun v ↦ by simp only [y]; split <;> norm_num, by
        rw [hsum y hy0]; simp [y]; norm_num⟩, hy0⟩
    let z : closedSimplex d.tetrahedron := ⟨y, closedSimplex_mono hsub hys⟩
    refine ⟨(h z).1, ⟨z, ?_, rfl⟩, (hh _ hsub z).2 hys⟩
    change ∑ v ∈ d.part, y v = 1 / 2
    rw [hsum y hy0]
    by_cases hA : a ∈ d.part <;> by_cases hB : b ∈ d.part <;> simp [hA, hB] at hne ⊢ <;> simp [y]

/-- Some edge has exactly one end cut off. -/
theorem NormalDiscType.exists_separated (d : T.NormalDiscType) :
    ∃ a ∈ d.tetrahedron, ∃ b ∈ d.tetrahedron, a ∈ d.part ∧ b ∉ d.part := by
  obtain ⟨a, ha⟩ : d.part.Nonempty := Finset.card_pos.1 (by
    rcases d.2.2.2 with h | ⟨h, -⟩
    · exact h ▸ Nat.one_pos
    · exact h ▸ Nat.two_pos)
  have hlt : d.part.card < d.tetrahedron.card := by
    have h4 : d.tetrahedron.card = 4 := (card_of_mem_simplicesOfDim d.2.1)
    rcases d.2.2.2 with h | ⟨h, -⟩ <;> · change d.1.2.card < _; omega
  obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨a, d.2.2.1 ha, b, hb, ha, hb'⟩

/-- An elementary disc is non-empty. -/
theorem IsElementaryDisc.nonempty {d : T.NormalDiscType} {E : Set (Fin T.numVertices → ℝ)}
    (hE : T.IsElementaryDisc d E) : E.Nonempty := by
  obtain ⟨a, ha, b, hb, ha', hb'⟩ := NormalDiscType.exists_separated d
  obtain ⟨x, hx, -⟩ := (IsElementaryDisc.meets_edge_iff hE (fun h ↦ hb' (by rwa [← h])) ha hb).2
    (by simp [ha', hb'])
  exact ⟨x, hx⟩

/-- An elementary disc leaves at most one arc on each face. -/
theorem IsElementaryDisc.inter_face_isPreconnected {d : T.NormalDiscType}
    {E : Set (Fin T.numVertices → ℝ)} (hE : T.IsElementaryDisc d E)
    {F : Finset (Fin T.numVertices)} (hF : F ⊆ d.tetrahedron) :
    IsPreconnected (E ∩ closedSimplex F) := by
  obtain ⟨h, hh, rfl⟩ := hE
  have hface : (fun x ↦ (h x).1) '' {x | ∑ v ∈ d.part, x.1 v = 1 / 2} ∩ closedSimplex F =
      (fun x ↦ (h x).1) '' {x | ∑ v ∈ d.part, x.1 v = 1 / 2 ∧ x.1 ∈ closedSimplex F} := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, (hh F hF x).1 hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxF⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hh F hF x).2 hxF⟩
  rw [hface]
  refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp h.continuous).continuousOn
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have hconv : Subtype.val '' {x : closedSimplex d.tetrahedron |
      ∑ v ∈ d.part, x.1 v = 1 / 2 ∧ x.1 ∈ closedSimplex F} =
      {x | x ∈ closedSimplex F ∧ ∑ v ∈ d.part, x v = 1 / 2} := by
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ ⟨hy.2, hy.1⟩,
      fun h ↦ ⟨⟨x, closedSimplex_mono hF h.1⟩, ⟨h.2, h.1⟩, rfl⟩⟩
  rw [hconv]
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦
    ⟨⟨convex_stdSimplex ℝ _ hx.1.1 hy.1.1 ha hb hab, fun v hv ↦ ?_⟩, ?_⟩
  · simp [hx.1.2 v hv, hy.1.2 v hv]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2, ← add_mul, hab, one_mul]

/-- An elementary disc is connected. -/
theorem IsElementaryDisc.isPreconnected {d : T.NormalDiscType} {E : Set (Fin T.numVertices → ℝ)}
    (hE : T.IsElementaryDisc d E) : IsPreconnected E := by
  simpa [inter_eq_left.2 (IsElementaryDisc.subset hE)] using
    IsElementaryDisc.inter_face_isPreconnected hE Subset.rfl

end Canon.Triangulation
