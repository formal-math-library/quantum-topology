import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.ElementaryDisc
import Canon.Other.Proofs.Lemmas.Topology.PreconnectedCover

/-!
# Normal coordinates solve the matching equations

The arcs in which a normal surface meets a face are seen alike from the two tetrahedra at that
face, so the coordinates of a normal surface are lattice points of the normal cone.
-/

open Set Topology

namespace Canon.Triangulation

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}

/-- A disc gives an arc around a corner of a face exactly when it crosses both sides there. -/
theorem NormalDiscType.arc_iff (d : T.NormalDiscType) {F : Finset (Fin T.numVertices)}
    {a : Fin T.numVertices}
    (ha : a ∈ F) :
    d.part ∩ F = {a} ∨ d.part ∩ F = F.erase a ↔
      ∀ b ∈ F, b ≠ a → ¬ (a ∈ d.part ↔ b ∈ d.part) := by
  constructor
  · intro h b hb hba
    rcases h with h | h
    · have h₁ := Finset.ext_iff.1 h a
      have h₂ := Finset.ext_iff.1 h b
      simp only [Finset.mem_inter, ha, hb, and_true, Finset.mem_singleton, hba, iff_false] at h₁ h₂
      simp [h₁, h₂]
    · have h₁ := Finset.ext_iff.1 h a
      have h₂ := Finset.ext_iff.1 h b
      simp only [Finset.mem_inter, ha, hb, and_true, Finset.mem_erase, ne_eq, hba,
        not_false_eq_true] at h₁ h₂
      simp [h₁, h₂]
  · intro h
    by_cases hA : a ∈ d.part
    · refine Or.inl (Finset.ext fun b ↦ ?_)
      simp only [Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun hb ↦ by_contra fun hba ↦ h b hb.2 hba (iff_of_true hA hb.1), ?_⟩
      rintro rfl
      exact ⟨hA, ha⟩
    · refine Or.inr (Finset.ext fun b ↦ ?_)
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun hb ↦ ⟨fun hba ↦ hA (hba ▸ hb.1), hb.2⟩,
        fun hb ↦ ⟨by_contra fun hbp ↦ h b hb.2 hb.1 (iff_of_false hA hbp), hb.2⟩⟩

open Classical in
/-- An arc count counts discs. -/
theorem arcCount_eq_card (v : T.NormalDiscType → ℕ) (s F : Finset (Fin T.numVertices))
    (a : Fin T.numVertices) :
    T.arcCount v s F a = Fintype.card
      (Σ d : {d : T.NormalDiscType //
        d.tetrahedron = s ∧ (d.part ∩ F = {a} ∨ d.part ∩ F = F.erase a)}, Fin (v d.1)) := by
  rw [Fintype.card_sigma, Triangulation.arcCount]
  simp only [Fintype.card_fin]
  refine Finset.sum_subtype _ (fun d ↦ ?_) v
  simp

/-- Discs of one tetrahedron are followed into the other across the common face. -/
theorem IsNormalSurfaceWithCoordinates.arcCount_le {S : Set M} {v : T.NormalDiscType → ℕ}
    (hv : T.IsNormalSurfaceWithCoordinates S v) {s s' F : Finset (Fin T.numVertices)}
    (hs : s ∈ T.simplicesOfDim 3) (hs' : s' ∈ T.simplicesOfDim 3) (hF : F ∈ T.simplicesOfDim 2)
    (hFs : F ⊆ s) (hFs' : F ⊆ s') {a : Fin T.numVertices} (ha : a ∈ F) :
    T.arcCount v s F a ≤ T.arcCount v s' F a := by
  classical
  obtain ⟨E, hE, hdE, hUE⟩ := hv.exists_discs s hs
  obtain ⟨G, hG, hdG, hUG⟩ := hv.exists_discs s' hs'
  let C := closedSimplex F
  let P : T.NormalDiscType → Prop := fun d ↦ d.part ∩ F = {a} ∨ d.part ∩ F = F.erase a
  have hsE : ∀ i, F ⊆ (i : Σ d : {d : T.NormalDiscType // d.tetrahedron = s},
      Fin (v d.1)).1.1.tetrahedron := fun i ↦ hFs.trans i.1.2.ge
  have hsG : ∀ j, F ⊆ (j : Σ d : {d : T.NormalDiscType // d.tetrahedron = s'},
      Fin (v d.1)).1.1.tetrahedron := fun j ↦ hFs'.trans j.1.2.ge
  have hcov : ⋃ i, E i ∩ C = ⋃ j, G j ∩ C := by
    rw [← iUnion_inter, ← iUnion_inter, hUE, hUG, inter_assoc, inter_assoc,
      inter_eq_right.2 (closedSimplex_mono hFs), inter_eq_right.2 (closedSimplex_mono hFs')]
  obtain ⟨b₀, hb₀, hb₀a⟩ := Finset.exists_mem_ne
    (by rw [card_of_mem_simplicesOfDim hF]; decide) a
  have hne : ∀ i, P i.1.1 → (E i ∩ C).Nonempty := fun i hi ↦ by
    obtain ⟨x, hx, hxe⟩ := (IsElementaryDisc.meets_edge_iff (hE i) hb₀a.symm (hsE i ha)
      (hsE i hb₀)).2
      ((NormalDiscType.arc_iff _ ha).1 hi b₀ hb₀ hb₀a)
    exact ⟨x, hx, closedSimplex_mono
      (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb₀)) hxe⟩
  have hdC : ∀ {ι : Type} {A : ι → Set (Fin T.numVertices → ℝ)},
      (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
      Pairwise fun i j ↦ Disjoint (A i ∩ C) (A j ∩ C) :=
    fun hA i j hij ↦ (hA hij).mono inter_subset_left inter_subset_left
  let ι : (Σ d : {d : T.NormalDiscType // d.tetrahedron = s ∧ P d}, Fin (v d.1)) →
      Σ d : {d : T.NormalDiscType // d.tetrahedron = s}, Fin (v d.1) :=
    fun i ↦ ⟨⟨i.1.1, i.1.2.1⟩, i.2⟩
  have hnext : ∀ i, ∃ j, P j.1.1 ∧ E (ι i) ∩ C ⊆ G j ∩ C := fun i ↦ by
    obtain ⟨j, hj⟩ := IsPreconnected.exists_subset_of_closed_cover
      (IsElementaryDisc.inter_face_isPreconnected (hE _) (hsE (ι i)))
      (hne (ι i) i.1.2.2)
      (fun j ↦ (IsElementaryDisc.isClosed (hG j)).inter (isClosed_closedSimplex F)) (hdC hdG)
      ((subset_iUnion (fun k ↦ E k ∩ C) (ι i)).trans hcov.subset)
    refine ⟨j, (NormalDiscType.arc_iff _ ha).2 fun b hb hba ↦ ?_, hj⟩
    obtain ⟨x, hx, hxe⟩ := (IsElementaryDisc.meets_edge_iff (hE (ι i)) hba.symm
      (hsE (ι i) ha) (hsE (ι i) hb)).2 ((NormalDiscType.arc_iff _ ha).1 i.1.2.2 b hb hba)
    exact (IsElementaryDisc.meets_edge_iff (hG j) hba.symm (hsG j ha) (hsG j hb)).1
      ⟨x, (hj ⟨hx, closedSimplex_mono
        (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)) hxe⟩).1, hxe⟩
  choose φ hPφ hφ using hnext
  have hinj : Function.Injective φ := fun m n h ↦ by
    obtain ⟨k, hk⟩ := IsPreconnected.exists_subset_of_closed_cover
      (IsElementaryDisc.inter_face_isPreconnected (hG (φ m)) (hsG (φ m)))
      ((hne (ι m) m.1.2.2).mono (hφ m))
      (fun k ↦ (IsElementaryDisc.isClosed (hE k)).inter (isClosed_closedSimplex F)) (hdC hdE)
      ((subset_iUnion (fun l ↦ G l ∩ C) (φ m)).trans hcov.symm.subset)
    have eq_k : ∀ l, φ l = φ m → ι l = k := fun l hl ↦ by_contra fun hlk ↦ by
      obtain ⟨x, hx⟩ := hne (ι l) l.1.2.2
      exact Set.disjoint_left.1 (hdC hdE hlk) hx (hk (hl ▸ hφ l hx))
    have hmn : ι m = ι n := (eq_k m rfl).trans (eq_k n h.symm).symm
    obtain ⟨⟨d, hd⟩, k₁⟩ := m
    obtain ⟨⟨d', hd'⟩, k₂⟩ := n
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 hmn
    obtain rfl : d = d' := congrArg Subtype.val h₁
    exact Sigma.ext rfl h₂
  rw [arcCount_eq_card, arcCount_eq_card]
  refine Fintype.card_le_of_injective
    (fun i ↦ ⟨⟨(φ i).1.1, (φ i).1.2, hPφ i⟩, (φ i).2⟩) fun m n h ↦ hinj ?_
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
  exact Sigma.ext (Subtype.ext (congrArg (fun d ↦ d.1) h₁)) h₂

/-- Normal coordinates satisfy the matching equations. -/
theorem IsNormalSurfaceWithCoordinates.satisfiesMatchingEquations {S : Set M}
    {v : T.NormalDiscType → ℕ}
    (hv : T.IsNormalSurfaceWithCoordinates S v) : T.SatisfiesMatchingEquations v :=
  fun _ hs _ hs' _ hF hFs hFs' _ ha ↦
    le_antisymm (IsNormalSurfaceWithCoordinates.arcCount_le hv hs hs' hF hFs hFs' ha)
      (IsNormalSurfaceWithCoordinates.arcCount_le hv hs' hs hF hFs' hFs ha)

/-- So they are lattice points of the normal cone. -/
theorem IsNormalSurfaceWithCoordinates.mem_normalCone {S : Set M} {v : T.NormalDiscType → ℕ}
    (hv : T.IsNormalSurfaceWithCoordinates S v) : (fun d ↦ (v d : ℝ)) ∈ T.normalCone := by
  refine ⟨fun d ↦ Nat.cast_nonneg _, fun s hs s' hs' F hF hFs hFs' a ha ↦ ?_⟩
  have h := congrArg (fun n : ℕ ↦ (n : ℝ))
    (IsNormalSurfaceWithCoordinates.satisfiesMatchingEquations hv s hs s' hs' F hF hFs hFs' a ha)
  simpa [Triangulation.arcCount] using h

end Canon.Triangulation
