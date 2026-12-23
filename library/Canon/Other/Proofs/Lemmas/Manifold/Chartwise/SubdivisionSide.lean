import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SimplexHeight
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Thickening

/-!
# The two thickened graphs of a subdivided complex

The vertices of the first subdivision which stand for faces of `k` or `k + 1` vertices span a
graph, with an edge for each pair of nested ones. The height is one less their coordinates, the
open stars are where their coordinates are positive, and along an edge the progress is the share
of its second end. Given coordinates for the tubes and connected levels this is a thickened graph;
the cases `k = 1` and `k = 3` are dual.

## Main definitions and results

* `Canon.sideThickening`
* `Canon.sideHeight_three`
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) {k : ℕ}
  {s t : Finset E} {x : K.space}

/-- The faces of `k` or `k + 1` vertices. -/
def sideFaces (k : ℕ) : Finset (Finset E) :=
  hK.toFinset.filter fun s ↦ s.card = k ∨ s.card = k + 1

omit [FiniteDimensional ℝ E] [DecidableEq E] in
theorem mem_sideFaces : s ∈ sideFaces hK k ↔ s ∈ K.faces ∧ (s.card = k ∨ s.card = k + 1) := by
  simp [sideFaces]

/-- The nested pairs of faces of `k` and `k + 1` vertices. -/
def sideEdges (k : ℕ) : Finset (Finset E × Finset E) :=
  (sideFaces hK k ×ˢ sideFaces hK k).filter fun q ↦ q.1 ⊂ q.2

omit [FiniteDimensional ℝ E] in
theorem mem_sideEdges {q : Finset E × Finset E} :
    q ∈ sideEdges hK k ↔ q.1 ∈ sideFaces hK k ∧ q.2 ∈ sideFaces hK k ∧ q.1 ⊂ q.2 := by
  simp [sideEdges, and_assoc]

omit [FiniteDimensional ℝ E] in
theorem card_of_mem_sideEdges {q : Finset E × Finset E} (hq : q ∈ sideEdges hK k) :
    q.1.card = k ∧ q.2.card = k + 1 := by
  obtain ⟨h₁, h₂, h⟩ := (mem_sideEdges hK).1 hq
  have := Finset.card_lt_card h
  rcases ((mem_sideFaces hK).1 h₁).2 with h₁ | h₁ <;>
    rcases ((mem_sideFaces hK).1 h₂).2 with h₂ | h₂ <;> omega

/-- One less the weights of the faces on a side. -/
def sideHeight (k : ℕ) : C(K.space, ℝ) where
  toFun x := 1 - ∑ s ∈ sideFaces hK k, faceWeight hK s x
  continuous_toFun :=
    continuous_const.sub (continuous_finsetSum _ fun s _ ↦ continuous_faceWeight hK s)

theorem sideHeight_apply (k : ℕ) (x : K.space) :
    sideHeight hK k x = 1 - ∑ s ∈ sideFaces hK k, faceWeight hK s x :=
  rfl

/-- The open star of a face in the first subdivision. -/
def faceStar (s : Finset E) : Set K.space :=
  {x | 0 < faceWeight hK s x}

theorem isOpen_faceStar (s : Finset E) : IsOpen (faceStar hK s) :=
  isOpen_lt continuous_const (continuous_faceWeight hK s)

/-- The share of the second of two faces in their weight. -/
def faceProgress (s t : Finset E) (x : K.space) : ℝ :=
  faceWeight hK t x / (faceWeight hK s x + faceWeight hK t x)

theorem continuousOn_faceProgress (s t : Finset E) :
    ContinuousOn (faceProgress hK s t) (faceStar hK s ∪ faceStar hK t) := by
  refine (continuous_faceWeight hK t).continuousOn.div
    ((continuous_faceWeight hK s).add (continuous_faceWeight hK t)).continuousOn fun x hx ↦ ?_
  rcases hx with hx | hx
  · exact (add_pos_of_pos_of_nonneg hx (faceWeight_nonneg hK)).ne'
  · exact (add_pos_of_nonneg_of_pos (faceWeight_nonneg hK) hx).ne'

omit [FiniteDimensional ℝ E] in
theorem eq_zero_of_notMem_faceStar (hx : x ∉ faceStar hK s) : faceWeight hK s x = 0 :=
  le_antisymm (not_lt.1 hx) (faceWeight_nonneg hK)

omit [FiniteDimensional ℝ E] in
/-- Two faces of one side whose stars meet are equal or an edge. -/
theorem eq_or_mem_sideEdges (hs : s ∈ sideFaces hK k) (ht : t ∈ sideFaces hK k)
    (hxs : x ∈ faceStar hK s) (hxt : x ∈ faceStar hK t) :
    s = t ∨ (s, t) ∈ sideEdges hK k ∨ (t, s) ∈ sideEdges hK k := by
  rcases eq_or_ne s t with h | h
  · exact Or.inl h
  rcases subset_or_subset_of_faceWeight_pos hK ((mem_sideFaces hK).1 hs).1
    ((mem_sideFaces hK).1 ht).1 hxs hxt with h' | h'
  · exact Or.inr (Or.inl ((mem_sideEdges hK).2 ⟨hs, ht, h'.ssubset_of_ne h⟩))
  · exact Or.inr (Or.inr ((mem_sideEdges hK).2 ⟨ht, hs, h'.ssubset_of_ne h.symm⟩))

variable (hpure : ∀ r ∈ K.faces, ∃ q ∈ topFaces hK 3, r ⊆ q)
include hpure

omit [FiniteDimensional ℝ E] in
theorem sum_sideFaces_le_one (k : ℕ) (x : K.space) :
    ∑ s ∈ sideFaces hK k, faceWeight hK s x ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
    faceWeight_nonneg hK).trans_eq (sum_faceWeight hK hpure x.2)

/-- The two sides take up all the weight. -/
theorem sideHeight_three (x : K.space) : sideHeight hK 3 x = 1 - sideHeight hK 1 x := by
  have h : sideFaces hK 3 = hK.toFinset.filter fun s ↦ ¬(s.card = 1 ∨ s.card = 1 + 1) := by
    refine Finset.filter_congr fun s hs ↦ ?_
    obtain ⟨q, hq, hsq⟩ := hpure s (hK.mem_toFinset.1 hs)
    have h₁ := (Finset.card_le_card hsq).trans_eq ((mem_topFaces hK).1 hq).2
    have h₂ := (K.nonempty_of_mem_faces (hK.mem_toFinset.1 hs)).card_pos
    omega
  rw [sideHeight_apply, sideHeight_apply, ← sum_faceWeight hK hpure x.2, h,
    ← Finset.sum_filter_add_sum_filter_not hK.toFinset fun s ↦ s.card = 1 ∨ s.card = 1 + 1]
  change _ = _ - (_ - ∑ s ∈ hK.toFinset.filter _, _)
  ring

variable (k)
  (hlevel : ∀ s ∈ sideFaces hK k, IsPathConnected (faceStar hK s ∩ sideHeight hK k ⁻¹' {1 / 2}))
  (htube : ∀ q ∈ sideEdges hK k,
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) K.space,
      Φ.source = ball 0 1 ×ˢ Ioo 0 1 ∧ Φ.target = faceStar hK q.1 ∩ faceStar hK q.2 ∧
      ∀ p ∈ Φ.source, sideHeight hK k (Φ p) = ‖p.1‖ ∧ faceProgress hK q.1 q.2 (Φ p) = p.2)

/-- The thickened graph of a side. -/
def sideThickening : GraphThickening K.space where
  height := sideHeight hK k
  height_mem x := by
    refine ⟨sub_nonneg.2 (sum_sideFaces_le_one hK hpure k x), sub_le_self _ ?_⟩
    exact Finset.sum_nonneg fun _ _ ↦ faceWeight_nonneg hK
  nodeCount := (sideFaces hK k).card
  edgeCount := (sideEdges hK k).card
  src i := (sideFaces hK k).equivFin
    ⟨_, ((mem_sideEdges hK).1 ((sideEdges hK k).equivFin.symm i).2).1⟩
  tgt i := (sideFaces hK k).equivFin
    ⟨_, ((mem_sideEdges hK).1 ((sideEdges hK k).equivFin.symm i).2).2.1⟩
  src_ne_tgt i h := ((mem_sideEdges hK).1 ((sideEdges hK k).equivFin.symm i).2).2.2.ne
    (congrArg Subtype.val ((sideFaces hK k).equivFin.injective h))
  ends_injective i j h := by
    have hi := ((mem_sideEdges hK).1 ((sideEdges hK k).equivFin.symm i).2).2.2
    have hj := ((mem_sideEdges hK).1 ((sideEdges hK k).equivFin.symm j).2).2.2
    rcases pair_eq_pair_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at h₁ h₂
    · exact (sideEdges hK k).equivFin.symm.injective (Subtype.ext (Prod.ext h₁ h₂))
    · exact absurd (hi.trans (h₂ ▸ h₁ ▸ hj)) (lt_irrefl _)
  star v := faceStar hK ((sideFaces hK k).equivFin.symm v)
  isOpen_star v := isOpen_faceStar hK _
  iUnion_star := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_Iio, sideHeight_apply, sub_lt_self_iff]
    rw [Finset.sum_pos_iff_of_nonneg fun _ _ ↦ faceWeight_nonneg hK]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨_, ((sideFaces hK k).equivFin.symm v).2, hv⟩,
      fun ⟨s, hs, h⟩ ↦ ⟨(sideFaces hK k).equivFin ⟨s, hs⟩, by simpa [faceStar] using h⟩⟩
  isPathConnected_level v := hlevel _ ((sideFaces hK k).equivFin.symm v).2
  tube i := (htube _ ((sideEdges hK k).equivFin.symm i).2).choose
  source_tube i := (htube _ ((sideEdges hK k).equivFin.symm i).2).choose_spec.1
  height_tube i p hp := ((htube _ ((sideEdges hK k).equivFin.symm i).2).choose_spec.2.2 p hp).1
  star_inter v w hvw x := by
    simp only [(htube _ ((sideEdges hK k).equivFin.symm _).2).choose_spec.2.1]
    constructor
    · rintro ⟨hv, hw⟩
      rcases eq_or_mem_sideEdges hK ((sideFaces hK k).equivFin.symm v).2
        ((sideFaces hK k).equivFin.symm w).2 hv hw with h | h | h
      · exact absurd ((sideFaces hK k).equivFin.symm.injective (Subtype.ext h)) hvw
      · exact ⟨(sideEdges hK k).equivFin ⟨_, h⟩, by simp, by simp [hv, hw]⟩
      · exact ⟨(sideEdges hK k).equivFin ⟨_, h⟩, by simp [pair_comm], by simp [hv, hw]⟩
    · rintro ⟨i, h, h₁, h₂⟩
      rcases pair_eq_pair_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simpa using h₁, by simpa using h₂⟩
      · exact ⟨by simpa using h₂, by simpa using h₁⟩
  disjoint_tube i j hij := by
    simp only [(htube _ ((sideEdges hK k).equivFin.symm _).2).choose_spec.2.1, disjoint_left]
    rintro x ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩
    set qi := ((sideEdges hK k).equivFin.symm i).1
    set qj := ((sideEdges hK k).equivFin.symm j).1
    have hqi : qi ∈ sideEdges hK k := ((sideEdges hK k).equivFin.symm i).2
    have hqj : qj ∈ sideEdges hK k := ((sideEdges hK k).equivFin.symm j).2
    have key : ∀ s t : Finset E, s ∈ sideFaces hK k → t ∈ sideFaces hK k → s.card = t.card →
        x ∈ faceStar hK s → x ∈ faceStar hK t → s = t := by
      intro s t hs ht hc hxs hxt
      rcases eq_or_mem_sideEdges hK hs ht hxs hxt with h | h | h
      · exact h
      all_goals have := card_of_mem_sideEdges hK h; simp only at this; omega
    obtain ⟨a₁, a₂⟩ := card_of_mem_sideEdges hK hqi
    obtain ⟨b₁, b₂⟩ := card_of_mem_sideEdges hK hqj
    obtain ⟨m₁, m₂, -⟩ := (mem_sideEdges hK).1 hqi
    obtain ⟨n₁, n₂, -⟩ := (mem_sideEdges hK).1 hqj
    exact hij ((sideEdges hK k).equivFin.symm.injective (Subtype.ext (Prod.ext
      (key _ _ m₁ n₁ (a₁.trans b₁.symm) hi₁ hj₁) (key _ _ m₂ n₂ (a₂.trans b₂.symm) hi₂ hj₂))))
  progress i := faceProgress hK ((sideEdges hK k).equivFin.symm i).1.1
    ((sideEdges hK k).equivFin.symm i).1.2
  continuousOn_progress i := by
    simpa using continuousOn_faceProgress hK _ _
  progress_tube i p hp := ((htube _ ((sideEdges hK k).equivFin.symm i).2).choose_spec.2.2 p hp).2
  progress_src i x hx := by
    simp only [Equiv.symm_apply_apply,
      (htube _ ((sideEdges hK k).equivFin.symm _).2).choose_spec.2.1] at hx
    simp [faceProgress, eq_zero_of_notMem_faceStar hK fun h ↦ hx.2 ⟨hx.1, h⟩]
  progress_tgt i x hx := by
    simp only [Equiv.symm_apply_apply,
      (htube _ ((sideEdges hK k).equivFin.symm _).2).choose_spec.2.1] at hx
    simp [faceProgress, eq_zero_of_notMem_faceStar hK fun h ↦ hx.2 ⟨h, hx.1⟩,
      (show 0 < faceWeight hK _ x from hx.1).ne']

@[simp]
theorem sideThickening_height :
    (sideThickening hK k hpure hlevel htube).height = sideHeight hK k :=
  rfl

end Canon
