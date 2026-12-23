import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Levels
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.Basic

/-!
# The regions of the level set of a four-dimensional complex

In barycentric coordinates the level set of height `c` splits by the drop: where it is at most `d`
lie the parts inside the top simplices, where it is at least `d` one part over each triangle,
inside which the three coordinates of the triangle lead. Two parts inside top simplices meet in
the part over their common face, which has at least four vertices; parts over two triangles are
apart.

## Main definitions

* `Canon.CraneYetter.levelSet`: the points of height `c`;
* `Canon.CraneYetter.simplexPiece`: those of drop at most `d` carried by a given simplex;
* `Canon.CraneYetter.triangleTorus`: those at which a given triangle leads by `d`.

## Main results

* `Canon.CraneYetter.levelSet_eq_union`;
* `Canon.CraneYetter.simplexPiece_inter`, `four_le_card_of_mem_simplexPiece`;
* `Canon.CraneYetter.disjoint_triangleTorus`;
* `Canon.CraneYetter.mem_simplexPiece_iff_of_mem_triangleTorus`.
-/

open Set

noncomputable section

namespace Canon.CraneYetter

open PLSmoothing (positiveSupport mem_positiveSupport positiveSupport_mem_faces nonneg_of_mem
  sum_eq_one_of_mem eq_zero_of_notMem_positiveSupport)

variable {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

/-- The points of height `c`. -/
def levelSet (c : ℝ) : Set (V → ℝ) := {x | x ∈ geometricRealization K ∧ height x = c}

/-- The points of height `c` and drop at most `d` carried by the vertices `f`. -/
def simplexPiece (c d : ℝ) (f : Finset V) : Set (V → ℝ) :=
  {x | x ∈ levelSet K c ∧ drop x ≤ d ∧ ∀ v ∉ f, x v = 0}

/-- The points of height `c` at which the coordinates on `s` lead all others by `d`. -/
def triangleTorus (c d : ℝ) (s : Finset V) : Set (V → ℝ) :=
  {x | x ∈ levelSet K c ∧ ∀ p ∈ s, ∀ v ∉ s, x v + d ≤ x p}

variable {K} {c d : ℝ}

/-- The level set is compact. -/
theorem isCompact_levelSet (c : ℝ) : IsCompact (levelSet K c) := by
  have hK : IsCompact (geometricRealization K) := (toFinite _).isCompact_biUnion fun f _ =>
    (isCompact_stdSimplex ℝ V).of_isClosed_subset (isClosed_closedSimplex f) fun _ h => h.1
  exact hK.inter_right (isClosed_eq continuous_height continuous_const)

/-- A part inside a simplex is compact. -/
theorem isCompact_simplexPiece (c d : ℝ) (f : Finset V) : IsCompact (simplexPiece K c d f) := by
  refine (isCompact_levelSet c).of_isClosed_subset ?_ fun _ h => h.1
  have : IsClosed {x : V → ℝ | drop x ≤ d ∧ ∀ v ∉ f, x v = 0} := by
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_drop continuous_const).inter
      (isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const)
  exact (isCompact_levelSet c).isClosed.inter this

/-- A part inside a simplex grows with the simplex. -/
theorem simplexPiece_mono {f g : Finset V} (h : f ⊆ g) :
    simplexPiece K c d f ⊆ simplexPiece K c d g :=
  fun _ hx => ⟨hx.1, hx.2.1, fun v hv => hx.2.2 v fun hf => hv (h hf)⟩

/-- Two parts inside simplices meet in the part of the common face. -/
theorem simplexPiece_inter [DecidableEq V] (f g : Finset V) :
    simplexPiece K c d f ∩ simplexPiece K c d g = simplexPiece K c d (f ∩ g) := by
  refine Subset.antisymm (fun x hx => ⟨hx.1.1, hx.1.2.1, fun v hv => ?_⟩)
    (subset_inter (simplexPiece_mono Finset.inter_subset_left)
      (simplexPiece_mono Finset.inter_subset_right))
  by_cases hvf : v ∈ f
  · exact hx.2.2.2 v fun hvg => hv (Finset.mem_inter.2 ⟨hvf, hvg⟩)
  · exact hx.1.2.2 v hvf

/-- A point carried by three vertices with height `c` has drop `(1 - c) / 3`. -/
theorem drop_eq_of_support [DecidableEq V] (hV : 4 ≤ Fintype.card V) {x : V → ℝ}
    (hx : x ∈ levelSet K c) {s : Finset V} (hs : s.card = 3) (h0 : ∀ v ∉ s, x v = 0) :
    drop x = (1 - c) / 3 := by
  have hnn := nonneg_of_mem hx.1
  have hle : ∀ u, u ∉ s → ∀ i ∈ s, x u ≤ x i := fun u hu i _ => (h0 u hu).le.trans (hnn i)
  have h3 : ranked 3 x = 0 := by
    refine le_antisymm ((ranked_le_iff hV).2 fun t ht => ?_) ?_
    · obtain ⟨u, hu, hus⟩ := Finset.not_subset.1 fun hsub : t ⊆ s => by
        have := Finset.card_le_card hsub
        omega
      exact ⟨u, hu, (h0 u hus).le⟩
    · obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset V)) (n := 4) (by simpa using hV)
      exact (le_ranked_iff hV).2 ⟨t, ht, fun i _ => hnn i⟩
  have hsum : ∑ i ∈ s, x i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ s) fun v _ hv => h0 v hv, sum_eq_one_of_mem hx.1]
  have hheight := height_eq_of_top hs hle
  rw [hx.2, hsum] at hheight
  rw [drop, h3]
  linarith

/-- A part inside a simplex misses the faces with at most three vertices. -/
theorem four_le_card_of_mem_simplexPiece [DecidableEq V] (hV : 4 ≤ Fintype.card V)
    (hcd : 3 * d + c < 1) {f : Finset V} {x : V → ℝ} (hx : x ∈ simplexPiece K c d f) :
    4 ≤ f.card := by
  by_contra hf
  obtain ⟨s, hfs, -, hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ f)
    (show f.card ≤ 3 by omega) (show 3 ≤ (Finset.univ : Finset V).card by
      rw [Finset.card_univ]; omega)
  have := drop_eq_of_support hV hx.1 hs fun v hv => hx.2.2 v fun h => hv (hfs h)
  linarith [hx.2.1]

/-- Parts over two triangles are apart. -/
theorem disjoint_triangleTorus (hd : 0 < d) {s t : Finset V} (hs : s.card = 3) (ht : t.card = 3)
    (hst : s ≠ t) : Disjoint (triangleTorus K c d s) (triangleTorus K c d t) := by
  refine disjoint_left.2 fun x hxs hxt => ?_
  obtain ⟨p, hp, hpt⟩ := Finset.not_subset.1 fun h =>
    hst (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨q, hq, hqs⟩ := Finset.not_subset.1 fun h =>
    hst (Finset.eq_of_subset_of_card_le h (by omega)).symm
  linarith [hxs.2 p hp q hqs, hxt.2 q hq p hpt]

/-- The drop over a triangle is at least `d`. -/
theorem le_drop_of_mem_triangleTorus (hV : 4 ≤ Fintype.card V) {s : Finset V} (hs : s.card = 3)
    {x : V → ℝ} (hx : x ∈ triangleTorus K c d s) : d ≤ drop x :=
  (le_drop_iff hV).2 ⟨s, hs, fun u hu i hi => hx.2 i hi u hu⟩

/-- A part over a triangle meets a part inside a simplex where its drop is exactly `d` and the
point is carried by the simplex. -/
theorem mem_simplexPiece_iff_of_mem_triangleTorus (hV : 4 ≤ Fintype.card V) {s f : Finset V}
    (hs : s.card = 3) {x : V → ℝ} (hx : x ∈ triangleTorus K c d s) :
    x ∈ simplexPiece K c d f ↔ drop x = d ∧ ∀ v ∉ f, x v = 0 :=
  ⟨fun h => ⟨h.2.1.antisymm (le_drop_of_mem_triangleTorus hV hs hx), h.2.2⟩,
    fun h => ⟨hx.1, h.1.le, h.2⟩⟩

/-- Where every face lies in one with five vertices, the level set is covered by the parts inside
these and the parts over the triangles. -/
theorem levelSet_eq_union (hV : 4 ≤ Fintype.card V) (hd : 0 < d)
    (hpure : ∀ g ∈ K.faces, ∃ f ∈ K.faces, g ⊆ f ∧ f.card = 5) :
    levelSet K c = (⋃ f ∈ {f ∈ K.faces | f.card = 5}, simplexPiece K c d f) ∪
      ⋃ s ∈ {s ∈ K.faces | s.card = 3}, triangleTorus K c d s := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (iUnion₂_subset fun _ _ _ h => h.1)
    (iUnion₂_subset fun _ _ _ h => h.1))
  have hsupp := positiveSupport_mem_faces hx.1
  rcases le_total (drop x) d with h | h
  · obtain ⟨f, hf, hsub, hcard⟩ := hpure _ hsupp
    exact Or.inl (mem_iUnion₂.2 ⟨f, ⟨hf, hcard⟩, hx, h,
      fun v hv => eq_zero_of_notMem_positiveSupport hx.1 fun hm => hv (hsub hm)⟩)
  · obtain ⟨s, hs, hlead⟩ := (le_drop_iff hV).1 h
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := s) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
    have hsub : s ⊆ positiveSupport x := fun i hi => mem_positiveSupport.2 (by
      linarith [hlead u hu i hi, nonneg_of_mem hx.1 u])
    refine Or.inr (mem_iUnion₂.2 ⟨s, ⟨?_, hs⟩, hx, fun p hp v hv => hlead v hv p hp⟩)
    exact (K.isRelLowerSet_faces hsupp).2 hsub (Finset.card_pos.1 (hs ▸ by norm_num))

end Canon.CraneYetter
