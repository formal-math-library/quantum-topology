import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Chamber
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.PieceSets

/-!
# The three pieces as complements of open cells

Each piece consists of the points outside the interiors of the cells along which it is glued: the
pieces are closed and cover all other points, and in a chamber every point of a piece that lies in
a cell is approached along a segment from outside.

## Main results

* `Canon.ChainMail.mem_firstPiece_iff`, `mem_secondPiece_iff`, `mem_thirdPiece_iff`
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Canon.ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}
  {L : SpatialFramedLink}

/-- A point approached along a segment of a chamber from outside a set is not in its interior. -/
theorem notMem_interior_of_segment {t : T.Simplex 3} {σ : Equiv.Perm (Fin 4)} {C : Set (Space T)}
    {a : chamber} {b : Fin 4 → ℝ} (hb : b ∈ chamber)
    (h : ∀ r : ℝ, 0 < r → r < 1 → ∀ c : chamber, c.1 = (1 - r) • a.1 + r • b →
      chamberMap t σ c ∉ C) :
    chamberMap t σ a ∉ interior C := fun ha => by
  let γ : Icc (0 : ℝ) 1 → chamber := fun r => ⟨(1 - (r : ℝ)) • a.1 + (r : ℝ) • b,
    convex_chamber a.2 hb (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel 1 (r : ℝ))⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (f := fun r : Icc (0 : ℝ) 1 => (1 - (r : ℝ)) • a.1 + (r : ℝ) • b)
      ?_ _
    fun_prop
  have h0 : γ ⟨0, by norm_num⟩ = a := Subtype.ext (by simp [γ])
  have hopen : IsOpen (chamberMap t σ ∘ γ ⁻¹' interior C) :=
    isOpen_interior.preimage ((map_continuous _).comp hγ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen ⟨0, by norm_num⟩
    (show chamberMap t σ (γ _) ∈ interior C by rwa [h0])
  set r : ℝ := min (ε / 2) (1 / 2)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine h r hr hr1 (γ ⟨r, hr.le, hr1.le⟩) rfl (interior_subset (s := C) (hball ?_))
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr]
  exact (min_le_left _ _).trans_lt (by linarith)

/-- Of a closed set and finitely many disjoint closed sets which cover what it misses, a point
outside the first is interior to one of the others. -/
theorem exists_mem_interior_of_notMem {X ι : Type*} [TopologicalSpace X] [Finite ι] {A : Set X}
    {C : ι → Set X} (hA : IsClosed A) (hC : ∀ i, IsClosed (C i))
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (hcov : Aᶜ ⊆ ⋃ i, C i) {x : X} (hx : x ∉ A) :
    ∃ i, x ∈ interior (C i) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
  refine ⟨i, interior_maximal (t := Aᶜ ∩ ⋂ j : {j // j ≠ i}, (C j)ᶜ) ?_ ?_ ⟨hx, ?_⟩⟩
  · rintro y ⟨hy, hy'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hy)
    by_contra hne
    exact mem_iInter.1 hy' ⟨j, fun e => hne (e ▸ hj)⟩ hj
  · exact hA.isOpen_compl.inter (isOpen_iInter_of_finite fun j => (hC _).isOpen_compl)
  · exact mem_iInter.2 fun j hj => disjoint_left.1 (hd _ _ j.2) hj hi

/-- The handle of a ring is closed. -/
theorem isClosed_ringHandle (c : T.Simplex 1 ⊕ T.Simplex 2) : IsClosed (ringHandle T c) := by
  rcases c with e | s
  · show IsClosed (highSet T (1 / 2) ∩ edgeSide T e)
    refine (isClosed_highSet _).inter ?_
    simp only [edgeSide, ofPred_and, ofPred_forall]
    exact (isClosed_le (((continuous_coord _).sub (continuous_coord _)).abs) continuous_const).inter
      (isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun i => isClosed_le (continuous_coord _) (continuous_coord _))
  · show IsClosed (lowSet T (2 / 5) ∩ triangleSide T (3 / 32) s)
    refine (isClosed_lowSet _).inter ?_
    simp only [triangleSide, ofPred_forall, ofPred_and]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      (isClosed_le (continuous_coord _) continuous_const).inter
        (isClosed_iInter fun i => isClosed_le (continuous_coord _) (continuous_coord _))

/-- The two ends of an edge have positive coordinates on its handle. -/
theorem pos_of_mem_handle_inl {e : T.Simplex 1} {x : Space T}
    (hx : x ∈ handle T (Sum.inl e)) : 0 < x.1 (e 0) ∧ 0 < x.1 (e 1) := by
  obtain ⟨-, hd, hle⟩ := hx
  obtain ⟨hd₁, hd₂⟩ := abs_le.1 hd
  have key : ∀ i, 0 < x.1 (e i) := fun i => by
    by_contra hc
    have h0 : x.1 (e i) = 0 := le_antisymm (not_lt.1 hc) (coord_nonneg x _)
    have hz : ∀ u, u ≠ e 0 → u ≠ e 1 → x.1 u = 0 := fun u h₀ h₁ =>
      le_antisymm (h0 ▸ hle u h₀ h₁ i) (coord_nonneg x u)
    have hne : e 0 ≠ e 1 := fun h => zero_ne_one (e.injective h)
    have hs : x.1 (e 0) + x.1 (e 1) = 1 := by
      rw [← Finset.sum_pair hne, ← sum_coord x]
      exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        exact hz u hu.1 hu.2
    fin_cases i <;> simp at h0 <;> linarith
  exact ⟨key 0, key 1⟩

variable {t : T.Simplex 3} {σ : Equiv.Perm (Fin 4)} {a : chamber}

/-- On the handle of an edge the first of the list leads by at most `1/4`. -/
theorem lead_le_of_mem_handle_inl {e : T.Simplex 1}
    (h : chamberMap t σ a ∈ handle T (Sum.inl e)) : a.1 0 ≤ a.1 1 + 1 / 4 := by
  obtain ⟨-, hd, hle⟩ := h
  obtain ⟨hd₁, hd₂⟩ := abs_le.1 hd
  have hmax : ∀ u, (chamberMap t σ a).1 u ≤
      max ((chamberMap t σ a).1 (e 0)) ((chamberMap t σ a).1 (e 1)) := fun u => by
    rcases eq_or_ne u (e 0) with rfl | h₀
    · exact le_max_left _ _
    rcases eq_or_ne u (e 1) with rfl | h₁
    · exact le_max_right _ _
    exact (hle u h₀ h₁ 0).trans (le_max_left _ _)
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ t (σ 0) := by
    by_contra hc
    push Not at hc
    exact zero_ne_one (e.injective ((hc 0).trans (hc 1).symm))
  have h1 := chamberMap_le_one (a := a) hi
  have h0 := hmax (t (σ 0))
  rw [chamberMap_apply] at h0
  fin_cases i <;> simp at h1 <;> rcases le_max_iff.1 h0 with h | h <;> linarith

/-- Beside a triangle the last of the list is small. -/
theorem le_of_mem_triangleBelow {s : T.Simplex 2} (h : chamberMap t σ a ∈ triangleBelow T s) :
    a.1 3 ≤ 3 / 32 := by
  obtain ⟨i, hi⟩ : ∃ i, t (σ i) ∉ s.vertices := by
    by_contra hc
    push Not at hc
    have : (Finset.univ.image fun i => t (σ i)).card ≤ s.vertices.card :=
      Finset.card_le_card fun u hu => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
        exact hc i
    rw [Finset.card_image_of_injective (f := fun i => t (σ i)) _ (t.injective.comp σ.injective),
      OrderedSimplicialComplex.Simplex.card_vertices] at this
    simp at this
  have h2 := (h.2 _ hi).1
  rw [chamberMap_apply] at h2
  exact (le_of_mem_chamber a.2 i).1.trans h2

/-- The list of the barycentre. -/
theorem centre_mem_chamber : (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) ∈ chamber := by
  simp [chamber]; norm_num

/-- The list of the middle of the edge of the two largest coordinates. -/
theorem edgeMiddle_mem_chamber : (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) ∈ chamber := by
  simp [chamber]; norm_num

/-- A point of a chamber at height `1/2` or below, or whose first coordinate leads by at most
`1/4`, is not interior to the cell of a vertex. -/
theorem notMem_interior_vertexCell [Nontrivial V]
    (h : a.1 0 + a.1 1 - 2 * a.1 2 ≤ 1 / 2 ∨ a.1 0 ≤ a.1 1 + 1 / 4) (v : V) :
    chamberMap t σ a ∉ interior (vertexCell T v) := by
  refine notMem_interior_of_segment centre_mem_chamber fun r hr hr1 c hc hcell => ?_
  have hcell' := exists_mem_vertexCell_chamberMap_iff.1 ⟨v, hcell⟩
  rw [hc] at hcell'
  simp at hcell'
  rcases h with h | h <;> nlinarith

/-- A point of a chamber at height `2/5` or above, or whose last coordinate is at most `3/32`, is
not interior to the cell of a tetrahedron. -/
theorem notMem_interior_tetCell [Nontrivial V]
    (h : 2 / 5 ≤ a.1 0 + a.1 1 - 2 * a.1 2 ∨ a.1 3 ≤ 3 / 32) (t' : T.Simplex 3) :
    chamberMap t σ a ∉ interior (tetCell T t') := by
  refine notMem_interior_of_segment edgeMiddle_mem_chamber fun r hr hr1 c hc hcell => ?_
  have hcell' := exists_mem_tetCell_chamberMap_iff.1 ⟨t', hcell⟩
  rw [hc] at hcell'
  simp at hcell'
  rcases h with h | h <;> nlinarith

variable [Nontrivial V]

/-- The first piece consists of the points outside the open cells of the vertices. -/
theorem mem_firstPiece_iff {x : Space T} :
    x ∈ firstPiece T ↔ ∀ v, x ∉ interior (vertexCell T v) := by
  constructor
  · intro hx v
    rcases hx with hx | hx
    · have hh := (mem_lowSet_iff_cutHeight (by norm_num) x).1 hx
      obtain ⟨t, σ, a, rfl⟩ := exists_chamberMap_eq_of_height_lt (hh.trans_lt (by norm_num))
      exact notMem_interior_vertexCell (Or.inl (height_chamberMap.symm.trans_le hh)) v
    · obtain ⟨e, he⟩ := mem_iUnion.1 hx
      obtain ⟨h₀, h₁⟩ := pos_of_mem_handle_inl he
      obtain ⟨t, σ, a, rfl⟩ :=
        exists_chamberMap_eq (fun h => zero_ne_one (e.injective h)) h₀ h₁
      exact notMem_interior_vertexCell (Or.inr (lead_le_of_mem_handle_inl he)) v
  · intro h
    by_contra hx
    refine (exists_mem_interior_of_notMem
      ((isClosed_lowSet _).union (isClosed_iUnion_of_finite fun e =>
        isClosed_ringHandle (T := T) (Sum.inl e)))
      isClosed_vertexCell (fun v w hvw => disjoint_vertexCell hvw) (fun y hy => ?_) hx).elim h
    · have hy' : y ∈ highSet T (1 / 2) :=
        ((lowSet_union_highSet (T := T) (1 / 2)).symm.subset (mem_univ y)).resolve_left
          fun h' => hy (Or.inl h')
      rw [highSet_eq_union] at hy'
      exact hy'.resolve_right fun h' => hy (Or.inr h')

/-- A point below height `1/2` outside the second piece is interior to the cell of a tetrahedron. -/
theorem exists_mem_interior_tetCell {x : Space T} (hx : x ∉ secondPiece T)
    (hlow : height x < 1 / 2) : ∃ t, x ∈ interior (tetCell T t) := by
  refine exists_mem_interior_of_notMem
    (((isCompact_slab _ _).isClosed.union (isClosed_iUnion_of_finite isClosed_ringHandle)).union
      (isClosed_le continuous_const continuous_height (f := fun _ => (1 : ℝ) / 2)))
    isClosed_tetCell (fun t t' hne => disjoint_tetCell hne)
    (fun y hy => ?_) fun h => h.elim hx hlow.not_ge
  obtain ⟨hy₁, hy₂⟩ := not_or.1 hy
  obtain ⟨hs, hh⟩ := not_or.1 hy₁
  have hlow' : height y ≤ 2 / 5 := le_of_not_gt fun hgt => hs ⟨hgt.le, (not_le.1 hy₂).le⟩
  have := (mem_lowSet_iff_cutHeight (by norm_num) y).2 hlow'
  rw [lowSet_eq_union (δ := 3 / 32) (by norm_num) (by norm_num)] at this
  rcases this with h' | h'
  · exact h'
  · obtain ⟨s, hs'⟩ := mem_iUnion.1 h'
    exact absurd (mem_iUnion.2 ⟨Sum.inr s, hs'⟩) hh

/-- The second piece consists of the points outside the open cells of the vertices and of the
tetrahedra. -/
theorem mem_secondPiece_iff {x : Space T} :
    x ∈ secondPiece T ↔
      (∀ v, x ∉ interior (vertexCell T v)) ∧ ∀ t, x ∉ interior (tetCell T t) := by
  constructor
  · intro hx
    rcases hx with ⟨h₁, h₂⟩ | hx
    · obtain ⟨t, σ, a, rfl⟩ := exists_chamberMap_eq_of_height_lt (h₂.trans_lt (by norm_num))
      rw [height_chamberMap] at h₁ h₂
      exact ⟨notMem_interior_vertexCell (Or.inl h₂), notMem_interior_tetCell (Or.inl h₁)⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
      rcases c with e | s
      · obtain ⟨h₀, h₁⟩ := pos_of_mem_handle_inl hc
        obtain ⟨t, σ, a, rfl⟩ :=
          exists_chamberMap_eq (fun h => zero_ne_one (e.injective h)) h₀ h₁
        refine ⟨notMem_interior_vertexCell (Or.inr (lead_le_of_mem_handle_inl hc)),
          notMem_interior_tetCell (Or.inl ?_)⟩
        rw [← height_chamberMap (t := t) (σ := σ)]
        exact le_trans (by norm_num) ((mem_highSet_iff_cutHeight (by norm_num) _).1 hc.1)
      · have hh := (mem_lowSet_iff_cutHeight (by norm_num) x).1 hc.1
        obtain ⟨t, σ, a, rfl⟩ := exists_chamberMap_eq_of_height_lt (hh.trans_lt (by norm_num))
        refine ⟨notMem_interior_vertexCell (Or.inl ?_),
          notMem_interior_tetCell (Or.inr (le_of_mem_triangleBelow hc))⟩
        rw [← height_chamberMap (t := t) (σ := σ)]
        exact hh.trans (by norm_num)
  · rintro ⟨hv, ht⟩
    by_contra hx
    rcases mem_firstPiece_iff.2 hv with h | h
    · rcases ((mem_lowSet_iff_cutHeight (by norm_num) x).1 h).lt_or_eq with h | h
      · obtain ⟨t, htm⟩ := exists_mem_interior_tetCell hx h
        exact ht t htm
      · exact hx (Or.inl ⟨le_of_le_of_eq (by norm_num) h.symm, h.le⟩)
    · obtain ⟨e, he⟩ := mem_iUnion.1 h
      exact hx (Or.inr (mem_iUnion.2 ⟨Sum.inl e, he⟩))

/-- An open cell of a tetrahedron lies below height `2/5`. -/
theorem height_lt_of_mem_interior_tetCell {x : Space T} {t : T.Simplex 3}
    (h : x ∈ interior (tetCell T t)) : height x < 2 / 5 := by
  have hle := (mem_lowSet_iff_cutHeight (by norm_num) x).1 (interior_subset h).1
  refine lt_of_le_of_ne hle fun he => ?_
  obtain ⟨t', σ, a, rfl⟩ := exists_chamberMap_eq_of_height_lt (hle.trans_lt (by norm_num))
  exact notMem_interior_tetCell (Or.inl (he.symm.trans height_chamberMap).le) t h

/-- The third piece consists of the points outside the placed open cells of the tetrahedra. -/
theorem mem_thirdPiece_iff (P : Placement T L) {q : SphereThree} :
    q ∈ thirdPiece P ↔
      ∀ t, q ∉ toSphereThree '' (P.map '' {x | x.1 ∈ interior (tetCell T t)}) := by
  have hmem : ∀ {x : Space T}, height x ≤ 2 / 5 → x ∈ lowSet T (2 / 3) := fun h =>
    (mem_lowSet_iff_cutHeight (by norm_num) _).2 (h.trans (by norm_num))
  constructor
  · rintro hq t ⟨_, ⟨⟨x, hx₀⟩, hx, rfl⟩, rfl⟩
    have hh := height_lt_of_mem_interior_tetCell (show x ∈ _ from hx)
    have he : sphereMap P x = toSphereThree (P.map ⟨x, hx₀⟩) := sphereMap_of_mem hx₀
    rcases hq with hq | hq
    · exact hq ⟨x, hh, he⟩
    · obtain ⟨s, y, hy, hye⟩ := mem_iUnion.1 hq
      have hyl : y ∈ lowSet T (2 / 3) := hmem ((mem_lowSet_iff_cutHeight (by norm_num) y).1 hy.1)
      obtain rfl := injOn_sphereMap (hmem hh.le) hyl (he.trans hye.symm)
      exact (mem_secondPiece_iff.1 (Or.inr (mem_iUnion.2 ⟨Sum.inr s, hy⟩))).2 t hx
  · intro h
    by_contra hq
    obtain ⟨hq₁, hq₂⟩ := not_or.1 hq
    obtain ⟨x, hx, rfl⟩ := not_not.1 hq₁
    refine (exists_mem_interior_tetCell (x := x) (fun hx₂ => ?_)
      (lt_trans hx (by norm_num))).elim fun t ht =>
        h t ⟨_, ⟨⟨x, hmem (le_of_lt hx)⟩, ht, rfl⟩, (sphereMap_of_mem _).symm⟩
    · rcases hx₂ with hs | hs
      · exact absurd hs.1 (not_le.2 hx)
      · obtain ⟨c, hc⟩ := mem_iUnion.1 hs
        rcases c with e | s
        · have := (mem_highSet_iff_cutHeight (by norm_num) x).1 hc.1
          rw [mem_ofPred_eq, height] at hx
          linarith
        · exact hq₂ (mem_iUnion.2 ⟨s, x, hc, rfl⟩)

end Canon.ChainMail

end
