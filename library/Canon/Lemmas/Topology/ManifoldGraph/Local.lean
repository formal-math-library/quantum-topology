import Canon.Lemmas.Geometry.Manifold.SmoothArc.EdgeStar
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Line
import Canon.Topology.ManifoldGraph.Basic

/-!
# The local pictures of a parametrised graph

A graph in a manifold given by parametrised edges and loops has a compact support; away from its
vertices the support is a smooth curve, at a vertex it has a star with one arc for each end of an
edge at the vertex, and at a vertex on the boundary it is a curve ending there.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace ManifoldGraph

open Manifold

variable (Γ : ManifoldGraph I M)

/-- An edge starts at a vertex. -/
theorem edge_zero_mem (i : Fin Γ.nE) : Γ.edge i 0 ∈ Γ.V := by
  simpa using Γ.edge_end_mem i false

/-- An edge ends at a vertex. -/
theorem edge_one_mem (i : Fin Γ.nE) : Γ.edge i 1 ∈ Γ.V := by
  simpa using Γ.edge_end_mem i true

/-- The inner points of an edge are neither vertices nor boundary points. -/
theorem edge_notMem (i : Fin Γ.nE) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Γ.edge i s ∉ Γ.V ∪ I.boundary M :=
  Γ.cell_notMem (Sum.inl i) s hs

/-- A loop takes the same value at parameters which differ by an integer. -/
theorem loop_sub_int (j : Fin Γ.nC) (t : ℝ) (n : ℤ) : Γ.loop j (t - n) = Γ.loop j t := by
  simpa using (Γ.periodic_loop j).sub_zsmul_eq n (x := t)

/-- A loop takes the same value at a parameter and at its fractional part. -/
theorem loop_fract (j : Fin Γ.nC) (s : ℝ) : Γ.loop j (Int.fract s) = Γ.loop j s :=
  Γ.loop_sub_int j s ⌊s⌋

/-- The points of a loop are neither vertices nor boundary points. -/
theorem loop_notMem (j : Fin Γ.nC) (s : ℝ) : Γ.loop j s ∉ Γ.V ∪ I.boundary M := by
  rw [← Γ.loop_fract j s]
  exact Γ.cell_notMem (Sum.inr j) _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩

/-- An inner point of an edge lies on no other edge, and on its own edge only once. -/
theorem edge_eq_edge {i i' : Fin Γ.nE} {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : Γ.edge i s = Γ.edge i' s') : i = i' ∧ s = s' := by
  have hV : Γ.edge i s ∉ Γ.V := fun hm => Γ.edge_notMem i hs (Or.inl hm)
  rcases eq_or_lt_of_le hs'.1 with h0 | h0
  · rw [h, ← h0] at hV
    exact absurd (Γ.edge_zero_mem i') hV
  rcases eq_or_lt_of_le hs'.2 with h1 | h1
  · rw [h, h1] at hV
    exact absurd (Γ.edge_one_mem i') hV
  · have := Γ.cell_inj (Sum.inl i) (Sum.inl i') s s' hs ⟨h0, h1⟩ h
    exact ⟨Sum.inl_injective this.1, this.2⟩

/-- No point of an edge lies on a loop. -/
theorem edge_ne_loop (i : Fin Γ.nE) (j : Fin Γ.nC) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (s' : ℝ) :
    Γ.edge i s ≠ Γ.loop j s' := by
  intro h
  have hL : Γ.loop j s' ∉ Γ.V := fun hm => Γ.loop_notMem j s' (Or.inl hm)
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h, ← h0] at hL
    exact hL (Γ.edge_zero_mem i)
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · rw [← h, h1] at hL
    exact hL (Γ.edge_one_mem i)
  · rw [← Γ.loop_fract j s'] at h
    have := Γ.cell_inj (Sum.inl i) (Sum.inr j) s _ ⟨h0, h1⟩
      ⟨Int.fract_nonneg s', Int.fract_lt_one s'⟩ h
    exact Sum.inl_ne_inr this.1

/-- Two loops meet only if they are the same loop, at parameters which differ by an integer. -/
theorem loop_eq_loop {j j' : Fin Γ.nC} {s s' : ℝ} (h : Γ.loop j s = Γ.loop j' s') :
    j = j' ∧ ∃ n : ℤ, s = s' + n := by
  rw [← Γ.loop_fract j s, ← Γ.loop_fract j' s'] at h
  have := Γ.cell_inj (Sum.inr j) (Sum.inr j') _ _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
    ⟨Int.fract_nonneg s', Int.fract_lt_one s'⟩ h
  refine ⟨Sum.inr_injective this.1, ⌊s⌋ - ⌊s'⌋, ?_⟩
  have h2 := this.2
  rw [Int.fract, Int.fract] at h2
  push_cast
  linarith

/-- The points of the support: the vertices, the points of the edges and the points of the
loops. -/
theorem mem_support_iff {x : M} : x ∈ Γ.support ↔
    x ∈ Γ.V ∨ (∃ i, ∃ t ∈ Icc (0 : ℝ) 1, Γ.edge i t = x) ∨ ∃ j t, Γ.loop j t = x := by
  simp only [support, path, dom, mem_union, mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr,
    mem_image, mem_univ, true_and]

/-- An edge is continuous on the unit interval. -/
theorem continuousOn_edge (i : Fin Γ.nE) : ContinuousOn (Γ.edge i) (Icc 0 1) :=
  (Γ.contMDiffOn_edge i).continuousOn

/-- A piece of an edge is compact. -/
theorem isCompact_edge_image (i : Fin Γ.nE) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsCompact (Γ.edge i '' Icc a b) :=
  isCompact_Icc.image_of_continuousOn ((Γ.continuousOn_edge i).mono (Icc_subset_Icc ha hb))

/-- A piece of a loop is compact. -/
theorem isCompact_loop_image (j : Fin Γ.nC) (a b : ℝ) : IsCompact (Γ.loop j '' Icc a b) :=
  isCompact_Icc.image (Γ.contMDiff_loop j).continuous

/-- A loop is traced out by the parameters of the unit interval. -/
theorem loop_image_univ (j : Fin Γ.nC) : Γ.loop j '' univ = Γ.loop j '' Icc 0 1 := by
  refine Subset.antisymm ?_ (image_mono (subset_univ _))
  rintro x ⟨t, -, rfl⟩
  exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Γ.loop_fract j t⟩

/-- The support of a graph is compact. -/
theorem isCompact_support : IsCompact Γ.support := by
  refine Γ.finite_V.isCompact.union (isCompact_iUnion fun c => ?_)
  rcases c with i | j
  · exact Γ.isCompact_edge_image i le_rfl le_rfl
  · change IsCompact (Γ.loop j '' univ)
    rw [Γ.loop_image_univ j]
    exact Γ.isCompact_loop_image j 0 1

/-- A point of the support which is not a vertex is an inner point of an edge or a point of a
loop. -/
theorem exists_of_mem_support_of_notMem {x : M} (hx : x ∈ Γ.support) (hV : x ∉ Γ.V) :
    (∃ i, ∃ s ∈ Ioo (0 : ℝ) 1, Γ.edge i s = x) ∨ ∃ j s, Γ.loop j s = x := by
  rcases Γ.mem_support_iff.1 hx with h | ⟨i, t, ht, rfl⟩ | h
  · exact absurd h hV
  · refine Or.inl ⟨i, t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl
      exact hV (Γ.edge_zero_mem i)
    · rintro rfl
      exact hV (Γ.edge_one_mem i)
  · exact Or.inr h

/-- A point of the support on the boundary of the manifold is a vertex. -/
theorem mem_V_of_mem_boundary {x : M} (hx : x ∈ Γ.support) (hb : x ∈ I.boundary M) : x ∈ Γ.V := by
  by_contra hV
  rcases Γ.exists_of_mem_support_of_notMem hx hV with ⟨i, s, hs, rfl⟩ | ⟨j, s, rfl⟩
  · exact Γ.edge_notMem i hs (Or.inr hb)
  · exact Γ.loop_notMem j s (Or.inr hb)

variable [T2Space M]

omit [T2Space M] in
/-- An edge is a regular curve up to its ends. -/
theorem isRegularCurveAt_edge (i : Fin Γ.nE) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsRegularCurveAt I (Γ.edge i) (Icc 0 1) t :=
  ⟨Γ.contMDiffOn_edge i t ht, Γ.mfderivWithin_edge_ne_zero i t ht⟩

/-- A piece of an edge which does not hold both ends of the edge is a smooth embedded arc. -/
theorem isSmoothArcOn_edge (i : Fin Γ.nE) {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : 0 < a ∨ b < 1) : IsSmoothArcOn I (Γ.edge i) (Icc a b) :=
  isSmoothArcOn_of_edge (Γ.isRegularCurveAt_edge i) (fun _ hs _ ht h => (Γ.edge_eq_edge hs ht h).2)
    hab ha hb h

/-- A piece of a loop of length one half is a smooth embedded arc. -/
theorem isSmoothArcOn_loop (j : Fin Γ.nC) (s : ℝ) :
    IsSmoothArcOn I (Γ.loop j) (Icc (s - 1 / 4) (s + 1 / 4)) := by
  refine isSmoothArcOn_Icc_of_injOn (J := univ) (Γ.contMDiff_loop j).contMDiffOn (fun t _ => ?_)
    (by linarith) (subset_univ _) ?_
  · rw [mfderivWithin_univ]
    exact Γ.mfderiv_loop_ne_zero j t
  · intro t ht t' ht' h
    obtain ⟨-, n, hn⟩ := Γ.loop_eq_loop h
    have h1 : (n : ℝ) < 1 := by linarith [ht.2, ht'.1]
    have h2 : (-1 : ℝ) < n := by linarith [ht.1, ht'.2]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    have hn0 : n = 0 := by omega
    rw [hn, hn0]
    simp

/-- The support without the vertices off the boundary is a smooth curve through each inner point
of an edge. -/
theorem isCurveAt_edge (i : Fin Γ.nE) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsCurveAt I (Γ.support \ (Γ.V \ I.boundary M)) (Γ.edge i s) (Ioo (-1) 1) := by
  have ha : (0 : ℝ) < s / 2 := by linarith [hs.1]
  have hb : (s + 1) / 2 < 1 := by linarith [hs.2]
  have hab : s / 2 < (s + 1) / 2 := by linarith
  have hin : ∀ t ∈ Ioo (s / 2) ((s + 1) / 2), t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine (Γ.isSmoothArcOn_edge i hab ha.le hb.le (Or.inl ha)).isCurveAt_Ioo
    (K := Γ.V ∪ (⋃ i', ⋃ (_ : i' ≠ i), Γ.edge i' '' Icc 0 1) ∪ (⋃ j, Γ.loop j '' Icc 0 1) ∪
      Γ.edge i '' Icc 0 (s / 2) ∪ Γ.edge i '' Icc ((s + 1) / 2) 1) ?_ ?_ ?_ ?_
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · refine (((Γ.finite_V.isClosed.union ?_).union ?_).union ?_).union ?_
    · exact isClosed_iUnion_of_finite fun i' => isClosed_iUnion_of_finite fun _ =>
        (Γ.isCompact_edge_image i' le_rfl le_rfl).isClosed
    · exact isClosed_iUnion_of_finite fun j => (Γ.isCompact_loop_image j 0 1).isClosed
    · exact (Γ.isCompact_edge_image i le_rfl (by linarith)).isClosed
    · exact (Γ.isCompact_edge_image i (by linarith) le_rfl).isClosed
  · rintro x ⟨t, ht, rfl⟩
    have ht' := hin t ht
    exact ⟨Γ.mem_support_iff.2 (Or.inr (Or.inl ⟨i, t, ⟨ht'.1.le, ht'.2.le⟩, rfl⟩)),
      fun hm => Γ.edge_notMem i ht' (Or.inl hm.1)⟩
  · rintro x ⟨hx, -⟩
    rcases Γ.mem_support_iff.1 hx with hV | ⟨i', t, ht, rfl⟩ | ⟨j, t, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl hV))))
    · by_cases hi : i' = i
      · subst hi
        rcases le_total t (s / 2) with h1 | h1
        · exact Or.inr (Or.inl (Or.inr ⟨t, ⟨ht.1, h1⟩, rfl⟩))
        rcases le_total t ((s + 1) / 2) with h2 | h2
        · exact Or.inl ⟨t, ⟨h1, h2⟩, rfl⟩
        · exact Or.inr (Or.inr ⟨t, ⟨h2, ht.2⟩, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨i', hi, t, ht, rfl⟩)))))
    · exact Or.inr (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨j, Int.fract t,
        ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Γ.loop_fract j t⟩))))
  · rw [Set.disjoint_left]
    rintro x ⟨t, ht, rfl⟩ hK
    have ht' := hin t ht
    rcases hK with (((hV | hE) | hL) | h1) | h2
    · exact Γ.edge_notMem i ht' (Or.inl hV)
    · obtain ⟨i', hi, t', ht'', h⟩ := mem_iUnion₂.1 hE
      exact hi (Γ.edge_eq_edge ht' ht'' h.symm).1.symm
    · obtain ⟨j, t', -, h⟩ := mem_iUnion.1 hL
      exact Γ.edge_ne_loop i j ⟨ht'.1.le, ht'.2.le⟩ t' h.symm
    · obtain ⟨t', ht'', h⟩ := h1
      have := (Γ.edge_eq_edge ht' ⟨ht''.1, by linarith [ht''.2]⟩ h.symm).2
      linarith [ht''.2, ht.1]
    · obtain ⟨t', ht'', h⟩ := h2
      have := (Γ.edge_eq_edge ht' ⟨by linarith [ht''.1], ht''.2⟩ h.symm).2
      linarith [ht''.1, ht.2]

/-- The support without the vertices off the boundary is a smooth curve through each point of a
loop. -/
theorem isCurveAt_loop (j : Fin Γ.nC) (s : ℝ) :
    IsCurveAt I (Γ.support \ (Γ.V \ I.boundary M)) (Γ.loop j s) (Ioo (-1) 1) := by
  refine (Γ.isSmoothArcOn_loop j s).isCurveAt_Ioo
    (K := Γ.V ∪ (⋃ i, Γ.edge i '' Icc 0 1) ∪ (⋃ j', ⋃ (_ : j' ≠ j), Γ.loop j' '' Icc 0 1) ∪
      Γ.loop j '' Icc (s + 1 / 4) (s + 3 / 4)) ?_ ?_ ?_ ?_ ⟨by linarith, by linarith⟩
  · refine ((Γ.finite_V.isClosed.union ?_).union ?_).union ?_
    · exact isClosed_iUnion_of_finite fun i => (Γ.isCompact_edge_image i le_rfl le_rfl).isClosed
    · exact isClosed_iUnion_of_finite fun j' => isClosed_iUnion_of_finite fun _ =>
        (Γ.isCompact_loop_image j' 0 1).isClosed
    · exact (Γ.isCompact_loop_image j _ _).isClosed
  · rintro x ⟨t, -, rfl⟩
    exact ⟨Γ.mem_support_iff.2 (Or.inr (Or.inr ⟨j, t, rfl⟩)),
      fun hm => Γ.loop_notMem j t (Or.inl hm.1)⟩
  · rintro x ⟨hx, -⟩
    rcases Γ.mem_support_iff.1 hx with hV | ⟨i, t, ht, rfl⟩ | ⟨j', t, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl hV)))
    · exact Or.inr (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩))))
    · by_cases hj : j' = j
      · subst hj
        have hfl := Int.floor_le (t - (s - 1 / 4))
        have hlt := Int.lt_floor_add_one (t - (s - 1 / 4))
        rw [← Γ.loop_sub_int j' t ⌊t - (s - 1 / 4)⌋]
        rcases le_total (t - ⌊t - (s - 1 / 4)⌋) (s + 1 / 4) with h1 | h1
        · exact Or.inl ⟨_, ⟨by linarith, h1⟩, rfl⟩
        · exact Or.inr (Or.inr ⟨_, ⟨h1, by linarith⟩, rfl⟩)
      · exact Or.inr (Or.inl (Or.inr (mem_iUnion₂.2 ⟨j', hj, Int.fract t,
          ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Γ.loop_fract j' t⟩)))
  · rw [Set.disjoint_left]
    rintro x ⟨t, ht, rfl⟩ hK
    rcases hK with ((hV | hE) | hL) | h1
    · exact Γ.loop_notMem j t (Or.inl hV)
    · obtain ⟨i, t', ht', h⟩ := mem_iUnion.1 hE
      exact Γ.edge_ne_loop i j ht' t h
    · obtain ⟨j', hj, t', -, h⟩ := mem_iUnion₂.1 hL
      exact hj (Γ.loop_eq_loop h).1
    · obtain ⟨t', ht', h⟩ := h1
      obtain ⟨-, n, hn⟩ := Γ.loop_eq_loop h
      have h1 : (n : ℝ) < 1 := by linarith [ht.1, ht'.2]
      have h2 : (0 : ℝ) < n := by linarith [ht.2, ht'.1]
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : 0 < n := by exact_mod_cast h2
      omega

/-- The support without the vertices off the boundary is a smooth curve through each of its
points which is not a vertex. -/
theorem isCurveAt_of_notMem {x : M} (hx : x ∈ Γ.support) (hV : x ∉ Γ.V) :
    IsCurveAt I (Γ.support \ (Γ.V \ I.boundary M)) x (Ioo (-1) 1) := by
  rcases Γ.exists_of_mem_support_of_notMem hx hV with ⟨i, s, hs, rfl⟩ | ⟨j, s, rfl⟩
  · exact Γ.isCurveAt_edge i hs
  · exact Γ.isCurveAt_loop j s

/-- At each of its vertices, the support of a graph has a star with one arc for each end of an
edge at the vertex, which away from the vertex avoids the vertices. -/
theorem hasStarAt_valence {v : M} (hv : v ∈ Γ.V) :
    HasStarAt I Γ.support (Γ.V \ I.boundary M) v (Γ.valence v) := by
  refine hasStarAt_card_ends (K := (Γ.V \ {v}) ∪ ⋃ j, Γ.loop j '' Icc 0 1) Γ.isRegularCurveAt_edge
    (fun i j s hs t ht h => Γ.edge_eq_edge hs ht h) ?_
    ((Γ.finite_V.subset sdiff_subset).isClosed.union
      (isClosed_iUnion_of_finite fun j => (Γ.isCompact_loop_image j 0 1).isClosed)) ?_ ?_ ?_
  · rintro i ⟨t, ht, rfl⟩
    exact Γ.edge_notMem i ht (Or.inl hv)
  · rintro (hm | hm)
    · exact hm.2 rfl
    · obtain ⟨j, t, -, rfl⟩ := mem_iUnion.1 hm
      exact Γ.loop_notMem j t (Or.inl hv)
  · intro x hx
    rcases Γ.mem_support_iff.1 hx with hV | ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
    · by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr (Or.inl (Or.inl ⟨hV, hxv⟩))
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨j, Int.fract t,
        ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Γ.loop_fract j t⟩)))
  · rintro i _ ⟨t, ht, rfl⟩
    exact ⟨Γ.mem_support_iff.2 (Or.inr (Or.inl ⟨i, t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)),
      fun hm => Γ.edge_notMem i ht (Or.inl hm.1)⟩

/-- The support without the vertices off the boundary is a smooth curve ending at each vertex
on the boundary. -/
theorem isCurveAt_of_mem_boundary {v : M} (hv : v ∈ Γ.V) (hb : v ∈ I.boundary M) :
    IsCurveAt I (Γ.support \ (Γ.V \ I.boundary M)) v (Ico 0 1) := by
  have h1 := Γ.hasStarAt_valence hv
  rw [show Γ.valence v = 1 from Γ.valence_ext v hv hb] at h1
  exact h1.isCurveAt_Ico ⟨Γ.mem_support_iff.2 (Or.inl hv), fun h => h.2 hb⟩

end ManifoldGraph
