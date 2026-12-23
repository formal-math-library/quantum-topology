import Canon.Lemmas.Geometry.Manifold.SmoothArc.Strip
import Canon.Topology.ManifoldGraph.Basic

/-!
# A tee in a strip

The strip `ℝ × [0, 1]` is a surface with boundary. The tee is the graph in it with a vertex of
valence three at the middle of the vertical line of abscissa `0`, from which one leg goes up to
the upper boundary line, one leg goes down to the lower boundary line, and one leg goes to the
right and ends inside the strip: a graph with internal vertices and with external ones.
-/

open Set Topology
open scoped Manifold ContDiff

namespace ManifoldGraph

open Manifold Manifold.Strip

/-- The point of the strip with abscissa `x` and with height `y`, cut to `[0, 1]`. -/
noncomputable def stripPt (x y : ℝ) : ℝ × Icc (0 : ℝ) 1 :=
  (x, projIcc 0 1 zero_le_one y)

/-- The point of the strip with abscissa `x` and with a height `y` in `[0, 1]`. -/
theorem stripPt_eq {x y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : stripPt x y = (x, ⟨y, hy⟩) :=
  Prod.ext rfl (projIcc_of_mem zero_le_one hy)

/-- Two points of the strip with heights in `[0, 1]` are equal exactly when their abscissas and
their heights are. -/
theorem stripPt_eq_iff {x y x' y' : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    stripPt x y = stripPt x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p : ℝ × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h
    simp only [stripPt, projIcc_of_mem _ hy, projIcc_of_mem _ hy'] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A point of the strip with height in `[0, 1]` lies on the boundary exactly when its height is
`0` or `1`. -/
theorem stripPt_mem_boundary_iff {x y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    stripPt x y ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Icc (0 : ℝ) 1) ↔ y = 0 ∨ y = 1 := by
  rw [mem_boundary_iff]
  simp only [stripPt, projIcc_of_mem _ hy]

/-- The abscissas of the four vertices of the tee. -/
noncomputable def teeVtxX : Fin 4 → ℝ := ![0, 0, 0, 1]

/-- The heights of the four vertices of the tee. -/
noncomputable def teeVtxY : Fin 4 → ℝ := ![1 / 2, 1, 0, 1 / 2]

/-- The four vertices of the tee: the middle vertex, the upper end, the lower end and the end on
the right. -/
noncomputable def teeVtx (k : Fin 4) : ℝ × Icc (0 : ℝ) 1 :=
  stripPt (teeVtxX k) (teeVtxY k)

/-- The abscissas along the three legs of the tee. -/
noncomputable def teeX : Fin 3 → ℝ → ℝ := ![fun _ => 0, fun _ => 0, fun t => t]

/-- The heights along the three legs of the tee. -/
noncomputable def teeY : Fin 3 → ℝ → ℝ :=
  ![fun t => 1 / 2 * t + 1 / 2, fun t => -(1 / 2) * t + 1 / 2, fun _ => 1 / 2]

/-- The three legs of the tee, each leaving the middle vertex at time `0`: upwards, downwards and
to the right. -/
noncomputable def teeEdge (i : Fin 3) (t : ℝ) : ℝ × Icc (0 : ℝ) 1 :=
  stripPt (teeX i t) (teeY i t)

/-- The heights of the vertices of the tee lie in `[0, 1]`. -/
theorem teeVtxY_mem (k : Fin 4) : teeVtxY k ∈ Icc (0 : ℝ) 1 := by
  fin_cases k <;> simp [teeVtxY] <;> norm_num

/-- The heights along the legs of the tee lie in `[0, 1]`. -/
theorem teeY_mem (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : teeY i t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases i
  · exact ⟨by change (0 : ℝ) ≤ 1 / 2 * t + 1 / 2; linarith,
      by change 1 / 2 * t + 1 / 2 ≤ (1 : ℝ); linarith⟩
  · exact ⟨by change (0 : ℝ) ≤ -(1 / 2) * t + 1 / 2; linarith,
      by change -(1 / 2) * t + 1 / 2 ≤ (1 : ℝ); linarith⟩
  · exact ⟨by change (0 : ℝ) ≤ 1 / 2; norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩

/-- The vertex at which each end of a leg of the tee lies. -/
def teeEndIdx : Fin 3 × Bool → Fin 4
  | (_, false) => 0
  | (0, true) => 1
  | (1, true) => 2
  | (2, true) => 3

/-- Each end of a leg of the tee is at its vertex. -/
theorem teeEdge_end (p : Fin 3 × Bool) :
    teeEdge p.1 (if p.2 then 1 else 0) = teeVtx (teeEndIdx p) := by
  obtain ⟨i, b⟩ := p
  refine (stripPt_eq_iff (teeY_mem i (by cases b <;> simp)) (teeVtxY_mem _)).2 ?_
  fin_cases i <;> cases b <;> simp [teeX, teeY, teeVtxX, teeVtxY, teeEndIdx]
  norm_num

/-- The four vertices of the tee are different points. -/
theorem teeVtx_injective : Function.Injective teeVtx := by
  intro k l h
  have h' := (stripPt_eq_iff (teeVtxY_mem k) (teeVtxY_mem l)).1 h
  fin_cases k <;> fin_cases l <;> simp [teeVtxX, teeVtxY] at h' ⊢

/-- An end of a leg of the tee is at a given vertex exactly when it is the end listed there. -/
theorem teeEnd_eq_iff (p : Fin 3 × Bool) (k : Fin 4) :
    teeEdge p.1 (if p.2 then 1 else 0) = teeVtx k ↔ teeEndIdx p = k := by
  rw [teeEdge_end]
  exact teeVtx_injective.eq_iff

/-- Each leg of the tee is a smooth embedded arc. -/
theorem isSmoothArcOn_teeEdge (i : Fin 3) :
    IsSmoothArcOn (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (teeEdge i) (Icc 0 1) := by
  fin_cases i
  · exact isSmoothArcOn_vArc (a := 0) (s := 1 / 2) (c := 1 / 2) (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact isSmoothArcOn_vArc (a := 0) (s := 1 / 2) (c := -(1 / 2)) (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact IsSmoothArcOn.of_comp (a := 1) (b := 0) (uniqueDiffOn_Icc zero_lt_one)
      (show ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞
        (fun t : ℝ => (t, projIcc (0 : ℝ) 1 zero_le_one (1 / 2))) (Icc 0 1) from
        contMDiffOn_id.prodMk contMDiffOn_const) contMDiff_fst one_ne_zero
      fun t _ => by simp [teeEdge, teeX, stripPt]

/-- A point inside a leg of the tee is neither a vertex nor on the boundary of the strip. -/
theorem teeEdge_notMem {i : Fin 3} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    teeEdge i s ∉ range teeVtx ∪ (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Icc (0 : ℝ) 1) := by
  have hmem := teeY_mem i ⟨hs.1.le, hs.2.le⟩
  obtain ⟨h0, h1⟩ := hs
  rintro (⟨k, hk⟩ | hb)
  · have h' := (stripPt_eq_iff (teeVtxY_mem k) hmem).1 hk
    fin_cases i <;> fin_cases k <;> simp [teeX, teeY, teeVtxX, teeVtxY] at h' <;> linarith
  · have h' := (stripPt_mem_boundary_iff hmem).1 hb
    fin_cases i <;> simp [teeY] at h' <;> rcases h' with h | h <;> linarith

/-- Two points inside legs of the tee are equal only if they are the same point of the same
leg. -/
theorem teeEdge_inj {i i' : Fin 3} {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    (h : teeEdge i s = teeEdge i' s') : i = i' ∧ s = s' := by
  have h' := (stripPt_eq_iff (teeY_mem i ⟨hs.1.le, hs.2.le⟩)
    (teeY_mem i' ⟨hs'.1.le, hs'.2.le⟩)).1 h
  obtain ⟨h0, h1⟩ := hs
  obtain ⟨h0', h1'⟩ := hs'
  fin_cases i <;> fin_cases i' <;> simp [teeX, teeY] at h' ⊢ <;> linarith

/-- The tee in the strip `ℝ × [0, 1]`: the middle vertex `(0, 1/2)` of valence three, joined by
three legs to the point `(0, 1)` of the upper boundary line, to the point `(0, 0)` of the lower
boundary line, and to the point `(1, 1/2)` inside the strip. -/
noncomputable def teeGraph : ManifoldGraph (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (ℝ × Icc (0 : ℝ) 1) where
  V := range teeVtx
  finite_V := finite_range _
  nE := 3
  nC := 0
  edge := teeEdge
  loop j := j.elim0
  contMDiffOn_edge i := (isSmoothArcOn_teeEdge i).1
  mfderivWithin_edge_ne_zero i := (isSmoothArcOn_teeEdge i).2.1
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i b := ⟨_, (teeEdge_end (i, b)).symm⟩
  cell_notMem c s hs := by
    rcases c with i | j
    · exact teeEdge_notMem hs
    · exact j.elim0
  cell_inj c c' s s' hs hs' h := by
    rcases c with i | j
    · rcases c' with i' | j'
      · exact (teeEdge_inj hs hs' h).imp (congrArg Sum.inl) id
      · exact j'.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    obtain ⟨k, rfl⟩ := hv
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => teeEnd_eq_iff p k),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    fin_cases k <;> decide
  valence_ext v hv hb := by
    obtain ⟨k, rfl⟩ := hv
    have hk := (stripPt_mem_boundary_iff (teeVtxY_mem k)).1 hb
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => teeEnd_eq_iff p k),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    fin_cases k <;> simp [teeVtxY] at hk <;> decide

/-- The points of the tee: its vertices and the points of its legs. -/
theorem mem_support_teeGraph {x : ℝ × Icc (0 : ℝ) 1} :
    x ∈ teeGraph.support ↔ x ∈ range teeVtx ∨ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, teeEdge i t = x := by
  simp only [support, path, dom, mem_union, mem_iUnion, Sum.exists, Sum.elim_inl, mem_image]
  constructor
  · rintro (h | h | ⟨j, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact j.elim0
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- The numbers of ends of legs at the four vertices of the tee: three at the middle vertex and
one at each of the three ends. -/
theorem valence_teeGraph (k : Fin 4) : teeGraph.valence (teeVtx k) = ![3, 1, 1, 1] k := by
  change Nat.card {p : Fin 3 × Bool // teeEdge p.1 (if p.2 then 1 else 0) = teeVtx k} = _
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => teeEnd_eq_iff p k),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  fin_cases k <;> decide

/-- The vertices of the tee on the boundary of the strip are its upper and its lower end. -/
theorem extVertices_teeGraph : teeGraph.extVertices = {teeVtx 1, teeVtx 2} := by
  ext x
  constructor
  · rintro ⟨⟨k, rfl⟩, hb⟩
    have hk := (stripPt_mem_boundary_iff (teeVtxY_mem k)).1 hb
    fin_cases k <;> simp [teeVtxY] at hk ⊢
  · rintro (rfl | rfl)
    · exact ⟨mem_range_self _, (stripPt_mem_boundary_iff (teeVtxY_mem 1)).2
        (Or.inr (by simp [teeVtxY]))⟩
    · exact ⟨mem_range_self _, (stripPt_mem_boundary_iff (teeVtxY_mem 2)).2
        (Or.inl (by simp [teeVtxY]))⟩

end ManifoldGraph
