/-
Frames around topological graphs.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscOpen
import Canon.Lemmas.Links5.Proofs.StringNet.Frame
import Canon.Lemmas.Links5.Proofs.StringNet.Splice
import Canon.Lemmas.Links5.Proofs.StringNet.TopGraph

/-!
# Frames around topological graphs

The windows of a fine division of the edges of a topological graph lie in small discs, and their
quarters and the vertices have neighbourhoods that meet only where they do themselves.

## Main results

* `Links5.StringNet.exists_isOpen_of_inter`: neighbourhoods of finitely many compact sets.
* `Links5.StringNet.exists_frame`: around every topological graph there is a frame.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc GraphData unitSquare
  openUnitSquare)
open BordismPresentation.StringNets (squareCentre centredBox isOpen_image_disc exists_chartDisc
  mem_interior_centredBox isCompact_unitSquare continuousOn_disc interior_centredBox
  openUnitSquare_subset)

universe s v u

/-- Finitely many compact sets have neighbourhoods that meet only if the sets do and lie in those of
finitely many open sets which contain the sets. -/
theorem exists_isOpen_of_inter {X ι : Type*} [TopologicalSpace X] [T2Space X] {s : Set ι}
    (hs : s.Finite) {K : ι → Set X} (hK : ∀ i ∈ s, IsCompact (K i)) {𝒪 : Set (Set X)}
    (h𝒪 : 𝒪.Finite) (ho : ∀ W ∈ 𝒪, IsOpen W) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i)) ∧ (∀ i, K i ⊆ O i) ∧
      (∀ i, ∀ W ∈ 𝒪, K i ⊆ W → O i ⊆ W) ∧
      ∀ i ∈ s, ∀ j ∈ s, (O i ∩ O j).Nonempty → (K i ∩ K j).Nonempty := by
  have h : ∀ i j, ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ K i ⊆ A ∧ K j ⊆ B ∧
      (i ∈ s → j ∈ s → (A ∩ B).Nonempty → (K i ∩ K j).Nonempty) := fun i j => by
    by_cases h : i ∈ s ∧ j ∈ s ∧ Disjoint (K i) (K j)
    · obtain ⟨A, B, hA, hB, h1, h2, h3⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i h.1) (hK j h.2.1) h.2.2
      exact ⟨A, B, hA, hB, h1, h2, fun _ _ h' => absurd h3 (not_disjoint_iff_nonempty_inter.2 h')⟩
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, fun hi hj _ =>
        not_disjoint_iff_nonempty_inter.1 fun hd => h ⟨hi, hj, hd⟩⟩
  choose A B hA hB hKA hKB hAB using h
  refine ⟨fun i => (⋂ j ∈ s, A i j ∩ B j i) ∩ ⋂ W ∈ {W ∈ 𝒪 | K i ⊆ W}, W, fun i => ?_, fun i => ?_,
    fun i W hW hi x hx => mem_iInter₂.1 hx.2 W ⟨hW, hi⟩, fun i hi j hj => ?_⟩
  · exact (hs.isOpen_biInter fun j _ => (hA i j).inter (hB j i)).inter
      ((h𝒪.subset (sep_subset _ _)).isOpen_biInter fun W hW => ho W hW.1)
  · exact subset_inter (subset_iInter₂ fun j _ => subset_inter (hKA i j) (hKB j i))
      (subset_iInter₂ fun W hW => hW.2)
  · rintro ⟨x, hx, hx'⟩
    exact hAB i j hi hj ⟨x, (mem_iInter₂.1 hx.1 j hj).1, (mem_iInter₂.1 hx'.1 i hi).2⟩

section Windows

variable {S : Type s} [TopologicalSpace S] {γ : ℝ → S}

/-- Short windows at the times near a given one stay in a neighbourhood. -/
theorem exists_nhds_window (hγ : ContinuousOn γ (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {W : Set S} (hW : W ∈ 𝓝 (γ t)) : ∃ A ∈ 𝓝[Icc 0 1] t, ∀ᶠ N : ℕ in atTop, ∀ r ∈ A,
      ∀ u ∈ Icc (0 : ℝ) 1, |u - r| * N ≤ 1 → γ u ∈ W := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 (hγ t ht hW)
  refine ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t (half_pos hδ)), ?_⟩
  filter_upwards [eventually_gt_atTop ⌈2 / δ⌉₊] with N hN r hr u hu hur
  have h1 : 2 / δ < N := (Nat.le_ceil _).trans_lt (Nat.cast_lt.2 hN)
  have h2 : |u - r| < δ / 2 := by
    rw [div_lt_iff₀ hδ] at h1
    by_contra h3
    nlinarith [not_lt.1 h3, abs_nonneg (u - r), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  refine h ⟨?_, hu⟩
  have h3 : |r - t| < δ / 2 := hr.2
  exact (abs_sub_le u r t).trans_lt (by linarith)

/-- Short windows lie in the sets of an open cover. -/
theorem eventually_exists_window (hγ : ContinuousOn γ (Icc 0 1)) {F : Set S} {W : S → Set S}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ F, W x ∈ 𝓝 (γ t)) : ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ F, ∀ u ∈ Icc (0 : ℝ) 1, |u - t| * N ≤ 1 → γ u ∈ W x := by
  refine isCompact_Icc.induction_on (p := fun A => ∀ᶠ N : ℕ in atTop, ∀ t ∈ A, ∃ x ∈ F,
    ∀ u ∈ Icc (0 : ℝ) 1, |u - t| * N ≤ 1 → γ u ∈ W x) (by simp) (fun A B hAB h => ?_)
    (fun A B hA hB => ?_) fun t ht => ?_
  · filter_upwards [h] with N hN t ht using hN t (hAB ht)
  · filter_upwards [hA, hB] with N hA hB t ht using ht.elim (hA t) (hB t)
  · obtain ⟨x, hx, hxt⟩ := h t ht
    obtain ⟨A, hA, h⟩ := exists_nhds_window hγ ht hxt
    refine ⟨A, hA, ?_⟩
    filter_upwards [h] with N hN t ht using ⟨x, hx, hN t ht⟩

end Windows

/-- The quarters of the window number `i` of `N`. -/
def quarter (N i : ℕ) : Fin 4 → Set ℝ :=
  ![Icc (i / N) ((i + 1 / 4) / N), Icc ((i + 1 / 4) / N) ((i + 1 / 2) / N),
    Icc ((i + 1 / 2) / N) ((i + 3 / 4) / N), Icc ((i + 3 / 4) / N) ((i + 1) / N)]

theorem isCompact_quarter {N i : ℕ} (k : Fin 4) : IsCompact (quarter N i k) := by
  fin_cases k <;> exact isCompact_Icc

theorem mem_quarter {N i : ℕ} (hN : 0 < N) {k : Fin 4} {t : ℝ} :
    t ∈ quarter N i k ↔ i + (k : ℝ) / 4 ≤ t * N ∧ t * N ≤ i + (k + 1) / 4 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  fin_cases k <;> simp [quarter, div_le_iff₀ hN', le_div_iff₀ hN'] <;> norm_num

theorem half_mem_quarter {N i : ℕ} (hN : 0 < N) {k : Fin 4} (hk : k = 1 ∨ k = 2) :
    ((i + 1 / 2) / N : ℝ) ∈ quarter N i k := by
  rw [mem_quarter hN, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')]
  rcases hk with rfl | rfl <;> norm_num

section Pieces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {D : GraphData C S} {N : ℕ}

theorem centre_eq_inr {e e' : Fin D.numEdges} {i i' : ℕ} (h : centre D N e i = .inr (e', i')) :
    e = e' ∧ i = i' := by
  unfold centre at h
  split_ifs at h
  simpa using h

/-- The vertices of a graph and the quarters of the windows of its edges. -/
def piece (D : GraphData C S) (N : ℕ) :
    Fin D.numVertices ⊕ Fin D.numEdges × ℕ × Fin 4 → Set S :=
  Sum.elim (fun v => {D.vertex v}) fun q => D.edge q.1 '' quarter N q.2.1 q.2.2

/-- The numbers of the pieces of a graph. -/
def pieces (D : GraphData C S) (N : ℕ) : Set (Fin D.numVertices ⊕ Fin D.numEdges × ℕ × Fin 4) :=
  {c | Sum.elim (fun _ => True) (fun q => q.2.1 < N) c}

theorem finite_pieces : (pieces D N).Finite := by
  refine ((finite_range Sum.inl).union ((finite_univ.prod ((finite_Iio N).prod finite_univ)).image
    Sum.inr)).subset fun c hc => ?_
  rcases c with v | q
  exacts [.inl ⟨v, rfl⟩, .inr ⟨q, ⟨mem_univ _, hc, mem_univ _⟩, rfl⟩]

end Pieces

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] {o : Canon.SurfaceOrientation S} {U : Set S}
  {G : Canon.StringNet.ColouredGraph o U (∅ : Canon.StringNet.BoundaryValue S C)}
  {D : GraphData C S} {N : ℕ}

/-- The vertices of a topological graph lie in its part of the surface. -/
theorem vertex_mem_part (hD : G.toGraphData = topData D) (v : Fin D.numVertices) :
    D.vertex v ∈ U := by
  have h := G.star
  rw [hD] at h
  obtain ⟨g, hg, ⟨z, hz, hgz⟩, -⟩ := h v
  exact mem_of_eq_of_mem hgz.symm (hg.mapsTo hz).1

/-- The edges of a topological graph start at their sources. -/
theorem edge_zero (hD : G.toGraphData = topData D) (e : Fin D.numEdges) :
    D.edge e 0 = D.vertex (D.source e) := by
  have h := G.edge_zero
  rw [hD] at h
  exact h e

/-- The edges of a topological graph end at their targets. -/
theorem edge_one (hD : G.toGraphData = topData D) (e : Fin D.numEdges) :
    D.edge e 1 = D.vertex (D.target e) := by
  have h := G.edge_one
  rw [hD] at h
  exact h e

/-- The edges of a topological graph lie in its part of the surface. -/
theorem mapsTo_edge (hD : G.toGraphData = topData D) (e : Fin D.numEdges) :
    MapsTo (D.edge e) (Icc 0 1) U := fun t ht => by
  have hm := G.edge_mem
  rw [hD] at hm
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact mem_of_eq_of_mem (edge_zero hD e) (vertex_mem_part hD _)
  rcases ht.2.eq_or_lt with rfl | ht1
  · exact mem_of_eq_of_mem (edge_one hD e) (vertex_mem_part hD _)
  · exact (hm e t ⟨ht0, ht1⟩).1.1

/-- The edges of a topological graph are continuous. -/
theorem continuousOn_edge (hD : G.toGraphData = topData D) (e : Fin D.numEdges) :
    ContinuousOn (D.edge e) (Icc 0 1) := by
  have h := G.continuousOn_edge
  rw [hD] at h
  exact h e

/-- A topological graph is at a vertex at the ends of its edges alone. -/
theorem eq_of_edge_eq_vertex (hD : G.toGraphData = topData D) {e : Fin D.numEdges} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {v : Fin D.numVertices} (h : D.edge e t = D.vertex v) :
    t = 0 ∧ D.source e = v ∨ t = 1 ∧ D.target e = v := by
  have hv := G.vertex_injective
  have hm := G.edge_mem
  rw [hD] at hv hm
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact .inl ⟨rfl, hv ((edge_zero hD e).symm.trans h)⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · exact .inr ⟨rfl, hv ((edge_one hD e).symm.trans h)⟩
  · exact absurd (.inl ⟨v, h.symm⟩) (hm e t ⟨ht0, ht1⟩).2

/-- The edges of a topological graph meet at vertices alone. -/
theorem eq_of_edge_eq_edge (hD : G.toGraphData = topData D) {e e' : Fin D.numEdges} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h : D.edge e t = D.edge e' t') :
    (e = e' ∧ t = t') ∨ ∃ v, D.edge e t = D.vertex v := by
  have hi := G.edge_injOn
  have hd := G.edge_disjoint
  rw [hD] at hi hd
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact .inr ⟨_, edge_zero hD e⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · exact .inr ⟨_, edge_one hD e⟩
  rcases ht'.1.eq_or_lt with rfl | ht0'
  · exact .inr ⟨_, h.trans (edge_zero hD e')⟩
  rcases ht'.2.eq_or_lt with rfl | ht1'
  · exact .inr ⟨_, h.trans (edge_one hD e')⟩
  by_cases he : e = e'
  · subst he
    exact .inl ⟨rfl, hi e ⟨ht0, ht1⟩ ⟨ht0', ht1'⟩ h⟩
  · exact absurd h (hd e e' he t ⟨ht0, ht1⟩ t' ⟨ht0', ht1'⟩)

/-- A window starts at the vertex there. -/
theorem edge_of_centre (hD : G.toGraphData = topData D) (hN : 0 < N) {e : Fin D.numEdges} {i : ℕ}
    {v : Fin D.numVertices} (h : centre D N e i = .inl v) : D.edge e (i / N) = D.vertex v := by
  unfold centre at h
  split_ifs at h with hi hi <;> obtain rfl := Sum.inl_injective h
  · simpa [hi] using edge_zero hD e
  · simpa [hi, hN.ne'] using edge_one hD e

theorem quarter_subset {i : ℕ} (hi : i < N) (k : Fin 4) : quarter N i k ⊆ Icc 0 1 := fun t ht => by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.zero_lt_of_lt hi)
  obtain ⟨h1, h2⟩ := (mem_quarter (Nat.zero_lt_of_lt hi)).1 ht
  have hk : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.2
  have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  exact ⟨by_contra fun h => by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) k],
    by_contra fun h => by nlinarith⟩

/-- A quarter of a window is at a vertex at the ends of the edge alone. -/
theorem end_of_vertex_mem (hD : G.toGraphData = topData D) {e : Fin D.numEdges} {i : ℕ} (hi : i < N)
    {k : Fin 4} {v : Fin D.numVertices} (h : D.vertex v ∈ D.edge e '' quarter N i k) :
    k = 0 ∧ i = 0 ∧ D.source e = v ∨ k = 3 ∧ i + 1 = N ∧ D.target e = v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨h1, h2⟩ := (mem_quarter (Nat.zero_lt_of_lt hi)).1 ht
  rcases eq_of_edge_eq_vertex hD (quarter_subset hi k ht) h with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · have : (4 * i + k : ℝ) ≤ 0 := by linarith
    have : 4 * i + k.1 ≤ 0 := by exact_mod_cast this
    exact .inl ⟨Fin.ext (by simp; omega), by omega, hs⟩
  · have : (4 * N : ℝ) ≤ 4 * i + (k + 1) := by linarith
    have : 4 * N ≤ 4 * i + (k.1 + 1) := by exact_mod_cast this
    exact .inr ⟨Fin.ext (by simp; omega), by omega, hs⟩

/-- Quarters of windows meet if they follow one another or at vertices. -/
theorem near_or_end_of_inter (hD : G.toGraphData = topData D) {e e' : Fin D.numEdges} {i i' : ℕ}
    (hi : i < N) (hi' : i' < N) {k k' : Fin 4}
    (h : (D.edge e '' quarter N i k ∩ D.edge e' '' quarter N i' k').Nonempty) :
    (e = e' ∧ 4 * i + k.1 ≤ 4 * i' + k'.1 + 1 ∧ 4 * i' + k'.1 ≤ 4 * i + k.1 + 1) ∨
      ∃ v, (k = 0 ∧ i = 0 ∧ D.source e = v ∨ k = 3 ∧ i + 1 = N ∧ D.target e = v) ∧
        (k' = 0 ∧ i' = 0 ∧ D.source e' = v ∨ k' = 3 ∧ i' + 1 = N ∧ D.target e' = v) := by
  obtain ⟨x, ⟨t, ht, rfl⟩, t', ht', h⟩ := h
  rcases eq_of_edge_eq_edge hD (quarter_subset hi k ht) (quarter_subset hi' k' ht') h.symm with
    ⟨rfl, rfl⟩ | ⟨v, hv⟩
  · obtain ⟨h1, h2⟩ := (mem_quarter (Nat.zero_lt_of_lt hi)).1 ht
    obtain ⟨h3, h4⟩ := (mem_quarter (Nat.zero_lt_of_lt hi)).1 ht'
    have h5 : (4 * i + k : ℝ) ≤ 4 * i' + k' + 1 := by linarith
    have h6 : (4 * i' + k' : ℝ) ≤ 4 * i + k + 1 := by linarith
    exact .inl ⟨rfl, by exact_mod_cast h5, by exact_mod_cast h6⟩
  · exact .inr ⟨v, end_of_vertex_mem hD hi ⟨t, ht, hv⟩,
      end_of_vertex_mem hD hi' ⟨t', ht', h.trans hv⟩⟩

/-- Sets around the pieces that meet only where the pieces do are a frame. -/
theorem isFrame_of_inter (hD : G.toGraphData = topData D) (hN : 2 ≤ N)
    {O : Fin D.numVertices ⊕ Fin D.numEdges × ℕ × Fin 4 → Set S} (hO : ∀ c, IsOpen (O c))
    (h : ∀ c ∈ pieces D N, ∀ c' ∈ pieces D N, (O c ∩ O c').Nonempty →
      (piece D N c ∩ piece D N c').Nonempty) :
    IsFrame D N (fun v => O (.inl v)) (fun e i s => O (.inr (e, i, cond s 3 0)))
      fun e i => O (.inr (e, i, 1)) ∪ O (.inr (e, i, 2)) where
  isOpen v := hO _
  eq_of_vertex v w hvw := by
    have hv := G.vertex_injective
    rw [hD] at hv
    obtain ⟨x, hx, hx'⟩ := h (.inl v) trivial (.inl w) trivial hvw
    exact hv ((mem_singleton_iff.1 hx).symm.trans hx')
  vertex_end v e i hi s hvs := by
    obtain ⟨x, rfl, hx⟩ := h (.inl v) trivial (.inr (e, i, cond s 3 0)) hi hvs
    rcases end_of_vertex_mem hD hi hx with ⟨hk, rfl, rfl⟩ | ⟨hk, hiN, rfl⟩ <;> cases s <;>
      simp_all [centre]
    omega
  vertex_middle v e i hi := by
    rw [disjoint_union_right]
    constructor <;> refine not_not.1 fun hd => ?_ <;>
      obtain ⟨x, rfl, hx⟩ := h (.inl v) trivial (.inr (e, i, _)) hi
        (not_disjoint_iff_nonempty_inter.1 hd) <;>
      simpa using end_of_vertex_mem hD hi hx
  end_end e e' i hi i' hi' s s' hs := by
    rcases near_or_end_of_inter hD hi hi' (h (.inr (e, i, cond s 3 0)) hi
      (.inr (e', i', cond s' 3 0)) hi' hs) with ⟨rfl, h1, h2⟩ | ⟨v, h1, h2⟩
    · refine congrArg (centre D N e) ?_
      cases s <;> cases s' <;> simp at h1 h2 ⊢ <;> omega
    · have key : ∀ (e : Fin D.numEdges) (i : ℕ) (s : Bool),
          (cond s (3 : Fin 4) 0 = 0 ∧ i = 0 ∧ D.source e = v ∨
            cond s (3 : Fin 4) 0 = 3 ∧ i + 1 = N ∧ D.target e = v) →
          centre D N e (i + s.toNat) = .inl v := by
        rintro e i (_ | _) (⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩) <;> simp_all [centre]
      rw [key e i s h1, key e' i' s' h2]
  middle_end e e' i hi i' hi' s hs := by
    have key : ∀ k : Fin 4, k = 1 ∨ k = 2 → (O (.inr (e, i, k)) ∩
        O (.inr (e', i', cond s 3 0))).Nonempty → e = e' ∧ i = i' := fun k hk hs => by
      rcases near_or_end_of_inter hD hi hi' (h (.inr (e, i, k)) hi (.inr (e', i', cond s 3 0)) hi'
        hs) with ⟨rfl, h1, h2⟩ | ⟨v, h1, h2⟩
      · refine ⟨rfl, ?_⟩
        rcases hk with rfl | rfl <;> cases s <;> simp at h1 h2 <;> omega
      · rcases hk with rfl | rfl <;> simp at h1
    obtain ⟨x, hx | hx, hx'⟩ := hs
    exacts [key 1 (.inl rfl) ⟨x, hx, hx'⟩, key 2 (.inr rfl) ⟨x, hx, hx'⟩]
  middle_middle e e' i hi i' hi' hs := by
    have key : ∀ k k' : Fin 4, k = 1 ∨ k = 2 → k' = 1 ∨ k' = 2 → (O (.inr (e, i, k)) ∩
        O (.inr (e', i', k'))).Nonempty → e = e' ∧ i = i' := fun k k' hk hk' hs => by
      rcases near_or_end_of_inter hD hi hi' (h (.inr (e, i, k)) hi (.inr (e', i', k')) hi'
        hs) with ⟨rfl, h1, h2⟩ | ⟨v, h1, h2⟩
      · refine ⟨rfl, ?_⟩
        rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;> simp at h1 h2 <;> omega
      · rcases hk with rfl | rfl <;> simp at h1
    obtain ⟨x, hx | hx, hx' | hx'⟩ := hs
    exacts [key 1 1 (.inl rfl) (.inl rfl) ⟨x, hx, hx'⟩, key 1 2 (.inl rfl) (.inr rfl) ⟨x, hx, hx'⟩,
      key 2 1 (.inr rfl) (.inl rfl) ⟨x, hx, hx'⟩, key 2 2 (.inr rfl) (.inr rfl) ⟨x, hx, hx'⟩]

end Graph

section Frame

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

theorem interior_centredBox_subset :
    interior (centredBox squareCentre (1 / 8)) ⊆ openUnitSquare := fun z hz => by
  rw [interior_centredBox] at hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  norm_num at h1 h2 h3 h4
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Finitely many small discs cover a topological graph; each holds at most one vertex, in its
middle, and no whole edge. -/
theorem exists_discs {G : Canon.StringNet.ColouredGraph (topOrientation σ) U
      (∅ : Canon.StringNet.BoundaryValue S C)} {D : GraphData C S}
    (hD : G.toGraphData = topData D) {ι : Type*} {W₀ : ι → Set S} (hW₀ : ∀ j, IsOpen (W₀ j))
    (hU₀ : U ⊆ ⋃ j, W₀ j) :
    ∃ (F : Set S) (g : S → ℂ → S), F.Finite ∧ range D.vertex ⊆ F ∧ (∀ x ∈ F,
        (∃ j, IsEmbeddedDisc σ (W₀ j) (g x)) ∧
        x ∈ g x '' interior (centredBox squareCentre (1 / 8)) ∧
        (∀ v, D.vertex v ∈ g x '' unitSquare → D.vertex v = x) ∧
        ∀ e, ∃ t ∈ Ico (0 : ℝ) 1, D.edge e t ∉ g x '' unitSquare) ∧
      ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ F,
        D.edge e t ∈ g x '' interior (centredBox squareCentre (1 / 8)) := by
  -- small discs around the points of the surface
  set P : Set S := range D.vertex ∪ range fun e => D.edge e (1 / 2) with hPdef
  have hP : P.Finite := (finite_range _).union (finite_range _)
  have hg : ∀ x ∈ U, ∃ g, (∃ j, IsEmbeddedDisc σ (W₀ j) g) ∧ g squareCentre = x ∧
      ∀ y ∈ P, y ∈ g '' unitSquare → y = x := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hU₀ hx)
    obtain ⟨g, hgx, -, -, hg⟩ := exists_chartDisc (σ := σ) (p := x) (O := W₀ j ∩ (P \ {x})ᶜ)
      (inter_mem ((hW₀ j).mem_nhds hj) ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (by simp))) isCompact_unitSquare squareCentre
    have h := hg (AffineMap.id ℝ ℂ) (by simp) fun z hz => hz
    refine ⟨g, ⟨j, h.mono inter_subset_left⟩, hgx, ?_⟩
    rintro _ hy ⟨z, hz, rfl⟩
    exact not_not.1 fun hyx => (h.mapsTo hz).2 ⟨hy, hyx⟩
  choose! g hg hgx hgP using hg
  have hW : ∀ x ∈ U, g x '' interior (centredBox squareCentre (1 / 8)) ∈ 𝓝 x := fun x hx =>
    (isOpen_image_disc (hg x hx).choose_spec isOpen_interior interior_centredBox_subset).mem_nhds
      ⟨_, mem_interior_centredBox (by norm_num), hgx x hx⟩
  -- finitely many of them cover the edges
  obtain ⟨F, hF, hcov⟩ := (isCompact_iUnion fun e => isCompact_Icc.image_of_continuousOn
    (continuousOn_edge hD e)).elim_nhds_subcover _ fun x hx => hW x <| by
      obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact mapsTo_edge hD e ht
  have hFU : ∀ x ∈ (F : Set S) ∪ range D.vertex, x ∈ U := by
    rintro x (hx | ⟨v, rfl⟩)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 (hF x hx)
      exact mapsTo_edge hD e ht
    · exact vertex_mem_part hD v
  refine ⟨F ∪ range D.vertex, g, F.finite_toSet.union (finite_range _), subset_union_right,
    fun x hx => ⟨hg x (hFU x hx), mem_of_mem_nhds (hW x (hFU x hx)), fun v =>
      hgP x (hFU x hx) _ (.inl ⟨v, rfl⟩), fun e => ?_⟩, fun e t ht => ?_⟩
  · by_cases h : D.edge e (1 / 2) = x
    · refine ⟨0, by norm_num, fun h' => ?_⟩
      have h0 := hgP x (hFU x hx) _ (.inl ⟨_, (edge_zero hD e).symm⟩) h'
      rcases eq_of_edge_eq_vertex hD (by norm_num) (h.trans (h0.symm.trans (edge_zero hD e)))
        with h | h <;> norm_num at h
    · exact ⟨1 / 2, by norm_num, fun h' => h (hgP x (hFU x hx) _ (.inr ⟨e, rfl⟩) h')⟩
  · obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 (hcov (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
    exact ⟨x, .inl hx, h⟩

/-- **Around every topological graph there is a frame** with a small disc around every centre, which
nearby graphs fit, and in which one passes from a nearby piecewise-linear graph to another inside
the middle halves of the windows. -/
theorem exists_frame (hU : IsOpen U) {G : Canon.StringNet.ColouredGraph (topOrientation σ) U
      (∅ : Canon.StringNet.BoundaryValue S C)} {D : GraphData C S}
    (hD : G.toGraphData = topData D) {ι : Type*} {W₀ : ι → Set S} (hW₀ : ∀ j, IsOpen (W₀ j))
    (hU₀ : U ⊆ ⋃ j, W₀ j) :
    ∃ (N : ℕ) (V : Fin D.numVertices → Set S) (A : Fin D.numEdges → ℕ → Bool → Set S)
      (B : Fin D.numEdges → ℕ → Set S), 2 ≤ N ∧ IsFrame D N V A B ∧ (∀ v, V v ⊆ U) ∧
      (∀ e, ∀ i < N, frameWindow A B e i ⊆ U) ∧
      (∀ v, ∃ j g, IsFrameDisc σ (W₀ j) D N V A B (.inl v) g) ∧
      (∀ e, ∀ i < N, 0 < i → ∃ j g, IsFrameDisc σ (W₀ j) D N V A B (.inr (e, i)) g) ∧
      ∃ T ∈ nearby ∅ (D.vertex, D.edge), ∀ p ∈ T, FitsFrame N V A B p ∧ ∀ q ∈ T, ∀ e, ∀ i < N,
        PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1) / N)).domRestrict (p.2 e)) →
        InjOn (p.2 e) (Icc ((i : ℝ) / N) ((i + 1) / N)) →
        PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1) / N)).domRestrict (q.2 e)) →
        InjOn (q.2 e) (Icc ((i : ℝ) / N) ((i + 1) / N)) →
        ∃ γ : ℝ → S, PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1) / N)).domRestrict γ) ∧
          InjOn γ (Icc ((i : ℝ) / N) ((i + 1) / N)) ∧
          EqOn γ (p.2 e) (Icc (i / N) ((i + 1 / 4) / N)) ∧
          EqOn γ (q.2 e) (Icc ((i + 3 / 4) / N) ((i + 1) / N)) ∧
          MapsTo γ (Icc ((i + 1 / 4) / N) ((i + 3 / 4) / N)) (B e i) := by
  obtain ⟨F, g, hF, hvF, hg, hcov⟩ := exists_discs hD hW₀ hU₀
  set W : S → Set S := fun x => g x '' interior (centredBox squareCentre (1 / 8)) with hWdef
  have hW : ∀ x ∈ F, IsOpen (W x) := fun x hx =>
    isOpen_image_disc (hg x hx).1.choose_spec isOpen_interior interior_centredBox_subset
  have hQ : ∀ x ∈ F, IsOpen (g x '' unitSquare)ᶜ := fun x hx => isOpen_compl_iff.2
    (isCompact_unitSquare.image_of_continuousOn
      (continuousOn_disc (hg x hx).1.choose_spec)).isClosed
  -- a fine division
  have key1 := eventually_all.2 fun e => eventually_exists_window (continuousOn_edge hD e) (F := F)
    (W := W) fun t ht => (hcov e t ht).imp fun x hx => ⟨hx.1, (hW x hx.1).mem_nhds hx.2⟩
  have key2 : ∀ᶠ N : ℕ in atTop, ∀ e, ∀ x ∈ F, ∃ t ∈ Ico (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      |u - t| * N ≤ 1 → D.edge e u ∈ (g x '' unitSquare)ᶜ :=
    eventually_all.2 fun e => (eventually_all_finite hF).2 fun x hx => by
      obtain ⟨t, ht, h⟩ := (hg x hx).2.2.2 e
      obtain ⟨A, hA, h⟩ := exists_nhds_window (continuousOn_edge hD e) (Ico_subset_Icc_self ht)
        ((hQ x hx).mem_nhds h)
      filter_upwards [h] with N hN using
        ⟨t, ht, hN t (mem_of_mem_nhdsWithin (Ico_subset_Icc_self ht) hA)⟩
  obtain ⟨N, hN1, hN2, hN⟩ := (key1.and (key2.and (eventually_ge_atTop 2))).exists
  have hN0 : 0 < N := by omega
  -- neighbourhoods of the pieces
  obtain ⟨O, hO, hKO, hO𝒪, hOK⟩ := exists_isOpen_of_inter (finite_pieces (D := D) (N := N))
    (K := piece D N) (𝒪 := insert U (W '' F ∪ (fun x => (g x '' unitSquare)ᶜ) '' F))
    (by
      rintro (v | ⟨e, i, k⟩) hi
      · exact isCompact_singleton
      · exact (isCompact_quarter k).image_of_continuousOn
          ((continuousOn_edge hD e).mono (quarter_subset hi k)))
    (((hF.image _).union (hF.image _)).insert _) (by
      rintro _ (rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      exacts [hU, hW x hx, hQ x hx])
  set V : Fin D.numVertices → Set S := fun v => O (.inl v) with hV
  set A : Fin D.numEdges → ℕ → Bool → Set S := fun e i s => O (.inr (e, i, cond s 3 0)) with hA
  set B : Fin D.numEdges → ℕ → Set S := fun e i => O (.inr (e, i, 1)) ∪ O (.inr (e, i, 2)) with hB
  have hinj : Injective D.vertex := by
    have h := G.vertex_injective
    rwa [hD] at h
  have hwin : ∀ Ω ∈ insert U (W '' F ∪ (fun x => (g x '' unitSquare)ᶜ) '' F), ∀ e, ∀ i < N,
      (∀ t ∈ Icc (0 : ℝ) 1, i ≤ t * N → t * N ≤ i + 1 → D.edge e t ∈ Ω) →
      frameWindow A B e i ⊆ Ω := fun Ω hΩ e i hi h => by
    have h' : ∀ k, O (.inr (e, i, k)) ⊆ Ω := fun k => hO𝒪 _ Ω hΩ <| by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_quarter hN0).1 ht
      have hk : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.2
      exact h t (quarter_subset hi k ht) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    exact union_subset (union_subset (h' 1) (h' 2)) (iUnion_subset fun s => h' _)
  have habs : ∀ x : ℝ, |x| * N = |x * N| := fun x => by rw [abs_mul, Nat.abs_cast]
  have hτ : ∀ {i : ℕ} (s : Bool) {t : ℝ}, i ≤ t * N → t * N ≤ i + 1 →
      |t - (i + s.toNat : ℕ) / N| * N ≤ 1 := fun {i} s t h1 h2 => by
    rw [habs, sub_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hN0.ne'), abs_le]
    cases s <;> simp <;> constructor <;> linarith
  have hdisc : ∀ c, ∀ x ∈ F, (∀ v, c = .inl v → D.vertex v = x) →
      (∀ e, ∀ i < N, ∀ s : Bool, centre D N e (i + s.toNat) = c → ∀ t ∈ Icc (0 : ℝ) 1,
        i ≤ t * N → t * N ≤ i + 1 → D.edge e t ∈ W x) →
      ∃ j, IsFrameDisc σ (W₀ j) D N V A B c (g x) := fun c x hx hcx hw => by
    obtain ⟨j, hj⟩ := (hg x hx).1
    have key : ∀ v, (V v ∩ g x '' unitSquare).Nonempty → D.vertex v = x := fun v ⟨y, hy, hy'⟩ =>
      (hg x hx).2.2.1 v <| not_not.1 fun h => hO𝒪 (.inl v) _ (.inr (.inr ⟨x, hx, rfl⟩))
        (singleton_subset_iff.2 h) hy hy'
    exact ⟨j, {
      isEmbeddedDisc := hj
      vertex := fun v hv => hO𝒪 (.inl v) _ (.inr (.inl ⟨x, hx, rfl⟩)) <|
        singleton_subset_iff.2 <| by
          rw [hcx v hv]
          exact (hg x hx).2.1
      window := fun e i hi s h => hwin _ (.inr (.inl ⟨x, hx, rfl⟩)) e i hi (hw e i hi s h)
      eq_of_vertex := fun v w hv hw => hinj ((key v hv).trans (key w hw).symm)
      exists_disjoint := fun e => by
        obtain ⟨t, ht, h⟩ := hN2 e x hx
        have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
        have ht0 : 0 ≤ t * N := mul_nonneg ht.1 hN'.le
        have hi : ⌊t * N⌋₊ < N := (Nat.floor_lt ht0).2 (mul_lt_of_lt_one_left hN' ht.2)
        refine ⟨_, hi, subset_compl_iff_disjoint_right.1 (hwin _ (.inr (.inr ⟨x, hx, rfl⟩)) e _ hi
          fun u hu h1 h2 => h u hu ?_)⟩
        rw [habs, sub_mul, abs_le]
        constructor <;> linarith [Nat.floor_le ht0, Nat.lt_floor_add_one (t * N)] }⟩
  have hdj : ∀ e, ∀ i < N, ∀ k k' : Fin 4, k.1 + 2 ≤ k'.1 →
      Disjoint (O (.inr (e, i, k))) (O (.inr (e, i, k'))) := fun e i hi k k' hk => by
    refine not_not.1 fun hd => ?_
    rcases near_or_end_of_inter (k := k) (k' := k') hD hi hi (hOK (.inr (e, i, k)) hi
      (.inr (e, i, k')) hi (not_disjoint_iff_nonempty_inter.1 hd)) with ⟨-, h1, h2⟩ | ⟨v, h1, h2⟩
    · omega
    · rcases h1 with ⟨rfl, rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h2 with ⟨rfl, -⟩ | ⟨rfl, h2, -⟩ <;>
        simp at hk
      omega
  -- connected sets around the middles of the windows
  have hmid : ∀ e i, i < N → ∃ M, IsOpen M ∧ _root_.IsPreconnected M ∧
      M ⊆ O (.inr (e, i, 1)) ∩ O (.inr (e, i, 2)) ∧ D.edge e ((i + 1 / 2) / N) ∈ M := by
    intro e i hi
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    have h : ∀ k : Fin 4, k = 1 ∨ k = 2 → D.edge e ((i + 1 / 2) / N) ∈ O (.inr (e, i, k)) :=
      fun k hk => hKO _ ⟨_, half_mem_quarter hN0 hk, rfl⟩
    exact ⟨_, ((hO _).inter (hO _)).connectedComponentIn, isPreconnected_connectedComponentIn,
      connectedComponentIn_subset _ _, mem_connectedComponentIn ⟨h 1 (.inl rfl), h 2 (.inr rfl)⟩⟩
  choose! M hMo hMc hMO hM using hmid
  refine ⟨N, V, A, B, hN, isFrame_of_inter hD hN hO hOK, fun v => hO𝒪 (.inl v) U (mem_insert _ _)
    (singleton_subset_iff.2 (vertex_mem_part hD v)), fun e i hi => hwin U (mem_insert _ _) e i hi
      fun t ht _ _ => mapsTo_edge hD e ht,
    fun v => (hdisc (.inl v) (D.vertex v) (hvF ⟨v, rfl⟩)
      (fun w hw => congrArg D.vertex (Sum.inl_injective hw).symm)
        fun e i hi s h t ht h1 h2 => ?_).imp fun _ h => ⟨_, h⟩,
    fun e i hi hi0 => ?_, {p | (∀ v, p.1 v ∈ V v) ∧ ∀ e, ∀ i < N,
      (∀ k, MapsTo (p.2 e) (quarter N i k) (O (.inr (e, i, k)))) ∧
        p.2 e ((i + 1 / 2) / N) ∈ M e i}, ?_, fun p hp => ⟨⟨hp.1, ?_, ?_, ?_⟩, ?_⟩⟩
  · have hmem : ((i + s.toNat : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
      (div_le_one (Nat.cast_pos.2 hN0)).2 (Nat.cast_le.2 (by cases s <;> simp <;> omega))⟩
    obtain ⟨x, hx, hxw⟩ := hN1 e _ hmem
    obtain rfl := (hg x hx).2.2.1 v <| edge_of_centre hD hN0 h ▸
      image_mono (interior_centredBox_subset.trans openUnitSquare_subset) (hxw _ hmem (by simp))
    exact hxw t ht (hτ s h1 h2)
  · obtain ⟨x, hx, hxw⟩ := hN1 e (i / N) ⟨by positivity,
      (div_le_one (Nat.cast_pos.2 hN0)).2 (Nat.cast_le.2 hi.le)⟩
    refine (hdisc _ x hx (fun v h => (Sum.inr_ne_inl h).elim)
      fun e' i' hi' s h t ht h1 h2 => ?_).imp
      fun _ h => ⟨_, h⟩
    obtain ⟨rfl, rfl⟩ := centre_eq_inr h
    exact hxw t ht (hτ s h1 h2)
  · have h1 : ∀ᶠ q in 𝓝 D.vertex, ∀ v, q v ∈ V v := eventually_all.2 fun v =>
      (continuous_apply v).continuousAt.eventually ((hO (.inl v)).mem_nhds (hKO (.inl v) rfl))
    have h2 : ∀ e, ∀ᶠ γ in closeOn (D.edge e) (Icc 0 1), ∀ i < N,
        (∀ k, MapsTo γ (quarter N i k) (O (.inr (e, i, k)))) ∧ γ ((i + 1 / 2) / N) ∈ M e i :=
      fun e => (eventually_all_finite (finite_lt_nat N)).2 fun i hi => by
        refine (eventually_all.2 fun k => ?_).and ?_
        · have h := eventually_mapsTo (f := D.edge e) (K := Icc 0 1) (isCompact_quarter k).isClosed
            (hO (.inr (e, i, k))) fun t ht => hKO (.inr (e, i, k)) ⟨t, ht.2, rfl⟩
          rwa [inter_eq_right.2 (quarter_subset hi k)] at h
        · have h := eventually_mapsTo (f := D.edge e) (K := Icc 0 1)
            (isClosed_singleton (x := ((i + 1 / 2) / N : ℝ))) (hMo e i hi) (by
              rintro t ⟨-, rfl⟩
              exact hM e i hi)
          filter_upwards [h] with γ hγ using
            hγ ⟨quarter_subset hi 1 (half_mem_quarter hN0 (.inl rfl)), rfl⟩
    exact mem_inf_of_left ((h1.prod_inl _).and ((eventually_pi h2).prod_inr _))
  · exact fun e i hi => (hp.2 e i hi).1 0
  · exact fun e i hi => (((hp.2 e i hi).1 1).union_union ((hp.2 e i hi).1 2)).mono_left
      Icc_subset_Icc_union_Icc
  · exact fun e i hi => (hp.2 e i hi).1 3
  · intro q hq e i hi hp1 hp2 hq1 hq2
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    have hle : ∀ {a b : ℝ}, a ≤ b → (i + a) / N ≤ (i + b) / N := fun h => by gcongr
    obtain ⟨γ, h1, h2, h3, h4, h5⟩ := exists_splice σ (α := p.2 e) (β := q.2 e) (a := i / N)
      (p := (i + 1 / 4) / N) (q := (i + 1 / 2) / N) (r := (i + 3 / 4) / N) (b := (i + 1) / N)
      (by gcongr; norm_num) (hle (by norm_num)) (hle (by norm_num)) (hle (by norm_num))
      (isPLMap_mono hp1 (Icc_subset_Icc le_rfl (hle (by norm_num))))
      (hp2.mono (Icc_subset_Icc le_rfl (hle (by norm_num))))
      (isPLMap_mono hq1 (Icc_subset_Icc (by gcongr; norm_num) le_rfl))
      (hq2.mono (Icc_subset_Icc (by gcongr; norm_num) le_rfl)) (hMo e i hi) (hMc e i hi)
      (hp.2 e i hi).2 (hq.2 e i hi).2
      (((hdj e i hi 0 2 (by simp)).union_right (hdj e i hi 0 3 (by simp))).mono
        (image_subset_iff.2 ((hp.2 e i hi).1 0)) (union_subset (fun x hx => .inl (hMO e i hi hx).2)
          (image_subset_iff.2 ((((hq.2 e i hi).1 2).union_union ((hq.2 e i hi).1 3)).mono_left
            Icc_subset_Icc_union_Icc))))
      (((hdj e i hi 0 3 (by simp)).symm.union_right (hdj e i hi 1 3 (by simp)).symm).mono
        (image_subset_iff.2 ((hq.2 e i hi).1 3)) (union_subset (fun x hx => .inr (hMO e i hi hx).1)
          (image_subset_iff.2 ((((hp.2 e i hi).1 0).union_union ((hp.2 e i hi).1 1)).mono_left
            Icc_subset_Icc_union_Icc))))
    refine ⟨γ, h1, h2, h3, h4, fun t ht => ?_⟩
    rcases h5 ⟨t, ht, rfl⟩ with (⟨u, hu, h⟩ | h) | ⟨u, hu, h⟩
    exacts [.inl (h ▸ (hp.2 e i hi).1 1 hu), .inl (hMO e i hi h).1, .inr (h ▸ (hq.2 e i hi).1 2 hu)]

end Frame

end Links5.StringNet
