import Canon.Other.Proofs.Lemmas.GroupTheory.TreeFold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DualCurves.TwoEdges
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.DeleteRegion

/-!
# Fewest dual circles

When the edges have cyclic stabilisers and the dual circles are as few as possible, the map of
trees that their labels give has no folds, since two circles folded at a vertex could be deleted;
so the tree of the circles maps injectively and each orbit of edges has at most one circle.

## Main results

* `Canon.DualCurves.injective_lift_vertex`
* `Canon.DualCurves.circle_eq_of_smul_edge_eq`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.DualCurves

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {V : Type*} {T : SimpleGraph V} {x₀ : M}
  [MulAction (FundamentalGroup M x₀) V] (C : DualCurves T x₀)

/-- A piece of the circles lies over one circle, the same for its translates. -/
theorem circle_eq_of_smul_eq {g : FundamentalGroup M x₀} {c d : Fin C.card} {x y : ℝ}
    {p : Quotient x₀ (C.band c (x, 0))} {q : Quotient x₀ (C.band d (y, 0))}
    (h : g • Piece.of (W := C.cut.surface) (C.apply_zero_mem c x) p =
      Piece.of (W := C.cut.surface) (C.apply_zero_mem d y) q) : c = d := by
  classical
  rw [Piece.smul_of, Piece.of_eq_of_iff] at h
  obtain ⟨η, hη, -⟩ := h
  have hlc : IsLocallyConstant fun t : I => decide (η t ∈ C.core c) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨e, he⟩ := mem_iUnion.1 (hη t : η t ∈ bandCores C.band)
    have hopen : IsOpen (range (C.band e)) :=
      (C.isAnnularBand e).isLocalDiffeomorph.isOpenMap.isOpen_range
    filter_upwards [(hopen.preimage η.continuous).mem_nhds (C.core_subset_range e he)] with t' ht'
    have hiff : ∀ s, η s ∈ range (C.band e) → (η s ∈ C.core c ↔ e = c) := fun s hs => by
      refine ⟨fun hc => ?_, fun he' => C.mem_core_of_mem (he' ▸ hs) (hη s)⟩
      by_contra hne
      exact disjoint_left.1 (C.pairwise_disjoint hne) hs (C.core_subset_range c hc)
    simp only [hiff t' ht', hiff t (C.core_subset_range e he)]
  have h01 := hlc.apply_eq_of_preconnectedSpace 0 1
  simp only [η.source, η.target, C.apply_zero_mem_core c x, decide_true] at h01
  have hy : C.band d (y, 0) ∈ C.core c := by simpa using h01.symm
  by_contra hne
  exact disjoint_left.1 (C.pairwise_disjoint hne) (C.core_subset_range c hy) (mem_range_self _)

/-- Any piece of a circle is a translate of any other. -/
theorem exists_smul_eq [PathConnectedSpace M] {c : Fin C.card} {x y : ℝ}
    (p : Quotient x₀ (C.band c (x, 0))) (q : Quotient x₀ (C.band c (y, 0))) :
    ∃ g : FundamentalGroup M x₀, g • Piece.of (W := C.cut.surface) (C.apply_zero_mem c x) p =
      Piece.of (W := C.cut.surface) (C.apply_zero_mem c y) q := by
  obtain ⟨η, hη⟩ := C.joinedIn_core c (C.apply_zero_mem_core c x) (C.apply_zero_mem_core c y)
  refine ⟨(FundamentalGroup.fromPath (q.trans (p.trans (qmk η)).symm))⁻¹, ?_⟩
  rw [← Piece.of_trans (W := C.cut.surface) (C.apply_zero_mem c x) (C.apply_zero_mem c y) p η
    fun t => C.core_subset_bandCores c (hη t), Piece.smul_of, inv_inv]
  show Piece.of _ ((q.trans (p.trans (qmk η)).symm).trans (p.trans (qmk η))) = _
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

variable [IsManifold (𝓡 2) ∞ M] [ConnectedSpace M]

/-- With the fewest circles the labels of the vertices are injective on the tree of the circles. -/
theorem injective_lift_vertex (o : ManifoldOrientation (𝓡 2) M)
    (hmin : ∀ C' : DualCurves T x₀, C.card ≤ C'.card) (hT : T.IsTree)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T)
    (hcyc : ∀ u v, T.Adj u v → ∃ d : FundamentalGroup M x₀,
      ∀ g : FundamentalGroup M x₀, g • (u, v) = (u, v) → g ∈ Subgroup.zpowers d) :
    Injective (Piece.lift (x₀ := x₀) (W := C.cut.surfaceᶜ) C.vertex) := by
  classical
  have hess : ∀ c, ¬ (C.coreLoop c).Homotopic (Path.refl _) := fun c h => by
    obtain ⟨C', hC'⟩ := C.exists_card_lt_of_nullhomotopic c h
    exact hC'.not_ge (hmin C')
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡 2) (M := M)
  obtain ⟨E, _, π, hπ, hπs, hE, _⟩ := exists_simplyConnected_covering (X := M) hloc
  have hp : IsUniversalCover π := ⟨hπ, hπs, hE⟩
  obtain ⟨w₀, rfl⟩ := hp.surjective x₀
  let f : Piece (π w₀) C.cut.surfaceᶜ → V := Piece.lift C.vertex
  have hfsmul : ∀ (g : FundamentalGroup M (π w₀)) P, f (g • P) = g • f P :=
    fun g P => Piece.lift_smul C.vertex g P
  -- adjacent vertices are the ends of an edge, and their labels the ends of its label
  have hends : ∀ {u w : Piece (π w₀) C.cut.surfaceᶜ}, (C.cut.graph (π w₀)).Adj u w →
      ∃ e, (C.cut.minus e = u ∧ C.cut.plus e = w ∨ C.cut.minus e = w ∧ C.cut.plus e = u) := by
    intro u w h
    rcases (C.cut.graph_adj_iff hloc).1 h with ⟨e, h⟩ | ⟨e, h⟩
    exacts [⟨e, .inl h⟩, ⟨e, .inr h⟩]
  have hedge : ∀ e, Piece.lift C.edge e = (f (C.cut.minus e), f (C.cut.plus e)) := fun e =>
    Prod.ext (C.lift_vertex_minus e).symm (C.lift_vertex_plus e).symm
  have hadj : ∀ {u w}, (C.cut.graph (π w₀)).Adj u w → T.Adj (f u) (f w) := fun h => by
    obtain ⟨e, he⟩ := hends h
    have h' := C.adj_lift_edge e
    rw [hedge] at h'
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h', h'.symm]
  refine TreeSplitting.injective_of_no_fold (T' := C.cut.graph (π w₀)) hT
    (fun u w h => (hadj h).ne) (fun v s t hs ht hst => ?_) (C.cut.isTree_graph hloc).connected
  suffices hne : f s ≠ f t by
    rw [SimpleGraph.dist_eq_one_iff_adj.2 (hadj hs), SimpleGraph.dist_eq_one_iff_adj.2 (hadj ht)]
    by_contra hd
    obtain ⟨a, -, ha, ha'⟩ := TreeSplitting.exists_adj_of_dist_ne hT (r := f v) (s := f s)
      (t := f t) (by
        rwa [SimpleGraph.dist_eq_one_iff_adj.2 (hadj hs),
          SimpleGraph.dist_eq_one_iff_adj.2 (hadj ht)])
    rw [SimpleGraph.dist_eq_one_iff_adj.2 (hadj hs), Nat.succ_inj,
      hT.connected.dist_eq_zero_iff] at ha
    rw [SimpleGraph.dist_eq_one_iff_adj.2 (hadj ht), Nat.succ_inj,
      hT.connected.dist_eq_zero_iff] at ha'
    exact hne (ha.symm.trans ha')
  intro hst'
  obtain ⟨e, he⟩ := hends hs
  obtain ⟨e', he'⟩ := hends ht
  obtain ⟨y, hy, p, hpe⟩ := e.exists_of
  obtain ⟨⟨c, x⟩, rfl⟩ := C.exists_apply_zero_eq hy
  obtain ⟨y', hy', q, hqe⟩ := e'.exists_of
  obtain ⟨⟨c', x'⟩, rfl⟩ := C.exists_apply_zero_eq hy'
  simp only at p q hpe hqe
  have hee' : e ≠ e' := fun h => by
    subst h
    rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he' with ⟨a', b'⟩ | ⟨a', b'⟩
    · exact hst (b.symm.trans b')
    · exact hs.ne (b'.symm.trans b)
    · exact ht.ne (b.symm.trans b')
    · exact hst (a.symm.trans a')
  -- the two labels
  have hlab : Piece.lift C.edge e' = Piece.lift C.edge e ∨
      Piece.lift C.edge e' = (Piece.lift C.edge e).swap := by
    rw [hedge, hedge]
    rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he' with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      simp [a, b, a', b', hst']
  have hcc' : c ≠ c' := by
    rintro rfl
    rcases hlab with h | h
    · rw [← hpe, ← hqe] at h hee'
      exact hee' (C.eq_of_lift_edge_eq o hess hcyc p q h.symm)
    · obtain ⟨g, hg⟩ := C.exists_smul_eq p q
      rw [hpe, hqe] at hg
      rw [← hg, Piece.lift_smul] at h
      exact hinv g (C.adj_lift_edge e) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hstabE : ∀ {d : Fin C.card} {z : ℝ} (r : Quotient (π w₀) (C.band d (z, 0))),
      ∀ g : FundamentalGroup M (π w₀),
      (g • Piece.of (W := C.cut.surface) (C.apply_zero_mem d z) r =
          Piece.of (C.apply_zero_mem d z) r ↔
        g • Piece.lift C.edge (Piece.of (W := C.cut.surface) (C.apply_zero_mem d z) r) =
          Piece.lift C.edge (Piece.of (W := C.cut.surface) (C.apply_zero_mem d z) r)) :=
    fun {d z} r g => by
    refine ⟨fun h => by rw [← Piece.lift_smul, h], fun h => ?_⟩
    rw [← Piece.lift_smul, Piece.smul_of] at h
    rw [Piece.smul_of]
    exact C.eq_of_lift_edge_eq o hess hcyc _ _ h
  have hstab : MulAction.stabilizer (FundamentalGroup M (π w₀)) e =
      MulAction.stabilizer (FundamentalGroup M (π w₀)) e' := by
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← hpe, ← hqe]
    refine (hstabE p g).trans (Iff.trans ?_ (hstabE q g).symm)
    rw [hpe, hqe]
    rcases hlab with h | h <;> rw [h]
    rw [show g • (Piece.lift C.edge e).swap = (g • Piece.lift C.edge e).swap from rfl]
    exact Prod.swap_injective.eq_iff.symm
  have hev : C.cut.minus e = v ∨ C.cut.plus e = v := he.imp And.left And.right
  have hev' : C.cut.minus e' = v ∨ C.cut.plus e' = v := he'.imp And.left And.right
  have hall : ∀ i, C.cut.minus i = v ∨ C.cut.plus i = v → i = e ∨ i = e' := fun i hi =>
    C.eq_or_eq_of_stabilizer_eq o hp hess hev hev' hi hee' hstab
  have hnbr : ∀ u, (C.cut.graph (π w₀)).Adj v u → u = s ∨ u = t := fun u hu => by
    obtain ⟨i, hi⟩ := hends hu
    rcases hall i (hi.imp And.left And.right) with rfl | rfl
    · refine .inl ?_
      rcases hi with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he with ⟨a', b'⟩ | ⟨a', b'⟩
      · exact b.symm.trans b'
      · exact absurd (a.symm.trans (a'.trans rfl)) hs.ne
      · exact absurd (b.symm.trans (b'.trans rfl)) hs.ne
      · exact a.symm.trans a'
    · refine .inr ?_
      rcases hi with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he' with ⟨a', b'⟩ | ⟨a', b'⟩
      · exact b.symm.trans b'
      · exact absurd (a.symm.trans (a'.trans rfl)) ht.ne
      · exact absurd (b.symm.trans (b'.trans rfl)) ht.ne
      · exact a.symm.trans a'
  have hcircle : ∀ (g : FundamentalGroup M (π w₀)), g • e ≠ e' := fun g h => by
    rw [← hpe, ← hqe] at h
    exact hcc' (C.circle_eq_of_smul_eq h)
  -- the neighbours of the vertex are not its translates
  have hnot : ∀ g : FundamentalGroup M (π w₀), g • v ≠ s ∧ g • v ≠ t := by
    have key : ∀ {i j : Piece (π w₀) C.cut.surface} {u : Piece (π w₀) C.cut.surfaceᶜ},
        (C.cut.graph (π w₀)).Adj v u →
        (C.cut.minus i = v ∧ C.cut.plus i = u ∨ C.cut.minus i = u ∧ C.cut.plus i = v) →
        (∀ k, C.cut.minus k = v ∨ C.cut.plus k = v → k = i ∨ k = j) →
        (∀ g : FundamentalGroup M (π w₀), g • i ≠ j) →
        ∀ g : FundamentalGroup M (π w₀), g • v ≠ u := by
      rintro i j u hu hi hk hij g rfl
      have hk' : C.cut.minus (g⁻¹ • i) = v ∨ C.cut.plus (g⁻¹ • i) = v := by
        rw [C.cut.minus_smul, C.cut.plus_smul]
        rcases hi with ⟨-, b⟩ | ⟨a, -⟩
        exacts [.inr (by rw [b, inv_smul_smul]), .inl (by rw [a, inv_smul_smul])]
      rcases hk _ hk' with h | h
      · have h' : g • i = i := (inv_smul_eq_iff.1 h).symm
        rcases hi with ⟨a, b⟩ | ⟨a, b⟩
        · have e1 : g • v = v := by rw [← a, ← C.cut.minus_smul, h']
          exact hu.ne e1.symm
        · have e1 : g • v = v := by rw [← b, ← C.cut.plus_smul, h']
          exact hu.ne e1.symm
      · exact hij _ h
    exact fun g => ⟨key hs he hall hcircle g,
      key ht he' (fun k hk => (hall k hk).symm) (fun g h => hcircle g⁻¹
        (inv_smul_eq_iff.2 h.symm)) g⟩
  -- the new labels
  have hfix : ∀ g : FundamentalGroup M (π w₀), g • v = v → g • f s = f s := fun g hg => by
    have hgs : (C.cut.graph (π w₀)).Adj v (g • s) := by
      have := C.cut.preservesAdj g hs
      rwa [hg] at this
    rw [← hfsmul]
    rcases hnbr _ hgs with h | h <;> rw [h]
    exact hst'.symm
  let F : Piece (π w₀) C.cut.surfaceᶜ → V := fun P =>
    if h : ∃ g : FundamentalGroup M (π w₀), g • v = P then h.choose • f s else f P
  have hFv : ∀ g : FundamentalGroup M (π w₀), F (g • v) = g • f s := fun g => by
    have h : ∃ k : FundamentalGroup M (π w₀), k • v = g • v := ⟨g, rfl⟩
    have hk : (g⁻¹ * h.choose) • v = v := by rw [mul_smul, h.choose_spec, inv_smul_smul]
    simp only [F, dif_pos h]
    exact inv_smul_eq_iff.1 ((mul_smul _ _ _).symm.trans (hfix _ hk))
  have hFsmul : ∀ (g : FundamentalGroup M (π w₀)) P, F (g • P) = g • F P := fun g P => by
    by_cases h : ∃ k : FundamentalGroup M (π w₀), k • v = P
    · obtain ⟨k, rfl⟩ := h
      rw [smul_smul, hFv, hFv, mul_smul]
    · have h' : ¬ ∃ k : FundamentalGroup M (π w₀), k • v = g • P := fun ⟨k, hk⟩ =>
        h ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩
      simp only [F, dif_neg h, dif_neg h', hfsmul]
  have hFst : F s = f s ∧ F t = f t :=
    ⟨dif_neg fun ⟨g, hg⟩ => (hnot g).1 hg, dif_neg fun ⟨g, hg⟩ => (hnot g).2 hg⟩
  set D : Set M := range (C.band c) ∪ range (C.band c')
  have hD : IsOpen D := (C.isAnnularBand c).isLocalDiffeomorph.isOpenMap.isOpen_range.union
    (C.isAnnularBand c').isLocalDiffeomorph.isOpenMap.isOpen_range
  obtain ⟨L, hL⟩ := C.cut.exists_labelling_compl_diff
    (hD.preimage continuous_subtype_val) F hFsmul fun y hy hyD r => by
    obtain ⟨⟨d, z⟩, rfl⟩ := C.exists_apply_zero_eq hy
    simp only at r
    have hflat : ∀ {i : Piece (π w₀) C.cut.surface} {u : Piece (π w₀) C.cut.surfaceᶜ},
        (C.cut.minus i = v ∧ C.cut.plus i = u ∨ C.cut.minus i = u ∧ C.cut.plus i = v) →
        F u = f s → ∀ g : FundamentalGroup M (π w₀),
          F (C.cut.minus (g • i)) = F (C.cut.plus (g • i)) := by
      intro i u hi hu g
      have hv : F v = f s := by
        have h := hFv 1
        rwa [one_smul, one_smul] at h
      rcases hi with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rw [C.cut.minus_smul, C.cut.plus_smul, a, b, hFsmul, hFsmul, hv, hu]
    rcases hyD with h | h
    · obtain rfl : d = c := by
        by_contra hne
        exact disjoint_left.1 (C.pairwise_disjoint hne) (mem_range_self _) h
      obtain ⟨g, hg⟩ := C.exists_smul_eq p r
      rw [hpe] at hg
      exact hg ▸ hflat he hFst.1 g
    · obtain rfl : d = c' := by
        by_contra hne
        exact disjoint_left.1 (C.pairwise_disjoint hne) (mem_range_self _) h
      obtain ⟨g, hg⟩ := C.exists_smul_eq q r
      rw [hqe] at hg
      exact hg ▸ hflat he' (hFst.2.trans hst'.symm) g
  -- the circles that are left
  let Keep := {d : Fin C.card // d ≠ c ∧ d ≠ c'}
  set m := Fintype.card Keep
  let emb : Fin m → Fin C.card := fun i => ((Fintype.equivFin Keep).symm i).1
  have hemb : Injective emb := Subtype.val_injective.comp (Equiv.injective _)
  set B : Fin m → ℝ × ℝ → M := fun i => C.band (emb i)
  have hkeep : (bandCores B)ᶜ ⊆ (C.cut.surface \ D)ᶜ := compl_subset_compl.2 fun y hy => by
    obtain ⟨d, hd⟩ := mem_iUnion.1 (hy.1 : y ∈ bandCores C.band)
    have hdc : d ≠ c ∧ d ≠ c' := by
      constructor <;> rintro rfl
      exacts [hy.2 (.inl (C.core_subset_range _ hd)), hy.2 (.inr (C.core_subset_range _ hd))]
    refine mem_iUnion.2 ⟨Fintype.equivFin Keep ⟨d, hdc⟩, ?_⟩
    simp only [B, emb, Equiv.symm_apply_apply]
    exact hd
  have hsub : bandCores B ⊆ bandCores C.band :=
    iUnion_subset fun i => C.core_subset_bandCores (emb i)
  let C' : DualCurves T (π w₀) := {
    card := m
    band := B
    isAnnularBand := fun i => C.isAnnularBand _
    pairwise_disjoint := C.pairwise_disjoint.comp_of_injective hemb
    vertex := L.restrict hkeep
    edge := C.edge.restrict hsub
    adj := fun y hy p => C.adj y (hsub hy) p
    vertex_band := fun i z r h0 hz k => by
      set P := Piece.of (W := C.cut.surface) (C.apply_zero_mem (emb i) z) k
      set k' := k.trans (qmk (bandSegment (C.isAnnularBand (emb i)) z r))
      have hP : ∀ g : FundamentalGroup M (π w₀), g • v ≠ C.cut.minus P ∧ g • v ≠ C.cut.plus P := by
        intro g
        have key : ¬ (C.cut.minus (g⁻¹ • P) = v ∨ C.cut.plus (g⁻¹ • P) = v) := fun h => by
          obtain ⟨hd, hd'⟩ := ((Fintype.equivFin Keep).symm i).2
          rcases hall _ h with h | h
          · rw [← hpe] at h; exact hd (C.circle_eq_of_smul_eq h)
          · rw [← hqe] at h; exact hd' (C.circle_eq_of_smul_eq h)
        constructor <;> intro h
        · exact key (.inl (by rw [C.cut.minus_smul, ← h, inv_smul_smul]))
        · exact key (.inr (by rw [C.cut.plus_smul, ← h, inv_smul_smul]))
      have hval : ∀ hr : r ≠ 0,
          (L.restrict hkeep).toFun _ hz k' = F (C.cut.side hr P) ∧
            ∀ {a : ℝ} (ha : a ≠ 0), 0 < a * r → C.cut.side hr P = C.cut.side ha P := fun hr => by
        have hzc : C.band (emb i) (z, r) ∈ C.cut.surfaceᶜ := fun h =>
          hr ((C.band_mem_iff (emb i) z r).1 h)
        have hside : Piece.of hzc k' = C.cut.side hr P := by
          rw [TwoSidedCut.side_of, TwoSidedCut.out_eq]
          have hh : ∀ {u u' : M} (e : u = u') (hu : u ∈ C.cut.surfaceᶜ) (hu' : u' ∈ C.cut.surfaceᶜ)
              (α : Path (C.band (emb i) (z, 0)) u) (α' : Path (C.band (emb i) (z, 0)) u'),
              (∀ t, α t = α' t) →
                Piece.of hu (k.trans (qmk α)) = Piece.of hu' (k.trans (qmk α')) := by
            rintro u u' rfl hu hu' α α' h
            rw [show α = α' from Path.ext (funext h)]
          refine (hh (C.cut_collar_band (emb i) z r (C.apply_zero_mem _ z)) _ hzc _ _
            fun t => ?_).symm
          show C.cut.collar (_, _) = _
          rw [cut_collar_band]
          rfl
        refine ⟨(hL _ hzc k').trans (congrArg F hside), fun {a} ha hat => ?_⟩
        exact (TwoSidedCut.side_of _ _ _ _).trans (C.cut.side_of_out ha hr hat
          ⟨C.band (emb i) (z, 0), C.apply_zero_mem (emb i) z⟩ k).symm
      constructor <;> intro h
      · obtain ⟨h1, h2⟩ := hval h.ne
        rw [h1, h2 (neg_ne_zero.2 one_ne_zero) (by linarith),
          show F (C.cut.minus P) = f (C.cut.minus P) from dif_neg fun ⟨g, hg⟩ => (hP g).1 hg]
        exact C.lift_vertex_minus P
      · obtain ⟨h1, h2⟩ := hval h.ne'
        rw [h1, h2 one_ne_zero (by linarith),
          show F (C.cut.plus P) = f (C.cut.plus P) from dif_neg fun ⟨g, hg⟩ => (hP g).2 hg]
        exact C.lift_vertex_plus P }
  refine (hmin C').not_gt ?_
  exact (Fintype.card_subtype_lt (p := fun d => d ≠ c ∧ d ≠ c') (x := c)
    fun h => h.1 rfl).trans_eq (Fintype.card_fin _)

/-- With the fewest circles each orbit of unordered edges has at most one circle. -/
theorem circle_eq_of_smul_edge_eq (o : ManifoldOrientation (𝓡 2) M)
    (hmin : ∀ C' : DualCurves T x₀, C.card ≤ C'.card) (hT : T.IsTree)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T)
    (hcyc : ∀ u v, T.Adj u v → ∃ d : FundamentalGroup M x₀,
      ∀ g : FundamentalGroup M x₀, g • (u, v) = (u, v) → g ∈ Subgroup.zpowers d)
    {c d : Fin C.card} {x y : ℝ} (p : Quotient x₀ (C.band c (x, 0)))
    (q : Quotient x₀ (C.band d (y, 0))) {g : FundamentalGroup M x₀}
    (h : s(g • (C.edge.toFun _ (C.apply_zero_mem c x) p).1,
        g • (C.edge.toFun _ (C.apply_zero_mem c x) p).2) =
      s((C.edge.toFun _ (C.apply_zero_mem d y) q).1,
        (C.edge.toFun _ (C.apply_zero_mem d y) q).2)) : c = d := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡 2) (M := M)
  have hinj := C.injective_lift_vertex o hmin hT hinv hcyc
  set P := Piece.of (W := C.cut.surface) (C.apply_zero_mem c x) p
  set Q := Piece.of (W := C.cut.surface) (C.apply_zero_mem d y) q
  change s(g • (Piece.lift C.edge P).1, g • (Piece.lift C.edge P).2) =
    s((Piece.lift C.edge Q).1, (Piece.lift C.edge Q).2) at h
  rw [← C.lift_vertex_minus, ← C.lift_vertex_plus, ← C.lift_vertex_minus, ← C.lift_vertex_plus,
    ← Piece.lift_smul, ← Piece.lift_smul, ← C.cut.minus_smul, ← C.cut.plus_smul] at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact C.circle_eq_of_smul_eq (C.cut.ends_injective hloc (hinj h1) (hinj h2))
  · exact (C.cut.minus_ne_plus hloc _ _ ⟨hinj h1, hinj h2⟩).elim

end Canon.DualCurves

end
