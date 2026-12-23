import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.InteriorChain
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Cycles of top degree on bordisms

The two collars of a bordism together are an open embedding of the boundary times the half-line;
pushing along it moves every chain into the interior. A cycle of the dimension of a bordism is a
boundary as soon as it is null at every interior point.
-/

noncomputable section

open Module Set Filter Topology
open scoped Manifold Topology

namespace Canon

/-- On a discrete space every cycle of positive degree one is a boundary. -/
theorem exists_boundary_eq_of_discrete {Z : Type} [TopologicalSpace Z] [DiscreteTopology Z]
    (y : singularChains Z 1) : ∃ v, singularBoundary Z 1 v = y := by
  refine chainsOf_le (H := (singularBoundary Z 1).range) (fun σ _ ↦ ?_)
    (by rw [chainsOf_true]; exact AddSubgroup.mem_top y)
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  obtain ⟨p, rfl⟩ : ∃ p : Z, σ = ContinuousMap.const _ p :=
    ⟨σ (stdSimplex.vertex 0), ContinuousMap.ext fun t ↦
      PreconnectedSpace.constant inferInstance σ.continuous⟩
  refine ⟨SingularSimplex.toChain (ContinuousMap.const _ p : SingularSimplex Z 2), ?_⟩
  have hf : ∀ i : Fin 3, SingularSimplex.face (ContinuousMap.const _ p : SingularSimplex Z 2) i =
      ContinuousMap.const _ p := fun i ↦ rfl
  rw [singularBoundary_toChain, Fin.sum_univ_three]
  simp [hf]

namespace Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

/-- The two collars as one map from the boundary times the half-line. -/
def collars : C((X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1, W.carrier) :=
  ⟨Sum.elim W.inCollar W.outCollar ∘ Homeomorph.sumProdDistrib,
    (W.isOpenEmbedding_inCollar.continuous.sumElim W.isOpenEmbedding_outCollar.continuous).comp
      Homeomorph.sumProdDistrib.continuous⟩

theorem isOpenEmbedding_collars : IsOpenEmbedding W.collars :=
  (W.isOpenEmbedding_inCollar.sumElim W.isOpenEmbedding_outCollar
    (W.isOpenEmbedding_inCollar.injective.sumElim W.isOpenEmbedding_outCollar.injective
      fun a b h ↦ disjoint_left.1 W.disjoint_collars ⟨a, rfl⟩ ⟨b, h.symm⟩)).comp
    Homeomorph.sumProdDistrib.isOpenEmbedding

/-- The new height of the point at height `t`, pushed by `s`. -/
def pushHeight (s t : ℝ) : ℝ :=
  max t (s * (1 + t / 2))

theorem pushHeight_of_two_le {s t : ℝ} (hs : s ≤ 1) (ht : 2 ≤ t) : pushHeight s t = t := by
  refine max_eq_left ?_
  nlinarith

open Classical in
/-- Pushing by `s` along the collars. -/
def pushAlong (s : unitInterval) (w : W.carrier) : W.carrier :=
  if h : w ∈ range W.collars then
    W.collars (h.choose.1, Manifold.halfLineMk (pushHeight s (Manifold.halfLineCoord h.choose.2)))
  else w

theorem pushAlong_collars (s : unitInterval) (p : (X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1) :
    W.pushAlong s (W.collars p) =
      W.collars (p.1, Manifold.halfLineMk (pushHeight s (Manifold.halfLineCoord p.2))) := by
  have h : W.collars p ∈ range W.collars := ⟨p, rfl⟩
  rw [pushAlong, dif_pos h, W.isOpenEmbedding_collars.injective h.choose_spec]

/-- The part of the bordism outside the collars up to height `r`. -/
def away (r : ℝ) : Set W.carrier :=
  (W.collars '' {p | Manifold.halfLineCoord p.2 < r})ᶜ

theorem isClosed_away (r : ℝ) : IsClosed (W.away r) :=
  isClosed_compl_iff.2 (W.isOpenEmbedding_collars.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_snd) continuous_const))

theorem isClosed_image_Icc (r : ℝ) :
    IsClosed (W.collars '' {p | Manifold.halfLineCoord p.2 ≤ r}) := by
  have hc : IsCompact {p : (X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1 |
      Manifold.halfLineCoord p.2 ≤ r} := by
    refine ((isCompact_univ (X := X.carrier ⊕ Y.carrier)).prod
      ((isCompact_Icc (a := 0) (b := r)).image
        Manifold.continuous_halfLineMk)).of_isClosed_subset
      (isClosed_le (Manifold.continuous_halfLineCoord.comp continuous_snd) continuous_const) ?_
    exact fun p hp ↦ ⟨mem_univ _,
      ⟨Manifold.halfLineCoord p.2, ⟨Manifold.halfLineCoord_nonneg _, hp⟩,
        Manifold.halfLineMk_coord _⟩⟩
  exact (hc.image W.collars.continuous).isClosed

theorem pushAlong_eq_self (s : unitInterval) {w : W.carrier}
    (hw : w ∉ W.collars '' {p | Manifold.halfLineCoord p.2 < 2}) : W.pushAlong s w = w := by
  by_cases h : w ∈ range W.collars
  · obtain ⟨p, rfl⟩ := h
    have hp : 2 ≤ Manifold.halfLineCoord p.2 := not_lt.1 fun h ↦ hw ⟨p, h, rfl⟩
    rw [W.pushAlong_collars, pushHeight_of_two_le s.2.2 hp, Manifold.halfLineMk_coord]
  · rw [pushAlong, dif_neg h]

theorem continuous_pushAlong :
    Continuous fun q : unitInterval × W.carrier ↦ W.pushAlong q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  by_cases h : q.2 ∈ W.collars '' {p | Manifold.halfLineCoord p.2 ≤ 2}
  · obtain ⟨p, hp, hq⟩ := h
    have he : IsOpenEmbedding (Prod.map id W.collars :
        unitInterval × ((X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1) →
          unitInterval × W.carrier) :=
      IsOpenEmbedding.id.prodMap W.isOpenEmbedding_collars
    rw [show q = Prod.map id W.collars (q.1, p) from Prod.ext rfl hq.symm,
      ← he.continuousAt_iff]
    refine Continuous.continuousAt ?_
    simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id, W.pushAlong_collars]
    refine W.collars.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (Manifold.continuous_halfLineMk.comp ?_))
    exact (Manifold.continuous_halfLineCoord.comp (continuous_snd.comp continuous_snd)).max
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.add
        ((Manifold.continuous_halfLineCoord.comp (continuous_snd.comp continuous_snd)).div_const 2)))
  · refine ContinuousAt.congr (f := Prod.snd) continuousAt_snd ?_
    filter_upwards [((W.isClosed_image_Icc 2).isOpen_compl.preimage continuous_snd).mem_nhds h]
      with r hr
    exact (W.pushAlong_eq_self r.1 fun ⟨p, hp, e⟩ ↦ hr ⟨p, le_of_lt (show _ < (2 : ℝ) from hp),
      e⟩).symm

/-- Pushing the bordism into its interior. -/
def push : C(W.carrier, W.carrier) :=
  ⟨W.pushAlong 1, W.continuous_pushAlong.comp (continuous_const.prodMk continuous_id)⟩

theorem homotopic_push : (ContinuousMap.id W.carrier).Homotopic W.push := by
  refine ⟨{ toFun := fun q ↦ W.pushAlong q.1 q.2
            continuous_toFun := W.continuous_pushAlong
            map_zero_left := fun w ↦ ?_
            map_one_left := fun _ ↦ rfl }⟩
  by_cases h : w ∈ range W.collars
  · obtain ⟨p, rfl⟩ := h
    show W.pushAlong 0 (W.collars p) = W.collars p
    have := Manifold.halfLineCoord_nonneg p.2
    simp [W.pushAlong_collars, pushHeight, this]
  · exact W.pushAlong_eq_self 0 fun ⟨p, _, e⟩ ↦ h ⟨p, e⟩

theorem isInteriorPoint_of_mem_away {r : ℝ} (hr : 0 < r) {w : W.carrier} (hw : w ∈ W.away r) :
    (collarModel d).IsInteriorPoint w := by
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).2 fun hb ↦ hw ?_
  have hb' : w ∈ (collarModel d).boundary W.carrier := hb
  rw [W.boundary_eq] at hb'
  rcases hb' with ⟨⟨x, t⟩, ht, rfl⟩ | ⟨⟨y, t⟩, ht, rfl⟩ <;> cases ht
  · exact ⟨(Sum.inl x, 0), by simpa using hr, rfl⟩
  · exact ⟨(Sum.inr y, 0), by simpa using hr, rfl⟩

theorem finrank_collarModel (d : ℕ) :
    finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) = d + 1 := by simp

/-- A chart at an interior point, restricted to interior points, with values in Euclidean space. -/
def interiorChart (x : W.carrier) :
    OpenPartialHomeomorph W.carrier (EuclideanSpace ℝ (Fin (d + 1))) :=
  interiorEuclideanChart (collarModel d) (finrank_collarModel d) x

theorem mem_interiorChart_source {x : W.carrier} (hx : (collarModel d).IsInteriorPoint x) :
    x ∈ (W.interiorChart x).source :=
  mem_interiorEuclideanChart_source (finrank_collarModel d) hx

/-- A compact set of interior points is exact from the dimension on. -/
theorem isTopExact_of_isInteriorPoint {A : Set W.carrier} (hA : IsCompact A)
    (hi : ∀ x ∈ A, (collarModel d).IsInteriorPoint x) : IsTopExact (d + 1) A :=
  isTopExact_of_forall_isInteriorPoint (finrank_collarModel d) hA hi

theorem isTopExact_away {r : ℝ} (hr : 0 < r) : IsTopExact (d + 1) (W.away r) :=
  W.isTopExact_of_isInteriorPoint (W.isClosed_away r).isCompact
    fun _ ↦ W.isInteriorPoint_of_mem_away hr

/-- A cycle near the boundary is a boundary. -/
theorem exists_boundary_eq_of_collars {z : singularChains W.carrier (d + 1)}
    (hz : singularBoundary W.carrier d z = 0) (hw : z ∈ chainsWithin (range W.collars) (d + 1)) :
    ∃ b, singularBoundary W.carrier (d + 1) b = z := by
  obtain ⟨u, hu⟩ := exists_pushChain_eq hw
  let g : C(range W.collars, (X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1) :=
    W.isOpenEmbedding_collars.isEmbedding.toHomeomorph.symm
  have hg : W.collars.comp g = subtypeInclusion (range W.collars) :=
    ContinuousMap.ext fun p ↦ congrArg Subtype.val
      (W.isOpenEmbedding_collars.isEmbedding.toHomeomorph.apply_symm_apply p)
  have hu0 : singularBoundary (range W.collars) d u = 0 := by
    refine pushChain_subtypeInclusion_injective _ ?_
    rw [pushChain_singularBoundary, hu, hz, map_zero]
  let y := pushChain g (d + 1) u
  have hy : singularBoundary _ d y = 0 := by
    rw [← pushChain_singularBoundary, hu0, map_zero]
  let i : C(X.carrier ⊕ Y.carrier, (X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1) :=
    ⟨fun x ↦ (x, 0), continuous_id.prodMk continuous_const⟩
  let π : C((X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1, X.carrier ⊕ Y.carrier) :=
    ⟨Prod.fst, continuous_fst⟩
  have hh : (i.comp π).Homotopic (ContinuousMap.id _) := by
    refine ⟨{ toFun := fun q ↦
                (q.2.1, Manifold.halfLineMk ((q.1 : ℝ) * Manifold.halfLineCoord q.2.2))
              continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
                (Manifold.continuous_halfLineMk.comp
                  ((continuous_subtype_val.comp continuous_fst).mul
                  (Manifold.continuous_halfLineCoord.comp (continuous_snd.comp continuous_snd))))
              map_zero_left := fun q ↦ ?_
              map_one_left := fun q ↦ ?_ }⟩
    · exact Prod.ext rfl (by simp [Manifold.halfLineMk_of_nonpos, i])
    · exact Prod.ext rfl (by simp)
  obtain ⟨w, hw'⟩ := exists_boundary_eq_sub_of_homotopic hh hy
  have hπ : singularBoundary (X.carrier ⊕ Y.carrier) d (pushChain π (d + 1) y) = 0 := by
    rw [← pushChain_singularBoundary, hy, map_zero]
  obtain ⟨v, hv⟩ : ∃ v, singularBoundary (X.carrier ⊕ Y.carrier) (d + 1) v =
      pushChain π (d + 1) y := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : DiscreteTopology (X.carrier ⊕ Y.carrier) := discreteTopology_iff_isOpen_singleton.2
        fun x ↦ by
          have e : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} :=
            Set.eq_singleton_iff_unique_mem.2 ⟨mem_chart_source _ x, fun y hy ↦
              (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
                (Subsingleton.elim _ _)⟩
          exact e ▸ (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source
      exact exists_boundary_eq_of_discrete _
    · obtain ⟨a, ha⟩ := IsNullAway.exists_eq_boundary (isTopExact_univ hd.ne'
        (M := X.carrier ⊕ Y.carrier) (d + 1) (pushChain π (d + 1) y) (Nat.le_succ d)
        (by rw [isCycleAway_succ, hπ]; exact zero_mem _) fun e ↦ absurd e (by omega))
      exact ⟨a, ha⟩
  refine ⟨pushChain W.collars (d + 2) (pushChain i (d + 2) v - w), ?_⟩
  rw [← pushChain_singularBoundary, map_sub, ← pushChain_singularBoundary, hv, hw',
    ← pushChain_comp, pushChain_id, sub_sub_cancel]
  show pushChain W.collars (d + 1) (pushChain g (d + 1) u) = z
  rw [← pushChain_comp, hg, hu]

/-- A cycle of the dimension of a bordism that is null at every interior point is a boundary. -/
theorem exists_boundary_eq {z : singularChains W.carrier (d + 1)}
    (hz : singularBoundary W.carrier d z = 0)
    (hloc : ∀ x, (collarModel d).IsInteriorPoint x → IsNullAway {x} z) :
    ∃ b, singularBoundary W.carrier (d + 1) b = z := by
  obtain ⟨e, he⟩ := exists_boundary_eq_sub_of_homotopic W.homotopic_push hz
  rw [pushChain_id] at he
  set z' := pushChain W.push (d + 1) z
  have hz' : singularBoundary W.carrier d z' = 0 := by
    rw [← pushChain_singularBoundary, hz, map_zero]
  obtain ⟨a, ha⟩ := W.isTopExact_away one_pos (d + 1) z' le_rfl
    (by rw [isCycleAway_succ, hz']; exact zero_mem _) fun _ x hx ↦ by
      have h := (hloc x (W.isInteriorPoint_of_mem_away one_pos hx)).sub (isNullAway_boundary e)
      rwa [he, sub_sub_cancel] at h
  rw [away, compl_compl] at ha
  obtain ⟨b, hb⟩ := W.exists_boundary_eq_of_collars
    (show singularBoundary W.carrier d (z' - singularBoundary W.carrier (d + 1) a) = 0 by
      rw [map_sub, hz', singularBoundary_boundary, sub_zero])
    (chainsWithin_mono (image_subset_range _ _) ha)
  exact ⟨e + (b + a), by rw [map_add, map_add, he, hb]; abel⟩

/-- Relative fundamental cycles with the same boundary differ by a boundary. -/
theorem exists_eq_add_boundary {c c' : singularChains W.carrier (d + 1)}
    (hc : IsFundamentalCycle W.orientation c) (hc' : IsFundamentalCycle W.orientation c')
    (he : singularBoundary W.carrier d c = singularBoundary W.carrier d c') :
    ∃ b, c' = c + singularBoundary W.carrier (d + 1) b := by
  obtain ⟨b, hb⟩ := W.exists_boundary_eq (z := c' - c) (by rw [map_sub, he, sub_self]) fun x hx ↦ by
    obtain ⟨σ, s, a, hσ, ha⟩ := hc.2 x hx
    obtain ⟨σ', s', a', hσ', ha'⟩ := hc'.2 x hx
    have hn := hσ'.isNullAway_sub'
      (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)) hσ
    have h := (show IsNullAway ({x} : Set W.carrier) (c' - s' • σ'.toChain) from ⟨a', ha'⟩).add
      (hn.sub (show IsNullAway ({x} : Set W.carrier) (c - s • σ.toChain) from ⟨a, ha⟩))
    convert h using 1
    abel
  exact ⟨b, by rw [hb, add_sub_cancel]⟩

end Bordism

end Canon

end
