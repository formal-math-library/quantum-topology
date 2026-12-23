/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.GraphBasis.Proofs.Manifold.SurgeryStep
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Spanning.Proofs.CarriedGraph
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Spanning.Proofs.SpherePair

/-!
# Connected fillings are enough

A filling with several components is joined into a connected one by tubes made off a closed set
which holds the graph.  As the space of two spheres is a line spanned by a connected filling, its
vector changes by a number only.

## Main results

* `ShortProofs.SurgeryHQFT.exists_join_step`: one tube.
* `ShortProofs.SurgeryHQFT.exists_connected_fillingVector_eq_smul`: the connected filling.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Set Function Filter Metric
open scoped Manifold ContDiff Topology
open SkeinStructure.GraphBasis (fillingVector)

noncomputable section

universe w v u

namespace ShortProofs.SurgeryHQFT

/-- A closed set of a bordism misses an interior point near each point outside it. -/
theorem exists_interior_notMem {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)
    {K : Set W.carrier} (hK : IsClosed K) {p : W.carrier} (hp : p ∉ K) :
    ∃ q ∈ connectedComponent p, q ∉ K ∧ (𝓡∂ (m + 1)).IsInteriorPoint q := by
  by_cases h : p ∈ (𝓡∂ (m + 1)).boundary W.carrier
  · rw [← W.range_boundaryMap] at h
    obtain ⟨v, rfl⟩ := h
    let γ : ℝ → W.carrier := fun t => W.doubleCollar (Manifold.halfLineMk t, v)
    have hγ : Continuous γ := W.isOpenEmbedding_doubleCollar.continuous.comp
      (Manifold.continuous_halfLineMk.prodMk continuous_const)
    have hγ0 : γ 0 = W.boundaryMap v := W.doubleCollar_zero v
    have hev : γ ⁻¹' Kᶜ ∈ 𝓝 (0 : ℝ) :=
      hγ.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds (by rwa [hγ0]))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
    refine ⟨γ (ε / 2), ?_, hball (by rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos (by linarith)]
                                     linarith), ?_⟩
    · rw [← hγ0]
      exact (isPreconnected_range hγ).subset_connectedComponent (mem_range_self 0)
        (mem_range_self _)
    · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      have := (W.doubleCollar_mem_boundary_iff (Manifold.halfLineMk (ε / 2), v)).1 hb
      rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith)] at this
      linarith
  · exact ⟨p, mem_connectedComponent, hp,
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p).2 h⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty} {S : DecoratedSurface C}
  {B₀ : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface (pairSurface C).surface}

/-- A finite set of interior points off a closed set that meets every non-empty clopen set. -/
def IsComponentSystem (W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
    S.surface) (K : Set W.carrier) (P : Finset W.carrier) : Prop :=
  (∀ p ∈ P, p ∉ K ∧ (𝓡∂ (2 + 1)).IsInteriorPoint p) ∧
    ∀ U : Set W.carrier, IsClopen U → U.Nonempty → ∃ p ∈ P, p ∈ U

/-- The map `j` carries a neighbourhood of `K` and of the boundary into `W₁`, keeping the
orientations and the outgoing collar, and the graph `T` onto `T₁`. -/
def IsJoining (W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) (K : Set W.carrier)
    (W₁ : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    (T₁ : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W₁)
    (j : W.carrier → W₁.carrier) (O : Set W.carrier) : Prop :=
  IsOpen O ∧ K ⊆ O ∧ InjOn j O ∧
    (∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j x ∧
      W.orientation.PreservesAt W₁.orientation j x) ∧
    (∀ y, W.outEnd y ∈ O ∧ j ∘ W.outCollar =ᶠ[𝓝 (Manifold.halfLineMk 0, y)] W₁.outCollar) ∧
    T₁.figure = T.figure.map j

/-- **One tube.**  Two of the points of a system are joined by a tube off the closed set; the
vector changes by a number and one point less is needed. -/
theorem exists_join_step (hfun : IsGraphFunctor obj map μ u) [ConnectedSpace B₀.carrier]
    (hspan : ∀ x : obj (pairSurface C), ∃ c : k, x = c • fillingVector map u
      (DecoratedCobordism.plain (S := DecoratedSurface.empty) (S' := pairSurface C) rfl
        (marks_pairSurface C) B₀ 0))
    (W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) (n : ℤ) {K : Set W.carrier}
    (hK : IsClosed K) (hT₁ : ∀ z ∈ T.figure.1, z.1 ∈ K)
    (hT₂ : ∀ w ∈ T.figure.2, ∀ q, w.1 q ∈ K) {P : Finset W.carrier}
    (hP : IsComponentSystem W K P) {a b : W.carrier} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    ∃ (W₁ : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
      (j : W.carrier → W₁.carrier) (O : Set W.carrier)
      (T₁ : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W₁) (c : k)
      (P₁ : Finset W₁.carrier),
      IsJoining W T K W₁ T₁ j O ∧ IsComponentSystem W₁ (j '' K) P₁ ∧ P₁.Nonempty ∧
        P₁.card < P.card ∧
        fillingVector map u (⟨W, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
          c • fillingVector map u (⟨W₁, T₁, n⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  classical
  -- the balls
  obtain ⟨Ua, Ub, hUa, hUb, haU, hbU, hUd⟩ := t2_separation hab
  let F : Finset W.carrier := (P.erase a).erase b
  have hF : ∀ p, p ∈ F ↔ p ≠ b ∧ p ≠ a ∧ p ∈ P := fun p => by simp [F]
  have havoid : IsOpen (Kᶜ ∩ (↑F : Set W.carrier)ᶜ) :=
    hK.isOpen_compl.inter F.finite_toSet.isClosed.isOpen_compl
  obtain ⟨i₁, h₁, h₁0, hi₁⟩ := exists_isBall_subset (hP.1 a ha).2
    ((hUa.inter havoid).mem_nhds ⟨haU, (hP.1 a ha).1, fun h => ((hF a).1 h).2.1 rfl⟩)
  obtain ⟨i₂, h₂, h₂0, hi₂⟩ := exists_isBall_subset (hP.1 b hb).2
    ((hUb.inter havoid).mem_nhds ⟨hbU, (hP.1 b hb).1, fun h => ((hF b).1 h).1 rfl⟩)
  have hd : Disjoint (range i₁) (range i₂) :=
    hUd.mono (hi₁.trans inter_subset_left) (hi₂.trans inter_subset_left)
  obtain ⟨B, V, jB, jV, hG, hrB, -⟩ := exists_isGluing_ballPair W h₁ h₂ hd
  have hBsub : range jB ⊆ Kᶜ ∩ (↑F : Set W.carrier)ᶜ := by
    rw [hrB]
    rintro x (⟨v, -, rfl⟩ | ⟨v, -, rfl⟩)
    exacts [(hi₁ (mem_range_self v)).2, (hi₂ (mem_range_self v)).2]
  have hA : IsClosed (range jB) := (isCompact_range hG.continuous_left).isClosed
  have haB : a ∈ range jB := by
    rw [hrB, ← h₁0]
    exact Or.inl (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
  have hbB : b ∈ range jB := by
    rw [hrB, ← h₂0]
    exact Or.inr (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
  have hAint : ∀ x ∈ range jB, (𝓡∂ (2 + 1)).IsInteriorPoint x := by
    rw [hrB]
    rintro x (⟨v, -, rfl⟩ | ⟨v, -, rfl⟩)
    exacts [h₁.isInteriorPoint v, h₂.isInteriorPoint v]
  -- the open part of the piece that is left
  have : Nonempty V.carrier :=
    ⟨V.inEnd (Sum.inl (Classical.arbitrary (ClosedOrientedManifold.sphere 2).carrier))⟩
  let Q : Set V.carrier := (V.inCollar '' {p | p.1.1 0 = 0})ᶜ
  have hseam : ∀ {w : B.carrier} {v : V.carrier}, jB w = jV v → v ∉ Q := fun h hv => by
    obtain ⟨y, -, rfl⟩ := (hG.eq_iff _ _).1 h
    exact hv ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hQ : Q = jV ⁻¹' (range jB)ᶜ := by
    ext v
    refine ⟨fun hv ⟨w, hw⟩ => hseam hw hv, fun hv ⟨⟨t, y⟩, hp, e⟩ => hv ⟨B.outEnd y, ?_⟩⟩
    obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 hp
    exact (hG.eq_iff _ _).2 ⟨y, rfl, e.symm⟩
  have hQo : IsOpen Q := hQ ▸ hA.isOpen_compl.preimage hG.continuous_right
  have hQimg : jV '' Q = (range jB)ᶜ := by
    rw [hQ, image_preimage_eq_inter_range]
    refine inter_eq_left.2 fun x hx => ?_
    exact ((hG.range_union ▸ mem_univ x : x ∈ range jB ∪ range jV)).resolve_left hx
  have hQout : ∀ y, V.outEnd y ∈ Q := fun y ⟨p, _, e⟩ =>
    disjoint_left.1 V.disjoint_range (mem_range_self p) ⟨_, e.symm⟩
  obtain ⟨εo, hεo, hout⟩ := hG.exists_outCollar
  have houtev : ∀ y, jV ∘ V.outCollar =ᶠ[𝓝 (Manifold.halfLineMk 0, y)] W.outCollar := fun y =>
    eventually_of_mem ((isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (by
        show Manifold.halfLineCoord (Manifold.halfLineMk 0) < εo
        rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl])) fun p hp => hout p hp
  have hjout : ∀ y, jV (V.outEnd y) = W.outEnd y := fun y => (houtev y).self_of_nhds
  -- the graph in that piece
  obtain ⟨T', hT', hT'A⟩ := SkeinStructure.GraphBasis.exists_chart_notMem T hA hAint
    (SkeinStructure.GraphBasis.disjoint_support_of_figure T hAint
      (fun z hz h => (hBsub h).1 (hT₁ z hz)) fun w hw q h => (hBsub h).1 (hT₂ w hw q))
  obtain ⟨TV, hTV, hTVQ⟩ := exists_graph_pullback_right (S₁ := pairSurface C) rfl
    (marks_pairSurface C) hQo (fun x hx => hG.isLocalDiffeomorphAt_right x hx)
    hG.injective_right.injOn (fun x hx => hG.preservesAt_right x hx) hQimg hQout houtev T' hT'A
  rw [hT'] at hTV
  have hTVfig := SkeinStructure.GraphBasis.figure_notMem_of_chart TV (A := Qᶜ)
    fun h p hp hn => hn (hTVQ h p hp)
  simp only [mem_compl_iff, not_not] at hTVfig
  -- the cut as a gluing of decorated cobordisms
  let M : DecoratedCobordism DecoratedSurface.empty (pairSurface C) :=
    DecoratedCobordism.plain rfl (marks_pairSurface C) B 0
  let N : DecoratedCobordism (pairSurface C) S := ⟨V, TV, n⟩
  let X : DecoratedCobordism DecoratedSurface.empty S := ⟨W, T, n⟩
  have := subsingleton_cohomology_pairSurface C
  have hX : M.IsGluing N X := by
    have hsM : M.graph.support = ∅ :=
      CobordismGraph.support_withoutRibbons rfl (marks_pairSurface C) _
    have hfM : M.graph.figure = (∅, ∅) :=
      CobordismGraph.figure_withoutRibbons rfl (marks_pairSurface C) _
    obtain ⟨β, hβ, -⟩ := (pairSurface C).isLagrangian
    refine ⟨jB, jV, hG, ?_, ?_, ?_, β, hβ, ?_⟩
    · rw [hsM]
      refine ((support_eq_image_support rfl (marks_pairSurface C) hjout TV T hTV.symm).trans
        ?_)
      exact ((congrArg (· ∪ _) (image_empty jB)).trans (empty_union _)).symm
    · rw [hfM]
      simp only [BordismFigure.map, image_empty, empty_union]
      show {z ∈ T.figure.1 | z.1 ∉ range (jB ∘ B.outEnd)} = (TV.figure.map jV).1
      rw [hTV]
      exact sep_eq_self_iff_mem_true.2 fun z hz h =>
        (hBsub (range_comp_subset_range _ _ h)).1 (hT₁ z hz)
    · rw [hfM]
      show T.figure.2 = _ ∪ (TV.figure.map jV).2
      rw [hTV]
      simp [BordismFigure.map]
    · rw [LinearMap.BilinForm.maslovIndex_of_subsingleton]
      show n = 0 + n - 0
      simp
  -- the tube in place of the two balls
  let M₀ : DecoratedCobordism DecoratedSurface.empty (pairSurface C) :=
    DecoratedCobordism.plain rfl (marks_pairSurface C) B₀ 0
  obtain ⟨X₁, hX₁⟩ := DecoratedCobordism.exists_isGluing M₀ N
  have hvec := hfun.map_comp M₀ N X₁ hX₁
  obtain ⟨kB, kV, hK₁, hs₁, hf₁, hf₂, β, hβ, hw⟩ := hX₁
  have hn : X₁.weight = n := by
    rw [hw, LinearMap.BilinForm.maslovIndex_of_subsingleton]
    show 0 + n - 0 = n
    simp
  obtain ⟨W₁, T₁, n₁⟩ := X₁
  dsimp only at hn kB kV hK₁ hs₁ hf₁ hf₂
  subst hn
  have hfM₀ : M₀.graph.figure = (∅, ∅) :=
    CobordismGraph.figure_withoutRibbons rfl (marks_pairSurface C) _
  have hT₁fig : T₁.figure = TV.figure.map kV := by
    rw [hfM₀] at hf₁ hf₂
    simp only [BordismFigure.map, image_empty, empty_union] at hf₁ hf₂
    refine Prod.ext ?_ hf₂
    refine Eq.trans ?_ hf₁
    refine (sep_eq_self_iff_mem_true.2 fun z hz h => ?_).symm
    obtain ⟨p, hp, -⟩ := DecoratedCobordism.fst_mem_of_mem_range_seam hK₁ T₁ hs₁ hz h
    obtain ⟨q, hq, -⟩ := hp
    simp [marks_pairSurface] at hq
  -- the map
  let j : W.carrier → W₁.carrier := fun x => kV (invFunOn jV Q x)
  let O : Set W.carrier := (range jB)ᶜ
  have hinv : ∀ v ∈ Q, invFunOn jV Q (jV v) = v := fun v hv =>
    hG.injective_right.injOn.leftInvOn_invFunOn hv
  have hmemO : ∀ x ∈ O, invFunOn jV Q x ∈ Q ∧ jV (invFunOn jV Q x) = x := fun x hx =>
    have hx' : ∃ v ∈ Q, jV v = x := hQimg.ge hx
    ⟨invFunOn_mem hx', invFunOn_eq hx'⟩
  have hnear : ∀ v ∈ Q, j ∘ jV =ᶠ[𝓝 v] kV := fun v hv =>
    eventually_of_mem (hQo.mem_nhds hv) fun x hx => congrArg kV (hinv x hx)
  have hloc : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j x ∧
      W.orientation.PreservesAt W₁.orientation j x := fun x hx => by
    obtain ⟨hl, ho⟩ := SkeinStructure.GraphBasis.invFunOn_spec (ψ := jV) hQo
      (fun v hv => hG.isLocalDiffeomorphAt_right v hv) hG.injective_right.injOn
      (fun v hv => hG.preservesAt_right v hv) (hQimg.ge hx)
    have hl' := hK₁.isLocalDiffeomorphAt_right _ (hmemO x hx).1
    exact ⟨IsLocalDiffeomorphAt.comp _ _ hl hl',
      Manifold.Orientation.PreservesAt.comp (hK₁.preservesAt_right _ (hmemO x hx).1) ho
        (hl'.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))⟩
  have hjoin : IsJoining W T K W₁ T₁ j O := by
    refine ⟨hA.isOpen_compl, fun x hx h => (hBsub h).1 hx, fun x hx y hy e => ?_, hloc,
      fun y => ⟨fun h => ?_, ?_⟩, ?_⟩
    · rw [← (hmemO x hx).2, ← (hmemO y hy).2, hK₁.injective_right e]
    · rw [← hjout y] at h
      obtain ⟨w, hw⟩ := h
      exact hseam hw (hQout y)
    · obtain ⟨ε₁, hε₁, hc⟩ := hK₁.exists_outCollar
      filter_upwards [houtev y, V.isLocalDiffeomorph_outCollar.contMDiff.continuous.continuousAt
        |>.preimage_mem_nhds (hQo.mem_nhds (hQout y)),
        (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
          continuous_const).mem_nhds (show Manifold.halfLineCoord
            ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × S.surface.carrier).1 < ε₁ by
          rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl])] with p hp hpQ hpε
      show j (W.outCollar p) = W₁.outCollar p
      rw [← hp]
      exact (congrArg kV (hinv _ hpQ)).trans (hc p hpε)
    · rw [hT₁fig, ← hTV, BordismFigure.map_map_of_mem]
      · exact (map_congr_of_mem _ (fun z hz => hnear _ (hTVfig.1 z hz))
          fun w hw q => congrArg kV (hinv _ (hTVfig.2 w hw q))).symm
      · exact fun z hz =>
          (hG.isLocalDiffeomorphAt_right _ (hTVfig.1 z hz)).mdifferentiableAt (by simp)
      · refine fun z hz => ((hloc _ ?_).1).mdifferentiableAt (by simp)
        exact (congrArg (fun s => jV z.1 ∈ s) hQimg).mp ⟨_, hTVfig.1 z hz, rfl⟩
  -- a point of the tube
  let z₀ : (pairSurface C).surface.carrier :=
    Sum.inl (Classical.arbitrary (ClosedOrientedManifold.sphere 2).carrier)
  let w₀ : B₀.carrier := B₀.outCollar (Manifold.halfLineMk 1, z₀)
  have hw₀ : w₀ ∉ B₀.outCollar '' {p | p.1.1 0 = 0} := by
    rintro ⟨p, hp, e⟩
    have h1 : Manifold.halfLineCoord p.1 = 0 := hp
    rw [B₀.injective_outCollar e, Manifold.halfLineCoord_mk_of_nonneg zero_le_one] at h1
    exact one_ne_zero h1
  have hw₀' : ∀ v, kB w₀ ≠ kV v := fun v e => by
    obtain ⟨y, hy, -⟩ := (hK₁.eq_iff _ _).1 e
    exact hw₀ ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, hy.symm⟩
  have hw₀i : (𝓡∂ (2 + 1)).IsInteriorPoint w₀ := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro h
    have h' : w₀ ∈ (𝓡∂ (2 + 1)).boundary B₀.carrier := h
    rw [B₀.boundary_eq] at h'
    rcases h' with ⟨p, -, -⟩ | h'
    · exact isEmptyElim p.2
    · exact hw₀ h'
  let P₁ : Finset W₁.carrier := insert (kB w₀) (F.image j)
  have hFO : ∀ p ∈ F, p ∈ O := fun p hp h => (hBsub h).2 hp
  refine ⟨W₁, j, O, T₁, ?_⟩
  obtain ⟨c, hc⟩ := hspan (fillingVector map u M)
  refine ⟨c, P₁, hjoin, ⟨fun p hp => ?_, fun U hU hne => ?_⟩, Finset.insert_nonempty _ _, ?_, ?_⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨fun ⟨x, _, e⟩ => hw₀' _ e.symm,
        ((hK₁.isLocalDiffeomorphAt_left _ hw₀).isInteriorPoint_iff (by simp)).1 hw₀i⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      refine ⟨fun ⟨y, hy, e⟩ => ?_,
        ((hloc x (hFO x hx)).1.isInteriorPoint_iff (by simp)).1 (hP.1 x ((hF x).1 hx).2.2).2⟩
      exact (hP.1 x ((hF x).1 hx).2.2).1
        (hjoin.2.2.1 (hjoin.2.1 hy) (hFO x hx) e ▸ hy)
  · by_cases hkU : kB w₀ ∈ U
    · exact ⟨_, Finset.mem_insert_self _ _, hkU⟩
    have htube : ∀ w, kB w ∉ U := fun w hw => by
      have : ConnectedSpace M₀.toBordismB.carrier := ‹ConnectedSpace B₀.carrier›
      have huniv : kB ⁻¹' U = univ := IsClopen.eq_univ (hU.preimage hK₁.continuous_left) ⟨w, hw⟩
      exact hkU (huniv.ge (mem_univ w₀))
    have hUQ : kV ⁻¹' U ⊆ Q := by
      rintro v hv ⟨⟨t, y⟩, hp, e⟩
      obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 hp
      have h : kB (B₀.outEnd y) = kV v := (hK₁.eq_iff _ _).2 ⟨y, rfl, e.symm⟩
      exact htube (B₀.outEnd y) (by rw [h]; exact hv)
    have hclosed : IsClosed (jV '' (kV ⁻¹' U)) :=
      ((hU.1.preimage hK₁.continuous_right).isCompact.image hG.continuous_right).isClosed
    have hopen : IsOpen (jV '' (kV ⁻¹' U)) := isOpen_iff_mem_nhds.2 <| by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨Φ, hvΦ, hΦ⟩ := hG.isLocalDiffeomorphAt_right v (hUQ hv)
      have hmem := (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        ((hU.2.preimage hK₁.continuous_right).inter Φ.open_source) inter_subset_right).mem_nhds
        (mem_image_of_mem _ ⟨hv, hvΦ⟩)
      rw [hΦ hvΦ]
      refine mem_of_superset hmem ?_
      rintro _ ⟨x, ⟨hx, hxΦ⟩, rfl⟩
      exact ⟨x, hx, hΦ hxΦ⟩
    have hne' : (kV ⁻¹' U).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      rcases (hK₁.range_union ▸ mem_univ x : x ∈ range kB ∪ range kV) with ⟨w, rfl⟩ | ⟨v, rfl⟩
      exacts [(htube w hx).elim, ⟨v, hx⟩]
    obtain ⟨p, hp, v, hv, rfl⟩ := hP.2 _ ⟨hclosed, hopen⟩ (hne'.image jV)
    have hpO : jV v ∈ O := hQimg.le ⟨v, hUQ hv, rfl⟩
    refine ⟨j (jV v), Finset.mem_insert_of_mem (Finset.mem_image_of_mem j ((hF _).2
      ⟨fun e => hpO (e ▸ hbB), fun e => hpO (e ▸ haB), hp⟩)), ?_⟩
    show kV (invFunOn jV Q (jV v)) ∈ U
    rw [hinv v (hUQ hv)]
    exact hv
  · have h1 : (F.image j).card ≤ F.card := Finset.card_image_le
    have h2 : F.card = P.card - 1 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha]
    have h3 : 2 ≤ P.card := Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩
    have := Finset.card_insert_le (kB w₀) (F.image j)
    show (insert (kB w₀) (F.image j)).card < P.card
    omega
  · show (u.hom ≫ map X).hom (1 : k) = c • (u.hom ≫ map _).hom (1 : k)
    rw [hfun.map_comp M N X hX, hvec]
    show (map N).hom (fillingVector map u M) = c • (map N).hom (fillingVector map u M₀)
    rw [hc, map_smul]

/-- **Iterated tubes.**  A non-empty system of points is reduced to one point. -/
theorem exists_joining_of_componentSystem (hfun : IsGraphFunctor obj map μ u)
    [ConnectedSpace B₀.carrier]
    (hspan : ∀ x : obj (pairSurface C), ∃ c : k, x = c • fillingVector map u
      (DecoratedCobordism.plain (S := DecoratedSurface.empty) (S' := pairSurface C) rfl
        (marks_pairSurface C) B₀ 0)) (n : ℤ) : ∀ (N : ℕ)
    (W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) (K : Set W.carrier),
    IsClosed K → (∀ z ∈ T.figure.1, z.1 ∈ K) → (∀ w ∈ T.figure.2, ∀ q, w.1 q ∈ K) →
    ∀ P : Finset W.carrier, P.card = N → P.Nonempty → IsComponentSystem W K P →
    ∃ (W₀ : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
      (j : W.carrier → W₀.carrier) (O : Set W.carrier)
      (T₀ : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W₀) (c : k),
      ConnectedSpace W₀.carrier ∧ IsJoining W T K W₀ T₀ j O ∧
        fillingVector map u (⟨W, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
          c • fillingVector map u (⟨W₀, T₀, n⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro W T K hK hT₁ hT₂ P hcard hne hP
    by_cases h2 : ∃ a ∈ P, ∃ b ∈ P, a ≠ b
    · obtain ⟨a, ha, b, hb, hab⟩ := h2
      obtain ⟨W₁, j₁, O₁, T₁, c₁, P₁, ⟨hO₁, hKO₁, hi₁, hl₁, ho₁, hf₁⟩, hP₁, hne₁, hlt, hv₁⟩ :=
        exists_join_step hfun hspan W T n hK hT₁ hT₂ hP ha hb hab
      have hc₁ : ContinuousOn j₁ O₁ := fun x hx =>
        (hl₁ x hx).1.contMDiffAt.continuousAt.continuousWithinAt
      have hK₁ : IsClosed (j₁ '' K) :=
        (hK.isCompact.image_of_continuousOn (hc₁.mono hKO₁)).isClosed
      obtain ⟨W₀, j₀, O₀, T₀, c₀, hconn, ⟨hO₀, hKO₀, hi₀, hl₀, ho₀, hf₀⟩, hv₀⟩ :=
        ih P₁.card (hcard ▸ hlt) W₁ T₁ (j₁ '' K) hK₁
          (by rw [hf₁]; rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem j₁ (hT₁ z hz))
          (by rw [hf₁]; rintro _ ⟨w, hw, rfl⟩ q; exact mem_image_of_mem j₁ (hT₂ w hw q))
          P₁ rfl hne₁ hP₁
      refine ⟨W₀, j₀ ∘ j₁, O₁ ∩ j₁ ⁻¹' O₀, T₀, c₁ * c₀, hconn,
        ⟨hc₁.isOpen_inter_preimage hO₁ hO₀,
          fun x hx => ⟨hKO₁ hx, hKO₀ (mem_image_of_mem j₁ hx)⟩,
          fun x hx y hy e => hi₁ hx.1 hy.1 (hi₀ hx.2 hy.2 e), fun x hx =>
            ⟨IsLocalDiffeomorphAt.comp _ _ (hl₁ x hx.1).1 (hl₀ _ hx.2).1,
              Manifold.Orientation.PreservesAt.comp (hl₀ _ hx.2).2 (hl₁ x hx.1).2
                ((hl₀ _ hx.2).1.mdifferentiableAt (by simp))
                ((hl₁ x hx.1).1.mdifferentiableAt (by simp))⟩,
          fun y => ⟨⟨(ho₁ y).1, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · show j₁ (W.outEnd y) ∈ O₀
        have h := (ho₁ y).2.self_of_nhds
        show j₁ (W.outCollar (Manifold.halfLineMk 0, y)) ∈ O₀
        rw [show j₁ (W.outCollar (Manifold.halfLineMk 0, y)) =
          W₁.outCollar (Manifold.halfLineMk 0, y) from h]
        exact (ho₀ y).1
      · filter_upwards [(ho₁ y).2, (ho₀ y).2] with p hp hp'
        show j₀ (j₁ (W.outCollar p)) = _
        rw [show j₁ (W.outCollar p) = _ from hp]
        exact hp'
      · rw [hf₀, hf₁]
        exact BordismFigure.map_map_of_mem _ _ _
          (fun z hz => (hl₁ _ (hKO₁ (hT₁ z hz))).1.mdifferentiableAt (by simp))
          (fun z hz => (hl₀ _ (hKO₀ (mem_image_of_mem j₁ (hT₁ z hz)))).1.mdifferentiableAt
            (by simp))
      · rw [hv₁, hv₀, smul_smul]
    · push Not at h2
      obtain ⟨p, hp⟩ := hne
      refine ⟨W, id, univ, T, 1, ?_, ⟨isOpen_univ, subset_univ _, injOn_id _, fun x _ =>
        ⟨(Diffeomorph.refl (𝓡∂ (2 + 1)) W.carrier ∞).isLocalDiffeomorph x,
          W.orientation.preservesAt_id x⟩, fun y => ⟨mem_univ _, EventuallyEq.rfl⟩,
        (BordismFigure.map_id_eq _).symm⟩, (one_smul k _).symm⟩
      refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun U hU => ?_,
               toNonempty := ⟨p⟩ }
      by_contra h
      push Not at h
      obtain ⟨a, ha, haU⟩ := hP.2 U hU h.1
      obtain ⟨b, hb, hbU⟩ := hP.2 Uᶜ hU.compl (nonempty_compl.2 h.2)
      exact hbU (h2 b hb a ha ▸ haU)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A closed set which leaves a point in every component has a non-empty system of points. -/
theorem exists_componentSystem
    (W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [Nonempty W.carrier] {K : Set W.carrier} (hK : IsClosed K)
    (hoff : ∀ x : W.carrier, ∃ p ∈ connectedComponent x, p ∉ K) :
    ∃ P : Finset W.carrier, P.Nonempty ∧ IsComponentSystem W K P := by
  classical
  have hq : ∀ x : W.carrier, ∃ q ∈ connectedComponent x, q ∉ K ∧
      (𝓡∂ (2 + 1)).IsInteriorPoint q := fun x => by
    obtain ⟨p, hp, hpK⟩ := hoff x
    obtain ⟨q, hq, h⟩ := exists_interior_notMem W hK hpK
    exact ⟨q, connectedComponent_eq hp ▸ hq, h⟩
  choose q hqc hqK hqi using hq
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : W.carrier => connectedComponent x)
    (fun _ => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  have hmem : ∀ x, ∃ y ∈ s, x ∈ connectedComponent y := fun x => by
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact ⟨y, hy, h⟩
  refine ⟨s.image q, ?_, fun p hp => ?_, fun U hU hne => ?_⟩
  · obtain ⟨y, hy, -⟩ := hmem (Classical.arbitrary W.carrier)
    exact ⟨q y, Finset.mem_image_of_mem q hy⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hqK x, hqi x⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, hxy⟩ := hmem x
    exact ⟨q y, Finset.mem_image_of_mem q hy, isPreconnected_connectedComponent.subset_isClopen hU
      ⟨x, hxy, hx⟩ (hqc y)⟩

section Theory

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Connected fillings are enough.**  In a theory of a modular category the vector of a filling
is a multiple of that of a connected one, made from it by tubes off a given closed set which
holds the graph and leaves a point in every component. -/
theorem exists_connected_fillingVector_eq_smul (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : DefectTQFT.RTTheory k θ D)
    {S : DecoratedSurface C}
    (W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    [Nonempty W.carrier] (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) (n : ℤ)
    {K : Set W.carrier} (hK : IsClosed K) (hT₁ : ∀ z ∈ T.figure.1, z.1 ∈ K)
    (hT₂ : ∀ w ∈ T.figure.2, ∀ q, w.1 q ∈ K)
    (hoff : ∀ x : W.carrier, ∃ p ∈ connectedComponent x, p ∉ K) :
    ∃ (W₀ : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
      (j : W.carrier → W₀.carrier) (O : Set W.carrier)
      (T₀ : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W₀) (c : k),
      ConnectedSpace W₀.carrier ∧ IsOpen O ∧ K ⊆ O ∧ InjOn j O ∧
        (∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j x ∧
          W.orientation.PreservesAt W₀.orientation j x) ∧
        (∀ y, W.outEnd y ∈ O ∧
          j ∘ W.outCollar =ᶠ[𝓝 (Manifold.halfLineMk 0, y)] W₀.outCollar) ∧
        T₀.figure = T.figure.map j ∧
        DefectTQFT.fillingVector Z.map Z.unit
            (⟨W, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
          c • DefectTQFT.fillingVector Z.map Z.unit
            (⟨W₀, T₀, n⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  obtain ⟨B₀, hB₀, hspan⟩ := exists_rtPairFilling_spanning hθ hD Z
  obtain ⟨P, hne, hP⟩ := exists_componentSystem W hK hoff
  obtain ⟨W₀, j, O, T₀, c, hconn, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h₇⟩ :=
    exists_joining_of_componentSystem (B₀ := B₀) Z.isGraphTQFT.1 hspan n P.card W T K hK hT₁ hT₂ P
      rfl hne hP
  exact ⟨W₀, j, O, T₀, c, hconn, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

end Theory

end ShortProofs.SurgeryHQFT

end
