/-
The order of disjoint arcs along the boundary is determined by their classes.
-/
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CuspSegments
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.NextWall
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.StripSide

/-!
# The order of arcs along the boundary

Disjoint arcs cut a surface into pieces. On the right side of each arc there is a piece, and its
boundary runs from the end of the arc to the beginning of the next one. If these pieces have at
least three arcs, the next arc is determined by the classes of the arcs.

## Main definitions

* `StatementNotions.OpenModuli.Follows`: the next arc.
* `StatementNotions.OpenModuli.IsPolygonal`: the pieces have at least three arcs.

## Main results

* `StatementNotions.OpenModuli.IsCuspedCover.follows_of_mk_eq`: arcs with the same classes follow each
  other in the same order.
-/

open Filter Topology Set FareySet Manifold OpenClosedTFT
open scoped unitInterval ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {S W E X G C : Type*} {ι : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace W] [TopologicalSpace E]
  [TopologicalSpace X] [Group G] [MulAction G E] [MulAction G X] {P : Set W}
  {p : E → {x : W // x ∉ P}} {q : X → W} {e : E → X} {j : S → W} {cusp : C → Filter E} {k : X → C}
  {κ : ι → Strip S} {δ : I}

/-- The boundary off the arcs runs from the end of the strip `i` to the beginning of the strip `i'`,
on the right sides. -/
def Follows (κ : ι → Strip S) (δ : I) (i i' : ι) : Prop :=
  JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1) ((κ i).toFun (stripPoint δ (1 / 2, 1)))
    ((κ i').toFun (stripPoint δ (1 / 2, 0)))

/-- The strips are disjoint, no arc cuts off a piece with one arc, and the pieces on the right sides
have at least three arcs. -/
structure IsPolygonal (κ : ι → Strip S) (δ : I) : Prop where
  ne_zero : δ ≠ 0
  eq_of_mem : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i'
  not_joinedIn : ∀ i, ∀ s ∈ ({-1 / 2, 1 / 2} : Set ℝ),
    ¬ JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1)
      ((κ i).toFun (stripPoint δ (s, 0))) ((κ i).toFun (stripPoint δ (s, 1)))
  exists_follows : ∀ i, ∃ i', Follows κ δ i i'
  not_follows : ∀ i i', Follows κ δ i i' → ¬ Follows κ δ i' i

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Paths over a part of an embedded space are paths in this part. -/
theorem _root_.JoinedIn.of_preimage_image {q : X → W} (hq : Continuous q) {j : S → W}
    (hj : IsEmbedding j) {B : Set S} {x y : X} (h : JoinedIn (q ⁻¹' (j '' B)) x y) {s t : S}
    (hs : q x = j s) (ht : q y = j t) : JoinedIn B s t := by
  have hB : ∀ {z s}, z ∈ q ⁻¹' (j '' B) → q z = j s → s ∈ B := fun hz hs =>
    (hj.injective.mem_set_image).1 (hs ▸ hz)
  have h1 := (h.map hq).mono (image_preimage_subset _ _)
  rwa [hs, ht, hj.isInducing.joinedIn_image (hB h.source_mem hs) (hB h.target_mem ht)] at h1

/-- The sides of a wall next to which a third cusp can be reached are those of the drawing. -/
theorem IsWallTree.side_eq {S : Type*} [TopologicalSpace S] [SimplyConnectedSpace E]
    [CircularOrder C] [MulAction G C] {ι' Λ : Type*} {p : E → S}
    (T : IdealTriangulation G p cusp ι') {D O : Set E} {ψ : Λ → ℝ × ℝ → E} {a b : Λ → C} (hW : IsWallFamily cusp D ψ a b)
    (hO : D \ ⋃ l, midLine (ψ l) = O) {τ : Λ → O → Bool} {c : Λ → C → Bool} {n : Λ → Bool → O}
    {A : C → O → Prop} (h : IsWallTree a b τ c n A) (hn : ∀ l ε, (n l ε : E) = nextTo (ψ l) ε)
    (hA : ∀ x v, A x v → ∀ N ∈ cusp x, (connectedComponentIn O v ∩ N).Nonempty) (l : Λ) {u : C}
    (hua : u ≠ a l) (hub : u ≠ b l) (hu : A u (n l false)) {R : C → Prop}
    (hR : ∀ s s' : Set E, IsOpen s → IsOpen s' → Disjoint s s' → s ∪ s' = (midLine (ψ l))ᶜ →
      (∀ z ∈ stripSquare, z.1 < 0 → ψ l z ∈ s) → (∀ z ∈ stripSquare, 0 < z.1 → ψ l z ∈ s') →
      ∀ x, x ≠ a l → x ≠ b l → (s ∈ cusp x ↔ R x)) {x : C} (hxa : x ≠ a l) (hxb : x ≠ b l) :
    c l x = true ↔ R x := by
  obtain ⟨s, s', hs, hs', hss, hun, hl, hr, -, hcr⟩ :=
    exists_cusp_sides T (hW.continuousOn l) (hW.injOn l) (hW.tendsto_left l) (hW.tendsto_right l)
  rw [← hR s s' hs hs' hss hun (fun z hz h0 => hl ⟨z, ⟨hz, h0⟩, rfl⟩)
    (fun z hz h0 => hr ⟨z, ⟨hz, h0⟩, rfl⟩) x hxa hxb]
  -- the region next to the wall is on one side
  have h1 : connectedComponentIn O (n l false : E) ⊆ s' := by
    refine ((isPreconnected_connectedComponentIn (F := O)).subset_or_subset hs hs' hss (by
      rw [hun]
      refine (connectedComponentIn_subset _ _).trans fun v hv hv' => ?_
      rw [← hO] at hv
      exact hv.2 (mem_iUnion.2 ⟨l, hv'⟩))).resolve_left fun h => ?_
    refine hss.le_bot ⟨h (mem_connectedComponentIn (n l false).2), hn l false ▸ hr ?_⟩
    exact ⟨_, ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩
  have h2 : s ∉ cusp u := fun h => by
    obtain ⟨v, hv, hv'⟩ := hA u _ hu s h
    exact hss.le_bot ⟨hv', h1 hv⟩
  have h3 : c l u = false := (h.eq_of_access l u _ hu hua hub).symm.trans (h.self l false)
  have h4 := (h.crosses l u x hua hub hxa hxb).symm.trans (hcr u x hua hub hxa hxb)
  rw [h3, iff_false_left h2, not_not, ne_comm, Bool.ne_false_iff] at h4
  exact h4

namespace IsCuspedCover

variable (h : IsCuspedCover (G := G) p q e j cusp k)

include h

/-- The sides of a lift of a strip are in the closures of the regions next to it. -/
theorem apply_mem_closure [Nonempty E] [T2Space S] [Finite ι] (hp : Continuous p)
    (hκ : IsPolygonal κ δ) (l : StripLift q j κ δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    l.2.1 (1 / 2, t) ∈ closure (e '' connectedComponentIn (offArcs p j κ)
      (nextTo (l.toCover e) false)) := by
  have hw := h.isWallFamily hp hκ.ne_zero hκ.eq_of_mem
  have h4 : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  refine map_mem_closure (f := fun u => l.2.1 (1 / 2, u)) (by fun_prop) h4 fun u hu => ?_
  have h1 : ((1 / 2, u) : ℝ × ℝ) ∈ stripSquare := ⟨by norm_num, hu⟩
  have h5 := hw.mem_component l h1 (by norm_num)
  rw [h.diff_midLine_eq, show decide ((1 / 2 : ℝ) < 0) = false by norm_num] at h5
  exact ⟨_, h5, h.toCover_eq l h1⟩

omit [TopologicalSpace W] h in
theorem access_of_mem {x : C} {v w : E} (hv : Access κ p q e j k x v)
    (hw : v ∈ connectedComponentIn (offArcs p j κ) w) : Access κ p q e j k x w := by
  rwa [Access, connectedComponentIn_eq hw]

variable [Nonempty E] [T2Space S] [Finite ι] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] [T2Space W] [CompactSpace W] (hP : P ⊆ (𝓡∂ 2).boundary W)

include hP

/-- The lift of a strip that follows. -/
theorem exists_lift_of_follows (hp : Continuous p) (hκ : IsPolygonal κ δ) (l : StripLift q j κ δ)
    {i : ι} (hf : Follows κ δ l.1 i) : ∃ m : StripLift q j κ δ, m.1 = i ∧
      k (m.2.1 (0, 0)) = k (l.2.1 (0, 1)) ∧ nextTo (m.toCover e) false ∈
        connectedComponentIn (offArcs p j κ) (nextTo (l.toCover e) false) := by
  obtain ⟨γ, hγ⟩ := hf
  obtain ⟨f, hf, hf0⟩ := h.isQuotientCoveringMap.isCoveringMap.exists_path_lifts
    ⟨fun t => j (γ t), h.isOpenEmbedding_surface.continuous.comp γ.continuous⟩ (l.2.1 (1 / 2, 1))
      (by simp [l.2.2])
  have hfγ : ∀ t, q (f t) = j (γ t) := congrFun hf
  obtain ⟨m, rfl, hm⟩ := h.exists_stripLift (κ := κ) (δ := δ) i (z := (1 / 2, 0)) (y := f 1)
    (by rw [hfγ, γ.target])
  have h1 : JoinedIn (segments q j κ) (l.2.1 (1 / 2, 1)) (m.2.1 (1 / 2, 0)) :=
    ⟨⟨f, hf0, hm.symm⟩, fun t => ⟨γ t, hγ t, (hfγ t).symm⟩⟩
  refine ⟨m, rfl, ?_, h.mem_connectedComponentIn_of_mem_closure hP h1.target_mem
    (h.mem_closure_of_joinedIn hP h1 (h.apply_mem_closure hp hκ l (by norm_num)))
      (h.apply_mem_closure hp hκ m (by norm_num))⟩
  rw [← h.cusp_strip m (1 / 2) (.inl rfl), ← h.cusp_strip l (1 / 2) (.inr rfl), eq_comm,
    h.eq_iff _ _ (h.strip_mem l _ (.inr rfl)) (h.strip_mem m _ (.inl rfl))]
  refine h1.mono (preimage_mono ?_)
  rintro _ ⟨s, hs, rfl⟩
  exact (h.mem_iff s).2 hs.1

variable [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E] [SimplyConnectedSpace X]
  {ι' : Type*} (T : IdealTriangulation G p cusp ι') [IsManifold (𝓡∂ 2) ∞ S]

include T

/-- Sides of strips at one region and one cusp are joined off the arcs. -/
theorem joinedIn_sides (hκ : IsPolygonal κ δ) {l m : StripLift q j κ δ}
    (hlm : nextTo (m.toCover e) false ∈
      connectedComponentIn (offArcs p j κ) (nextTo (l.toCover e) false)) (t t' : Bool)
    (hk : k (l.2.1 (0, bif t then 1 else 0)) = k (m.2.1 (0, bif t' then 1 else 0))) :
    JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1)
      ((κ l.1).toFun (stripPoint δ (1 / 2, bif t then 1 else 0)))
      ((κ m.1).toFun (stripPoint δ (1 / 2, bif t' then 1 else 0))) := by
  have hp := T.isQuotientCoveringMap.isCoveringMap.continuous
  have h1 : ∀ t : Bool, (bif t then 1 else 0 : ℝ) = 0 ∨ (bif t then 1 else 0 : ℝ) = 1 := by simp
  have h2 : ∀ t : Bool, (bif t then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    rintro (_ | _) <;> norm_num
  have h3 : ∀ (l : StripLift q j κ δ) t, l.2.1 (1 / 2, bif t then 1 else 0) ∈ segments q j κ :=
    fun l t => l.apply_mem_segments hκ.ne_zero hκ.eq_of_mem (by norm_num) (by norm_num) t
  refine (h.joinedIn_segments_of_cusp_eq hP T hκ.ne_zero hκ.eq_of_mem hκ.not_joinedIn (h3 l t)
    (h3 m t') (h.apply_mem_closure hp hκ l (h2 t)) ?_ ?_).of_preimage_image
      h.isQuotientCoveringMap.isCoveringMap.continuous h.isOpenEmbedding_surface.isEmbedding
        (l.2.2 _) (m.2.2 _)
  · rw [connectedComponentIn_eq hlm]
    exact h.apply_mem_closure hp hκ m (h2 t')
  · rw [h.cusp_strip l _ (h1 t), h.cusp_strip m _ (h1 t'), hk]

/-- The two ends of a lift of a strip are at different cusps. -/
theorem cusp_ne (hκ : IsPolygonal κ δ) (l : StripLift q j κ δ) :
    k (l.2.1 (0, 0)) ≠ k (l.2.1 (0, 1)) := fun hk => by
  have h1 := h.joinedIn_sides hP T hκ (l := l) (m := l) (t := false) (t' := true)
    (mem_connectedComponentIn ?_) hk
  · exact hκ.not_joinedIn l.1 (1 / 2) (by simp) h1
  · have h2 := h.apply_mem_closure T.isQuotientCoveringMap.isCoveringMap.continuous hκ l
      (t := 0) (by norm_num)
    obtain ⟨_, v, hv, -⟩ := closure_nonempty_iff.1 ⟨_, h2⟩
    exact connectedComponentIn_nonempty_iff.1 ⟨v, hv⟩

/-- The region next to an arc has a third cusp. -/
theorem exists_third (hκ : IsPolygonal κ δ) (l : StripLift q j κ δ) :
    ∃ u, u ≠ k (l.2.1 (0, 0)) ∧ u ≠ k (l.2.1 (0, 1)) ∧
      Access κ p q e j k u (nextTo (l.toCover e) false) := by
  have hp := T.isQuotientCoveringMap.isCoveringMap.continuous
  obtain ⟨i, hi⟩ := hκ.exists_follows l.1
  obtain ⟨m, rfl, hk, hm⟩ := h.exists_lift_of_follows hP hp hκ l hi
  refine ⟨k (m.2.1 (0, 1)), fun he => ?_, fun he => ?_,
    access_of_mem (h.access_nextTo hp hκ.ne_zero hκ.eq_of_mem m (.inr rfl) false) hm⟩
  · refine hκ.not_follows _ _ hi (h.joinedIn_sides hP T hκ (t := true) (t' := false) ?_ he)
    rw [← connectedComponentIn_eq hm]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hm⟩)
  · exact h.cusp_ne hP T hκ m (hk.trans he.symm)

variable (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (o : Manifold.Orientation (𝓡∂ 2) W)

include hj

/-- The side of a lift of a strip on which a cusp lies. -/
theorem exists_side_iff : ∃ s₀ : Bool, ∀ {ι : Type u} [Finite ι] {κ : ι → Strip S} {δ : I},
    IsPolygonal κ δ → (∀ i, (planeOrientation.restrictOpens halfAnnulus).Preserves o
      (j ∘ (κ i).toFun)) → ∃ τ c n, IsWallTree (fun l : StripLift q j κ δ => k (l.2.1 (0, 0)))
        (fun l => k (l.2.1 (0, 1))) τ c n (fun x v => Access κ p q e j k x (v : offArcs p j κ)) ∧
      (∀ l ε, (n l ε : E) = nextTo (l.toCover e) ε) ∧
      (∀ v w : offArcs p j κ, (∀ l, τ l v = τ l w) ↔
        (w : E) ∈ connectedComponentIn (offArcs p j κ) v) ∧
      ∀ l x, x ≠ k (l.2.1 (0, 0)) → x ≠ k (l.2.1 (0, 1)) →
        (c l x = true ↔ (sbtw (k (l.2.1 (0, 0))) x (k (l.2.1 (0, 1))) ↔ s₀ = true)) := by
  have := ChartedSpace.secondCountableTopology_of_compactSpace (𝓡∂ 2) W
  have := h.locallyPathConnectedSpace
  have := h.isOpenEmbedding.locallyPathConnectedSpace
  obtain ⟨s₀, hs₀⟩ := h.exists_mem_cusp_iff T hj o
  refine ⟨s₀, fun {ι _ κ δ} hκ ho => ?_⟩
  obtain ⟨τ, c, n, hw, hn, hr⟩ := h.exists_isWallTree T hκ.ne_zero hκ.eq_of_mem
  refine ⟨τ, c, n, hw, hn, hr, fun l x hx0 hx1 => ?_⟩
  obtain ⟨u, hu0, hu1, hu⟩ := h.exists_third hP T hκ l
  exact hw.side_eq T (h.isWallFamily T.isQuotientCoveringMap.isCoveringMap.continuous hκ.ne_zero
    hκ.eq_of_mem) h.diff_midLine_eq hn (fun x v hv N hN => h.nonempty_of_access hv hN) l hu0 hu1
      (by rwa [hn]) (hs₀ (κ l.1) δ l.2.1 hκ.ne_zero l.2.2 (ho l.1) (h.cusp_ne hP T hκ l)) hx0 hx1

/-- **The order of the arcs along the boundary** is determined by their classes. -/
theorem follows_of_mk_eq (hκ : IsPolygonal κ δ)
    (ho : ∀ i, (planeOrientation.restrictOpens halfAnnulus).Preserves o (j ∘ (κ i).toFun))
    {ι₂ : Type u} [Finite ι₂] {κ' : ι₂ → Strip S} {δ' : I} (hκ' : IsPolygonal κ' δ')
    (ho' : ∀ i, (planeOrientation.restrictOpens halfAnnulus).Preserves o (j ∘ (κ' i).toFun))
    (hsub : arcClasses κ' ⊆ arcClasses κ) {i₁ i₂ : ι} {i₁' i₂' : ι₂}
    (h₁ : (.mk (κ' i₁').arc : ArcClass ((𝓡∂ 2).boundary S)) = .mk (κ i₁).arc)
    (h₂ : (.mk (κ' i₂').arc : ArcClass ((𝓡∂ 2).boundary S)) = .mk (κ i₂).arc)
    (hf : Follows κ δ i₁ i₂) : Follows κ' δ' i₁' i₂' := by
  have hp := T.isQuotientCoveringMap.isCoveringMap.continuous
  obtain ⟨s₀, hs₀⟩ := h.exists_side_iff hP T hj o
  obtain ⟨τ, c, n, hw, hn, hr, hside⟩ := hs₀ hκ ho
  obtain ⟨τ', c', n', hw', hn', hr', hside'⟩ := hs₀ hκ' ho'
  -- the lifts of the arcs
  obtain ⟨x, y, hxy⟩ := h.exists_joins (.mk (κ i₁).arc)
  obtain ⟨l, rfl, rfl, rfl⟩ := h.exists_stripLift_of_joins T (δ := δ) hxy
  obtain ⟨m, rfl, hk, hm⟩ := h.exists_lift_of_follows hP hp hκ l hf
  obtain ⟨l', rfl, hl0, hl1⟩ := h.exists_stripLift_of_joins T (δ := δ') (h₁ ▸ l.joins (k := k))
  obtain ⟨m', rfl, hm0, hm1⟩ := h.exists_stripLift_of_joins T (δ := δ') (h₂ ▸ m.joins (k := k))
  have hthird : ∀ l : StripLift q j κ' δ', ∃ u w, u ≠ k (l.2.1 (0, 0)) ∧ u ≠ k (l.2.1 (0, 1)) ∧
      Access κ' p q e j k u (w : offArcs p j κ') ∧ ∀ r, τ' r w = τ' r (n' l false) := fun l => by
    obtain ⟨u, hu0, hu1, hu⟩ := h.exists_third hP T hκ' l
    exact ⟨u, n' l false, hu0, hu1, by rwa [hn'], fun r => rfl⟩
  have key := hw.eq_of_consecutive hw' (ε := false) (l := l) (m := m) (l' := l') (m' := m')
    ⟨hl0, hl1⟩ ⟨hm0, hm1⟩ hk.symm (h.cusp_ne hP T hκ l) (h.cusp_ne hP T hκ m) (fun he => ?_)
    ((hr _ _).2 (by rwa [hn, hn])) (fun x hx0 hx1 => ?_) (fun x hx0 hx1 => ?_) (fun r' => ?_)
    (by simpa only [hl0, hl1] using hthird l') (by simpa only [hm0, hm1] using hthird m')
  · exact h.joinedIn_sides hP T hκ' (t := true) (t' := false)
      (by simpa only [hn'] using (hr' _ _).1 key) (hl1.trans (hm0.trans hk).symm)
  · refine hκ.not_follows _ _ hf (h.joinedIn_sides hP T hκ (t := true) (t' := false) ?_ he.symm)
    rw [← connectedComponentIn_eq hm]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hm⟩)
  · rw [Bool.eq_iff_iff, hside l x hx0 hx1, hside' l' x (hl0 ▸ hx0) (hl1 ▸ hx1), hl0, hl1]
  · rw [Bool.eq_iff_iff, hside m x hx0 hx1, hside' m' x (hm0 ▸ hx0) (hm1 ▸ hx1), hm0, hm1]
  · obtain ⟨i, hi | hi⟩ := mem_iUnion.1 (hsub (mem_iUnion.2 ⟨r'.1, .inl rfl⟩))
    · obtain ⟨r, -, h3, h4⟩ := h.exists_stripLift_of_joins T (δ := δ) (hi ▸ r'.joins (k := k))
      exact ⟨r, congrArg₂ _ h3 h4⟩
    · have h5 := r'.joins (k := k)
      rw [hi, joins_reverse] at h5
      obtain ⟨r, -, h3, h4⟩ := h.exists_stripLift_of_joins T (δ := δ) h5
      exact ⟨r, (congrArg₂ _ h3 h4).trans Sym2.eq_swap⟩

end IsCuspedCover

end StatementNotions.OpenModuli
