/-
Among the pieces of a surface cut along arcs there is one with three sides.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CuspSegments
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.NextWall

/-!
# Pieces with three sides

Disjoint arcs cut a surface into simply connected pieces. If the universal cover of the surface has
at least three cusps, one of the pieces has at least three sides.

## Main results

* `StatementNotions.OpenModuli.IsWallTree.exists_access_three`: a region with three cusps.
* `StatementNotions.OpenModuli.IsCuspedCover.exists_three_sides`: a piece with three sides.
-/

open FareySet

namespace StatementNotions.OpenModuli.IsWallTree

variable {Λ V C : Type*} [CircularOrder C] {a b : Λ → C} {τ : Λ → V → Bool} {c : Λ → C → Bool}
  {n : Λ → Bool → V} {A : C → V → Prop}

/-- If there are three cusps, then some region has three. -/
theorem exists_access_three (h : IsWallTree a b τ c n A) {x y z : C} (hxy : x ≠ y) (hyz : y ≠ z)
    (hzx : z ≠ x) : ∃ (x y z : C) (u v w : V), x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ A x u ∧ A y v ∧ A z w ∧
      (∀ l, τ l u = τ l v) ∧ ∀ l, τ l v = τ l w := by
  -- a region with two cusps, and a third cusp
  obtain ⟨v, w, x', hx', hv, hw, hvw⟩ := h.exists_access_ne hxy.symm
  obtain ⟨t, htx, htx'⟩ : ∃ t, t ≠ x ∧ t ≠ x' := by
    by_cases hy : y = x'
    · exact ⟨z, hzx, fun e => hyz (hy.trans e.symm)⟩
    · exact ⟨y, hxy.symm, hy⟩
  obtain ⟨u, hu⟩ := h.exists_access t
  clear hxy hyz hzx
  induction hN : {l | τ l v ≠ τ l u}.ncard using Nat.strong_induction_on
    generalizing x x' t u v w with
  | _ N ih =>
    subst hN
    by_cases hall : ∀ l, τ l v = τ l u
    · exact ⟨x', x, t, w, v, u, hx', htx.symm, htx', hw, hv, hu, fun l => (hvw l).symm, hall⟩
    push Not at hall
    obtain ⟨l, hl⟩ := hall
    by_cases hend : ∃ e, (e = a l ∨ e = b l) ∧ e ≠ x ∧ e ≠ x'
    · -- the wall has a third end, which is nearer
      obtain ⟨e, he, hex, hex'⟩ := hend
      have hA : A e (n l (τ l v)) := by
        rcases he with rfl | rfl
        exacts [h.access_left l _, h.access_right l _]
      have hs := h.step (σ := fun m => τ m v) (v := u) (fun _ _ => ⟨v, rfl, rfl⟩) (Ne.symm hl)
      have h1 : ∀ u, {m | τ m v ≠ τ m u} = {m | τ m u ≠ τ m v} := fun u => by
        ext m
        exact ne_comm
      refine ih _ ?_ v w x' hx' hv hw hvw e hex hex' _ hA rfl
      rw [h1, h1]
      exact Set.ncard_lt_ncard hs (h.finite u v)
    push Not at hend
    have ha := hend (a l) (Or.inl rfl)
    have hb := hend (b l) (Or.inr rfl)
    have hta : t ≠ a l := fun e => htx' (e.trans (ha (e ▸ htx)))
    have htb : t ≠ b l := fun e => htx' (e.trans (hb (e ▸ htx)))
    have hab : a l ≠ b l := fun hab => by
      -- a wall from a cusp to itself separates no other cusps
      have key : ∀ o s, A o s → τ l s = τ l v → o = a l := fun o s hs hsv => by
        by_contra ho
        have hob : o ≠ b l := hab ▸ ho
        refine (h.crosses l o t ho hob hta htb).not.1
          (fun hc => hc.not_isDiag_left (by simp [hab])) ?_
        rw [← h.eq_of_access l _ _ hs ho hob, ← h.eq_of_access l _ _ hu hta htb, hsv]
        exact hl
      exact hx' ((key x' w hw (hvw l).symm).trans (key x v hv rfl).symm)
    -- the wall joins the two cusps, and the region on its other side is nearer
    have hs := h.step (σ := fun m => τ m u) (fun _ _ => ⟨u, rfl, rfl⟩) hl
    exact ih _ (Set.ncard_lt_ncard hs (h.finite v u)) _ _ _ hab.symm (h.access_left l _)
      (h.access_right l _) (fun _ => rfl) t hta htb u hu rfl

end StatementNotions.OpenModuli.IsWallTree

open Filter Topology Set FareySet Manifold
open scoped unitInterval ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

namespace IsCuspedCover

variable {S W E X G C ι : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  [MulAction G X] {P : Set W} {p : E → {x : W // x ∉ P}} {q : X → W} {e : E → X} {j : S → W}
  {cusp : C → Filter E} {k : X → C} {κ : ι → Strip S} {δ : I}
  (h : IsCuspedCover (G := G) p q e j cusp k) [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) 1 W] [T2Space W] [CompactSpace W] [Finite ι] [T2Space S]
  (hP : P ⊆ (𝓡∂ 2).boundary W) [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E]
  {ι' : Type*} (T : IdealTriangulation G p cusp ι')

include h hP T

/-- The regions over simply connected pieces are mapped injectively. -/
theorem eq_of_mem_closure (hcut : IsCutSystem κ) {x y : X} {v : E} (hx : x ∈ regions q j κ)
    (hxv : x ∈ closure (e '' connectedComponentIn (offArcs p j κ) v))
    (hyv : y ∈ closure (e '' connectedComponentIn (offArcs p j κ) v)) (hxy : q x = q y) :
    x = y := by
  have := h.locallyPathConnectedSpace
  have := h.isOpenEmbedding.locallyPathConnectedSpace
  have hX := h.isQuotientCoveringMap.toContinuousConstSMul
  have hq := h.isQuotientCoveringMap.isCoveringMap
  have hj := h.isOpenEmbedding_surface
  have hy : y ∈ regions q j κ := by rwa [regions, mem_preimage, ← hxy]
  rw [h.mem_closure_iff hP hx] at hxv
  rw [h.mem_closure_iff hP hy] at hyv
  obtain ⟨g, rfl⟩ := h.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hxy
  -- a point of the universal cover near `y` stays in the region
  have h1 := (connectedComponentIn_eq hyv.2).trans (connectedComponentIn_eq hxv.2).symm
  have hO := (isOpen_regions hq hj (κ := κ)).connectedComponentIn (x := y)
  obtain ⟨_, ⟨hw, hgw⟩, w, rfl⟩ := (h.denseRange hP).inter_open_nonempty _
    (hO.inter (hO.preimage (continuous_const_smul g))) ⟨y, mem_connectedComponentIn hy, by
      rw [h1]
      exact mem_connectedComponentIn hx⟩
  have hwO : w ∈ offArcs p j κ := by
    have := connectedComponentIn_subset _ _ hw
    rw [regions, mem_preimage, h.proj_eq] at this
    exact this
  obtain rfl := h.eq_one_of_mem_component hcut (h.isOpen_offArcs T) (v := w) (g := g) (by
    rw [h.mem_connectedComponentIn_iff hP hwO, ← connectedComponentIn_eq hw, h.map_smul]
    exact hgw)
  exact one_smul G y

/-- **Pieces with three sides**: if disjoint arcs cut a surface into discs, there are three boundary
points of one piece that are not joined by the boundary off the arcs. -/
theorem exists_three_sides [SimplyConnectedSpace X] [IsManifold (𝓡∂ 2) ∞ S] (hδ : δ ≠ 0)
    (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i')
    (hcut : IsCutSystem κ) : ∃ f : Fin 3 → S, (∀ i, f i ∈ (𝓡∂ 2).boundary S) ∧
      (∀ i i', f i ∈ connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ (f i')) ∧
      ∀ i i', JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1) (f i) (f i') → i = i' := by
  have := h.locallyPathConnectedSpace
  have := h.isOpenEmbedding.locallyPathConnectedSpace
  have hq := h.isQuotientCoveringMap.isCoveringMap
  have hj := h.isOpenEmbedding_surface
  obtain ⟨τ, c, n, hw, -, hτ⟩ := h.exists_isWallTree T hδ hκ
  obtain ⟨a, b, c, hab, hbc, hac⟩ := T.exists_three
  obtain ⟨a, b, c, u, v, w, hab, hbc, hca, hu, hv, hw, huv, hvw⟩ :=
    hw.exists_access_three hab hbc hac.symm
  have hmem : ∀ i, Access κ p q e j k (![a, b, c] i) v := by
    have h1 : ∀ {x u}, Access κ p q e j k x (u : offArcs p j κ) → (∀ l, τ l u = τ l v) →
        Access κ p q e j k x v := fun hu huv => by
      rwa [Access, ← connectedComponentIn_eq ((hτ _ _).1 huv)]
    intro i
    fin_cases i
    exacts [h1 hu huv, hv, h1 hw fun l => (hvw l).symm]
  have hinj : Function.Injective ![a, b, c] := by
    intro i i' hi
    fin_cases i <;> fin_cases i'
    exacts [rfl, (hab hi).elim, (hca hi.symm).elim, (hab hi.symm).elim, rfl, (hbc hi).elim,
      (hca hi).elim, (hbc hi.symm).elim, rfl]
  choose y s hs hsκ hys hk hcl using hmem
  have hyr : ∀ i, y i ∈ regions q j κ := fun i => ⟨_, hsκ i, (hys i).symm⟩
  refine ⟨s, hs, fun i i' => ?_, fun i i' hii => hinj ?_⟩
  · have h1 : ∀ i, connectedComponentIn (regions q j κ) (y i) =
        connectedComponentIn (regions q j κ) (e v) := fun i =>
      connectedComponentIn_eq ((h.mem_closure_iff hP (hyr i)).1 (hcl i)).2
    have h2 := subset_image_connectedComponentIn hj.isEmbedding
      ((isPreconnected_connectedComponentIn (F := regions q j κ) (x := y i')).image q
        hq.continuous.continuousOn) ((image_mono (connectedComponentIn_subset _ _)).trans
          (image_preimage_subset _ _)) (s := s i')
        ⟨y i', mem_connectedComponentIn (hyr i'), hys i'⟩
    refine hj.injective.mem_set_image.1 (h2 ⟨y i, ?_, hys i⟩)
    rw [h1, ← h1 i]
    exact mem_connectedComponentIn (hyr i)
  · obtain ⟨γ, hγ⟩ := hii
    obtain ⟨f, hf, hf0⟩ := hq.exists_path_lifts ⟨fun t => j (γ t), hj.continuous.comp γ.continuous⟩
      (y i) ((congrArg j γ.source).trans (hys i).symm)
    have hfγ : ∀ t, q (f t) = j (γ t) := congrFun hf
    have h1 : JoinedIn (segments q j κ) (y i) (f 1) :=
      ⟨⟨f, hf0, rfl⟩, fun t => ⟨γ t, hγ t, (hfγ t).symm⟩⟩
    have h2 := h.eq_of_mem_closure hP T hcut (segments_subset_regions h1.target_mem)
      (h.mem_closure_of_joinedIn hP h1 (hcl i)) (hcl i') (by rw [hfγ, γ.target, hys])
    rw [← hk, ← hk, ← h2, h.eq_iff _ _ (hys i ▸ (h.mem_iff _).2 (hs i))
      (hfγ 1 ▸ (h.mem_iff _).2 (hγ 1).1)]
    refine h1.mono (preimage_mono ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact (h.mem_iff s).2 hs.1

end IsCuspedCover

end StatementNotions.OpenModuli
