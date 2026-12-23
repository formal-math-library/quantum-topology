/-
A band of a state removed from its other side.
-/
import Canon.Lemmas.NormalSurfaces.Shrink.Steps
import Canon.NormalSurfaces.BallJoins.Proofs.BandRemoval
import Canon.NormalSurfaces.Filling.Proofs.BandGeometry
import Canon.NormalSurfaces.Filling.Proofs.StateSides

/-!
# A shrinking band

A band is drawn as a strip inside its face.  So a state before a band has a ball side on the
other side as soon as the state after it has, provided that the band shrinks.

## Main results

* `NormalSurfaces.State.hasBallSide_of_strip`: the step for a band drawn as a strip.
* `NormalSurfaces.State.IsShrinkingBand.hasBallSide`: the step.
-/

open Set Topology NormalSurface BallCut

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q Q' : State g N}

/-- Points of the part of a component are in one part with the coloured point. -/
theorem conn_of_mem_part {t : τ} (F : BallFilling simplexBoundary (Q.faceSides t)) {i : F.index}
    (hi : F.colour i = true) {p : Point N} {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ F.part i)
    (hxp : x ∈ Q.boundaryPart t p) :
    ∃ q, Q.Conn t p q ∧ F.part i = Q.boundaryPart t q := by
  obtain ⟨q, -, hpart⟩ := exists_part_eq_boundaryPart F i
  rw [hi] at hpart
  refine ⟨q, by_contra fun hne => ?_, hpart⟩
  exact disjoint_left.1 (disjoint_boundaryPart hne) hxp (hpart.subset hx)

/-- A point of a face is in the part of the component of its region. -/
theorem faceRegion_subset_boundaryPart {t : τ} {a : Fin 4} {p : Point N} :
    Q.faceRegion (t, a) p ⊆ Q.boundaryPart t p := fun _ hx =>
  mem_biUnion (show p ∈ {q | Q.Conn t p q} from
    Q.conn_refl (Q.rel_mem' (rel_self_of_mem_faceRegion hx)).2.2.1) (mem_iUnion.2 ⟨a, hx⟩)

/-- The sides pulled back along maps that keep the faces form a division with a ball side. -/
private theorem isDivision_hasBallSide_of_image
    {side₁ : τ → Bool → Set (stdSimplex ℝ (Fin 4))}
    (h : τ → (stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)))
    (hface : ∀ u, IsFacePreserving (h u))
    (hglue : ∀ u c (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) c = 0 →
      h (g.partner (u, c)).1 (permPoint (g.vertexMap (u, c)) z) =
        permPoint (g.vertexMap (u, c)) (h u z))
    (hs : ∀ u c, h u '' side₁ u c = Q'.faceSides u c)
    (hb : HasBallSide g Q'.faceSides false) :
    IsDivision g side₁ ∧ HasBallSide g side₁ false := by
  have hR : ∀ u, h u '' simplexBoundary = simplexBoundary := fun u =>
    (hface u).image_simplexBoundary
  have hmem : ∀ u c (z : stdSimplex ℝ (Fin 4)),
      h u z ∈ Q'.faceSides u c ↔ z ∈ side₁ u c := fun u c z => by
    rw [← hs, (h u).injective.mem_set_image]
  refine ⟨⟨fun u => ?_, fun u c b z hz => ?_⟩, hb.of_homeomorph (fun u => (h u).symm)
    (fun u z c => ?_) (fun u c z hz => ?_)
    fun u c => by rw [← hs, ← image_comp, (h u).symm_comp_self, image_id]⟩
  · have := Q'.faceSides_union u
    rw [← hs, ← hs, ← image_union, ← hR u] at this
    exact (h u).injective.image_injective this
  · rw [← hmem, ← hmem, hglue u c z hz]
    exact Q'.isDivision_faceSides.mem_iff u c b _ ((hface u z c).2 hz)
  · rw [← hface u, (h u).apply_symm_apply]
  · rw [Homeomorph.symm_apply_eq, hglue u c _ (by
      rw [← hface u, (h u).apply_symm_apply]; exact hz), (h u).apply_symm_apply]

/-- Two parts of points that meet one part of a filling are one part. -/
private theorem conn_of_mem_part_of_mem_part {t : τ}
    (F : BallFilling simplexBoundary (Q.faceSides t)) {i : F.index} (hi : F.colour i = true)
    {p r : Point N} {z w : stdSimplex ℝ (Fin 4)} (hzi : z ∈ F.part i)
    (hzp : z ∈ Q.boundaryPart t p) (hwi : w ∈ F.part i) (hwr : w ∈ Q.boundaryPart t r) :
    Q.Conn t p r := by
  obtain ⟨q, hq, hpq⟩ := conn_of_mem_part F hi hzi hzp
  obtain ⟨q', hq', hpq'⟩ := conn_of_mem_part F hi hwi hwr
  refine hq.trans (Conn.trans ?_ hq'.symm)
  by_contra hne'
  exact disjoint_left.1 (disjoint_boundaryPart hne') (hpq.subset hzi) (hpq'.subset hzi)

/-- A connected set in a side widened by a strip is in one part and the strip, as the ends of the
strip are in one part. -/
private theorem exists_subset_part_union_strip {t : τ} {a : Fin 4} {p r : Point N}
    (hnearConn : Q.Conn t p r)
    {δ G G' H H' : Set (stdSimplex ℝ (Fin 4))} {mid : Bool → Set (stdSimplex ℝ (Fin 4))}
    (hnear : IsStrip (Q.faceSides t) mid δ G G' H H')
    (hG : G ⊆ Q.faceRegion (t, a) p) (hG' : G' ⊆ Q.faceRegion (t, a) r)
    (F : BallFilling simplexBoundary (Q.faceSides t)) {S : Set (stdSimplex ℝ (Fin 4))}
    (hS : _root_.IsConnected S) (hsub : S ⊆ Q.faceSides t true ∪ δ) :
    ∃ j, F.colour j = true ∧ S ⊆ F.part j ∪ δ := by
  classical
  obtain ⟨j₀, hj₀, hpart₀⟩ := exists_index_boundaryPart F (b := true) (p := p) hnearConn.1
  have : Finite F.index := F.finite
  let Z : {j // F.colour j = true} → Set (stdSimplex ℝ (Fin 4)) :=
    fun j => if j.1 = j₀ then F.part j ∪ δ else F.part j
  have hZδ : ∀ j : {j // F.colour j = true}, ∀ v ∈ δ, v ∈ F.part j.1 → j.1 = j₀ := by
    intro j v hv hvj
    have hv₀ : v ∈ F.part j₀ := by
      have hside : v ∈ δ ∩ Q.faceSides t true := ⟨hv, (F.iUnion_part true).subset
        (mem_iUnion.2 ⟨⟨j.1, j.2⟩, hvj⟩)⟩
      rw [hnear.inter_true] at hside
      rcases hside with h' | h'
      · exact hpart₀.superset (faceRegion_subset_boundaryPart (hG h'))
      · exact hpart₀.superset ((boundaryPart_congr hnearConn).superset
          (faceRegion_subset_boundaryPart (hG' h')))
    exact by_contra fun e =>
      disjoint_left.1 (F.disjoint_part _ _ e (j.2.trans hj₀.symm)) hvj hv₀
  obtain ⟨⟨j, hj⟩, hSZ⟩ := exists_subset_of_isConnected_of_subset_iUnion (F := Z) (fun j => by
      simp only [Z]
      split_ifs
      exacts [(F.isClosed_part _).union hnear.isBallPair.isClosed, F.isClosed_part _])
    (fun j k hjk => by
      show Disjoint (Z j) (Z k)
      rw [disjoint_left]
      intro v hvj hvk
      have hne' : j.1 ≠ k.1 := fun e => hjk (Subtype.ext e)
      simp only [Z] at hvj hvk
      have hd := disjoint_left.1 (F.disjoint_part _ _ hne' (j.2.trans k.2.symm))
      split_ifs at hvj hvk with h1 h2 h3
      · exact hne' (h1.trans h2.symm)
      · rcases hvj with hvj | hvj
        exacts [hd hvj hvk, h2 (hZδ k v hvj hvk)]
      · rcases hvk with hvk | hvk
        exacts [hd hvj hvk, h1 (hZδ j v hvk hvj)]
      · exact hd hvj hvk)
    hS (fun v hv => by
      rcases hsub hv with hv' | hv'
      · obtain ⟨j, hj⟩ := mem_iUnion.1 ((F.iUnion_part true).superset hv')
        refine mem_iUnion.2 ⟨j, ?_⟩
        simp only [Z]
        split_ifs
        exacts [.inl hj, hj]
      · exact mem_iUnion.2 ⟨⟨j₀, hj₀⟩, by simp only [Z, if_pos]; exact .inr hv'⟩)
  refine ⟨j, hj, hSZ.trans ?_⟩
  simp only [Z]
  split_ifs
  exacts [subset_rfl, subset_union_left]

/-- If the far ends of the strip lie in one part, the state joins them in the far tetrahedron:
through a new strip the ends can only reach the part of the near ends. -/
private theorem conn_map_of_far_ends {t : τ} {a : Fin 4} {p r : Point N}
    (hnearConn : Q.Conn t p r)
    {δ G G' H H' : Set (stdSimplex ℝ (Fin 4))} {mid mid' : Bool → Set (stdSimplex ℝ (Fin 4))}
    (hδ : ∀ z ∈ δ, (z : Fin 4 → ℝ) a = 0 ∧ ∀ c, c ≠ a → (z : Fin 4 → ℝ) c ≠ 0)
    (hnear : IsStrip (Q.faceSides t) mid δ G G' H H')
    (hne : (g.partner (t, a)).1 ≠ t → mid' = Q.faceSides (g.partner (t, a)).1)
    (heq : (g.partner (t, a)).1 = t → mid' = mid)
    (hG : G ⊆ Q.faceRegion (t, a) p) (hG' : G' ⊆ Q.faceRegion (t, a) r)
    {K : BallFilling simplexBoundary mid'} {i : K.index} (hi : K.colour i = true)
    {z w : stdSimplex ℝ (Fin 4)} (hz : z ∈ permPoint (g.vertexMap (t, a)) '' G)
    (hzi : z ∈ K.part i) (hw : w ∈ permPoint (g.vertexMap (t, a)) '' G') (hwi : w ∈ K.part i) :
    Q.Conn (g.partner (t, a)).1 (p.map (g.vertexMap (t, a))) (r.map (g.vertexMap (t, a))) := by
  obtain ⟨F⟩ := Q.exists_fillings
  set t' := (g.partner (t, a)).1
  have hfarRegion : ∀ {A : Set (stdSimplex ℝ (Fin 4))} {q : Point N},
      A ⊆ Q.faceRegion (t, a) q → permPoint (g.vertexMap (t, a)) '' A ⊆
        Q.boundaryPart t' (q.map (g.vertexMap (t, a))) := fun hA =>
    ((image_mono hA).trans (Q.image_permPoint_faceRegion (t, a) _).subset).trans
      faceRegion_subset_boundaryPart
  by_cases hte : t' = t
  · obtain ⟨j, hj, hsub⟩ := exists_subset_part_union_strip hnearConn hnear hG hG' (F t)
      (K.isConnected_part i) fun v hv => by
        have hv' := (K.iUnion_part true).subset (mem_iUnion.2 ⟨⟨i, hi⟩, hv⟩)
        rwa [heq hte, hnear.true_eq] at hv'
    -- the moved strip is off the strip
    have hoffδ : ∀ {A : Set (stdSimplex ℝ (Fin 4))} {v}, A ⊆ δ →
        v ∈ permPoint (g.vertexMap (t, a)) '' A → v ∈ K.part i → v ∈ (F t).part j := by
      rintro A _ hA ⟨v, hv, rfl⟩ hvi
      refine (hsub hvi).resolve_right fun hvδ => g.partner_ne (t, a) (Prod.ext hte ?_)
      by_contra hne'
      refine (hδ _ hvδ).2 _ hne' ?_
      rw [← g.vertexMap_self (t, a), permPoint_apply]
      exact (hδ v (hA hv)).1
    have hGδ : G ⊆ δ := fun v hv => hnear.rim_subset (.inl (.inl (.inl hv)))
    have hG'δ : G' ⊆ δ := fun v hv => hnear.rim_subset (.inl (.inl (.inr hv)))
    rw [hte] at hfarRegion ⊢
    exact conn_of_mem_part_of_mem_part (F t) hj (hoffδ hGδ hz hzi) (hfarRegion hG hz)
      (hoffδ hG'δ hw hwi) (hfarRegion hG' hw)
  · have hmid' := hne hte
    subst hmid'
    exact conn_of_mem_part_of_mem_part K hi hzi (hfarRegion hG hz) hwi (hfarRegion hG' hw)

/-- **A shrinking band, drawn as a strip.** -/
theorem hasBallSide_of_strip [Finite τ] (hM : TopManifold.IsClosedManifold 3 g.space)
    (hb : HasBallSide g Q'.faceSides false) {t : τ} {a : Fin 4} {p r x y : Point N}
    (hnearConn : Q.Conn t p r)
    (hclause : Q.Conn (g.partner (t, a)).1 (p.map (g.vertexMap (t, a)))
      (r.map (g.vertexMap (t, a))) → ¬ Q'.dual.Linked (t, x) (t, y))
    {side₁ : τ → Bool → Set (stdSimplex ℝ (Fin 4))}
    (h : τ → (stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)))
    (hface : ∀ u, IsFacePreserving (h u))
    (hglue : ∀ u c (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) c = 0 →
      h (g.partner (u, c)).1 (permPoint (g.vertexMap (u, c)) z) =
        permPoint (g.vertexMap (u, c)) (h u z))
    (hs : ∀ u c, h u '' side₁ u c = Q'.faceSides u c)
    {δ G G' H H' : Set (stdSimplex ℝ (Fin 4))}
    (hδ : ∀ z ∈ δ, (z : Fin 4 → ℝ) a = 0 ∧ ∀ c, c ≠ a → (z : Fin 4 → ℝ) c ≠ 0)
    (hoff : ∀ u, u ≠ t → u ≠ (g.partner (t, a)).1 → side₁ u = Q.faceSides u)
    {mid mid' : Bool → Set (stdSimplex ℝ (Fin 4))}
    (hnear : IsStrip (Q.faceSides t) mid δ G G' H H')
    (hfar : IsStrip mid' (side₁ (g.partner (t, a)).1) (permPoint (g.vertexMap (t, a)) '' δ)
      (permPoint (g.vertexMap (t, a)) '' G) (permPoint (g.vertexMap (t, a)) '' G')
      (permPoint (g.vertexMap (t, a)) '' H) (permPoint (g.vertexMap (t, a)) '' H'))
    (hne : (g.partner (t, a)).1 ≠ t →
      mid = side₁ t ∧ mid' = Q.faceSides (g.partner (t, a)).1)
    (heq : (g.partner (t, a)).1 = t → mid' = mid)
    (hG : G ⊆ Q.faceRegion (t, a) p) (hG' : G' ⊆ Q.faceRegion (t, a) r)
    (hH : h t '' H ⊆ Q'.dual.faceRegion (t, a) x)
    (hH' : h t '' H' ⊆ Q'.dual.faceRegion (t, a) y) :
    HasBallSide g Q.faceSides false := by
  classical
  obtain ⟨F⟩ := Q.exists_fillings
  have hR : ∀ u, h u '' simplexBoundary = simplexBoundary := fun u =>
    (hface u).image_simplexBoundary
  obtain ⟨hdiv₁, hb₁⟩ := isDivision_hasBallSide_of_image h hface hglue hs hb
  refine hasBallSide_of_strips hM F hdiv₁ hb₁ hδ hoff hnear hfar hne heq ?_ ?_
  · intro K
    have hne₁ : G.Nonempty := (hnear.isBallPair_end G (by simp)).isConnected.nonempty
    have hne₂ : G'.Nonempty := (hnear.isBallPair_end G' (by simp)).isConnected.nonempty
    obtain ⟨i, hi, hpart⟩ := exists_index_boundaryPart K (b := true) (p := p) hnearConn.1
    refine ⟨i, hi, hne₁.mono fun z hz => ⟨hz, ?_⟩, hne₂.mono fun z hz => ⟨hz, ?_⟩⟩
    · exact hpart.superset (faceRegion_subset_boundaryPart (hG hz))
    · exact hpart.superset ((boundaryPart_congr hnearConn).superset
        (faceRegion_subset_boundaryPart (hG' hz)))
  -- the far ends in one part: the state joins them in the far tetrahedron
  intro K ⟨i, hi, ⟨z, hz, hzi⟩, ⟨w, hw, hwi⟩⟩
  have hconn := conn_map_of_far_ends hnearConn hδ hnear (fun hte => (hne hte).2) heq hG hG'
    hi hz hzi hw hwi
  intro F₁ S hS hSS ⟨z₁, hS₁, v, hv, e₁⟩ ⟨z₂, hS₂, v', hv', e₂⟩
  subst e₁ e₂
  obtain ⟨e, he⟩ := exists_homeomorph_of_compatible (g := g) h hface hglue
  have himg := image_gluedSolid F₁ (fun u => (F₁ u).image (h u) (hR u) (hs u)) false h
    (fun u => (BallFilling.solid_image (F₁ u) (h u) (hR u) (hs u) false).symm) he
  refine hclause hconn (linked_of_isConnected (b := false) _ (hS.image e e.continuous.continuousOn)
    ((image_mono hSS).trans himg.subset)
    (faceRegion_subset_boundaryPart (hH ⟨v, hv, rfl⟩))
    (faceRegion_subset_boundaryPart (hH' ⟨v', hv', rfl⟩)) ?_ ?_)
  · exact ⟨_, hS₁, he t v⟩
  · exact ⟨_, hS₂, he t v'⟩

/-- **A shrinking band undone keeps a side of balls.** -/
theorem IsShrinkingBand.hasBallSide [Finite τ] (hM : TopManifold.IsClosedManifold 3 g.space)
    (h : Q.IsShrinkingBand Q') (hb : HasBallSide g Q'.faceSides false) :
    HasBallSide g Q.faceSides false := by
  obtain ⟨⟨t, a⟩, p, r, hband, hconn, hclause⟩ := h
  obtain ⟨δ, G, G', H, H', e, side₁, mid, hδ, hface, hglue, hs, hoff, hnear, hother, hsame, hG,
    hG', x, y, hxy, hxy', hH, hH'⟩ := hband.exists_geometry
  by_cases hte : (g.partner (t, a)).1 = t
  · exact hasBallSide_of_strip hM hb hconn (fun hc => hclause hc x y hxy hxy') e hface hglue hs
      hδ hoff hnear (mid' := mid) (by rw [congrArg side₁ hte]; exact hsame hte)
      (fun hne => absurd hte hne) (fun _ => rfl) hG hG' hH hH'
  · exact hasBallSide_of_strip hM hb hconn (fun hc => hclause hc x y hxy hxy') e hface hglue hs
      hδ hoff hnear (hother hte).2 (fun _ => ⟨(hother hte).1, rfl⟩)
      (fun h => absurd h hte) hG hG' hH hH'

end State

end NormalSurfaces
