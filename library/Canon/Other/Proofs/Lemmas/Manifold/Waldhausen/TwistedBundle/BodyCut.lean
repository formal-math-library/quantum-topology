import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.RimColours

/-!
# A piece of the body cut along the middles of the slabs

The middle discs in a piece of the body are a collared set with the slabs as collar. Paths in one
disc with common ends are homotopic, and so are paths off the discs, as what is left of the piece
off the discs moves into its ball.

## Main definitions

* `Canon.Carving.slabBand`
* `Canon.Carving.bodyCut`

## Main results

* `Canon.Carving.exists_disc_path`
* `Canon.Carving.homotopic_of_bodyCut_surface`, `Canon.Carving.homotopic_of_bodyCut_compl`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.Carving

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The disc. -/
private abbrev Disc : Type := closedBall (0 : E2) 1

variable {W : Type} [TopologicalSpace W] [T2Space W] (K : Carving W)

/-- The slabs as one band in the body. -/
def slabBand (q : (Fin K.numSlabs × Disc) × Icc (-1 : ℝ) 1) : K.body :=
  ⟨K.slab q.1.1 (q.1.2, q.2), K.slabsInBody.range_subset _ (mem_range_self _)⟩

omit [T2Space W] in
theorem continuous_slabBand : Continuous K.slabBand :=
  Continuous.subtype_mk ((continuous_prod_of_discrete_left (f := fun w : Fin K.numSlabs ×
    (Disc × Icc (-1 : ℝ) 1) => K.slab w.1 w.2)).2
      (fun i => (K.slabsInBody.isEmbedding i).continuous) |>.comp
        (by fun_prop : Continuous fun q : (Fin K.numSlabs × Disc) × Icc (-1 : ℝ) 1 =>
          (q.1.1, (q.1.2, q.2)))) _

theorem isEmbedding_slabBand : IsEmbedding K.slabBand :=
  (K.continuous_slabBand.isClosedEmbedding fun a b h => by
    obtain ⟨h1, h2⟩ := slab_apply_eq K.slabsInBody.isEmbedding K.slabsInBody.disjoint
      (congrArg Subtype.val h)
    simp only [Prod.mk.injEq] at h2
    exact Prod.ext (Prod.ext h1 h2.1) h2.2).isEmbedding

theorem isOpen_slabBand_inside : IsOpen (K.slabBand '' {q | |(q.2 : ℝ)| < 1}) := by
  choose O hO hOV using fun i => K.exists_isOpen_slab_image i
    (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs continuous_const :
      IsOpen {w : Disc × Icc (-1 : ℝ) 1 | |(w.2 : ℝ)| < 1}) fun w hw => hw
  have h : K.slabBand '' {q | |(q.2 : ℝ)| < 1} = Subtype.val ⁻¹' ⋃ i, O i := by
    ext z
    simp only [mem_preimage, mem_iUnion]
    refine ⟨?_, fun ⟨i, hi⟩ => ?_⟩
    · rintro ⟨⟨⟨i, w⟩, t⟩, ht, rfl⟩
      exact ⟨i, ((Set.ext_iff.1 (hOV i) _).2 ⟨(w, t), ht, rfl⟩).1⟩
    · obtain ⟨⟨w, t⟩, ht, he⟩ := (Set.ext_iff.1 (hOV i) z).1 ⟨hi, z.2⟩
      exact ⟨((i, w), t), ht, Subtype.ext he⟩
  rw [h]
  exact (isOpen_iUnion hO).preimage continuous_subtype_val

variable (x₀ : K.body)

/-- The middle discs of the slabs in a piece of the body. -/
def pieceDiscs : Set (Fin K.numSlabs × Disc) :=
  (fun iw => K.slabBand (iw, bandMiddle)) ⁻¹' connectedComponent x₀

omit [T2Space W] in
theorem slabBand_mem_piece_iff {iw : Fin K.numSlabs × Disc} {t : Icc (-1 : ℝ) 1} :
    K.slabBand (iw, t) ∈ connectedComponent x₀ ↔ iw ∈ K.pieceDiscs x₀ := by
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hpre : IsPreconnected (range fun t => K.slabBand (iw, t)) :=
    isPreconnected_range (K.continuous_slabBand.comp (by fun_prop))
  have key : ∀ s s', K.slabBand (iw, s) ∈ connectedComponent x₀ →
      K.slabBand (iw, s') ∈ connectedComponent x₀ := fun s s' h => by
    have h1 := hpre.subset_connectedComponent (mem_range_self s) (mem_range_self s')
    rwa [← connectedComponent_eq h] at h1
  exact ⟨key t bandMiddle, key bandMiddle t⟩

omit [T2Space W] in
/-- A middle disc that meets the piece lies in it. -/
theorem mem_pieceDiscs_of_mem {i : Fin K.numSlabs} {u : Disc} (h : (i, u) ∈ K.pieceDiscs x₀)
    (w : Disc) : (i, w) ∈ K.pieceDiscs x₀ := by
  have : PreconnectedSpace Disc :=
    Subtype.preconnectedSpace (convex_closedBall (0 : E2) 1).isPreconnected
  have hpre : IsPreconnected (range fun w => K.slabBand ((i, w), bandMiddle)) :=
    isPreconnected_range (K.continuous_slabBand.comp (by fun_prop))
  have h1 := hpre.subset_connectedComponent (mem_range_self u) (mem_range_self w)
  rwa [← connectedComponent_eq h] at h1

/-- The slabs in a piece of the body as one band. -/
def pieceBand (q : K.pieceDiscs x₀ × Icc (-1 : ℝ) 1) : connectedComponent x₀ :=
  ⟨K.slabBand (q.1, q.2), (K.slabBand_mem_piece_iff x₀).2 q.1.2⟩

theorem isEmbedding_pieceBand : IsEmbedding (K.pieceBand x₀) :=
  IsEmbedding.of_comp ((K.continuous_slabBand.comp (by fun_prop)).subtype_mk _)
    continuous_subtype_val
    (K.isEmbedding_slabBand.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))

theorem isOpen_pieceBand_inside : IsOpen (K.pieceBand x₀ '' {q | |(q.2 : ℝ)| < 1}) := by
  convert K.isOpen_slabBand_inside.preimage
    (continuous_subtype_val (p := (· ∈ connectedComponent x₀))) using 1
  ext z
  refine ⟨?_, fun ⟨⟨iw, t⟩, ht, he⟩ =>
    ⟨(⟨iw, (K.slabBand_mem_piece_iff x₀).1 (he.symm ▸ z.2)⟩, t), ht, Subtype.ext he⟩⟩
  rintro ⟨⟨iw, t⟩, ht, rfl⟩
  exact ⟨(iw.1, t), ht, rfl⟩

instance : CompactSpace (K.pieceDiscs x₀) :=
  isCompact_iff_compactSpace.1
    (isClosed_connectedComponent.preimage (K.continuous_slabBand.comp (by fun_prop))).isCompact

/-- The middle discs in a piece of the body, with the open slabs as collar. -/
def bodyCut : TwoSidedCut (connectedComponent x₀) :=
  TwoSidedCut.ofBand (K.isEmbedding_pieceBand x₀) (K.isOpen_pieceBand_inside x₀)

theorem pieceBand_mem_bodyCut (a : K.pieceDiscs x₀) :
    K.pieceBand x₀ (a, bandMiddle) ∈ (K.bodyCut x₀).surface :=
  ⟨a, rfl⟩

/-- The collar over a point of a disc runs along the slab. -/
theorem bodyCut_collar (a : K.pieceDiscs x₀) (r : ℝ) :
    (K.bodyCut x₀).collar (⟨_, K.pieceBand_mem_bodyCut x₀ a⟩, r) =
      K.pieceBand x₀ (a, openLevel r) :=
  TwoSidedCut.collar_ofBand (K.isEmbedding_pieceBand x₀) (K.isOpen_pieceBand_inside x₀) _ r

/-- The points of the piece on a middle disc. -/
theorem mem_bodyCut_iff {z : connectedComponent x₀} :
    z ∈ (K.bodyCut x₀).surface ↔ ∃ i w, K.slab i (w, bandMiddle) = (z.1 : W) := by
  refine ⟨?_, fun ⟨i, w, h⟩ => ?_⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.1.1, a.1.2, rfl⟩
  · have he : K.slabBand ((i, w), bandMiddle) = z.1 := Subtype.ext h
    exact ⟨⟨(i, w), (K.slabBand_mem_piece_iff x₀).1 (he.symm ▸ z.2)⟩, Subtype.ext he⟩

/-- A disc in the piece. -/
def pieceDisc {i : Fin K.numSlabs} (hi : ∀ w, (i, w) ∈ K.pieceDiscs x₀) :
    C(Disc, connectedComponent x₀) :=
  ⟨fun w => K.pieceBand x₀ (⟨(i, w), hi w⟩, bandMiddle),
    (K.isEmbedding_pieceBand x₀).continuous.comp (by fun_prop)⟩

/-- A path in the middle discs runs in one of them. -/
theorem exists_disc_path {a b : connectedComponent x₀} (η : Path a b)
    (hη : ∀ t, η t ∈ (K.bodyCut x₀).surface) :
    ∃ (i : Fin K.numSlabs) (hi : ∀ w, (i, w) ∈ K.pieceDiscs x₀) (u v : Disc) (δ : Path u v),
      ∀ t, K.pieceDisc x₀ hi (δ t) = η t := by
  choose c hc using hη
  have hcc : Continuous c := ((K.isEmbedding_pieceBand x₀).comp
    (isEmbedding_prodMkLeft bandMiddle)).isInducing.continuous_iff.2
      (η.continuous.congr fun t => (hc t).symm)
  have hfst : ∀ t, (c t).1.1 = (c 0).1.1 := fun t =>
    PreconnectedSpace.constant inferInstance (f := fun t => (c t).1.1) (by fun_prop)
  refine ⟨(c 0).1.1, K.mem_pieceDiscs_of_mem x₀ (c 0).2, (c 0).1.2, (c 1).1.2,
    ⟨⟨fun t => (c t).1.2, by fun_prop⟩, rfl, rfl⟩, fun t => ?_⟩
  refine Eq.trans ?_ (hc t)
  exact congrArg (fun r => K.pieceBand x₀ (r, bandMiddle))
    (Subtype.ext (Prod.ext (hfst t).symm rfl))

/-- Paths in the middle discs with common ends are homotopic. -/
theorem homotopic_of_bodyCut_surface {a b : connectedComponent x₀} (η ζ : Path a b)
    (hη : ∀ t, η t ∈ (K.bodyCut x₀).surface) (hζ : ∀ t, ζ t ∈ (K.bodyCut x₀).surface) :
    η.Homotopic ζ := by
  obtain ⟨i, hi, u, v, δ, hδ⟩ := K.exists_disc_path x₀ η hη
  obtain ⟨i', hi', u', v', δ', hδ'⟩ := K.exists_disc_path x₀ ζ hζ
  have hu : K.pieceDisc x₀ hi' u' = K.pieceDisc x₀ hi u := by
    rw [← δ.source, ← δ'.source, hδ, hδ', η.source, ζ.source]
  have hv : K.pieceDisc x₀ hi' v' = K.pieceDisc x₀ hi v := by
    rw [← δ.target, ← δ'.target, hδ, hδ', η.target, ζ.target]
  have hu' := congrArg (fun q : K.pieceDiscs x₀ × Icc (-1 : ℝ) 1 => q.1.1)
    ((K.isEmbedding_pieceBand x₀).injective hu)
  have hv' := congrArg (fun q : K.pieceDiscs x₀ × Icc (-1 : ℝ) 1 => q.1.1)
    ((K.isEmbedding_pieceBand x₀).injective hv)
  simp only [Prod.mk.injEq] at hu' hv'
  obtain ⟨rfl, rfl⟩ := hu'
  obtain rfl := hv'.2
  have : ContractibleSpace Disc :=
    (convex_closedBall (0 : E2) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨F⟩ := (SimplyConnectedSpace.paths_homotopic δ δ').map (K.pieceDisc x₀ hi)
  exact ⟨{
    toFun := F
    continuous_toFun := F.continuous
    map_zero_left := fun t => (F.apply_zero t).trans (hδ t)
    map_one_left := fun t => (F.apply_one t).trans (hδ' t)
    prop' := fun s t ht => (F.eq_fst s ht).trans (hδ t) }⟩

/-- Paths of the piece off the middle discs with common ends are homotopic in the piece. -/
theorem homotopic_of_bodyCut_compl {a b : connectedComponent x₀} (η ζ : Path a b)
    (hη : ∀ t, η t ∈ (K.bodyCut x₀).surfaceᶜ) (hζ : ∀ t, ζ t ∈ (K.bodyCut x₀).surfaceᶜ) :
    η.Homotopic ζ := by
  classical
  set k := K.pieceBand x₀
  have hk := K.isEmbedding_pieceBand x₀
  have ho := K.isOpen_pieceBand_inside x₀
  set S := (K.bodyCut x₀).surface
  set O := k '' {q | |(q.2 : ℝ)| < 1}
  obtain ⟨r, hr, hrs⟩ := exists_pushOut_band hk ho
  -- what is off the inside is the ball
  let B : Set (connectedComponent x₀) := Oᶜ
  have hBb : ∀ z : B, (z.1.1 : W) ∈ K.balls := fun z => by
    refine ⟨z.1.1.2, fun hm => ?_⟩
    obtain ⟨i, ⟨w, t⟩, hw, he⟩ := mem_iUnion.1 hm
    have he' : K.slabBand ((i, w), t) = z.1.1 := Subtype.ext he
    exact z.2 ⟨(⟨(i, w), (K.slabBand_mem_piece_iff x₀).1 (he'.symm ▸ z.1.2)⟩, t), hw,
      Subtype.ext he'⟩
  have hbody : ∀ z : connectedComponent x₀,
      (z.1 : W) ∈ connectedComponentIn K.body (x₀ : W) := fun z => by
    rw [connectedComponentIn_eq_image x₀.2]
    exact mem_image_of_mem _ z.2
  have ha : a ∈ Sᶜ := η.source ▸ hη 0
  have hb : b ∈ Sᶜ := η.target ▸ hη 1
  let z₀ : B := r ⟨a, ha⟩
  set P := connectedComponentIn K.balls (z₀.1.1 : W)
  obtain ⟨ψ⟩ := K.nonempty_homeomorph_ball _ (hBb z₀)
  have hBP : ∀ z : B, (z.1.1 : W) ∈ P := fun z => K.subset_ball _ (hBb z₀)
    ⟨connectedComponentIn_eq (hbody z₀.1) ▸ hbody z.1, hBb z⟩
  have hPB : ∀ p : P, ∃ z : B, (z.1.1 : W) = p := fun p => by
    have hp := connectedComponentIn_mono (z₀.1.1 : W) balls_subset_body p.2
    rw [← connectedComponentIn_eq (hbody z₀.1), connectedComponentIn_eq_image x₀.2] at hp
    obtain ⟨w, hw, hwp⟩ := hp
    refine ⟨⟨⟨w, hw⟩, ?_⟩, hwp⟩
    rintro ⟨⟨iw, t⟩, ht, he⟩
    exact (connectedComponentIn_subset _ _ p.2).2 (hwp ▸ mem_iUnion.2
      ⟨iw.1.1, (iw.1.2, t), ht, congrArg (fun z : connectedComponent x₀ => (z.1 : W)) he⟩)
  have hjP : IsEmbedding fun z : B => (⟨z.1.1, hBP z⟩ : P) :=
    IsEmbedding.of_comp ((by fun_prop : Continuous fun z : B => (z.1.1 : W)).subtype_mk _)
      continuous_subtype_val
      ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal)
  let eB : B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := (hjP.toHomeomorph.trans
    ((Homeomorph.setCongr (range_eq_univ.2 fun p => (hPB p).imp fun z h => Subtype.ext h)).trans
      (Homeomorph.Set.univ P))).trans ψ
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace B := eB.contractibleSpace
  -- the push along the fibres
  let g : C(↥Sᶜ, connectedComponent x₀) :=
    ⟨fun z => (r z).1, continuous_subtype_val.comp r.continuous⟩
  let f : C(↥Sᶜ, connectedComponent x₀) := ⟨Subtype.val, continuous_subtype_val⟩
  have hrk : ∀ z : ↥Sᶜ, (z : connectedComponent x₀) ∈ range k → (r z).1 ∈ range k := fun z hz => by
    obtain ⟨⟨c, s⟩, hc⟩ := hz
    obtain ⟨s', -, hs'⟩ := hrs z c s hc.symm
    exact ⟨(c, s'), hs'.symm⟩
  have hfg : f.Homotopic g := by
    let e := hk.toHomeomorph.symm
    let D : Set (I × ↥Sᶜ) := {q | (q.2 : connectedComponent x₀) ∈ range k}
    let D' : Set (I × ↥Sᶜ) := {q | (q.2 : connectedComponent x₀) ∉ O}
    have hmix : ∀ (u : I) (s s' : Icc (-1 : ℝ) 1),
        (1 - (u : ℝ)) * s + u * s' ∈ Icc (-1 : ℝ) 1 := fun u s s' =>
      convex_Icc (-1 : ℝ) 1 s.2 s'.2 (sub_nonneg.2 u.2.2) u.2.1 (by ring)
    let H : I × ↥Sᶜ → connectedComponent x₀ := fun q =>
      if h : (q.2 : connectedComponent x₀) ∈ range k then
        k ((e ⟨_, h⟩).1, ⟨_, hmix q.1 (e ⟨_, h⟩).2 (e ⟨_, hrk q.2 h⟩).2⟩)
      else q.2
    have hHk : ∀ (u : I) (z : ↥Sᶜ) c s s', (z : connectedComponent x₀) = k (c, s) →
        (r z).1 = k (c, s') → H (u, z) = k (c, ⟨_, hmix u s s'⟩) := fun u z c s s' hz hz' => by
      have h : (z : connectedComponent x₀) ∈ range k := ⟨_, hz.symm⟩
      have e₁ : e ⟨_, h⟩ = (c, s) := hk.toHomeomorph.symm_apply_eq.2 (Subtype.ext hz)
      have e₂ : e ⟨_, hrk z h⟩ = (c, s') := hk.toHomeomorph.symm_apply_eq.2 (Subtype.ext hz')
      refine (dif_pos h).trans ?_
      simp only [e₁, e₂]
    have hout : ∀ q ∈ D', H q = q.2 := fun q hq => by
      by_cases h : (q.2 : connectedComponent x₀) ∈ range k
      · obtain ⟨⟨c, s⟩, hc⟩ := h
        rw [show H q = _ from hHk q.1 q.2 c s s hc.symm ((hr q.2 hq).trans hc.symm), ← hc]
        exact congrArg k (Prod.ext rfl (Subtype.ext (by ring)))
      · exact dif_neg h
    have hHc : Continuous H := by
      rw [← continuousOn_univ, show (univ : Set (I × ↥Sᶜ)) = D ∪ D' from
        (eq_univ_of_forall fun q => (em ((q.2 : connectedComponent x₀) ∈ O)).elim
          (fun h => .inl (image_subset_range _ _ h)) .inr).symm]
      refine ContinuousOn.union_of_isClosed ?_ ((by fun_prop : Continuous fun q : I × ↥Sᶜ =>
        (q.2 : connectedComponent x₀)).continuousOn.congr hout)
        ((isCompact_range hk.continuous).isClosed.preimage (by fun_prop))
        (ho.isClosed_compl.preimage (by fun_prop))
      rw [continuousOn_iff_continuous_domRestrict]
      have hc₁ : Continuous fun q : D => e ⟨(q.1.2 : connectedComponent x₀), q.2⟩ :=
        e.continuous.comp ((by fun_prop : Continuous fun q : D =>
          (q.1.2 : connectedComponent x₀)).subtype_mk _)
      have hc₂ : Continuous fun q : D => e ⟨(r q.1.2).1, hrk q.1.2 q.2⟩ :=
        e.continuous.comp ((g.continuous.comp
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      refine (hk.continuous.comp ((continuous_fst.comp hc₁).prodMk
        (Continuous.subtype_mk ?_ fun q : D => hmix q.1.1 (e ⟨_, q.2⟩).2 (e ⟨_, hrk _ q.2⟩).2)))
        |>.congr fun q => ?_
      swap
      · obtain ⟨⟨u, z⟩, hz⟩ := q
        obtain ⟨⟨c, s⟩, hc⟩ := id hz
        obtain ⟨s', -, hs'⟩ := hrs z c s hc.symm
        refine Eq.trans ?_ (hHk u z c s s' hc.symm hs').symm
        have e₁ : e ⟨(z : connectedComponent x₀), hz⟩ = (c, s) :=
          hk.toHomeomorph.symm_apply_eq.2 (Subtype.ext hc.symm)
        have e₂ : e ⟨(r z).1, hrk z hz⟩ = (c, s') :=
          hk.toHomeomorph.symm_apply_eq.2 (Subtype.ext hs')
        simp only [Function.comp_apply, e₁, e₂]
        rfl
      exact ((continuous_const.sub (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))).mul
          (continuous_subtype_val.comp (continuous_snd.comp hc₁))).add
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
          (continuous_subtype_val.comp (continuous_snd.comp hc₂)))
    refine ⟨⟨⟨H, hHc⟩, fun z => ?_, fun z => ?_⟩⟩ <;>
      by_cases h : (z : connectedComponent x₀) ∈ range k
    · obtain ⟨⟨c, s⟩, hc⟩ := h
      obtain ⟨s', -, hs'⟩ := hrs z c s hc.symm
      refine (hHk 0 z c s s' hc.symm hs').trans ?_
      refine Eq.trans ?_ hc
      exact congrArg k (Prod.ext rfl (Subtype.ext (by simp)))
    · exact dif_neg h
    · obtain ⟨⟨c, s⟩, hc⟩ := h
      obtain ⟨s', -, hs'⟩ := hrs z c s hc.symm
      refine (hHk 1 z c s s' hc.symm hs').trans ?_
      refine Eq.trans ?_ hs'.symm
      exact congrArg k (Prod.ext rfl (Subtype.ext (by simp)))
    · exact (dif_neg h).trans (hr z fun h' => h (image_subset_range _ _ h')).symm
  obtain ⟨F⟩ := hfg
  let lift : ∀ {c : Path a b}, (∀ t, c t ∈ Sᶜ) →
      Path (⟨a, ha⟩ : ↥Sᶜ) ⟨b, hb⟩ :=
    fun {c} h => ⟨⟨fun t => ⟨c t, h t⟩, c.continuous.subtype_mk _⟩, Subtype.ext c.source,
      Subtype.ext c.target⟩
  have h₁ := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F (lift hη))
  have h₂ := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F (lift hζ))
  have hg : qmk ((lift hη).map g.continuous) = qmk ((lift hζ).map g.continuous) := by
    refine Path.Homotopic.Quotient.eq.2 ?_
    exact (SimplyConnectedSpace.paths_homotopic ((lift hη).map r.continuous)
      ((lift hζ).map r.continuous)).map ⟨Subtype.val, continuous_subtype_val⟩
  simp only [Path.Homotopic.Quotient.mk_trans, hg] at h₁ h₂
  have h₃ := congrArg (fun c => Path.Homotopic.Quotient.trans c
    (qmk (F.evalAt _)).symm) (h₁.trans h₂.symm)
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h₃
  exact Path.Homotopic.Quotient.eq.1 h₃

end Canon.Carving

end
