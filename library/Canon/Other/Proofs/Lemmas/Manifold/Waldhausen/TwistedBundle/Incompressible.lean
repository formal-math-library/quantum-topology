import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Range
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BodyCut
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Conditions
import Canon.Other.Proofs.Lemmas.Topology.SmallLoopsInherit
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.TwoColours

/-!
# Boundary incompressibility from moves of half discs

A path in the boundary homotopic in the body to one in the sides of the band crosses the middle
discs on its way through the tree of the body. When each colour reaches each face along one arc,
both paths leave a ball through one slab, where a crossing joined to the start in both colours
brings the problem one ball nearer.

## Main results

* `Canon.Carving.isBoundaryIncompressible_of_moves`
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

variable {W : Type} [TopologicalSpace W] [T2Space W] {K : Carving W}

variable {x₀ : K.body}

/-- A point of a colour in the piece is off the middle discs just when it is off the middle
rims. -/
private theorem notMem_rims_iff {z : connectedComponent x₀}
    (hz : (z.1 : W) ∈ K.outer ∪ K.bandSides) :
    (z.1 : W) ∉ ⋃ j, K.rim j bandMiddle ↔ z ∈ (K.bodyCut x₀).surfaceᶜ := by
  rw [mem_compl_iff, not_iff_not, mem_bodyCut_iff, mem_iUnion]
  refine exists_congr fun j => ⟨?_, fun ⟨w, hw⟩ => ?_⟩
  · rintro ⟨⟨w, t⟩, ⟨-, ht⟩, h⟩
    obtain rfl : t = bandMiddle := ht
    exact ⟨w, h⟩
  · exact ⟨(w, bandMiddle),
      ⟨(K.slabsInBody.mem_iff j (w, bandMiddle)).1 (hw ▸ hz), rfl⟩, hw⟩

/-- Points joined in a colour of the piece off the middle discs are in one component of the colour
off the middle rims. -/
private theorem mem_component_of_joinedIn {X : Set W} (hXF : X ⊆ K.outer ∪ K.bandSides)
    {a b : connectedComponent x₀}
    (h : JoinedIn ((fun z : connectedComponent x₀ => (z.1 : W)) ⁻¹' X \ (K.bodyCut x₀).surface)
      a b) :
    (b.1 : W) ∈ connectedComponentIn (X \ ⋃ j, K.rim j bandMiddle) (a.1 : W) := by
  obtain ⟨η, hη⟩ := h
  refine (isPreconnected_range (f := fun t => ((η t).1 : W)) (by fun_prop))
    |>.subset_connectedComponentIn ⟨0, by simp⟩ ?_ ⟨1, by simp⟩
  rintro _ ⟨t, rfl⟩
  exact ⟨(hη t).1, (notMem_rims_iff (hXF (hη t).1)).2 (hη t).2⟩

/-- A transverse colour that reaches each face along one arc of the rim is a colour of the cut. -/
private theorem isColour_bodyCut (ht : K.IsTransverse) {X : Set W}
    (hX : X = K.outer ∨ X = K.bandSides) (hface : K.IsFaceUniqueIn X) :
    (K.bodyCut x₀).IsColour ((fun z : connectedComponent x₀ => (z.1 : W)) ⁻¹' X) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, a, rfl⟩ r
    rw [show (K.bodyCut x₀).collar (⟨_, _⟩, r) = _ from K.bodyCut_collar x₀ a r]
    exact ht.slab_mem_colour_iff hX a.1.1 a.1.2 (openLevel r) bandMiddle
  have hXF : X ⊆ K.outer ∪ K.bandSides := by
    rcases hX with rfl | rfl
    exacts [subset_union_left, subset_union_right]
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h hone hsX hs'X ⟨η, hη⟩ hout
  obtain ⟨⟨i, u⟩, hu⟩ := a
  obtain ⟨⟨i', u'⟩, hu'⟩ := b
  obtain ⟨l, hl, p, q, δ, hδ⟩ := K.exists_disc_path x₀ η hη
  have h₀ := congrArg (fun z : K.pieceDiscs x₀ × Icc (-1 : ℝ) 1 => z.1.1.1)
    ((K.isEmbedding_pieceBand x₀).injective ((hδ 0).trans η.source))
  have h₁ := congrArg (fun z : K.pieceDiscs x₀ × Icc (-1 : ℝ) 1 => z.1.1.1)
    ((K.isEmbedding_pieceBand x₀).injective ((hδ 1).trans η.target))
  change l = i at h₀
  change l = i' at h₁
  subst h₀
  subst h₁
  have hh0 : (openLevel h : ℝ) ≠ 0 :=
    openLevel_ne_middle (by rcases hone with rfl | rfl <;> norm_num)
  have hmid : K.slab l (u, bandMiddle) ∈ X := hsX
  have hmid' : K.slab l (u', bandMiddle) ∈ X := hs'X
  have hu1 : ‖(u : E2)‖ = 1 := (K.slabsInBody.mem_iff l (u, bandMiddle)).1 (hXF hmid)
  have hu1' : ‖(u' : E2)‖ = 1 := (K.slabsInBody.mem_iff l (u', bandMiddle)).1 (hXF hmid')
  obtain ⟨v, a, hv, ha1, haX⟩ := ht.exists_noncrossing_mem_colour hX l hu1 hmid
  obtain ⟨v', a', hv', ha1', haX'⟩ := ht.exists_noncrossing_mem_colour hX l hu1' hmid'
  -- the arcs at the height of the side are off the middles
  have harc : ∀ {c c' : Disc} (e : Path c c') (he : ∀ s, K.slab l (e s, bandMiddle) ∈ X),
      K.slab l (c', openLevel h) ∈ connectedComponentIn (X \ ⋃ j, K.rim j bandMiddle)
        (K.slab l (c, openLevel h)) := fun {c c'} e he => by
    refine ((isPreconnected_range (f := fun s => K.slab l (e s, openLevel h))
      ((K.slabsInBody.isEmbedding l).continuous.comp (by fun_prop))).subset_connectedComponentIn
        ⟨0, by simp⟩ ?_ ⟨1, by simp⟩)
    rintro _ ⟨s, rfl⟩
    refine ⟨(ht.slab_mem_colour_iff hX l _ _ _).2 (he s), fun hm => hh0 ?_⟩
    obtain ⟨j, ⟨w, t⟩, ⟨-, htm⟩, hw⟩ := mem_iUnion.1 hm
    obtain ⟨rfl, hwt⟩ := slab_apply_eq K.slabsInBody.isEmbedding K.slabsInBody.disjoint hw
    have h2 : t = openLevel h := congrArg Prod.snd hwt
    rw [← h2, show t = bandMiddle from htm]
  have h₀ := mem_component_of_joinedIn hXF hout
  rw [show (K.bodyCut x₀).collar (⟨_, _⟩, h) = _ from K.bodyCut_collar x₀ ⟨(l, u), hu⟩ h,
    show (K.bodyCut x₀).collar (⟨_, _⟩, h) = _ from K.bodyCut_collar x₀ ⟨(l, u'), hu'⟩ h] at h₀
  change K.slab l (u', openLevel h) ∈
    connectedComponentIn (X \ ⋃ j, K.rim j bandMiddle) (K.slab l (u, openLevel h)) at h₀
  have hcomp : K.slab l (v', openLevel h) ∈ connectedComponentIn
      (X \ ⋃ j, K.rim j bandMiddle) (K.slab l (v, openLevel h)) := by
    rw [← connectedComponentIn_eq (harc a haX), connectedComponentIn_eq h₀]
    exact harc a' haX'
  obtain ⟨b, hb1, hbc⟩ := exists_path_rim (ht.finite_crossings l)
    (hface l (openLevel h) hh0 v v' (a.target ▸ ha1 1) (a'.target ▸ ha1' 1) hv hv' hcomp)
  have hbX : ∀ s, K.slab l (b s, bandMiddle) ∈ X := fun s =>
    ht.mem_colour_of_preconnected hX (T := I) (g := fun s => K.slab l (b s, bandMiddle))
      ((K.slabsInBody.isEmbedding l).continuous.comp (by fun_prop))
      (fun r => (K.slabsInBody.mem_iff l _).2 (hb1 r))
      (fun r hr => hbc r ((ht.slab_mem_iff (i := l) (w := (b r, bandMiddle))).1 hr)) (a := 0)
      (by simpa using a.target ▸ haX 1) s
  have hjoin : ∀ {c c' : Disc} (e : Path c c') (he : ∀ s, K.slab l (e s, bandMiddle) ∈ X),
      JoinedIn ((fun z : connectedComponent x₀ => (z.1 : W)) ⁻¹' X ∩ (K.bodyCut x₀).surface)
        (K.pieceDisc x₀ hl c) (K.pieceDisc x₀ hl c') := fun e he =>
    ⟨e.map (K.pieceDisc x₀ hl).continuous, fun s => ⟨he s, K.pieceBand_mem_bodyCut x₀ _⟩⟩
  exact ((hjoin a haX).trans (hjoin b hbX)).trans (hjoin a' haX').symm

omit [T2Space W] in
/-- A path into a set from a point of a clopen part of it runs in that part. -/
private theorem exists_lift {Z T : Type*} [TopologicalSpace Z] [TopologicalSpace T] {ι : T → Z}
    (hι : IsEmbedding ι) (hr : IsClopen (range ι)) {a b : T} (γ : Path (ι a) (ι b)) :
    ∃ γ' : Path a b, ∀ t, ι (γ' t) = γ t := by
  choose c hc using fun t => (isPreconnected_range γ.continuous).subset_isClopen hr
    ⟨_, ⟨0, γ.source⟩, mem_range_self a⟩ (mem_range_self t)
  exact ⟨⟨⟨c, hι.isInducing.continuous_iff.2 (γ.continuous.congr fun t => (hc t).symm)⟩,
    hι.injective ((hc 0).trans γ.source), hι.injective ((hc 1).trans γ.target)⟩, hc⟩

/-- Boundary incompressibility follows when both colours reach each face along one arc, a slab
reached in both colours has a crossing so reached, and a half disc off the middle rims moves into
the seam. -/
theorem isBoundaryIncompressible_of_moves (_hW : IsTopologicalManifoldWithBoundary 3 W)
    (ht : K.IsTransverse) (hinj : IsPi1Injective K.bandSides)
    (ho : K.IsFaceUniqueIn K.outer) (hb : K.IsFaceUniqueIn K.bandSides)
    (hcross : ∀ x ∈ K.seam, ∀ (i : Fin K.numSlabs) (t : Icc (-1 : ℝ) 1), (t : ℝ) ≠ 0 →
      ∀ u v : closedBall (0 : E2) 1, ‖(u : E2)‖ = 1 → ‖(v : E2)‖ = 1 →
      K.slab i (u, t) ∈ connectedComponentIn (K.outer \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x →
      K.slab i (v, t) ∈ connectedComponentIn (K.bandSides \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x →
      ∃ c ∈ K.crossings i,
        K.slab i (c, t) ∈ connectedComponentIn (K.outer \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x ∧
        K.slab i (c, t) ∈ connectedComponentIn (K.bandSides \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x)
    (hhalf : ∀ (x y : W) (hx : x ∈ K.bandSides) (hy : y ∈ K.bandSides), x ∈ K.seam → y ∈ K.seam →
      y ∈ connectedComponentIn (K.outer \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x →
      y ∈ connectedComponentIn (K.bandSides \ ⋃ j, K.rim j ⟨0, by norm_num⟩) x →
      ∃ η β : Path (⟨x, hx⟩ : K.bandSides) ⟨y, hy⟩, (∀ t, (η t : W) ∈ K.seam) ∧
        (∀ t, (β t : W) ∈ K.bandSides \ ⋃ j, K.rim j ⟨0, by norm_num⟩) ∧ η.Homotopic β) :
    K.IsBoundaryIncompressible := by
  intro x y hxs hys hxb hyb hxseam hyseam γ α γ' hα hγ' hαγ
  -- the piece of the body and its sides of the band
  let x₀ : K.body := ⟨x, hxb⟩
  let M := connectedComponent x₀
  let C := K.bodyCut x₀
  have : CompactSpace K.body := isCompact_iff_compactSpace.1 K.slabsInBody.isCompact
  have : LocallyPathConnectedSpace K.body := K.slabsInBody.isManifold.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := isOpen_connectedComponent.locallyPathConnectedSpace
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_nullhomotopic_connectedComponent (fun z : K.body =>
    letI : ChartedSpace (EuclideanHalfSpace 3) K.body := K.slabsInBody.isManifold.atlas
    exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) z) x₀
  have hMc : IsClopen M := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let jM : C(M, K.body) := ⟨Subtype.val, continuous_subtype_val⟩
  let XO : Set M := (fun z => (z.1 : W)) ⁻¹' K.outer
  let XB : Set M := (fun z => (z.1 : W)) ⁻¹' K.bandSides
  let jB : C(XB, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let iB : C(XB, K.bandSides) := ⟨fun z => ⟨(z.1.1 : W), z.2⟩, by fun_prop⟩
  have hiB : IsEmbedding iB := IsEmbedding.of_comp iB.continuous continuous_subtype_val
    ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal)
  have hiBr : IsClopen (range iB) := by
    convert hMc.preimage (continuous_inclusion (bandSides_subset_body (K := K))) using 1
    ext z
    exact ⟨fun ⟨w, hw⟩ => hw ▸ w.1.2, fun hz => ⟨⟨⟨_, hz⟩, z.2⟩, rfl⟩⟩
  -- a class in the sides is known in the body
  have hjB : ∀ {a b : XB} (c c' : Path a b),
      (c.map jB.continuous).Homotopic (c'.map jB.continuous) → qmk c = qmk c' := by
    intro a b c c' h
    refine (bijective_quotient_map_of_isClopen_range hiB hiBr a b).1
      (Path.Homotopic.Quotient.eq.2 ?_)
    refine homotopic_of_isPi1Injective_range (ι := (Subtype.val : K.bandSides → W))
      IsEmbedding.subtypeVal (Subtype.range_coe.symm ▸ hinj) _ _ ?_
    obtain ⟨F⟩ := h.map ⟨fun z : M => (z.1 : W), by fun_prop⟩
    exact ⟨F.cast (Path.ext rfl) (Path.ext rfl)⟩
  have hseamO : ∀ {a b : XB} (c : Path a b), (∀ t, ((c t).1.1 : W) ∈ K.seam) →
      ∀ t, (c.map jB.continuous) t ∈ XO := fun c hc t => seam_subset_outer (hc t)
  have htrans : ∀ {a b c : XB} (p : Path a b) (q : Path b c),
      (∀ t, ((p t).1.1 : W) ∈ K.seam) → (∀ t, ((q t).1.1 : W) ∈ K.seam) →
      ∀ t, ((p.trans q t).1.1 : W) ∈ K.seam := fun p q hp hq t => by
    rw [Path.trans_apply]; split_ifs
    exacts [hp _, hq _]
  have hXO : C.IsColour XO := isColour_bodyCut ht (.inl rfl) ho
  have hXB : C.IsColour XB := isColour_bodyCut ht (.inr rfl) hb
  have hsc : ∀ (z w : M) (η ζ : Path z w), (∀ t, η t ∈ C.surface) → (∀ t, ζ t ∈ C.surface) →
      η.Homotopic ζ := fun _ _ => K.homotopic_of_bodyCut_surface x₀
  have hvert : ∀ (z w : M) (η ζ : Path z w), (∀ t, η t ∈ C.surfaceᶜ) →
      (∀ t, ζ t ∈ C.surfaceᶜ) → η.Homotopic ζ := fun _ _ => K.homotopic_of_bodyCut_compl x₀
  -- points of the seam move along it off the middle discs
  have hslide : ∀ z : XB, (z.1.1 : W) ∈ K.seam → ∃ (z' : XB) (ν : Path z z'),
      z'.1 ∉ C.surface ∧ ∀ t, ((ν t).1.1 : W) ∈ K.seam := fun z hz => by
    by_cases hzS : z.1 ∈ C.surface
    swap
    · exact ⟨z, Path.refl z, hzS, fun _ => hz⟩
    have hcollar : ∀ r, ((C.collar (⟨z.1, hzS⟩, r)).1 : W) ∈ K.seam := by
      obtain ⟨a, ha⟩ := id hzS
      intro r
      rw [show (⟨z.1, hzS⟩ : C.surface) = ⟨_, K.pieceBand_mem_bodyCut x₀ a⟩ from
        Subtype.ext ha.symm, K.bodyCut_collar x₀ a r]
      have hmid : K.slab a.1.1 (a.1.2, bandMiddle) ∈ K.seam :=
        (congrArg (fun w : M => (w.1 : W) ∈ K.seam) ha).mpr hz
      exact (ht.slab_mem_iff (w := (a.1.2, openLevel r))).2
        ((ht.slab_mem_iff (w := (a.1.2, bandMiddle))).1 hmid)
    refine ⟨⟨C.collar (⟨z.1, hzS⟩, 1), seam_subset_bandSides (hcollar 1)⟩,
      ⟨⟨fun t => ⟨C.fibrePath ⟨z.1, hzS⟩ 0 1 t, seam_subset_bandSides (hcollar _)⟩, by fun_prop⟩,
        Subtype.ext ((C.fibrePath _ 0 1).source.trans (C.collar_zero _)),
        Subtype.ext (C.fibrePath _ 0 1).target⟩,
      fun h => one_ne_zero (C.collar_mem_surface_iff.1 h), fun t => hcollar _⟩
  -- the two paths in the piece
  let xB : XB := ⟨⟨x₀, mem_connectedComponent⟩, hxs⟩
  let yB : XB := ⟨⟨⟨y, hyb⟩, (isPreconnected_range α.continuous).subset_connectedComponent
    ⟨0, α.source⟩ ⟨1, α.target⟩⟩, hys⟩
  obtain ⟨αM, hαM⟩ := exists_lift (ι := jM) IsEmbedding.subtypeVal
    (Subtype.range_coe.symm ▸ hMc) (a := jB xB) (b := jB yB) α
  obtain ⟨γB, hγB⟩ := exists_lift hiB hiBr (a := xB) (b := yB) γ
  have hclass : qmk αM = (qmk γB).map jB := by
    refine (bijective_quotient_map_of_isClopen_range (j := jM) IsEmbedding.subtypeVal
      (Subtype.range_coe.symm ▸ hMc) _ _).1 (Path.Homotopic.Quotient.eq.2 ?_)
    obtain ⟨F⟩ := hαγ
    exact ⟨F.cast (Path.ext (funext fun t => (hαM t).symm)) (Path.ext (funext fun t =>
      Subtype.ext ((hγ' t).trans (congrArg Subtype.val (hγB t)).symm)))⟩
  obtain ⟨x₁, νx, hx₁, hνx⟩ := hslide xB hxseam
  obtain ⟨y₁, νy, hy₁, hνy⟩ := hslide yB hyseam
  have hx₁s : (x₁.1.1 : W) ∈ K.seam := νx.target ▸ hνx 1
  have hy₁s : (y₁.1.1 : W) ∈ K.seam := νy.target ▸ hνy 1
  -- induction on the distance in the tree
  have main : ∀ (n : ℕ) (z : XB) (hzS : z.1 ∈ C.surfaceᶜ) (_ : (z.1.1 : W) ∈ K.seam)
      (p : Quotient (jB xB) (jB z)) (a : Path (jB z) (jB y₁)) (_ : ∀ t, a t ∈ XO)
      (c : Path z y₁) (_ : qmk a = (qmk c).map jB)
      (_ : (C.graph (jB xB)).dist (Piece.of hzS p)
        (Piece.of (W := C.surfaceᶜ) hy₁ (p.trans (qmk a))) = n),
      ∃ η : Path z y₁, (∀ t, ((η t).1.1 : W) ∈ K.seam) ∧ qmk η = qmk c := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    intro z hzS hz p a ha c hac hn
    have hzX : jB z ∈ XO \ C.surface := ⟨seam_subset_outer hz, hzS⟩
    have hyX : jB y₁ ∈ XO \ C.surface := ⟨seam_subset_outer hy₁s, hy₁⟩
    have hcompO : ∀ {w : M}, JoinedIn (XO \ C.surface) (jB z) w →
        (w.1 : W) ∈ connectedComponentIn (K.outer \ ⋃ j, K.rim j bandMiddle) (z.1.1 : W) :=
      fun h => mem_component_of_joinedIn subset_union_left h
    have hcompB : ∀ {w : M}, JoinedIn (XB \ C.surface) (jB z) w →
        (w.1 : W) ∈ connectedComponentIn (K.bandSides \ ⋃ j, K.rim j bandMiddle) (z.1.1 : W) :=
      fun h => mem_component_of_joinedIn subset_union_right h
    -- a half disc gives a class in the seam
    have hmove : ∀ w : XB, (w.1.1 : W) ∈ K.seam →
        (w.1.1 : W) ∈ connectedComponentIn (K.outer \ ⋃ j, K.rim j bandMiddle) (z.1.1 : W) →
        (w.1.1 : W) ∈ connectedComponentIn (K.bandSides \ ⋃ j, K.rim j bandMiddle) (z.1.1 : W) →
        ∃ η β : Path z w, (∀ t, ((η t).1.1 : W) ∈ K.seam) ∧
          (∀ t, (β t).1 ∈ C.surfaceᶜ) ∧ qmk η = qmk β := by
      intro w hw hwO hwB
      obtain ⟨η, β, hη, hβ, hηβ⟩ := hhalf _ _ z.2 w.2 hz hw hwO hwB
      obtain ⟨η', hη'⟩ := exists_lift hiB hiBr (a := z) (b := w) η
      obtain ⟨β', hβ'⟩ := exists_lift hiB hiBr (a := z) (b := w) β
      refine ⟨η', β', fun t => (congrArg Subtype.val (hη' t) :) ▸ hη t, fun t => ?_, ?_⟩
      · refine (notMem_rims_iff (.inr (β' t).2)).1 fun h => (hβ t).2 ?_
        rwa [← hβ' t]
      · refine (bijective_quotient_map_of_isClopen_range hiB hiBr _ _).1
          (Path.Homotopic.Quotient.eq.2 ?_)
        obtain ⟨F⟩ := hηβ
        exact ⟨F.cast (Path.ext (funext fun t => (hη' t).symm))
          (Path.ext (funext fun t => (hβ' t).symm))⟩
    rcases C.exists_common_step hloc hsc hvert hXO hXB hzX z.2 hyX y₁.2 p a
        (c.map jB.continuous) ha (fun t => (c t).2) (Path.Homotopic.Quotient.eq.1 hac) with
      ⟨hpiece, hjO, hjB'⟩ | ⟨e, hone, s, s', hsX, hs'X, hjS, hjO, hjB', hnear⟩
    · obtain ⟨η, β, hη, hβ, hηβ⟩ := hmove y₁ hy₁s (hcompO hjO) (hcompB hjB')
      refine ⟨η, hη, hηβ.trans (hjB β c ?_)⟩
      obtain ⟨δ, hδ, hpδ⟩ := Piece.of_eq_of_iff.1 hpiece
      refine Path.Homotopic.trans (hvert _ _ (β.map jB.continuous) δ hβ hδ)
        (Path.Homotopic.Quotient.eq.1 ?_)
      have h := congrArg (fun r => p.symm.trans r) hpδ
      simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans] at h
      exact h.symm.trans hac
    obtain ⟨_, a₁, rfl⟩ := s
    obtain ⟨_, a₂, rfl⟩ := s'
    obtain ⟨η₀, hη₀⟩ := id hjS
    obtain ⟨l, hl, q₁, q₂, δ, hδ⟩ := K.exists_disc_path x₀ η₀ hη₀
    obtain ⟨⟨i, u⟩, hu⟩ := a₁
    obtain ⟨⟨i', u'⟩, hu'⟩ := a₂
    have h₁ := congrArg (fun w : K.pieceDiscs x₀ × Icc (-1 : ℝ) 1 => w.1.1.1)
      ((K.isEmbedding_pieceBand x₀).injective ((hδ 0).trans η₀.source))
    have h₂ := congrArg (fun w : K.pieceDiscs x₀ × Icc (-1 : ℝ) 1 => w.1.1.1)
      ((K.isEmbedding_pieceBand x₀).injective ((hδ 1).trans η₀.target))
    change l = i at h₁
    change l = i' at h₂
    subst h₁
    subst h₂
    have he0 : e ≠ 0 := by rcases hone with rfl | rfl <;> norm_num
    have hO := hcompO hjO
    have hB := hcompB hjB'
    rw [show C.collar (⟨_, _⟩, e) = _ from K.bodyCut_collar x₀ ⟨(l, u), hu⟩ e] at hO
    rw [show C.collar (⟨_, _⟩, e) = _ from K.bodyCut_collar x₀ ⟨(l, u'), hu'⟩ e] at hB
    obtain ⟨k, hk, hkO, hkB⟩ := hcross _ hz l (openLevel e) (openLevel_ne_middle he0) u u'
      ((K.slabsInBody.mem_iff l (u, bandMiddle)).1 (.inl hsX))
      ((K.slabsInBody.mem_iff l (u', bandMiddle)).1 (.inr hs'X)) hO hB
    let sc : C.surface := ⟨_, K.pieceBand_mem_bodyCut x₀ ⟨(l, k), hl k⟩⟩
    have hscW : ∀ r, ((C.collar (sc, r)).1 : W) = K.slab l (k, openLevel r) := fun r =>
      congrArg (fun w : M => (w.1 : W)) (K.bodyCut_collar x₀ ⟨(l, k), hl k⟩ r)
    have hscs : ∀ r, ((C.collar (sc, r)).1 : W) ∈ K.seam := fun r => by
      rw [hscW]
      exact (ht.slab_mem_iff (w := (k, openLevel r))).2 hk
    let w₁ : XB := ⟨C.collar (sc, e), seam_subset_bandSides (hscs e)⟩
    let w₂ : XB := ⟨C.collar (sc, -e), seam_subset_bandSides (hscs (-e))⟩
    have hw₂ : w₂.1 ∈ C.surfaceᶜ := fun h => neg_ne_zero.2 he0 (C.collar_mem_surface_iff.1 h)
    obtain ⟨η₁, β₁, hη₁, hβ₁, hηβ₁⟩ := hmove w₁ (hscs e)
      (by rw [show (w₁.1.1 : W) = _ from hscW e]; exact hkO)
      (by rw [show (w₁.1.1 : W) = _ from hscW e]; exact hkB)
    let fib : Path w₁ w₂ :=
      ⟨⟨fun t => ⟨C.fibrePath sc e (-e) t, seam_subset_bandSides (hscs _)⟩, by fun_prop⟩,
        Subtype.ext (C.fibrePath sc e (-e)).source, Subtype.ext (C.fibrePath sc e (-e)).target⟩
    have : PathConnectedSpace Disc := isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : E2) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    have hjc : JoinedIn C.surface (K.pieceBand x₀ (⟨(l, u), hu⟩, bandMiddle)) (sc : M) :=
      ⟨((PathConnectedSpace.somePath u k).map (K.pieceDisc x₀ hl).continuous).cast rfl rfl,
        fun t => K.pieceBand_mem_bodyCut x₀ _⟩
    have hlt := hnear sc (β₁.map jB.continuous) hw₂ hjc hβ₁
    set ω : Path z w₂ := η₁.trans fib
    let p' : Quotient (jB xB) (jB w₂) :=
      (p.trans (qmk (β₁.map jB.continuous))).trans (qmk (C.fibrePath sc e (-e)))
    have hω : (qmk ω).map jB = (qmk (β₁.map jB.continuous)).trans
        (qmk (C.fibrePath sc e (-e))) := by
      rw [Path.Homotopic.Quotient.mk_trans, quotient_map_trans, hηβ₁]
      rfl
    let a' : Path (jB w₂) (jB y₁) := (ω.map jB.continuous).symm.trans a
    have ha' : ∀ t, a' t ∈ XO := fun t => by
      simp only [a', Path.trans_apply, Path.symm_apply]
      split_ifs
      exacts [hseamO ω (htrans _ _ hη₁ fun r => hscs _) _, ha _]
    have hac' : qmk a' = (qmk (ω.symm.trans c)).map jB := by
      simp only [a', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        quotient_map_trans, quotient_map_symm, hac]
      rfl
    have hend : p'.trans (qmk a') = p.trans (qmk a) := by
      have h : p' = p.trans ((qmk ω).map jB) :=
        (Path.Homotopic.Quotient.trans_assoc _ _ _).trans (congrArg p.trans hω.symm)
      simp only [a', h, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_map]
      rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
        ((qmk ω).map jB), Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    have hdist : (C.graph (jB xB)).dist (Piece.of hw₂ p')
        (Piece.of (W := C.surfaceᶜ) hy₁ (p'.trans (qmk a'))) < n := by
      rw [hend, ← hn]
      exact hlt
    obtain ⟨η₂, hη₂, hη₂c⟩ := ih _ hdist w₂ hw₂ (hscs (-e)) p' a' ha'
      (ω.symm.trans c) hac' rfl
    refine ⟨ω.trans η₂, htrans _ _ (htrans _ _ hη₁ fun r => hscs _) hη₂, ?_⟩
    rw [Path.Homotopic.Quotient.mk_trans ω, hη₂c, Path.Homotopic.Quotient.mk_trans ω.symm,
      Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  let a₁ : Path (jB x₁) (jB y₁) :=
    ((νx.map jB.continuous).symm.trans αM).trans (νy.map jB.continuous)
  have hαO : ∀ t, αM t ∈ XO := fun t => by
    show ((αM t).1 : W) ∈ K.outer
    rw [show (αM t).1 = α t from hαM t]
    exact hα t
  obtain ⟨η, hη, hηc⟩ := main _ x₁ hx₁ hx₁s (qmk (νx.map jB.continuous)) a₁ (fun t => by
      simp only [a₁, Path.trans_apply, Path.symm_apply]
      split_ifs
      exacts [hseamO νx hνx _, hαO _, hseamO νy hνy _])
    ((νx.symm.trans γB).trans νy) (by
      simp only [a₁, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        quotient_map_trans, quotient_map_symm, hclass]
      rfl) rfl
  let ζ : Path xB yB := (νx.trans η).trans νy.symm
  have hζ : ∀ t, ((ζ t).1.1 : W) ∈ K.seam :=
    htrans _ _ (htrans _ _ hνx hη) fun t => by
      rw [Path.symm_apply]
      exact hνy _
  have hζγ : qmk ζ = qmk γB := by
    simp only [ζ, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hηc,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  obtain ⟨F⟩ := (Path.Homotopic.Quotient.eq.1 hζγ).map iB
  exact ⟨ζ.map iB.continuous, hζ, ⟨F.cast rfl (Path.ext (funext fun t => hγB t))⟩⟩

end Canon.Carving

end
