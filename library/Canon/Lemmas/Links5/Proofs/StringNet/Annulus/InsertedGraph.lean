/-
Annulus graphs can be inserted at boundary circles.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.InsertedEdges

/-!
# Inserting annulus graphs at boundary circles

A graph on a surface less discs and annulus graphs at the boundary circles fit together to a
coloured graph.

## Main results

* `Links5.StringNet.insertedGraph`: the coloured graph.
-/

open CategoryTheory MonoidalCategory Set Metric Function

noncomputable section

namespace Links5.StringNet

open Canon.StringNet

universe t v u

variable {T : Type t} [TopologicalSpace T] {o : Canon.SurfaceOrientation T} {A : Type}
  {d : DiscFamily o A}

section Legs

/-- Families of paths that follow each other. -/
theorem continuousOn_uncurry_joinPaths {γ γ' : ℝ → ℝ → T}
    (h : ContinuousOn (uncurry γ) (Icc 0 1 ×ˢ Icc 0 1))
    (h' : ContinuousOn (uncurry γ') (Icc 0 1 ×ˢ Icc 0 1))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, γ t 1 = γ' t 0) :
    ContinuousOn (uncurry fun t => joinPaths (γ t) (γ' t)) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hu : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [show Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 = Icc 0 1 ×ˢ Icc 0 (1 / 2) ∪ Icc 0 1 ×ˢ Icc (1 / 2) 1 by
    rw [← prod_union, ← hu]]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)
  · exact (h.comp (f := fun x : ℝ × ℝ => (x.1, 2 * x.2)) (by fun_prop) fun x hx =>
      ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩).congr fun x hx => if_pos hx.2.2
  · refine (h'.comp (f := fun x : ℝ × ℝ => (x.1, 2 * x.2 - 1)) (by fun_prop) fun x hx =>
      ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩).congr fun x hx => ?_
    rcases hx.2.1.eq_or_lt with h2 | h2
    · simp [joinPaths, uncurry, ← h2, he _ hx.1]
    · exact if_neg h2.not_ge

/-- The straight pieces, as constant families. -/
theorem continuousOn_straight (a : A) (u : Circle) (p q : ℝ)
    (h : MapsTo (fun t => p + q * t) (Icc 0 1) (Icc 0 1)) : ContinuousOn (uncurry
      fun _ t : ℝ => d.collar a (annulusPoint u (p + q * t))) (Icc 0 1 ×ˢ Icc 0 1) :=
  (continuousOn_collar d a).comp (f := fun x : ℝ × ℝ => annulusPoint u (p + q * x.2))
    (by unfold annulusPoint; fun_prop) fun x hx => by
      rw [closedAnnulus, mem_ofPred, norm_annulusPoint _ (by linarith [(h hx.2).2])]
      constructor <;> linarith [(h hx.2).1, (h hx.2).2]

/-- Squeezed paths. -/
theorem continuousOn_outer (a : A) {X : Type*} [TopologicalSpace X] {K : Set X} {γ : X → ℂ}
    (h : ContinuousOn γ K) (hγ : MapsTo γ K closedAnnulus) :
    ContinuousOn (fun x => d.collar a (radialMap outerRadius (γ x))) K :=
  (continuousOn_collar d a).comp ((continuous_radialMap
    isRadiusChange_outerRadius).comp_continuousOn h) fun _ hx => mapsTo_outerRadius (hγ hx)

/-- Families of continued legs of an inserted graph. -/
theorem continuousOn_outerLeg (a : A) (u : Circle) {γ : ℝ → ℝ → ℂ}
    (h : ContinuousOn (uncurry γ) (Icc 0 1 ×ˢ Icc 0 1))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, γ t s ∈ closedAnnulus)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, γ t 1 = annulusPoint u 1) :
    ContinuousOn (uncurry fun t => joinPaths (fun s => d.collar a (radialMap outerRadius
      (γ t s))) fun s => d.collar a (annulusPoint u (1 / 4 + s / 8))) (Icc 0 1 ×ˢ Icc 0 1) := by
  refine continuousOn_uncurry_joinPaths (continuousOn_outer a h fun x hx => hγ _ hx.1 _ hx.2)
    ((continuousOn_straight (d := d) a u (1 / 4) (1 / 8) fun t ht => ?_).congr fun x _ => ?_)
    fun t ht => ?_
  · constructor <;> linarith [ht.1, ht.2]
  · exact congrArg (fun r => d.collar a (annulusPoint u r)) (by ring)
  · rw [h1 t ht, radialMap_annulusPoint _ _ (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num,
      (outerRadius_mem (r := 1)).2.2.1]
    norm_num

variable [Fintype A] [T2Space T]

/-- Families of continued legs of a graph. -/
theorem continuousOn_innerLeg (a : A) (u : Circle) {γ : ℝ → ℝ → T}
    (h : ContinuousOn (uncurry γ) (Icc 0 1 ×ˢ Icc 0 1))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, γ t s ∈ offDiscs d)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, γ t 1 = d.collar a (annulusPoint u 0)) :
    ContinuousOn (uncurry fun t => joinPaths (fun s => collarShrink d.collar (γ t s))
      fun s => d.collar a (annulusPoint u (1 / 2 - s / 8))) (Icc 0 1 ×ˢ Icc 0 1) := by
  refine continuousOn_uncurry_joinPaths (continuousOn_collarShrink.comp h fun x hx =>
    hγ _ hx.1 _ hx.2) ((continuousOn_straight (d := d) a u (1 / 2) (-1 / 8) fun t ht => ?_).congr
      fun x _ => ?_) fun t ht => ?_
  · constructor <;> linarith [ht.1, ht.2]
  · exact congrArg (fun r => d.collar a (annulusPoint u r)) (by ring)
  · rw [h1 t ht, collarShrink_apply (injOn_collar d) a, radialMap_annulusPoint _ _ two_pos,
      sub_zero, (innerRadius_mem (r := 1)).2.2.2]
    · norm_num
    · rw [closedAnnulus, mem_ofPred, norm_annulusPoint _ (by norm_num)]
      norm_num

end Legs

variable [Fintype A] [T2Space T] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Canon.PivotalCategory C] {V W : A → BoundaryValue Circle C}
  {G : ColouredGraph o d.holed (d.circlesValue V)}
  {F : ∀ a, ColouredGraph Canon.SurfaceOrientation.plane annulus (annulusValue (V a) (W a))}

theorem insertion_continuousOn_edge (E : Fin (insertedData G F).numEdges) :
    ContinuousOn ((insertedData G F).edge E) (Icc 0 1) := by
  have key : ∀ {γ : ℝ → T}, ContinuousOn (uncurry fun _ : ℝ => γ) (Icc 0 1 ×ˢ Icc 0 1) →
      ContinuousOn γ (Icc 0 1) := fun h => h.comp (f := fun s => (0, s)) (by fun_prop) fun s hs =>
    ⟨by simp, hs⟩
  obtain ⟨e | ⟨a, e⟩, rfl⟩ := (insertedEdge G F).surjective E
  · rcases exists_target G e with ⟨v, hv⟩ | ⟨x, rfl⟩
    · rw [insertion_edge_of_ne fun x hx => Sum.inl_ne_inr (hv.symm.trans hx)]
      exact continuousOn_collarShrink.comp (G.continuousOn_edge e) fun t => edge_mem_offDiscs e
    · rw [insertion_edge_leg]
      exact key (continuousOn_innerLeg x.1 _
        ((G.continuousOn_edge _).comp continuousOn_snd fun _ h => h.2)
        (fun _ _ _ => edge_mem_offDiscs _) fun _ _ => by
          rw [G.edge_one, G.target_leg, Sum.elim_inr, circlesValue_point])
  · by_cases h : ∃ i, (F a).target e = .inr ((annulusEnd (V a) (W a)).symm (.inl i))
    · obtain ⟨i, hi⟩ := h
      obtain rfl : e = (F a).leg ((annulusEnd (V a) (W a)).symm (.inl i)) :=
        ((F a).existsUnique_leg _).unique hi ((F a).target_leg _)
      rw [insertion_edge_outerLeg]
      exact key (continuousOn_outerLeg a _
        (((F a).continuousOn_edge _).comp continuousOn_snd fun _ h => h.2)
        (fun _ _ _ => (F a).edge_mem_closedAnnulus _) fun _ _ => by
          rw [(F a).edge_one, hi, Sum.elim_inr, annulusValue_point, Sum.elim_inl])
    · rw [insertion_edge_outer_of_ne (not_exists.1 h)]
      exact continuousOn_outer a ((F a).continuousOn_edge e) fun t => (F a).edge_mem_closedAnnulus _

omit [T2Space T] in
theorem insertion_vertexColour_inner (v : Fin G.numVertices) :
    ∃ he : G.ends v = (insertedData G F).ends (insertedVertex G F (.inl (.inl v))),
      G.vertexColour v ≫ eqToHom (congrArg (Canon.endsObject id) he) =
        (insertedData G F).vertexColour (insertedVertex G F (.inl (.inl v))) :=
  exists_eqToHom_trans ⟨by simp [comp_def], rfl⟩ (exists_ofFintype_vertexColour _)

omit [T2Space T] in
theorem insertion_vertexColour_outer (a : A) (v : Fin (F a).numVertices) :
    ∃ he : (F a).ends v = (insertedData G F).ends (insertedVertex G F (.inl (.inr ⟨a, v⟩))),
      (F a).vertexColour v ≫ eqToHom (congrArg (Canon.endsObject id) he) =
        (insertedData G F).vertexColour (insertedVertex G F (.inl (.inr ⟨a, v⟩))) :=
  exists_eqToHom_trans ⟨by simp [comp_def], rfl⟩ (exists_ofFintype_vertexColour _)

/-- **Pictures of the graph** are pictures of the graph that is pushed inwards. -/
theorem insertion_presents_inner {R : T → T} (hR : IsMove o univ ∅ R)
    (hRs : ∀ x ∈ offDiscs d, R x = collarShrink d.collar x) {h : ℂ → T}
    (hh : IsEmbeddedSquare o (d.holed \ range (d.circlesValue V).point) h)
    {L : List (Canon.TangleEnd C)} {N : SlicedNet C L} (hN : G.Presents h N) :
    IsEmbeddedSquare o (d.holed \ range (d.circlesValue W).point) (R ∘ h) ∧
      (insertedData G F).Presents (R ∘ h) N := by
  have hRh : ∀ {x}, x ∈ d.holed → R x = collarShrink d.collar x := fun hx =>
    hRs _ (holed_subset_offDiscs hx)
  have hρ : ∀ {x}, x ∈ R '' d.holed → collarRadius d.collar x < 3 / 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hRh hx ▸ collarRadius_collarShrink_lt hx
  choose s hs hs1 he he' using fun e => insertion_edge_inner (c := d.collar)
    (pos := d.circlesEnd V) (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W) (G := G)
    (F := F) e
  let P : G.toGraphData.PartMap (insertedData G F) R d.holed := {
    vertexMap := fun v => insertedVertex G F (.inl (.inl v))
    edgeMap := fun e => insertedEdge G F (.inl e)
    scale := s
    scale_mem := hs
    scale_end := hs1
    vertex_eq := fun v => (insertion_vertex_inner v).trans (hRh (vertex_mem G v).1).symm
    edge_eq := fun e t ht => (he e t ht).trans (hRs _ (edge_mem_offDiscs e ht)).symm
    colour_eq := insertion_colour_inner
    halfEdges_eq := insertion_halfEdges_inner
    vertexColour_eq := insertion_vertexColour_inner
    vertex_cover := fun v' hv' => by
      have := hρ hv'
      obtain ⟨(v | x) | x, rfl⟩ := (insertedVertex G F).surjective v'
      · exact ⟨v, rfl⟩
      · rw [insertion_vertex_outer] at this
        linarith [(collarRadius_outer (d := d) x.1 ((F x.1).vertex_mem_annulus x.2)).1]
      · rw [insertion_vertex_junction, collarRadius_annulusPoint _ _ (by norm_num)] at this
        norm_num at this
    edge_cover := fun e' t ht h => by
      have := hρ h
      obtain ⟨e | ⟨a, e⟩, rfl⟩ := (insertedEdge G F).surjective e'
      · rcases le_or_gt t (s e) with hts | hts
        · have hI : t / s e ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht.1 (hs e).1.le, (div_le_one (hs e).1).2 hts⟩
          exact ⟨e, _, hI, (congrArg _ (mul_div_cancel₀ t (hs e).1.ne')).symm.trans
            ((he e _ hI).trans (hRs _ (edge_mem_offDiscs e hI)).symm)⟩
        · obtain ⟨x, -, h2, hx⟩ := he' e t ⟨hts, ht.2⟩
          rw [hx, collarRadius_annulusPoint _ _ ⟨by linarith [ht.2], by linarith⟩] at this
          linarith
      · rcases insertion_edge_outer_mem (c := d.collar) (pos := d.circlesEnd V)
          (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W) (G := G) (F := F) a e ht with
          ⟨z, hz, hx⟩ | ⟨i, -, h2, hx⟩
        · rw [hx, collarRadius_apply (injOn_collar d) a ⟨le_trans (by norm_num) hz.1, hz.2⟩] at this
          linarith [hz.1]
        · rw [hx, collarRadius_annulusPoint _ _ ⟨by linarith, by linarith [ht.2]⟩] at this
          linarith [ht.2] }
  have hh' := hR.isEmbeddedSquare (h := h) ⟨hh.isEmbedding, fun _ _ => ⟨mem_univ _, notMem_empty _⟩,
    hh.positive⟩
  have hm : ∀ z ∈ unitSquare, R (h z) ∈ d.holed := fun z hz =>
    hRh (hh.mapsTo hz).1 ▸ collarShrink_mem_holed (hh.mapsTo hz).1
  exact ⟨⟨hh'.isEmbedding, fun z hz => ⟨hm z hz, fun ⟨b, hb⟩ =>
    point_notMem_holed b (hb ▸ hm z hz)⟩, hh'.positive⟩, P.presents hR.injective
      (fun v a ha h => by simpa [h] using (G.mem_halfEdges v a).1 ha)
      (fun z hz => (hh.mapsTo hz).1) hN⟩

/-- **Pictures of an inserted graph** are pictures of its squeezed copy. -/
theorem insertion_presents_outer (a : A) {h : ℂ → ℂ}
    (hh : IsEmbeddedSquare Canon.SurfaceOrientation.plane
      (annulus \ range (annulusValue (V a) (W a)).point) h) {L : List (Canon.TangleEnd C)}
    {N : SlicedNet C L} (hN : (F a).Presents h N) :
    IsEmbeddedSquare o (d.holed \ range (d.circlesValue W).point)
        ((d.collar a ∘ radialMap outerRadius) ∘ h) ∧
      (insertedData G F).Presents ((d.collar a ∘ radialMap outerRadius) ∘ h) N := by
  have hsub : annulus ⊆ closedAnnulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hn : ∀ {z}, z ∈ annulus → radialMap outerRadius z ∈ closedAnnulus := fun hz => by
    have := outerRadius_mem.2.1 hz
    rw [← norm_radialMap isRadiusChange_outerRadius] at this
    exact ⟨le_trans (by norm_num) this.1.le, this.2.le⟩
  have hinj : ∀ {a' a : A} {w z : ℂ}, w ∈ closedAnnulus → z ∈ closedAnnulus →
      d.collar a' w = d.collar a z → a' = a := fun hw hz h => congrArg Prod.fst
    (injOn_collar d (mk_mem_prod (mem_univ _) hw) (mk_mem_prod (mem_univ _) hz) h)
  have hρ : ∀ {x}, x ∈ (d.collar a ∘ radialMap outerRadius) '' annulus →
      ∃ z, ‖z‖ ∈ Ioo (7 / 4 : ℝ) 2 ∧ x = d.collar a z := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, norm_radialMap isRadiusChange_outerRadius z ▸ outerRadius_mem.2.1 hz, rfl⟩
  choose s hs hs1 he he' using fun e => insertion_edge_outer (c := d.collar)
    (pos := d.circlesEnd V) (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W) (G := G)
    (F := F) a e
  let P : (F a).toGraphData.PartMap (insertedData G F) (d.collar a ∘ radialMap outerRadius)
      annulus := {
    vertexMap := fun v => insertedVertex G F (.inl (.inr ⟨a, v⟩))
    edgeMap := fun e => insertedEdge G F (.inr ⟨a, e⟩)
    scale := s
    scale_mem := hs
    scale_end := hs1
    vertex_eq := fun v => insertion_vertex_outer ⟨a, v⟩
    edge_eq := he
    colour_eq := fun e => insertion_colour_outer ⟨a, e⟩
    halfEdges_eq := fun v => insertion_halfEdges_outer ⟨a, v⟩
    vertexColour_eq := insertion_vertexColour_outer a
    vertex_cover := fun v' hv' => by
      obtain ⟨z, hz, h⟩ := hρ hv'
      have hz' : z ∈ closedAnnulus := ⟨le_trans (by norm_num) hz.1.le, hz.2.le⟩
      have h' := congrArg (collarRadius d.collar) h
      rw [collarRadius_apply (injOn_collar d) a hz'] at h'
      obtain ⟨(p | ⟨a', p⟩) | x, rfl⟩ := (insertedVertex G F).surjective v'
      · rw [insertion_vertex_inner] at h'
        linarith [collarRadius_collarShrink_lt (vertex_mem G p).1, hz.1]
      · obtain rfl := hinj (hn ((F a').vertex_mem_annulus p)) hz'
          ((insertion_vertex_outer ⟨a', p⟩).symm.trans h)
        exact ⟨p, rfl⟩
      · rw [insertion_vertex_junction, collarRadius_annulusPoint _ _ (by norm_num)] at h'
        linarith [hz.1]
    edge_cover := fun e' t ht h => by
      obtain ⟨z, hz, h⟩ := hρ h
      have hz' : z ∈ closedAnnulus := ⟨le_trans (by norm_num) hz.1.le, hz.2.le⟩
      have h' := congrArg (collarRadius d.collar) h
      rw [collarRadius_apply (injOn_collar d) a hz'] at h'
      obtain ⟨e | ⟨a', e⟩, rfl⟩ := (insertedEdge G F).surjective e'
      · rcases insertion_edge_inner_mem (c := d.collar) (pos := d.circlesEnd V)
          (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W) (G := G) (F := F) e ht with
          ⟨y, hy⟩ | ⟨x, -, h2, hx⟩
        · linarith [hy ▸ collarRadius_collarShrink_le (injOn_collar d) y, hz.1]
        · rw [hx, collarRadius_annulusPoint _ _ ⟨by linarith [ht.2], by linarith⟩] at h'
          linarith [hz.1, ht.2]
      · rcases insertion_edge_outer_mem (c := d.collar) (pos := d.circlesEnd V)
          (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W) (G := G) (F := F) a' e ht with
          ⟨w, hw, hx⟩ | ⟨i, -, h2, hx⟩
        · obtain rfl := hinj ⟨le_trans (by norm_num) hw.1, hw.2⟩ hz' (hx.symm.trans h)
          rcases le_or_gt t (s e) with hts | hts
          · have hI : t / s e ∈ Icc (0 : ℝ) 1 :=
              ⟨div_nonneg ht.1 (hs e).1.le, (div_le_one (hs e).1).2 hts⟩
            exact ⟨e, _, hI, (congrArg _ (mul_div_cancel₀ t (hs e).1.ne')).symm.trans (he e _ hI)⟩
          · obtain ⟨i, -, h2, hi⟩ := he' e t ⟨hts, ht.2⟩
            rw [hi, collarRadius_annulusPoint _ _ ⟨by linarith, by linarith [ht.2]⟩] at h'
            linarith [hz.1]
        · rw [hx, collarRadius_annulusPoint _ _ ⟨by linarith, by linarith [ht.2]⟩] at h'
          linarith [hz.1] }
  have hm : ∀ z ∈ unitSquare, d.collar a (radialMap outerRadius (h z)) ∈ d.holed := fun z hz =>
    (collar_mem_holed_iff a (hn (hh.mapsTo hz).1)).2 (norm_radialMap isRadiusChange_outerRadius _ ▸
      (outerRadius_mem.2.1 (hh.mapsTo hz).1).2)
  refine ⟨⟨isEmbedding_domRestrict (continuousOn_outer a hh.continuousOn fun z hz =>
    hsub (hh.mapsTo hz).1) fun z hz w hw h => hh.injOn hz hw (eq_of_outer_eq
      (hsub (hh.mapsTo hz).1) (hsub (hh.mapsTo hw).1) h).2,
    fun z hz => ⟨hm z hz, fun ⟨b, hb⟩ => point_notMem_holed b (hb ▸ hm z hz)⟩, fun z hz => ?_⟩,
    P.presentsOn (fun z hz w hw h => (eq_of_outer_eq hz hw h).2) hsub
      (fun e t => (F a).edge_mem_closedAnnulus e) (fun v => hsub ((F a).vertex_mem_annulus v))
      (fun v a ha h => by simpa [h] using ((F _).mem_halfEdges v a).1 ha)
      (fun z hz => (hh.mapsTo hz).1) hN⟩
  have hzc := (hh.continuousOn.mono openUnitSquare_subset_unitSquare).continuousAt
    (isOpen_openUnitSquare.mem_nhds hz)
  have hn' := outerRadius_mem.2.1 (hh.mapsTo (openUnitSquare_subset_unitSquare hz)).1
  rw [← norm_radialMap isRadiusChange_outerRadius] at hn'
  refine (isPositiveAt_collar d a (lt_trans (by norm_num) hn'.1)).comp
    (f := radialMap outerRadius ∘ h)
    (isPositiveAt_radialMap_comp isRadiusChange_outerRadius (hh.positive z hz) hzc).preserves
    ((continuous_radialMap isRadiusChange_outerRadius).continuousAt.comp hzc) (U := annulus) ?_
    ((continuousOn_collar d a).mono hsub) fun z hz w hw h => ?_
  · exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨lt_trans (by norm_num) hn'.1, hn'.2⟩
  · exact congrArg Prod.snd (injOn_collar d (mk_mem_prod (mem_univ a) (hsub hz))
      (mk_mem_prod (mem_univ a) (hsub hw)) h)

omit [T2Space T] in
/-- Around a junction there is that vertex alone. -/
theorem exists_star_junction (x : Σ a, Fin (V a).size) : ∃ h : ℂ → T,
    IsEmbeddedSquare o (d.holed \ range (d.circlesValue W).point) h ∧
      (insertedData G F).vertex (insertedVertex G F (.inr x)) ∈ h '' unitSquare ∧
      (insertedData G F).Presents h (.vertex [] [] .empty
        ((insertedData G F).ends (insertedVertex G F (.inr x)))
        ((insertedData G F).vertexColour (insertedVertex G F (.inr x)))) := by
  obtain ⟨a, i⟩ := x
  let K : Set ℂ := ⋃ j ∈ {j | j ≠ i}, annulusPoint ((V a).point j) '' Icc (1 / 4) (1 / 2)
  have key : ∀ (x : Σ a, Fin (V a).size) {τ : ℝ} {z : ℂ}, τ ∈ Icc (1 / 4 : ℝ) (1 / 2) →
      z ∈ annulus → d.collar x.1 (annulusPoint ((V x.1).point x.2) τ) = d.collar a z →
        z ∈ K ∨ z = annulusPoint ((V a).point i) τ := fun ⟨b, j⟩ τ z hτ hz h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (injOn_collar d (mk_mem_prod (mem_univ b)
      (annulusPoint_mem _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
      (mk_mem_prod (mem_univ a) ⟨hz.1.le, hz.2.le⟩) h)
    rcases eq_or_ne j i with rfl | hj
    exacts [.inr rfl, .inl (mem_biUnion (x := j) hj ⟨τ, hτ, rfl⟩)]
  have hring : ∀ {z : ℂ} {x}, z ∈ annulus → |‖z‖ - 13 / 8| < 1 / 8 → x = d.collar a z →
      collarRadius d.collar x ∈ Ioo (3 / 2 : ℝ) (7 / 4) := fun hz hb h => by
    rw [h, collarRadius_apply (injOn_collar d) a ⟨hz.1.le, hz.2.le⟩]
    constructor <;> linarith [(abs_lt.1 hb).1, (abs_lt.1 hb).2]
  refine exists_junctionSquare (c := d.collar a) (K := K) (X := (V a).colour i)
    (insertedData G F) (continuousOn_collar d a) (fun z hz w hw h => congrArg Prod.snd
      (injOn_collar d (mk_mem_prod (mem_univ a) hz) (mk_mem_prod (mem_univ a) hw) h))
    (fun z hz => isPositiveAt_collar d a hz.1) (fun z hz => ?_) ((V a).point i)
    ((Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_Icc.image
      (by unfold annulusPoint; fun_prop)).isClosed) ?_
    (insertion_vertex_junction ⟨a, i⟩) (insertion_halfEdges_junction ⟨a, i⟩) ?_ ?_
    (fun t ht h => ?_) (fun t ht h => ?_) (insertion_vertexColour_junction ⟨a, i⟩)
    (fun E t ht z hz hb h => ?_) fun v z hz hb hv => ?_
  · have := (collar_mem_holed_iff (d := d) a ⟨hz.1.le, hz.2.le⟩).2 hz.2
    exact ⟨this, fun ⟨b, hb⟩ => point_notMem_holed b (hb ▸ this)⟩
  · intro h
    obtain ⟨j, hj, τ, hτ, h⟩ := mem_iUnion₂.1 h
    have hn := congrArg norm h
    rw [norm_annulusPoint _ (by linarith [hτ.2]), norm_annulusPoint _ (by norm_num)] at hn
    obtain rfl : τ = 3 / 8 := by linarith
    exact hj ((V a).point_injective (annulusPoint_injective (by norm_num) h))
  · rw [insertion_colour_inner, G.colour_leg, d.circlesValue_colour]
  · rw [insertion_colour_outer, (F a).colour_leg, annulusValue_colour, Sum.elim_inl]
  · rw [insertion_edge_leg ⟨a, i⟩, joinPaths, if_neg h,
      show 1 / 2 - (2 * t - 1) / 8 = 5 / 8 - t / 4 by ring]
  · rw [insertion_edge_outerLeg a i, joinPaths, if_neg h,
      show 1 / 4 + (2 * t - 1) / 8 = 1 / 8 + t / 4 by ring]
  · have hr := hring hz hb h
    obtain ⟨e | ⟨a', e⟩, rfl⟩ := (insertedEdge G F).surjective E
    · rcases insertion_edge_inner_mem (c := d.collar) (pos := d.circlesEnd V)
        (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W) (G := G) (F := F) e ht with
        ⟨y, hy⟩ | ⟨x, -, h2, hx⟩
      · exact (hr.1.not_ge (hy ▸ collarRadius_collarShrink_le (injOn_collar d) y)).elim
      · have hτ : 5 / 8 - t / 4 ∈ Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith⟩
        exact (key x hτ hz (hx.symm.trans h)).imp_right fun h => ⟨_, hτ, h⟩
    · rcases insertion_edge_outer_mem (c := d.collar) (pos := d.circlesEnd V)
        (hpos := d.circlesValue_colour V) (pos' := d.circlesEnd W) (G := G) (F := F) a' e ht with
        ⟨w, hw, hx⟩ | ⟨j, -, h2, hx⟩
      · rw [hx, collarRadius_apply (injOn_collar d) a' ⟨le_trans (by norm_num) hw.1, hw.2⟩] at hr
        linarith [hw.1, hr.2]
      · have hτ : 1 / 8 + t / 4 ∈ Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith [ht.2]⟩
        exact (key ⟨a', j⟩ hτ hz (hx.symm.trans h)).imp_right fun h => ⟨_, hτ, h⟩
  · have hr := hring hz hb hv
    obtain ⟨(p | p) | x, rfl⟩ := (insertedVertex G F).surjective v
    · rw [insertion_vertex_inner] at hr
      linarith [collarRadius_collarShrink_lt (vertex_mem G p).1, hr.1]
    · rw [insertion_vertex_outer] at hr
      linarith [(collarRadius_outer (d := d) p.1 ((F p.1).vertex_mem_annulus p.2)).1, hr.2]
    · exact key x (by norm_num) hz ((insertion_vertex_junction x).symm.trans hv)

variable (G F) in
/-- **Annulus graphs inserted at the boundary circles** of a surface less discs. -/
def insertedGraph : ColouredGraph o d.holed (d.circlesValue W) where
  toGraphData := (insertedData G F)
  vertex_injective := insertion_vertex_injective
  continuousOn_edge := insertion_continuousOn_edge
  edge_zero := insertion_edge_zero
  edge_one := insertion_edge_one
  edge_injOn _ _ ht _ ht' h := (insertion_edge_inj ht ht' h).2
  edge_mem e _ ht := ⟨insertion_edge_mem_holed e ht, insertion_edge_notMem e ht⟩
  edge_disjoint _ _ hne _ ht _ ht' h := hne (insertion_edge_inj ht ht' h).1
  existsUnique_leg := insertion_existsUnique_leg
  leg_colour := insertion_leg_colour
  nodup_halfEdges := insertion_nodup_halfEdges
  mem_halfEdges := insertion_mem_halfEdges
  star v := by
    obtain ⟨(v | ⟨a, v⟩) | x, rfl⟩ := (insertedVertex G F).surjective v
    · obtain ⟨H, hH, hHs⟩ := exists_isMoveFamily_collarShrink d
      obtain ⟨h, hh, ⟨z, hz, hzv⟩, hp⟩ := G.star v
      obtain ⟨hh', hp'⟩ := insertion_presents_inner (W := W) (F := F) (hH.isMove 1) hHs hh hp
      obtain ⟨he, hc⟩ := insertion_vertexColour_inner (F := F) v
      exact ⟨_, hh', ⟨z, hz, (congrArg (H 1) hzv).trans ((hHs _ (holed_subset_offDiscs
        (vertex_mem G v).1)).trans (insertion_vertex_inner v).symm)⟩,
        GraphData.presents_vertex_congr he hc hp'⟩
    · obtain ⟨h, hh, ⟨z, hz, hzv⟩, hp⟩ := (F a).star v
      obtain ⟨hh', hp'⟩ := insertion_presents_outer (G := G) a hh hp
      obtain ⟨he, hc⟩ := insertion_vertexColour_outer (G := G) a v
      exact ⟨_, hh', ⟨z, hz, (congrArg (d.collar a ∘ radialMap outerRadius) hzv).trans
        (insertion_vertex_outer ⟨a, v⟩).symm⟩, GraphData.presents_vertex_congr he hc hp'⟩
    · exact exists_star_junction x

end Links5.StringNet

end
