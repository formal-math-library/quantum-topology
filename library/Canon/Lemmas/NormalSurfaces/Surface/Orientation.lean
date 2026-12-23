/-
Orientability of a union of polygons.
-/
import Canon.Lemmas.NormalSurfaces.Surface.SignCriterion
import Canon.Lemmas.NormalSurfaces.Surface.VertexChart
import Canon.TopManifold.Orientation

/-!
# Orientability of a union of polygons

When the ends at every vertex of a union of finitely many polygons are joined, the union is a
surface, whose interior is covered up to the vertices by the open polygons and the strips across
inner sides.  It is orientable exactly when the polygons have signs that change across an inner
side exactly when the side is kept.

## Main result

* `NormalSurfaces.nonempty_orientation_carrier_iff`.
-/

open Set Metric Topology Surface Complex AlgebraicTopology

noncomputable section

namespace NormalSurfaces

variable {Z : Type} [TopologicalSpace Z]

/-- A point with a chart from the plane is not a boundary point. -/
theorem target_subset_manifoldInterior (e : OpenPartialHomeomorph ℂ Z) :
    e.target ⊆ TopManifold.manifoldInterior 2 Z := fun _x hx {_} =>
  TopManifold.notMem_boundary_of_mem_source
    (e.symm.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph) hx

/-- A chart into an open set, read in it. -/
theorem exists_chart_subtype {M : Set Z} (hM : IsOpen M) (e : OpenPartialHomeomorph ℂ Z)
    (hne : e.source.Nonempty) (h : e.target ⊆ M) :
    ∃ e' : OpenPartialHomeomorph ℂ M, e'.source = e.source ∧
      (∀ z ∈ e.source, (e' z : Z) = e z) ∧ ∀ y : M, y ∈ e'.target ↔ (y : Z) ∈ e.target := by
  obtain ⟨z₀, hz₀⟩ := hne
  have : Nonempty M := ⟨⟨e z₀, h (e.map_source hz₀)⟩⟩
  let v := hM.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  have hv : v.target = M := by simp [v]
  refine ⟨e.trans v.symm, ?_, fun z hz => ?_, fun y => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hv]
    exact inter_eq_left.2 fun z hz => h (e.map_source hz)
  · exact v.right_inv (hv.symm ▸ h (e.map_source hz))
  · rw [OpenPartialHomeomorph.trans_target]
    simp [v]

variable {X : Type} [TopologicalSpace X] {ι : Type} {P : PolygonPresentation X ι} {κ : Set ι}
  [T2Space X]

/-- **The chart of an open polygon.** -/
theorem exists_discChart [Finite ι] (i : κ) :
    ∃ e : OpenPartialHomeomorph ℂ (carrier P κ), e.source = ball 0 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, e z = carrierPolygon P κ i z := by
  classical
  have hc := (continuousOn_carrierPolygon (P := P) i).mono ball_subset_closedBall
  have hfib : ∀ u ∈ ball (0 : ℂ) 1, ∀ j : κ, ∀ w ∈ closedBall (0 : ℂ) 1,
      carrierPolygon P κ j w = carrierPolygon P κ i u → j = i ∧ w = u := by
    intro u hu j w hw h
    have h' := congrArg Subtype.val h
    rw [coe_carrierPolygon _ hw, coe_carrierPolygon _ (ball_subset_closedBall hu)] at h'
    obtain ⟨h1, h2⟩ := P.interior_inj _ _ hu _ w hw h'
    exact ⟨Subtype.ext h1, h2⟩
  have hinj : InjOn (carrierPolygon P κ i) (ball 0 1) := fun u hu w hw h =>
    (hfib w hw i u (ball_subset_closedBall hu) h).2
  have hmap : IsOpenMap ((ball (0 : ℂ) 1).domRestrict (carrierPolygon P κ i)) := fun U hU => by
    rw [domRestrict_eq, image_comp]
    refine isOpen_of_preimages fun j => ⟨if j = i then Subtype.val '' U else ∅, ?_,
      fun w hw => ⟨?_, ?_⟩⟩
    · split_ifs
      exacts [isOpen_ball.isOpenMap_subtype_val _ hU, isOpen_empty]
    · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      obtain ⟨rfl, rfl⟩ := hfib u u.2 j w hw h.symm
      rw [if_pos rfl]
      exact mem_image_of_mem _ hu
    · intro h
      split_ifs at h with hji
      · exact hji ▸ mem_image_of_mem _ h
      · exact absurd h (notMem_empty w)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict hinj.toPartialEquiv hc hmap isOpen_ball,
    rfl, fun _ _ => rfl⟩

omit [T2Space X] in
/-- Where a point of a union of polygons lies. -/
theorem carrierPolygon_cases [Fintype ι] (x : carrier P κ) :
    (∃ i, ∃ z ∈ ball (0 : ℂ) 1, carrierPolygon P κ i z = x) ∨
      (∃ (s : P.Side) (hs : s.1 ∈ κ), ∃ t ∈ Ioo (0 : ℝ) 1,
        carrierPolygon P κ ⟨s.1, hs⟩ (rim (P.sides s.1) (s.2 + t)) = x) ∨
      ∃ (e : P.Side × Bool) (he : e.1.1 ∈ κ),
        carrierPolygon P κ ⟨e.1.1, he⟩ (endCentre P e) = x := by
  obtain ⟨i, z, hz, rfl⟩ := exists_carrierPolygon_eq x
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · exact Or.inl ⟨i, z, mem_ball_zero_iff.2 h, rfl⟩
  obtain ⟨T, hT, rfl⟩ := exists_rim_eq (sides_ne_zero P i.1) h
  obtain ⟨l, hl, u, hu, hu1, rfl⟩ :
      ∃ l : ℕ, l < P.sides i.1 ∧ ∃ u, (0 : ℝ) ≤ u ∧ u < 1 ∧ (l : ℝ) + u = T :=
    ⟨⌊T⌋₊, (Nat.floor_lt hT.1).2 hT.2, T - ⌊T⌋₊, by linarith [Nat.floor_le hT.1],
      by linarith [Nat.lt_floor_add_one T], by ring⟩
  rcases hu.eq_or_lt with rfl | hu0
  · refine Or.inr (Or.inr ⟨(⟨i.1, ⟨l, hl⟩⟩, false), i.2, ?_⟩)
    simp [endCentre, turnParam]
  · exact Or.inr (Or.inl ⟨⟨i.1, ⟨l, hl⟩⟩, i.2, u, ⟨hu0, hu1⟩, rfl⟩)

/-- A point of the interior has a chart from the plane. -/
theorem exists_planeChart [Fintype ι] (hJ : JoinedCorners P κ) {x : carrier P κ}
    (hx : x ∈ TopManifold.manifoldInterior 2 (carrier P κ)) :
    ∃ e : OpenPartialHomeomorph ℂ (carrier P κ), x ∈ e.target := by
  rcases carrierPolygon_cases x with ⟨i, z, hz, rfl⟩ | ⟨s, hs, t, ht, rfl⟩ | ⟨d, hd, rfl⟩
  · obtain ⟨e, he, hez⟩ := exists_discChart (P := P) i
    exact ⟨e, hez z hz ▸ e.map_source (he.superset hz)⟩
  · by_cases hp : (P.partner s).1 ∈ κ
    · obtain ⟨e, he, hup, -⟩ := exists_sideChart s hs hp
      have hts : (t : ℂ) ∈ strip := ht
      refine ⟨e, ?_⟩
      rw [← sideExp_ofReal, ← hup _ hts (by simp)]
      exact e.map_source (he.superset hts)
    · exact absurd (point_mem_boundary_of_free s hs hp ht) hx
  · rcases exists_vertexChart_or_mem_boundary hJ d hd with ⟨-, h⟩ | ⟨ρ, hρ, Φ, hΦ, h0⟩
    · exact absurd h hx
    · exact ⟨Φ, h0 ▸ Φ.map_source (hΦ.superset (mem_ball_self hρ))⟩

/-- **Orientability of a union of polygons.**  It is orientable exactly when the polygons have
signs that change across an inner side exactly when the side is kept. -/
theorem nonempty_orientation_carrier_iff [Fintype ι] (hJ : JoinedCorners P κ) :
    Nonempty (TopManifold.Orientation 2 (carrier P κ)) ↔
      ∃ ε : ι → Bool, ∀ s : P.Side, s.1 ∈ κ → (P.partner s).1 ∈ κ →
        ε (P.partner s).1 = (ε s.1 ^^ !P.flipped s) := by
  classical
  set M := TopManifold.manifoldInterior 2 (carrier P κ)
  have hMo : IsOpen M := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨e, he⟩ := exists_planeChart hJ hx
    exact Filter.mem_of_superset (e.open_target.mem_nhds he) (target_subset_manifoldInterior e)
  choose d hds hdz using fun i : κ => exists_discChart (P := P) i
  choose c hcs hcu hcl using fun s hs hp => exists_sideChart (P := P) (κ := κ) s hs hp
  have hne : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  choose e hes hez het using fun i => exists_chart_subtype hMo (d i) ⟨0, (hds i).superset hne⟩
    (target_subset_manifoldInterior _)
  choose f hfs hfz hft using fun s hs hp => exists_chart_subtype hMo (c s hs hp)
    ⟨(1 / 2 : ℝ), (hcs s hs hp).superset (⟨by norm_num, by norm_num⟩ : ((1 / 2 : ℝ) : ℂ) ∈ strip)⟩
    (target_subset_manifoldInterior _)
  have hev : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, (e i u : carrier P κ) = carrierPolygon P κ i u :=
    fun i u hu => (hez i u ((hds i).superset hu)).trans (hdz i u hu)
  have hY : ∀ y : M, ∃ g : OpenPartialHomeomorph ℂ M, y ∈ g.target := fun y => by
    obtain ⟨g, hg⟩ := exists_planeChart hJ y.2
    obtain ⟨g', -, -, hg'⟩ := exists_chart_subtype hMo g ⟨g.symm y, g.map_target hg⟩
      (target_subset_manifoldInterior g)
    exact ⟨g', (hg' y).2 hg⟩
  have hA : IsPolygonAtlas P e f :=
    { source_disc := fun i => (hes i).trans (hds i)
      source_side := fun s hs hp => (hfs s hs hp).trans (hcs s hs hp)
      eq_of_eq := fun i j u hu v hv h => by
        have h' := congrArg (Subtype.val ∘ Subtype.val) h
        simp only [Function.comp_apply, hev i u hu, hev j v hv,
          coe_carrierPolygon _ (ball_subset_closedBall hu),
          coe_carrierPolygon _ (ball_subset_closedBall hv)] at h'
        exact Subtype.ext (P.interior_inj _ _ hu _ v (ball_subset_closedBall hv) h'.symm).1.symm
      upper := fun s hs hp z hz him => Subtype.ext <| by
        rw [hfz s hs hp z ((hcs s hs hp).superset hz), hcu s hs hp z hz him.le,
          hev _ _ ((sideExp_mem_ball (sides_ne_zero P _)).2 him)]
      lower := fun s hs hp z hz him => Subtype.ext <| by
        rw [hfz s hs hp z ((hcs s hs hp).superset hz), hcl s hs hp z hz him.le,
          hev _ _ ((sideExp_mem_ball (sides_ne_zero P _)).2 (by rw [im_turnPlane]; linarith))]
      middle := fun s hs hp z hz i u hu h h0 => by
        have h' := congrArg (Subtype.val ∘ Subtype.val) h
        simp only [Function.comp_apply, hev i u hu, coe_carrierPolygon _
            (ball_subset_closedBall hu),
          hfz s hs hp z ((hcs s hs hp).superset hz), hcu s hs hp z hz h0.ge,
          carrierPolygon_eq_point s hs h0] at h'
        exact map_ne_point hu s z.re h'
      dense := by
        rw [dense_iff_inter_open]
        rintro U hU ⟨y, hy⟩
        obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
        obtain ⟨i, z, hz, hzy⟩ := exists_carrierPolygon_eq (y : carrier P κ)
        have hzV : carrierPolygon P κ i z ∈ V ∩ M := by
          rw [hzy]
          exact ⟨hy, y.2⟩
        have hm := (continuousOn_carrierPolygon i z hz).preimage_mem_nhdsWithin
          ((hV.inter hMo).mem_nhds hzV)
        rw [mem_nhdsWithin] at hm
        obtain ⟨O, hO, hzO, hOV⟩ := hm
        obtain ⟨u, huO, hu⟩ := mem_closure_iff.1
          (show z ∈ closure (ball (0 : ℂ) 1) by rwa [closure_ball _ one_ne_zero]) O hO hzO
        obtain ⟨huV, huM⟩ := hOV ⟨huO, ball_subset_closedBall hu⟩
        exact ⟨⟨_, huM⟩, huV, mem_iUnion.2
          ⟨i, (het i _).2 (by
            change carrierPolygon P κ i u ∈ (d i).target
            rw [← hdz i u hu]
            exact (d i).map_source ((hds i).superset hu))⟩⟩
      cover := by
        refine ⟨Subtype.val ⁻¹' ⋃ (d : P.Side × Bool) (hd : d.1.1 ∈ κ),
          {carrierPolygon P κ ⟨d.1.1, hd⟩ (endCentre P d)},
          (finite_iUnion fun d => finite_iUnion fun _ => finite_singleton _).preimage
            Subtype.val_injective.injOn, fun y hy => ?_⟩
        rcases carrierPolygon_cases (y : carrier P κ) with
          ⟨i, z, hz, h⟩ | ⟨s, hs, t, ht, h⟩ | ⟨v, hv, h⟩
        · exact Or.inl ⟨i, (het i y).2 (by
            rw [← h, ← hdz i z hz]
            exact (d i).map_source ((hds i).superset hz))⟩
        · by_cases hp : (P.partner s).1 ∈ κ
          · have hts : (t : ℂ) ∈ strip := ht
            refine Or.inr ⟨s, hs, hp, (hft s hs hp y).2 ?_⟩
            rw [← h, ← sideExp_ofReal, ← hcu s hs hp _ hts (by simp)]
            exact (c s hs hp).map_source ((hcs s hs hp).superset hts)
          · exact absurd (h ▸ point_mem_boundary_of_free s hs hp ht) y.2
        · exact absurd (mem_iUnion₂.2 ⟨v, hv, h.symm⟩) hy }
  have hcrit := exists_isLocallyConsistent_iff_signs hY hA
  constructor
  · rintro ⟨o⟩
    obtain ⟨ε, hε⟩ := hcrit.1 ⟨fun y => (o.toFun y).val, fun y => (o.toFun y).span_eq_top,
      fun y => by
        obtain ⟨Φ, hy, ht, r, hr, μB, -, hμB⟩ := o.locally_consistent y
        exact ⟨Φ.symm '' ball (Φ y) r,
          Φ.isOpen_image_symm_of_subset_target isOpen_ball (ht ▸ subset_univ _),
          ⟨Φ y, mem_ball_self hr, Φ.left_inv hy⟩, μB, hμB⟩⟩
    refine ⟨fun i => if h : i ∈ κ then ε ⟨i, h⟩ else false, fun s hs hp => ?_⟩
    simp only [dif_pos hs, dif_pos hp]
    exact hε s hs hp
  · rintro ⟨ε, hε⟩
    obtain ⟨μ, hgen, hμ⟩ := hcrit.2 ⟨fun i => ε i.1, fun s hs hp => hε s hs hp⟩
    refine ⟨⟨fun y => ⟨μ y, hgen y⟩, fun y => ?_⟩⟩
    obtain ⟨Φ₀, hΦ₀⟩ := exists_euclideanChart hY y
    obtain ⟨Φ, hy, ht⟩ := exists_chart_target_eq_univ Φ₀ hΦ₀
    obtain ⟨r, hr, μB, hB, hμB⟩ :=
      homologyAlong.exists_ball_of_isLocallyConsistent ℤ hμ hgen Φ hy
    exact ⟨Φ, hy, ht, r, hr, μB, hB, hμB⟩

end NormalSurfaces
