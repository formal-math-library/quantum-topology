/-
The regions of a state drawn in the faces.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.RimArcs
import Canon.Lemmas.NormalSurfaces.Pattern.State

/-!
# The regions of a state in the faces

A region of a state in a face is drawn as the hull, in the round model, of the arcs of its points.
The regions of the state and of its other side tile each face and meet in chords, and glued faces
carry the same picture.

* `NormalSurfaces.State.faceRegion`: the region of a point.
* `NormalSurfaces.State.exists_mem_faceRegion`: the regions of both sides cover a face.
* `NormalSurfaces.State.exists_arc_faceRegion_inter`: regions of the two sides meet in arcs.
* `NormalSurfaces.State.isBallPair_faceRegion`: a region is a disc with its rim.
* `NormalSurfaces.State.image_permPoint_faceRegion`: glued faces agree.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology NormalSurface BallCut

namespace NormalSurfaces

/-- The inside of a ball is dense in it. -/
theorem subset_closure_sdiff_of_isBallPair {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A T : Set X} (h : IsBallPair E A T) :
    A ⊆ closure (A \ T) := by
  obtain ⟨a, ha⟩ := h
  intro x hx
  have h1 : ((a ⟨x, hx⟩ : closedBall (0 : E) 1) : E) ∈ closure (ball (0 : E) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact (a ⟨x, hx⟩).2
  set B : Set (closedBall (0 : E) 1) := {u | ‖(u : E)‖ < 1}
  have h2 : a ⟨x, hx⟩ ∈ closure B := by
    rw [closure_subtype]
    refine closure_mono (fun v hv => ?_) h1
    exact ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩
  have h3 : (⟨x, hx⟩ : A) ∈ closure (a ⁻¹' B) := by
    rw [← a.preimage_closure]
    exact h2
  refine closure_mono ?_ (image_closure_subset_closure_image continuous_subtype_val
    (mem_image_of_mem Subtype.val h3))
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.2, fun hT => hy.ne ((ha y).1 hT)⟩

variable {a : Fin 4}

/-- A part of the disc read back in the face is compact when it is compact. -/
theorem isCompact_faceSet_inter_preimage (a : Fin 4) {K : Set E₂} (hK : IsClosed K) :
    IsCompact (faceSet a ∩ faceCoord a ⁻¹' K) := by
  refine IsClosed.isCompact ?_
  exact (continuous_faceCoord a).preimage_isClosed_of_isClosed
    (isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const) hK

/-- A part of the disc read back in the face is the same space. -/
noncomputable def facePullback (a : Fin 4) {K : Set E₂} (hK : IsClosed K)
    (hsub : K ⊆ closedBall 0 1) : (faceSet a ∩ faceCoord a ⁻¹' K : Set _) ≃ₜ K :=
  have : CompactSpace (faceSet a ∩ faceCoord a ⁻¹' K : Set _) :=
    isCompact_iff_compactSpace.1 (isCompact_faceSet_inter_preimage a hK)
  (((continuous_faceCoord a).mono inter_subset_left).domRestrict.subtype_mk
    fun x => x.2.2).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun x : (faceSet a ∩ faceCoord a ⁻¹' K : Set _) => (⟨faceCoord a x, x.2.2⟩ : K))
      ⟨fun x y e => Subtype.ext (injOn_faceCoord a x.2.1 y.2.1 (congrArg Subtype.val e)),
        fun u => by
        obtain ⟨x, hx, e⟩ := (image_faceCoord a).superset (hsub u.2)
        exact ⟨⟨x, hx, show faceCoord a x ∈ K from e ▸ u.2⟩, Subtype.ext e⟩⟩)

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} (Q : State g N)

/-- The region of the point `p` drawn in the face `f`; it is empty when `p` is no coloured point
of the face. -/
noncomputable def faceRegion (f : τ × Fin 4) (p : Point N) : Set (stdSimplex ℝ (Fin 4)) :=
  faceHull f.2 (⋃ q ∈ {q | Q.rel f p q}, q.arc)

variable {Q} {f : τ × Fin 4} {p q r : Point N}

/-- In the round model a region is the hull of its cells. -/
theorem image_faceRegion (Q : State g N) (f : τ × Fin 4) (p : Point N) :
    faceCoord f.2 '' Q.faceRegion f p =
      convexHull ℝ (rimSet (fun t => faceCoord f.2 (faceRimPoint N f.2 t))
        (Point.key f.2 '' {q | Q.rel f p q})) := by
  rw [faceRegion, image_faceHull,
    rimSet_key (S := {q | Q.rel f p q}) fun q hq => (Q.rel_mem' hq).2.1]

/-- A region lies in its face. -/
theorem faceRegion_subset (Q : State g N) (f : τ × Fin 4) (p : Point N) :
    Q.faceRegion f p ⊆ faceSet f.2 :=
  inter_subset_left

/-- Membership of a region, read in the round model. -/
theorem mem_faceRegion_iff {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet f.2) :
    x ∈ Q.faceRegion f p ↔ faceCoord f.2 x ∈
      convexHull ℝ (rimSet (fun t => faceCoord f.2 (faceRimPoint N f.2 t))
        (Point.key f.2 '' {q | Q.rel f p q})) := by
  rw [← image_faceRegion, (injOn_faceCoord f.2).mem_image_iff (Q.faceRegion_subset f p) hx]

/-- A point with a region is a coloured point of the face. -/
theorem rel_self_of_mem_faceRegion {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ Q.faceRegion f p) :
    Q.rel f p p := by
  by_contra hne
  have : {q | Q.rel f p q} = ∅ := eq_empty_iff_forall_notMem.2 fun q hq =>
    hne (Q.rel_trans f p q p hq (Q.rel_symm f p q hq))
  have h := (mem_faceRegion_iff (Q.faceRegion_subset f p hx)).1 hx
  simp [this, rimSet] at h

/-- Points of one region have one region. -/
theorem faceRegion_congr (h : Q.rel f p q) : Q.faceRegion f p = Q.faceRegion f q := by
  rw [faceRegion, faceRegion, show {r | Q.rel f p r} = {r | Q.rel f q r} from Set.ext fun r =>
    ⟨fun hr => Q.rel_trans f q p r (Q.rel_symm f p q h) hr, fun hr => Q.rel_trans f p q r h hr⟩]

/-- A larger state has larger regions. -/
theorem faceRegion_mono {Q' : State g N} (h : Q ≤ Q') (f : τ × Fin 4) (p : Point N) :
    Q.faceRegion f p ⊆ Q'.faceRegion f p :=
  inter_subset_inter_right _ <| preimage_mono <| convexHull_mono <| image_mono <|
    inter_subset_inter_right _ <| biUnion_subset_biUnion_left fun q hq => h.2 f p q hq

/-- The numbers of a region form its class in the chord system. -/
theorem key_image_rel (Q : State g N) (f : τ × Fin 4) (p : Point N) (hp : p.OnFace f.2) :
    Point.key f.2 '' {q | Q.rel f p q} =
      {k | ∃ x y : Point N, Q.rel f x y ∧ x.key f.2 = p.key f.2 ∧ y.key f.2 = k} := by
  ext k
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨p, q, hq, rfl, rfl⟩
  · rintro ⟨x, y, h, hx, rfl⟩
    obtain rfl := Point.key_injective (Q.rel_mem' h).1 hp hx
    exact mem_image_of_mem _ h

/-- The numbers of a region of the other side are those that no chord separates from its point. -/
theorem key_image_dualRel (Q : State g N) (f : τ × Fin 4) (hr : r.OnFace f.2)
    (hrX : r ∉ Q.pts f.1) :
    Point.key f.2 '' {s | Q.dual.rel f r s} =
      {i | i < 3 * (N + 1) ∧ ¬ (∃ s : Point N, s.OnFace f.2 ∧ s.key f.2 = i ∧ s ∈ Q.pts f.1) ∧
        Unseparated (fun k l => ∃ x y : Point N, Q.rel f x y ∧ x.key f.2 = k ∧ y.key f.2 = l)
          (r.key f.2) i} := by
  ext k
  constructor
  · rintro ⟨s, ⟨-, hs, -, hsX, h⟩, rfl⟩
    refine ⟨Point.key_lt hs, fun ⟨s', hs', e, hY⟩ => hsX (Point.key_injective hs' hs e ▸ hY), ?_⟩
    rintro _ _ ⟨x, y, hxy, rfl, rfl⟩
    exact h x y hxy
  · rintro ⟨hk, hX, hu⟩
    obtain ⟨s, hs, rfl⟩ := Point.exists_key_eq f.2 hk
    exact ⟨s, ⟨hr, hs, hrX, fun e => hX ⟨s, hs, rfl, e⟩,
      fun x y hxy => hu _ _ ⟨x, y, hxy, rfl, rfl⟩⟩, rfl⟩

/-- A region is closed. -/
theorem isClosed_faceRegion (Q : State g N) (f : τ × Fin 4) (p : Point N) :
    _root_.IsClosed (Q.faceRegion f p) := by
  have h : Q.faceRegion f p = faceSet f.2 ∩ faceCoord f.2 ⁻¹'
      convexHull ℝ (rimSet (fun t => faceCoord f.2 (faceRimPoint N f.2 t))
        (Point.key f.2 '' {q | Q.rel f p q})) :=
    Set.ext fun x => ⟨fun hx => ⟨Q.faceRegion_subset f p hx,
      (mem_faceRegion_iff (Q.faceRegion_subset f p hx)).1 hx⟩,
      fun hx => (mem_faceRegion_iff hx.1).2 hx.2⟩
  rw [h]
  refine (isCompact_faceSet_inter_preimage f.2 ?_).isClosed
  exact (ChordHull.isCompact_convexHull ((isRimLoop_faceCoord N f.2).isCompact_rimSet
    ((toFinite {q | Q.rel f p q}).image _))).isClosed

/-- Different regions are disjoint. -/
theorem disjoint_faceRegion (h : ¬ Q.rel f p q) :
    Disjoint (Q.faceRegion f p) (Q.faceRegion f q) := by
  rw [disjoint_left]
  intro x hxp hxq
  have hx := Q.faceRegion_subset f p hxp
  have hp := rel_self_of_mem_faceRegion hxp
  have hq := rel_self_of_mem_faceRegion hxq
  have h1 := (mem_faceRegion_iff hx).1 hxp
  have h2 := (mem_faceRegion_iff hx).1 hxq
  rw [key_image_rel Q f p (Q.rel_mem' hp).1] at h1
  rw [key_image_rel Q f q (Q.rel_mem' hq).1] at h2
  refine disjoint_left.1 ((isRimLoop_faceCoord N f.2).disjoint_hulls (Q.isChordSystem f)
    ⟨p, p, hp, rfl, rfl⟩ ⟨q, q, hq, rfl, rfl⟩ ?_) h1 h2
  rintro ⟨p', q', h', ep, eq⟩
  rw [Point.key_injective (Q.rel_mem' h').1 (Q.rel_mem' hp).1 ep,
    Point.key_injective (Q.rel_mem' h').2.1 (Q.rel_mem' hq).1 eq] at h'
  exact h h'

/-- A region meets the sides of its face in the arcs of its points. -/
theorem faceRegion_inter_faceBoundary (Q : State g N) (f : τ × Fin 4) (p : Point N) :
    Q.faceRegion f p ∩ faceBoundary f.2 = faceSet f.2 ∩ ⋃ q ∈ {q | Q.rel f p q}, q.arc := by
  have hS : ∀ q ∈ {q | Q.rel f p q}, q.OnFace f.2 := fun q hq => (Q.rel_mem' hq).2.1
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    have h := (isRimLoop_faceCoord N f.2).hull_inter_sphere (Point.key f.2 '' {q | Q.rel f p q})
    have hm := h.subset ⟨(mem_faceRegion_iff hb.1).1 hx,
      mem_sphere_zero_iff_norm.2 ((norm_faceCoord_eq_one_iff hb.1).2 hb)⟩
    rwa [rimSet_key hS, (injOn_faceCoord f.2).mem_image_iff inter_subset_left hb.1] at hm
  · rintro ⟨hx, hm⟩
    refine ⟨(mem_faceRegion_iff hx).2 (subset_convexHull ℝ _ ?_), ?_⟩
    · rw [rimSet_key hS]
      exact mem_image_of_mem _ ⟨hx, hm⟩
    · obtain ⟨q, -, hq⟩ := mem_iUnion₂.1 hm
      exact q.faceSet_inter_arc_subset ⟨hx, hq⟩

/-- The arc of a point in a face lies in the region of the point. -/
theorem faceSet_inter_arc_subset_faceRegion (hp : p.OnFace f.2) (hY : p ∈ Q.pts f.1) :
    faceSet f.2 ∩ p.arc ⊆ Q.faceRegion f p := fun _ hx =>
  ((Q.faceRegion_inter_faceBoundary f p).superset
    ⟨hx.1, mem_biUnion (show p ∈ {q | Q.rel f p q} from Q.rel_refl f p hp hY) hx.2⟩).1

/-- A region is connected. -/
theorem isPreconnected_faceRegion (Q : State g N) (f : τ × Fin 4) (p : Point N) :
    IsPreconnected (Q.faceRegion f p) := by
  set K := convexHull ℝ (rimSet (fun t => faceCoord f.2 (faceRimPoint N f.2 t))
    (Point.key f.2 '' {q | Q.rel f p q}))
  have hK : _root_.IsClosed K := (ChordHull.isCompact_convexHull
    ((isRimLoop_faceCoord N f.2).isCompact_rimSet ((toFinite _).image _))).isClosed
  have hsub : K ⊆ closedBall 0 1 := convexHull_min
    (((isRimLoop_faceCoord N f.2).rimSet_subset _).trans sphere_subset_closedBall)
    (convex_closedBall _ _)
  rw [show Q.faceRegion f p = faceSet f.2 ∩ faceCoord f.2 ⁻¹' K from
    Set.ext fun x => ⟨fun hx => ⟨Q.faceRegion_subset f p hx,
      (mem_faceRegion_iff (Q.faceRegion_subset f p hx)).1 hx⟩,
      fun hx => (mem_faceRegion_iff hx.1).2 hx.2⟩, isPreconnected_iff_preconnectedSpace]
  have : PreconnectedSpace K :=
    isPreconnected_iff_preconnectedSpace.1 (convex_convexHull ℝ _).isPreconnected
  exact (facePullback f.2 hK hsub).symm.surjective.denseRange.preconnectedSpace
    (facePullback f.2 hK hsub).symm.continuous

/-- The regions of both sides cover the face. -/
theorem exists_mem_faceRegion (Q : State g N) (f : τ × Fin 4) {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ faceSet f.2) :
    (∃ p, x ∈ Q.faceRegion f p) ∨ ∃ r, x ∈ Q.dual.faceRegion f r := by
  by_contra hne
  push Not at hne
  obtain ⟨j, hj, hjY, hmem⟩ := (isRimLoop_faceCoord N f.2).exists_hull_of_mem (Q.isChordSystem f)
    (by omega) (z := faceCoord f.2 x)
    (mem_closedBall_zero_iff.1 ((image_faceCoord f.2).subset (mem_image_of_mem _ hx))) (by
      rintro k ⟨p, p', h, rfl, -⟩ hm
      rw [← key_image_rel Q f p (Q.rel_mem' h).1] at hm
      exact hne.1 p ((mem_faceRegion_iff hx).2 hm))
  obtain ⟨r, hr, rfl⟩ := Point.exists_key_eq f.2 hj
  have hrX : r ∉ Q.pts f.1 := fun e => hjY ⟨r, hr, rfl, e⟩
  rw [← key_image_dualRel Q f hr hrX] at hmem
  exact hne.2 r ((mem_faceRegion_iff hx).2 hmem)

/-- Glued faces carry the same picture. -/
theorem image_permPoint_faceRegion (Q : State g N) (f : τ × Fin 4) (p : Point N) :
    permPoint (g.vertexMap f) '' Q.faceRegion f p =
      Q.faceRegion (g.partner f) (p.map (g.vertexMap f)) := by
  rw [faceRegion, faceRegion, image_permPoint_faceHull, g.vertexMap_self f]
  congr 1
  simp only [image_iUnion₂, Point.image_permPoint_arc]
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨q, hq, hx⟩
    exact ⟨_, Q.rel_map f p q hq, hx⟩
  · rintro ⟨q, hq, hx⟩
    have h := Q.rel_map (g.partner f) _ q hq
    rw [g.partner_partner, g.vertexMap_partner, Point.map_inv_map] at h
    refine ⟨_, h, ?_⟩
    rwa [← Point.map_mul, mul_inv_cancel, Point.map_one]

/-- **Regions of the two sides meet in arcs that end on the sides of the face.** -/
theorem exists_arc_faceRegion_inter (hne : (Q.faceRegion f p ∩ Q.dual.faceRegion f r).Nonempty) :
    ∃ e : unitInterval → stdSimplex ℝ (Fin 4), Continuous e ∧ Function.Injective e ∧
      range e = Q.faceRegion f p ∩ Q.dual.faceRegion f r ∧
      ∀ s, e s ∈ faceBoundary f.2 ↔ s = 0 ∨ s = 1 := by
  obtain ⟨x, hxp, hxr⟩ := hne
  have hp := rel_self_of_mem_faceRegion hxp
  obtain ⟨hr, -, hrX, -, -⟩ := rel_self_of_mem_faceRegion hxr
  have hx := Q.faceRegion_subset f p hxp
  have h1 := (mem_faceRegion_iff hx).1 hxp
  have h2 := (mem_faceRegion_iff hx).1 hxr
  rw [key_image_rel Q f p (Q.rel_mem' hp).1] at h1
  rw [key_image_dualRel Q f hr hrX] at h2
  obtain ⟨a, b, hab, ha, hb, -, -, -, -, heq⟩ := (isRimLoop_faceCoord N f.2).hull_inter_dual
    (Q.isChordSystem f) (by omega) (x := p.key f.2) ⟨p, p, hp, rfl, rfl⟩ (Point.key_lt hr)
    (fun ⟨s, hs, e, hY⟩ => hrX (Point.key_injective hs hr e ▸ hY)) ⟨_, h1, h2⟩
  have ha1 := (isRimLoop_faceCoord N f.2).rimSet_subset _ ha
  have hb1 := (isRimLoop_faceCoord N f.2).rimSet_subset _ hb
  have hseg : segment ℝ a b ⊆ closedBall 0 1 := (convex_closedBall _ _).segment_subset
    (sphere_subset_closedBall ha1) (sphere_subset_closedBall hb1)
  have hI : ∀ s : unitInterval, AffineMap.lineMap a b (s : ℝ) ∈ segment ℝ a b := fun s => by
    rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ s.2
  let L : unitInterval → closedBall (0 : E₂) 1 := fun s => ⟨_, hseg (hI s)⟩
  have hL : Continuous L :=
    (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  let e : unitInterval → stdSimplex ℝ (Fin 4) := fun s => ((faceHomeomorph f.2).symm (L s)).1
  have he : ∀ s, e s ∈ faceSet f.2 ∧ faceCoord f.2 (e s) = AffineMap.lineMap a b (s : ℝ) :=
    fun s => ⟨((faceHomeomorph f.2).symm (L s)).2, by
      rw [← coe_faceHomeomorph, Homeomorph.apply_symm_apply]⟩
  refine ⟨e, continuous_subtype_val.comp ((faceHomeomorph f.2).symm.continuous.comp hL),
    fun s t hst => ?_, ?_, fun s => ?_⟩
  · have := congrArg (faceCoord f.2) hst
    rw [(he s).2, (he t).2] at this
    exact Subtype.ext ((AffineMap.lineMap_injective ℝ hab) this)
  · refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨s, rfl⟩
      have h := heq.superset ((he s).2 ▸ hI s)
      refine ⟨(mem_faceRegion_iff (he s).1).2 ?_, (mem_faceRegion_iff (he s).1).2 ?_⟩
      · rw [key_image_rel Q f p (Q.rel_mem' hp).1]; exact h.1
      · rw [key_image_dualRel Q f hr hrX]; exact h.2
    · have hy' := Q.faceRegion_subset f p hy.1
      have h1' := (mem_faceRegion_iff hy').1 hy.1
      have h2' := (mem_faceRegion_iff hy').1 hy.2
      rw [key_image_rel Q f p (Q.rel_mem' hp).1] at h1'
      rw [key_image_dualRel Q f hr hrX] at h2'
      have := heq.subset ⟨h1', h2'⟩
      rw [segment_eq_image_lineMap] at this
      obtain ⟨s, hs, es⟩ := this
      exact ⟨⟨s, hs⟩, injOn_faceCoord f.2 (he ⟨s, hs⟩).1 hy' ((he ⟨s, hs⟩).2.trans es)⟩
  · rw [← norm_faceCoord_eq_one_iff (he s).1, (he s).2]
    constructor
    · intro h
      rcases ChordHull.eq_or_eq_of_mem_segment (mem_sphere_zero_iff_norm.1 ha1)
        (mem_sphere_zero_iff_norm.1 hb1) (hI s) h with e' | e'
      · exact .inl (Subtype.ext (AffineMap.lineMap_injective ℝ hab
          (e'.trans (AffineMap.lineMap_apply_zero a b).symm)))
      · exact .inr (Subtype.ext (AffineMap.lineMap_injective ℝ hab
          (e'.trans (AffineMap.lineMap_apply_one a b).symm)))
    · rintro (rfl | rfl)
      · simpa using mem_sphere_zero_iff_norm.1 ha1
      · simpa using mem_sphere_zero_iff_norm.1 hb1

/-- **A region is a disc, bounded by its arcs and its chords.** -/
theorem isBallPair_faceRegion (hp : Q.rel f p p) :
    IsBallPair E₂ (Q.faceRegion f p)
      ((Q.faceRegion f p ∩ faceBoundary f.2) ∪ ⋃ r, Q.faceRegion f p ∩ Q.dual.faceRegion f r) := by
  set γ := fun t => faceCoord f.2 (faceRimPoint N f.2 t)
  have hγ := isRimLoop_faceCoord N f.2
  set S := {k | ∃ x y : Point N, Q.rel f x y ∧ x.key f.2 = p.key f.2 ∧ y.key f.2 = k}
  have hSfin : S.Finite := (finite_Iio (3 * (N + 1))).subset fun k ⟨x, y, h, _, hk⟩ =>
    hk ▸ Point.key_lt (Q.rel_mem' h).2.1
  set K := convexHull ℝ (rimSet γ S)
  obtain ⟨a, ha⟩ : IsBallPair E₂ K _ :=
    hγ.isBallPair_hull (by omega) hSfin ⟨p.key f.2, p, p, hp, rfl, rfl⟩
  have hK : _root_.IsClosed K :=
    (ChordHull.isCompact_convexHull (hγ.isCompact_rimSet hSfin)).isClosed
  have hsub : K ⊆ closedBall 0 1 := convexHull_min
    ((hγ.rimSet_subset _).trans sphere_subset_closedBall) (convex_closedBall _ _)
  have hR : Q.faceRegion f p = faceSet f.2 ∩ faceCoord f.2 ⁻¹' K := Set.ext fun x => by
    constructor
    · intro hx
      refine ⟨Q.faceRegion_subset f p hx, ?_⟩
      have := (mem_faceRegion_iff (Q.faceRegion_subset f p hx)).1 hx
      rwa [key_image_rel Q f p (Q.rel_mem' hp).1] at this
    · intro hx
      rw [mem_faceRegion_iff hx.1, key_image_rel Q f p (Q.rel_mem' hp).1]
      exact hx.2
  refine ⟨((Homeomorph.setCongr hR).trans (facePullback f.2 hK hsub)).trans a, fun x => ?_⟩
  have hx := Q.faceRegion_subset f p x.2
  have hxK : faceCoord f.2 x ∈ K := (hR.subset x.2).2
  refine Iff.trans ?_ (ha ⟨faceCoord f.2 x, hxK⟩)
  rw [mem_union, mem_union]
  constructor
  · rintro (⟨-, hb⟩ | hch)
    · left
      have := (hγ.hull_inter_sphere S).subset ⟨hxK,
        mem_sphere_zero_iff_norm.2 ((norm_faceCoord_eq_one_iff hx).2 hb)⟩
      exact this
    · obtain ⟨r, -, hxr⟩ := mem_iUnion.1 hch
      obtain ⟨hr, -, hrX, -, -⟩ := rel_self_of_mem_faceRegion hxr
      have h2 := (mem_faceRegion_iff hx).1 hxr
      rw [key_image_dualRel Q f hr hrX] at h2
      obtain ⟨u, v, huv, hu, hv, -, -, hpos, -, heq⟩ := hγ.hull_inter_dual
        (Q.isChordSystem f) (by omega) (x := p.key f.2) ⟨p, p, hp, rfl, rfl⟩ (Point.key_lt hr)
        (fun ⟨s, hs, e, hY⟩ => hrX (Point.key_injective hs hr e ▸ hY)) ⟨_, hxK, h2⟩
      right
      exact mem_biUnion hu (mem_biUnion hv (mem_iUnion.2 ⟨⟨huv, hpos⟩, heq.subset ⟨hxK, h2⟩⟩))
  · rintro (hb | hch)
    · exact .inl ⟨x.2, (norm_faceCoord_eq_one_iff hx).1
        (mem_sphere_zero_iff_norm.1 (hγ.rimSet_subset S hb))⟩
    · simp only [mem_iUnion] at hch
      obtain ⟨u, hu, v, hv, ⟨huv, hpos⟩, hxuv⟩ := hch
      obtain ⟨i, hi, hiY, -, hui, i', hi', hi'Y, hvi', huns⟩ := hγ.exists_gap_class
        (Q.isChordSystem f) (by omega) (x := p.key f.2) ⟨p, p, hp, rfl, rfl⟩ hu hv huv hpos
      obtain ⟨r, hr, rfl⟩ := Point.exists_key_eq f.2 hi
      have hrX : r ∉ Q.pts f.1 := fun e => hiY ⟨r, hr, rfl, e⟩
      refine .inr (mem_iUnion.2 ⟨r, x.2, (mem_faceRegion_iff hx).2 ?_⟩)
      rw [key_image_dualRel Q f hr hrX]
      refine segment_subset_convexHull ?_ ?_ hxuv
      · exact mem_biUnion (show r.key f.2 ∈ _ from ⟨hi, hiY, fun _ _ _ => SameSide.refl _ _ _⟩) hui
      · exact mem_biUnion (show i' ∈ _ from ⟨hi', hi'Y, huns⟩) hvi'

end State

end NormalSurfaces
