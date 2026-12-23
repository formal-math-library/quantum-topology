import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeStar
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Coverings of a triangulated surface given by crossings of edges

A permutation of a set for each side of each face defines a covering of the surface less the
marked points, trivial over every open face: a point of the fibre over a face passes through a side
into the star of the edge by the permutation of that side. So crossing an edge from one side to
the other acts by the inverse of the permutation of the second side after that of the first.
-/

noncomputable section

open scoped Topology
open Set Bundle

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S) {A : Type*}
  (w : Fin T.numFaces → Fin 3 → Equiv.Perm A)

/-- The open faces and the stars of the edges, in the surface less the marked points. -/
def chartSet : Fin T.numFaces ⊕ Fin T.numEdges → Set S.punctured
  | .inl f => Subtype.val ⁻¹' T.openFace f
  | .inr i => Subtype.val ⁻¹' T.edgeStar i

/-- A chart set is open. -/
lemma isOpen_chartSet (c : Fin T.numFaces ⊕ Fin T.numEdges) : IsOpen (T.chartSet c) := by
  cases c with
  | inl f => exact (T.isOpen_openFace f).preimage continuous_subtype_val
  | inr i => exact (T.isOpen_edgeStar i).preimage continuous_subtype_val

/-- The chart sets cover. -/
lemma exists_mem_chartSet (x : S.punctured) : ∃ c, x ∈ T.chartSet c := by
  rcases T.exists_mem_openFace_or_edgeStar x.2 with ⟨f, h⟩ | ⟨i, h⟩
  exacts [⟨.inl f, h⟩, ⟨.inr i, h⟩]

open Classical in
/-- The passage from the coordinate of a face to that of a chart: the identity for a face, and in
a sector of a star the permutation of the side. -/
def crossingCoord : Fin T.numFaces ⊕ Fin T.numEdges → S.carrier → Equiv.Perm A
  | .inl _, _ => 1
  | .inr i, x =>
    if h : ∃ p : Fin T.numFaces × Fin 3,
        T.side p.1 p.2 = i ∧ x ∈ T.face p.1 '' stdTriangleSector p.2 then
      w h.choose.1 h.choose.2
    else 1

/-- In a face the passage is the identity. -/
lemma crossingCoord_inl (f : Fin T.numFaces) (x : S.carrier) :
    T.crossingCoord w (.inl f) x = 1 := rfl

/-- In the sector along a side the passage is by the permutation of this side. -/
lemma crossingCoord_of_mem_sector {f : Fin T.numFaces} {k : Fin 3} {x : S.carrier}
    (hx : x ∈ T.face f '' stdTriangleSector k) :
    T.crossingCoord w (.inr (T.side f k)) x = w f k := by
  have h : ∃ p : Fin T.numFaces × Fin 3,
      T.side p.1 p.2 = T.side f k ∧ x ∈ T.face p.1 '' stdTriangleSector p.2 := ⟨(f, k), rfl, hx⟩
  rw [crossingCoord, dif_pos h]
  obtain ⟨-, z, hz, ez⟩ := h.choose_spec
  obtain ⟨v, hv, ev⟩ := hx
  obtain ⟨e₁, rfl⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hz.1) hv.1
    (ez.trans ev.symm)
  rw [e₁, stdTriangleSector_inj hz (stdTriangleSector_subset_closedSector k hv)]

/-- The passage between two charts is locally constant where both are defined. -/
lemma eventually_crossingCoord_eq {c d : Fin T.numFaces ⊕ Fin T.numEdges} {x : S.punctured}
    (hc : x ∈ T.chartSet c) (hd : x ∈ T.chartSet d) :
    ∀ᶠ y : S.punctured in 𝓝 x, T.crossingCoord w d y.1 * (T.crossingCoord w c y.1)⁻¹ =
      T.crossingCoord w d x.1 * (T.crossingCoord w c x.1)⁻¹ := by
  have sector : ∀ f i, x.1 ∈ T.openFace f → x.1 ∈ T.edgeStar i →
      ∀ᶠ y in 𝓝 x, T.crossingCoord w (.inr i) y.1 = T.crossingCoord w (.inr i) x.1 := by
    intro f i hf hi
    obtain ⟨k, hk, hx⟩ := T.exists_sector_of_mem_edgeStar hi hf
    filter_upwards [((T.isOpen_face_image_sector f k).preimage continuous_subtype_val).mem_nhds hx]
      with y hy
    subst hk
    rw [T.crossingCoord_of_mem_sector w hy, T.crossingCoord_of_mem_sector w hx]
  rcases c with f | i <;> rcases d with g | j
  · exact Filter.Eventually.of_forall fun y => rfl
  · filter_upwards [sector f j hc hd] with y hy
    rw [crossingCoord_inl, crossingCoord_inl, hy]
  · filter_upwards [sector g i hd hc] with y hy
    rw [crossingCoord_inl, crossingCoord_inl, hy]
  · obtain rfl : i = j := by_contra fun h => disjoint_left.1 (T.edgeStar_disjoint h) hc hd
    exact Filter.Eventually.of_forall fun y => by simp

variable [TopologicalSpace A] [DiscreteTopology A]


/-- The covering of the surface less the marked points defined by the permutations of the sides. -/
def crossingCore : FiberBundleCore (Fin T.numFaces ⊕ Fin T.numEdges) S.punctured A where
  baseSet := T.chartSet
  isOpen_baseSet := T.isOpen_chartSet
  indexAt x := (T.exists_mem_chartSet x).choose
  mem_baseSet_at x := (T.exists_mem_chartSet x).choose_spec
  coordChange c d x a := (T.crossingCoord w d x * (T.crossingCoord w c x)⁻¹) a
  coordChange_self c x _ a := by simp
  continuousOn_coordChange c d := by
    rintro ⟨x, a⟩ ⟨⟨hc, hd⟩, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const
      (y := (T.crossingCoord w d x * (T.crossingCoord w c x)⁻¹) a)).congr ?_
    rw [nhds_prod_eq, nhds_discrete A]
    filter_upwards [(T.eventually_crossingCoord_eq w hc hd).prod_mk
      (show ∀ᶠ b in pure a, b = a from rfl)] with p hp
    rw [hp.1, hp.2]
  coordChange_comp c d e x _ a := by simp [Equiv.Perm.mul_apply]

/-- The total space of the covering defined by the permutations of the sides. -/
abbrev CrossingSpace : Type _ := (T.crossingCore w).TotalSpace

/-- The projection of the crossing covering. -/
def crossingProj : T.CrossingSpace w → S.punctured := (T.crossingCore w).proj

/-- The crossing covering is a covering map. -/
lemma isCoveringMap_crossingProj : IsCoveringMap (T.crossingProj w) :=
  FiberBundle.isCoveringMap (F := A) (E := (T.crossingCore w).Fiber)

/-- The coordinate of a point of the covering in a chart. -/
def sheet (c : Fin T.numFaces ⊕ Fin T.numEdges) (e : T.CrossingSpace w) : A :=
  ((T.crossingCore w).localTriv c e).2

/-- The point of the covering with a given coordinate in a chart. -/
def sheetPoint (c : Fin T.numFaces ⊕ Fin T.numEdges) (x : S.punctured) (a : A) :
    T.CrossingSpace w :=
  ((T.crossingCore w).localTriv c).toOpenPartialHomeomorph.symm (x, a)

/-- A point with a given coordinate in a chart lies over its point. -/
lemma crossingProj_sheetPoint {c : Fin T.numFaces ⊕ Fin T.numEdges} {x : S.punctured}
    (hx : x ∈ T.chartSet c) (a : A) : T.crossingProj w (T.sheetPoint w c x a) = x :=
  ((T.crossingCore w).localTriv c).proj_symm_apply' hx

/-- A point is given back its coordinate. -/
lemma sheet_sheetPoint {c : Fin T.numFaces ⊕ Fin T.numEdges} {x : S.punctured}
    (hx : x ∈ T.chartSet c) (a : A) : T.sheet w c (T.sheetPoint w c x a) = a :=
  congrArg Prod.snd (((T.crossingCore w).localTriv c).apply_symm_apply' hx)

/-- A point over a chart set is determined by its projection and its coordinate there. -/
lemma sheetPoint_sheet {c : Fin T.numFaces ⊕ Fin T.numEdges} {e : T.CrossingSpace w}
    (he : T.crossingProj w e ∈ T.chartSet c) :
    T.sheetPoint w c (T.crossingProj w e) (T.sheet w c e) = e :=
  ((T.crossingCore w).localTriv c).symm_apply_mk_proj
    (((T.crossingCore w).localTriv c).mem_source.2 he)

/-- Over a sector the coordinate in the star is the permutation of the side applied to the
coordinate in the face. -/
lemma sheet_edgeStar {f : Fin T.numFaces} {k : Fin 3} {e : T.CrossingSpace w}
    (he : (T.crossingProj w e).1 ∈ T.face f '' stdTriangleSector k) :
    T.sheet w (.inr (T.side f k)) e = w f k (T.sheet w (.inl f) e) := by
  set x := (T.crossingProj w e).1
  change (T.crossingCoord w _ x * (T.crossingCoord w _ x)⁻¹) e.2 =
    w f k ((T.crossingCoord w (.inl f) x * (T.crossingCoord w _ x)⁻¹) e.2)
  simp [crossingCoord_inl, T.crossingCoord_of_mem_sector w he, x]
  rfl

/-- The coordinate in a chart is locally constant over its chart set. -/
lemma eventually_sheet_eq {c : Fin T.numFaces ⊕ Fin T.numEdges} {e : T.CrossingSpace w}
    (he : T.crossingProj w e ∈ T.chartSet c) :
    ∀ᶠ e' in 𝓝 e, T.sheet w c e' = T.sheet w c e := by
  have hcont : ContinuousAt (fun e' => ((T.crossingCore w).localTriv c e').2) e :=
    continuousAt_snd.comp (((T.crossingCore w).localTriv c).continuousAt
      (((T.crossingCore w).localTriv c).mem_source.2 he))
  rw [ContinuousAt, nhds_discrete A] at hcont
  exact (Filter.tendsto_pure.1 hcont :)

/-- Over a preconnected set inside one chart the coordinate in this chart is constant. -/
lemma sheet_eq_of_isPreconnected {c : Fin T.numFaces ⊕ Fin T.numEdges} {X : Type*}
    [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s) {g : X → T.CrossingSpace w}
    (hg : ContinuousOn g s) (hc : ∀ x ∈ s, T.crossingProj w (g x) ∈ T.chartSet c) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : T.sheet w c (g x) = T.sheet w c (g y) := by
  refine hs.constant (f := fun x => T.sheet w c (g x)) (fun z hz => ?_) hx hy
  refine (Filter.tendsto_congr' ?_).2 tendsto_const_nhds
  exact (hg z hz).eventually (T.eventually_sheet_eq w (hc z hz))

end Canon.IdealTriangulation

end
