/-
The cells over a finite complex in a covering of its space.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold3.EquivariantSphere.CellHomeo
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Lifting a finite complex to a covering

Let `p : X → M` be a covering and `e` a homeomorphism from the space of a finite complex `K` onto
`M`.  The lifts of the vertices are the vertices of the lifted complex and the lifts of the
tetrahedra its cells; a lift of a simplex is unique when one value is given.  If every simplex is
in a tetrahedron, the lifted tetrahedra give a homeomorphism of their polyhedron onto `X`.

## Main definitions

* `EquivariantSphere.LiftVertex`: the points over the vertices.
* `EquivariantSphere.IsCellLift`, `EquivariantSphere.liftCells`: the lifted tetrahedra.
* `EquivariantSphere.coverMap`: the map of their polyhedron into the covering.

## Main results

* `EquivariantSphere.finite_star_liftCells`: the lifted complex is locally finite.
* `EquivariantSphere.exists_coverHomeomorph`: the map is a homeomorphism.
-/

open Set Filter Topology
open Geometry (SimplicialComplex)

noncomputable section

namespace EquivariantSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M X : Type*} [TopologicalSpace M]
  [TopologicalSpace X] {K : SimplicialComplex ℝ E}

/-- The point of the complex under a point of the covering. -/
def below (e : K.space ≃ₜ M) (p : X → M) (x : X) : E :=
  (e.symm (p x) : E)

/-- The points of the covering over the vertices. -/
abbrev LiftVertex (e : K.space ≃ₜ M) (p : X → M) : Type _ :=
  {x : X // ({below e p x} : Finset E) ∈ K.faces}

/-- A map which lifts a closed simplex to the covering. -/
def IsLiftOn (e : K.space ≃ₜ M) (p : X → M) (s : Finset E) (L : E → X) : Prop :=
  ContinuousOn L (convexHull ℝ (s : Set E)) ∧
    ∀ y : K.space, (y : E) ∈ convexHull ℝ (s : Set E) → p (L y) = e y

variable {e : K.space ≃ₜ M} {p : X → M} {s s' : Finset E} {L L' : E → X}

/-- The vertices `t` are those of the lift `L` of the tetrahedron `s`. -/
structure IsCellLift (e : K.space ≃ₜ M) (p : X → M) (t : Finset (LiftVertex e p)) (s : Finset E)
    (L : E → X) : Prop where
  mem_faces : s ∈ K.faces
  card_eq : s.card = 4
  isLiftOn : IsLiftOn e p s L
  bijOn : BijOn (fun v : LiftVertex e p => below e p v.1) t s
  apply_vertex : ∀ v ∈ t, L (below e p v.1) = v.1

/-- The lifted tetrahedra. -/
def liftCells (e : K.space ≃ₜ M) (p : X → M) : Set (Finset (LiftVertex e p)) :=
  {t | ∃ s L, IsCellLift e p t s L}

/-- The point with the weights `w` on the images of the vertices of `t`. -/
def vertexPoint {e : K.space ≃ₜ M} {p : X → M} (t : Finset (LiftVertex e p))
    (w : LiftVertex e p → ℝ) : E :=
  ∑ v ∈ t, w v • below e p v.1

variable {t t' : Finset (LiftVertex e p)} {w w' : LiftVertex e p → ℝ}

/-- The point of the complex under a point depends continuously on it. -/
theorem continuous_below (hp : IsCoveringMap p) : Continuous (below e p) :=
  continuous_subtype_val.comp (e.symm.continuous.comp hp.continuous)

/-- The point under a lift of a point is the point. -/
theorem IsLiftOn.below_apply (hL : IsLiftOn e p s L) (hs : s ∈ K.faces) {z : E}
    (hz : z ∈ convexHull ℝ (s : Set E)) : below e p (L z) = z := by
  have h := hL.2 ⟨z, K.convexHull_subset_space hs hz⟩ hz
  simp only [below]
  rw [show p (L z) = e ⟨z, K.convexHull_subset_space hs hz⟩ from h, e.symm_apply_apply]

/-- Two lifts with one value in common agree on the common simplex. -/
theorem IsLiftOn.eqOn (hp : IsCoveringMap p) (hs : s ∈ K.faces) (hL : IsLiftOn e p s L)
    (hL' : IsLiftOn e p s' L') {z : E} (hz : z ∈ convexHull ℝ (s : Set E))
    (hz' : z ∈ convexHull ℝ (s' : Set E)) (h : L z = L' z) :
    EqOn L L' (convexHull ℝ (s : Set E) ∩ convexHull ℝ (s' : Set E)) := by
  refine hp.eqOn_of_comp_eqOn
    ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)).isPreconnected
    (hL.1.mono inter_subset_left) (hL'.1.mono inter_subset_right) (fun y hy => ?_) ⟨hz, hz'⟩ h
  exact (hL.2 ⟨y, K.convexHull_subset_space hs hy.1⟩ hy.1).trans
    (hL'.2 ⟨y, K.convexHull_subset_space hs hy.1⟩ hy.2).symm

/-- A simplex lifts through every point over one of its points. -/
theorem exists_isLiftOn (hp : IsCoveringMap p) (hs : s ∈ K.faces) {x : X}
    (hx : below e p x ∈ convexHull ℝ (s : Set E)) :
    ∃ L, IsLiftOn e p s L ∧ L (below e p x) = x := by
  classical
  set C := convexHull ℝ (s : Set E)
  have : ContractibleSpace C := (convex_convexHull ℝ _).contractibleSpace ⟨_, hx⟩
  have : LocallyPathConnectedSpace C := (convex_convexHull ℝ _).locallyPathConnectedSpace
  let f : C(C, M) :=
    ⟨fun z => e ⟨z.1, K.convexHull_subset_space hs z.2⟩,
      e.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts f ⟨_, hx⟩ x
    (show p x = e ⟨below e p x, _⟩ from (e.apply_symm_apply (p x)).symm)
  refine ⟨fun z => if hz : z ∈ C then F ⟨z, hz⟩ else x, ⟨?_, fun y hy => ?_⟩, ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact F.continuous.congr fun z => by simp [Set.domRestrict, z.2]
  · dsimp only
    rw [dif_pos hy]
    exact congrFun hF ⟨y, hy⟩
  · dsimp only
    rw [dif_pos hx, hF0]

/-- Every lift of a tetrahedron is the lift of a cell. -/
theorem exists_isCellLift (hs : s ∈ K.faces) (hc : s.card = 4) (hL : IsLiftOn e p s L) :
    ∃ t : Finset (LiftVertex e p), IsCellLift e p t s L := by
  have hb : ∀ v ∈ s, below e p (L v) = v := fun v hv =>
    hL.below_apply hs (subset_convexHull ℝ _ hv)
  let f : s ↪ LiftVertex e p :=
    ⟨fun v => ⟨L v.1, by
      rw [hb v.1 v.2]
      exact K.down_closed hs (Finset.singleton_subset_iff.2 v.2) (Finset.singleton_nonempty _)⟩,
    fun v v' h => Subtype.ext (by
      have := congrArg (fun u : LiftVertex e p => below e p u.1) h
      simpa [hb v.1 v.2, hb v'.1 v'.2] using this)⟩
  have hmem : ∀ u, u ∈ s.attach.map f ↔ ∃ v : s, f v = u := by simp
  refine ⟨s.attach.map f, hs, hc, hL, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro u hu
    obtain ⟨v, rfl⟩ := (hmem u).1 (Finset.mem_coe.1 hu)
    show below e p (L v.1) ∈ (s : Set E)
    rw [hb v.1 v.2]
    exact v.2
  · rintro u hu u' hu' h
    obtain ⟨v, rfl⟩ := (hmem u).1 (Finset.mem_coe.1 hu)
    obtain ⟨v', rfl⟩ := (hmem u').1 (Finset.mem_coe.1 hu')
    exact congrArg f (Subtype.ext (((hb v.1 v.2).symm.trans h).trans (hb v'.1 v'.2)))
  · intro v hv
    exact ⟨f ⟨v, hv⟩, Finset.mem_coe.2 ((hmem _).2 ⟨_, rfl⟩), hb v hv⟩
  · intro u hu
    obtain ⟨v, rfl⟩ := (hmem u).1 hu
    exact congrArg L (hb v.1 v.2)

namespace IsCellLift

/-- The image of a cell is its tetrahedron. -/
theorem image_eq [DecidableEq E] (h : IsCellLift e p t s L) :
    t.image (fun v => below e p v.1) = s :=
  Finset.coe_injective (by rw [Finset.coe_image]; exact h.bijOn.image_eq)

/-- A cell has four vertices. -/
theorem card (h : IsCellLift e p t s L) : t.card = 4 := by
  classical
  rw [← Finset.card_image_of_injOn h.bijOn.injOn, h.image_eq, h.card_eq]

/-- The image of a point of a cell lies in its tetrahedron. -/
theorem vertexPoint_mem (h : IsCellLift e p t s L) (hw : w ∈ cell t) :
    vertexPoint t w ∈ convexHull ℝ (s : Set E) :=
  (convex_convexHull ℝ _).sum_mem (fun _ _ => hw.2.1 _) hw.2.2 fun _ hv =>
    subset_convexHull ℝ _ (h.bijOn.mapsTo hv)

/-- Only one cell over a tetrahedron passes through a point. -/
theorem eq_of_apply_eq (hp : IsCoveringMap p) (h : IsCellLift e p t s L)
    (h' : IsCellLift e p t' s L') {z : E} (hz : z ∈ convexHull ℝ (s : Set E))
    (he : L z = L' z) : t = t' := by
  have key : ∀ {t₁ t₂ : Finset (LiftVertex e p)} {L₁ L₂ : E → X}, IsCellLift e p t₁ s L₁ →
      IsCellLift e p t₂ s L₂ → EqOn L₁ L₂ (convexHull ℝ (s : Set E)) → t₁ ⊆ t₂ := by
    intro t₁ t₂ L₁ L₂ h₁ h₂ heq v hv
    obtain ⟨u, hu, huv⟩ := h₂.bijOn.surjOn (h₁.bijOn.mapsTo hv)
    have : u = v := Subtype.ext <| by
      rw [← h₂.apply_vertex u hu, show below e p u.1 = below e p v.1 from huv,
        ← heq (subset_convexHull ℝ _ (h₁.bijOn.mapsTo hv)), h₁.apply_vertex v hv]
    exact this ▸ hu
  have heq := h.isLiftOn.eqOn hp h.mem_faces h'.isLiftOn hz hz he
  rw [inter_self] at heq
  exact (key h h' heq).antisymm (key h' h heq.symm)

/-- A cell through a lifted vertex. -/
theorem eq_of_mem (hp : IsCoveringMap p) (h : IsCellLift e p t s L)
    (h' : IsCellLift e p t' s L') {v : LiftVertex e p} (hv : v ∈ t) (hv' : v ∈ t') : t = t' :=
  h.eq_of_apply_eq hp h' (subset_convexHull ℝ _ (h.bijOn.mapsTo hv))
    ((h.apply_vertex v hv).trans (h'.apply_vertex v hv').symm)

/-- The weights of a point of a cell are those of its image. -/
theorem weight_eq [DecidableEq E] (h : IsCellLift e p t s L) (hw : w ∈ cell t) {u : Finset E}
    (hu : u ⊆ s) {b : E → ℝ} (hb₁ : ∑ z ∈ u, b z = 1)
    (hb : ∑ z ∈ u, b z • z = vertexPoint t w) {v : LiftVertex e p} (hv : v ∈ t) :
    w v = if below e p v.1 ∈ u then b (below e p v.1) else 0 := by
  let g : t ↪ s := ⟨fun v => ⟨below e p v.1.1, h.bijOn.mapsTo v.2⟩, fun a c hac =>
    Subtype.ext (h.bijOn.injOn a.2 c.2 (congrArg (fun z : s => (z : E)) hac :))⟩
  have hind : AffineIndependent ℝ fun v : t => below e p v.1.1 :=
    (K.indep h.mem_faces).comp_embedding g
  set c : E → ℝ := fun z => if z ∈ u then b z else 0
  have hc₁ : ∑ v ∈ t, c (below e p v.1) = 1 := by
    rw [← Finset.sum_image h.bijOn.injOn (f := c), h.image_eq]
    simp [c, Finset.sum_ite_mem, Finset.inter_eq_right.2 hu, hb₁]
  have hc : ∑ v ∈ t, c (below e p v.1) • below e p v.1 = vertexPoint t w := by
    rw [← Finset.sum_image h.bijOn.injOn (f := fun z => c z • z), h.image_eq]
    simp [c, ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hu, hb]
  refine sub_eq_zero.1 (hind.eq_zero_of_sum_eq_zero (s := Finset.univ)
    (w := fun v : t => w v.1 - c (below e p v.1.1)) ?_ ?_ ⟨v, hv⟩ (Finset.mem_univ _))
  · rw [Finset.sum_coe_sort t fun v => w v - c (below e p v.1), Finset.sum_sub_distrib, hw.2.2,
      hc₁, sub_self]
  · rw [Finset.sum_coe_sort t fun v => (w v - c (below e p v.1)) • below e p v.1]
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [hc]
    exact sub_self _

/-- A point of two cells has one image. -/
theorem apply_vertexPoint_eq (hp : IsCoveringMap p) (h : IsCellLift e p t s L)
    (h' : IsCellLift e p t' s' L') (hw : w ∈ cell t) (hw' : w ∈ cell t') :
    vertexPoint t w = vertexPoint t' w ∧ L (vertexPoint t w) = L' (vertexPoint t' w) := by
  have hsum : ∀ r : Finset (LiftVertex e p), w ∈ cell r →
      vertexPoint r w = vertexPoint (carrier w) w := fun r hr =>
    (Finset.sum_subset (carrier_subset hr) fun v _ hv => by
      rw [eq_zero_of_notMem_carrier hr hv, zero_smul]).symm
  have hpt : vertexPoint t w = vertexPoint t' w := (hsum t hw).trans (hsum t' hw').symm
  obtain ⟨v, hv⟩ := nonempty_of_mem_cell (mem_cell_carrier hw)
  have hv₁ := carrier_subset hw hv
  have hv₂ := carrier_subset hw' hv
  refine ⟨hpt, ?_⟩
  rw [← hpt]
  exact h.isLiftOn.eqOn hp h.mem_faces h'.isLiftOn
    (subset_convexHull ℝ _ (h.bijOn.mapsTo hv₁)) (subset_convexHull ℝ _ (h'.bijOn.mapsTo hv₂))
    ((h.apply_vertex v hv₁).trans (h'.apply_vertex v hv₂).symm)
    ⟨h.vertexPoint_mem hw, hpt ▸ h'.vertexPoint_mem hw'⟩

/-- The points of two cells with one image have the same weights on the first cell. -/
theorem weight_eq_of_apply_eq (hp : IsCoveringMap p) (h : IsCellLift e p t s L)
    (h' : IsCellLift e p t' s' L') (hw : w ∈ cell t) (hw' : w' ∈ cell t')
    (he : L (vertexPoint t w) = L' (vertexPoint t' w')) : ∀ v ∈ t, w v = w' v := by
  classical
  intro v hv
  have hz := h.vertexPoint_mem hw
  have hz' := h'.vertexPoint_mem hw'
  have hpt : vertexPoint t w = vertexPoint t' w' := by
    rw [← h.isLiftOn.below_apply h.mem_faces hz, he, h'.isLiftOn.below_apply h'.mem_faces hz']
  rw [← hpt] at hz' he
  have hy := K.inter_subset_convexHull h.mem_faces h'.mem_faces ⟨hz, hz'⟩
  rw [← Finset.coe_inter] at hy
  obtain ⟨b, -, hb₁, hb⟩ := Finset.mem_convexHull'.1 hy
  rw [h.weight_eq hw Finset.inter_subset_left hb₁ hb hv]
  by_cases hvu : below e p v.1 ∈ s ∩ s'
  · obtain ⟨-, hvs'⟩ := Finset.mem_inter.1 hvu
    obtain ⟨u, hu, huv⟩ := h'.bijOn.surjOn hvs'
    have huv' : below e p u.1 = below e p v.1 := huv
    obtain rfl : u = v := Subtype.ext <| by
      rw [← h'.apply_vertex u hu, huv',
        ← h.isLiftOn.eqOn hp h.mem_faces h'.isLiftOn hz hz' he
          ⟨subset_convexHull ℝ _ (h.bijOn.mapsTo hv), subset_convexHull ℝ _ hvs'⟩,
        h.apply_vertex v hv]
    rw [h'.weight_eq hw' Finset.inter_subset_right hb₁ (hb.trans hpt) hu]
  · rw [if_neg hvu]
    by_cases hv' : v ∈ t'
    · rw [h'.weight_eq hw' Finset.inter_subset_right hb₁ (hb.trans hpt) hv', if_neg hvu]
    · exact (hw'.1 v hv').symm

end IsCellLift

/-- Every point of the polyhedron of the lifted cells is in a lifted cell. -/
theorem exists_isCellLift_of_mem (w : polyhedron (liftCells e p)) :
    ∃ t s L, IsCellLift e p t s L ∧ (w : LiftVertex e p → ℝ) ∈ cell t := by
  obtain ⟨t, ⟨s, L, h⟩, hw⟩ := mem_iUnion₂.1 w.2
  exact ⟨t, s, L, h, hw⟩

/-- The map of the polyhedron of the lifted cells into the covering. -/
def coverMap (w : polyhedron (liftCells e p)) : X :=
  (exists_isCellLift_of_mem w).choose_spec.choose_spec.choose
    (vertexPoint (exists_isCellLift_of_mem w).choose w.1)

/-- On each cell the map is the lift of the affine map of the cell. -/
theorem coverMap_eq (hp : IsCoveringMap p) (h : IsCellLift e p t s L)
    {w : polyhedron (liftCells e p)} (hw : w.1 ∈ cell t) :
    coverMap w = L (vertexPoint t w.1) :=
  ((exists_isCellLift_of_mem w).choose_spec.choose_spec.choose_spec.1.apply_vertexPoint_eq hp h
    (exists_isCellLift_of_mem w).choose_spec.choose_spec.choose_spec.2 hw).2

/-- The map is injective. -/
theorem injective_coverMap (hp : IsCoveringMap p) :
    Function.Injective (coverMap : polyhedron (liftCells e p) → X) := by
  intro w w' he
  obtain ⟨t, s, L, h, hw⟩ := exists_isCellLift_of_mem w
  obtain ⟨t', s', L', h', hw'⟩ := exists_isCellLift_of_mem w'
  rw [coverMap_eq hp h hw, coverMap_eq hp h' hw'] at he
  refine Subtype.ext (funext fun v => ?_)
  by_cases hv : v ∈ t
  · exact h.weight_eq_of_apply_eq hp h' hw hw' he v hv
  · by_cases hv' : v ∈ t'
    · exact (h'.weight_eq_of_apply_eq hp h hw' hw he.symm v hv').symm
    · rw [hw.1 v hv, hw'.1 v hv']

/-- Over every point of a tetrahedron there are points of lifted cells. -/
theorem exists_coverMap_eq (hp : IsCoveringMap p) (hs : s ∈ K.faces) (hc : s.card = 4) {x : X}
    (hx : below e p x ∈ convexHull ℝ (s : Set E)) :
    ∃ t L, IsCellLift e p t s L ∧ ∃ w : polyhedron (liftCells e p),
      w.1 ∈ cell t ∧ coverMap w = x := by
  classical
  obtain ⟨L, hL, hLx⟩ := exists_isLiftOn hp hs hx
  obtain ⟨t, h⟩ := exists_isCellLift hs hc hL
  obtain ⟨b, hb₀, hb₁, hb⟩ := Finset.mem_convexHull'.1 hx
  set w : LiftVertex e p → ℝ := fun v => if v ∈ t then b (below e p v.1) else 0
  have hw : w ∈ cell t := by
    refine ⟨fun v hv => if_neg hv, fun v => ?_, ?_⟩
    · by_cases hv : v ∈ t
      · rw [show w v = b (below e p v.1) from if_pos hv]
        exact hb₀ _ (h.bijOn.mapsTo hv)
      · exact (if_neg hv).ge
    · rw [Finset.sum_congr rfl fun v hv => show w v = b (below e p v.1) from if_pos hv,
        ← Finset.sum_image h.bijOn.injOn (f := b), h.image_eq, hb₁]
  have hpt : vertexPoint t w = below e p x := by
    rw [vertexPoint, Finset.sum_congr rfl fun v hv => show w v • below e p v.1 =
        b (below e p v.1) • below e p v.1 by rw [show w v = b (below e p v.1) from if_pos hv],
      ← Finset.sum_image h.bijOn.injOn (f := fun z => b z • z), h.image_eq, hb]
  let w₀ : polyhedron (liftCells e p) := ⟨w, mem_iUnion₂.2 ⟨t, ⟨s, L, h⟩, hw⟩⟩
  exact ⟨t, L, h, w₀, hw, by rw [coverMap_eq hp h (w := w₀) hw, hpt, hLx]⟩

/-- A lifted vertex is on finitely many cells. -/
theorem finite_star_liftCells (hp : IsCoveringMap p) (hK : K.faces.Finite)
    (v : LiftVertex e p) : {t ∈ liftCells e p | v ∈ t}.Finite := by
  refine (hK.biUnion (t := fun s => {t | (∃ L, IsCellLift e p t s L) ∧ v ∈ t})
    fun s _ => Subsingleton.finite ?_).subset ?_
  · rintro t ⟨⟨L, h⟩, hv⟩ t' ⟨⟨L', h'⟩, hv'⟩
    exact h.eq_of_mem hp h' hv hv'
  · rintro t ⟨⟨s, L, h⟩, hv⟩
    exact mem_iUnion₂.2 ⟨s, h.mem_faces, ⟨L, h⟩, hv⟩

/-- Near a point of the covering every cell which is met passes through the point. -/
theorem exists_nhds_forall_mem (hp : IsCoveringMap p) (hK : K.faces.Finite) (x : X) :
    ∃ U ∈ 𝓝 x, ∀ t s L, IsCellLift e p t s L → ∀ z ∈ convexHull ℝ (s : Set E), L z ∈ U →
      below e p x ∈ convexHull ℝ (s : Set E) ∧ L (below e p x) = x := by
  obtain ⟨f, hxf, hpf⟩ := hp.isLocalHomeomorph x
  set y := below e p x
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ z : K.space, (z : E) ∈ Metric.ball y δ → e z ∈ f.target := by
    have hmem : e ⁻¹' f.target ∈ 𝓝 (e.symm (p x)) :=
      e.continuous.continuousAt.preimage_mem_nhds (f.open_target.mem_nhds (by
        rw [e.apply_symm_apply, hpf]
        exact f.map_source hxf))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hmem
    exact ⟨δ, hδ, fun z hz => hsub (by simpa [Metric.mem_ball, Subtype.dist_eq, y, below] using hz)⟩
  obtain ⟨η, hη, hηs⟩ : ∃ η > 0, ∀ s ∈ K.faces, y ∉ convexHull ℝ (s : Set E) →
      Disjoint (Metric.ball y η) (convexHull ℝ (s : Set E)) := by
    have hcl : IsClosed (⋃ s ∈ {s ∈ K.faces | y ∉ convexHull ℝ (s : Set E)},
        convexHull ℝ (s : Set E)) :=
      (hK.sep _).isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
    obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl y (by
      simp only [mem_compl_iff, mem_iUnion₂, not_exists]
      exact fun s hs hy => hs.2 hy)
    exact ⟨η, hη, fun s hs hy => Set.disjoint_left.2 fun z hz hzs =>
      hsub hz (mem_iUnion₂.2 ⟨s, ⟨hs, hy⟩, hzs⟩)⟩
  set ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  refine ⟨f.source ∩ below e p ⁻¹' Metric.ball y ε,
    inter_mem (f.open_source.mem_nhds hxf)
      ((continuous_below hp).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds y hε)),
    fun t s L h z hz hzU => ?_⟩
  have hzb : z ∈ Metric.ball y ε := by
    have := hzU.2
    rwa [mem_preimage, h.isLiftOn.below_apply h.mem_faces hz] at this
  have hys : y ∈ convexHull ℝ (s : Set E) := by
    by_contra hy
    exact Set.disjoint_left.1 (hηs s h.mem_faces hy)
      (Metric.ball_subset_ball (min_le_right _ _) hzb) hz
  refine ⟨hys, ?_⟩
  have hC : segment ℝ y z ⊆ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).segment_subset hys hz
  have hCb : segment ℝ y z ⊆ Metric.ball y ε :=
    (convex_ball y ε).segment_subset (Metric.mem_ball_self hε) hzb
  have : PreconnectedSpace (segment ℝ y z) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_segment y z).isPreconnected
  let a : segment ℝ y z → K.space := fun c =>
    ⟨c.1, K.convexHull_subset_space h.mem_faces (hC c.2)⟩
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  have hat : ∀ c, e (a c) ∈ f.target := fun c =>
    hδf (a c) (Metric.ball_subset_ball (min_le_left _ _) (hCb c.2))
  have heq : EqOn (fun c : segment ℝ y z => L c) (fun c => f.symm (e (a c))) univ := by
    refine hp.eqOn_of_comp_eqOn isPreconnected_univ
      (h.isLiftOn.1.comp_continuous continuous_subtype_val fun c => hC c.2).continuousOn
      (f.continuousOn_symm.comp_continuous (e.continuous.comp ha) hat).continuousOn
      (fun c _ => ?_) (mem_univ (⟨z, right_mem_segment ℝ y z⟩ : segment ℝ y z)) ?_
    · show p (L c) = p (f.symm (e (a c)))
      rw [congrFun hpf (f.symm (e (a c))), f.right_inv (hat c)]
      exact h.isLiftOn.2 (a c) (hC c.2)
    · show L z = f.symm (e (a ⟨z, right_mem_segment ℝ y z⟩))
      rw [← f.left_inv hzU.1, ← hpf]
      exact congrArg f.symm (h.isLiftOn.2 (a ⟨z, right_mem_segment ℝ y z⟩) hz)
  refine (heq (mem_univ ⟨y, left_mem_segment ℝ y z⟩)).trans ?_
  show f.symm (e (a ⟨y, left_mem_segment ℝ y z⟩)) = x
  rw [show a ⟨y, left_mem_segment ℝ y z⟩ = e.symm (p x) from Subtype.ext rfl, e.apply_symm_apply,
    hpf, f.left_inv hxf]

/-- **The polyhedron of the lifted tetrahedra is the covering space.** -/
theorem exists_coverHomeomorph [T2Space X] (hp : IsCoveringMap p) (hK : K.faces.Finite)
    (hpure : ∀ r ∈ K.faces, ∃ q ∈ K.faces, q.card = 4 ∧ r ⊆ q) :
    ∃ h : polyhedron (liftCells e p) ≃ₜ X, ∀ w, h w = coverMap w := by
  have hbij : Function.Bijective (coverMap : polyhedron (liftCells e p) → X) := by
    refine ⟨injective_coverMap hp, fun x => ?_⟩
    obtain ⟨r, hr, hxr⟩ := SimplicialComplex.mem_space_iff.1 (e.symm (p x)).2
    obtain ⟨q, hq, hqc, hrq⟩ := hpure r hr
    obtain ⟨-, -, -, w, -, hwx⟩ := exists_coverMap_eq hp hq hqc (x := x)
      (convexHull_mono (Finset.coe_subset.2 hrq) hxr)
    exact ⟨w, hwx⟩
  set A : liftCells e p → Set (polyhedron (liftCells e p)) := fun t =>
    Subtype.val ⁻¹' cell t.1
  have hlf : LocallyFinite A := locallyFinite_cell (finite_star_liftCells hp hK)
  have hcov : ⋃ t, A t = univ := eq_univ_of_forall fun w => by
    obtain ⟨t, ht, hw⟩ := mem_iUnion₂.1 w.2
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hw⟩
  have hAc : ∀ t, IsClosed (A t) := fun t =>
    (isClosed_cell _).preimage continuous_subtype_val
  have hon : ∀ t, ContinuousOn (coverMap : polyhedron (liftCells e p) → X) (A t) := by
    rintro ⟨t, s, L, h⟩
    refine ContinuousOn.congr (h.isLiftOn.1.comp (Continuous.continuousOn ?_)
      fun w hw => h.vertexPoint_mem hw) fun w hw => coverMap_eq hp h hw
    exact continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have hcont : Continuous (coverMap : polyhedron (liftCells e p) → X) :=
    hlf.continuous hcov hAc hon
  have hAcpt : ∀ t, IsCompact (A t) := fun t =>
    Subtype.isCompact_iff.2 <| by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 (show cell t.1 ⊆ polyhedron (liftCells e p)
        from subset_biUnion_of_mem t.2)]
      exact isCompact_cell _
  have himg : LocallyFinite fun t => coverMap '' A t := by
    intro x
    obtain ⟨U, hU, hUt⟩ := exists_nhds_forall_mem hp hK (e := e) x
    refine ⟨U, hU, ?_⟩
    have hfin : {t : liftCells e p | ∃ s L, IsCellLift e p t.1 s L ∧
        below e p x ∈ convexHull ℝ (s : Set E) ∧ L (below e p x) = x}.Finite := by
      refine (hK.biUnion (t := fun s => {t : liftCells e p | ∃ L, IsCellLift e p t.1 s L ∧
        below e p x ∈ convexHull ℝ (s : Set E) ∧ L (below e p x) = x})
        fun s _ => Subsingleton.finite ?_).subset fun t ⟨s, L, h⟩ =>
          mem_iUnion₂.2 ⟨s, h.1.mem_faces, L, h⟩
      rintro t ⟨L, h, hx, hL⟩ t' ⟨L', h', -, hL'⟩
      exact Subtype.ext (h.eq_of_apply_eq hp h' hx (hL.trans hL'.symm))
    refine hfin.subset ?_
    rintro ⟨t, ht⟩ ⟨z, ⟨w, hw, rfl⟩, hz⟩
    obtain ⟨s, L, h⟩ := ht
    rw [coverMap_eq hp h hw] at hz
    exact ⟨s, L, h, hUt t s L h _ (h.vertexPoint_mem hw) hz⟩
  refine ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed hcont fun C hC => ?_,
    fun w => rfl⟩
  show IsClosed (coverMap '' C)
  rw [← inter_univ C, ← hcov, inter_iUnion, image_iUnion]
  exact (himg.subset fun t => image_mono inter_subset_right).isClosed_iUnion fun t =>
    (((hAcpt t).inter_left hC).image hcont).isClosed

end EquivariantSphere
