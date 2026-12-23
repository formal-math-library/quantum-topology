import Canon.Lemmas.Topology.TruncatedDoubledTetrahedron
import Canon.Models.DoubledTetrahedron
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# The doubled tetrahedron with its four corners cut off

Two tetrahedra truncated at all corners along `xₖ = 2/3` and glued along their faces form a
compact connected 3-manifold with four boundary spheres.  The space of the doubled tetrahedron is
this manifold with each boundary sphere collapsed, so the doubled tetrahedron is an ideal
triangulation of it.

## Main definitions

* `TruncatedDoubleFour.Manifold`: the manifold, charted over the half-space.
* `TruncatedDoubleFour.triangulation`: its ideal triangulation by two tetrahedra.
-/

open Set Topology Function
open scoped Manifold

noncomputable section

namespace TruncatedDoubleFour

open Canon.Models.DoubledTetrahedron (doubleGluing kHomeoSphere)

/-- The tetrahedron truncated at all four corners. -/
def Trunc : Set (Fin 4 → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ k, x k ≤ 2 / 3}

/-- Two copies of the truncated tetrahedron. -/
abbrev Pieces : Type := Σ _ : Fin 2, Trunc

/-- The gluing of the two copies along their faces. -/
def rel (p q : Pieces) : Prop :=
  p.2.1 = q.2.1 ∧ p.1 ≠ q.1 ∧ ∃ j, p.2.1 j = 0

/-- The doubled truncated tetrahedron. -/
def Manifold : Type := Quot rel

/-- The quotient topology. -/
instance : TopologicalSpace Manifold := inferInstanceAs (TopologicalSpace (Quot rel))

/-- The class of a point of a piece. -/
def mk (p : Pieces) : Manifold := Quot.mk rel p

/-- The class map is surjective. -/
theorem mk_surjective : Surjective mk := Quot.exists_rep

/-- The class map is continuous. -/
theorem continuous_mk : Continuous mk := continuous_quot_mk

/-- The barycentric coordinates of a point. -/
def coord : Manifold → (Fin 4 → ℝ) :=
  Quot.lift (fun p : Pieces => p.2.1) fun _ _ h => h.1

/-- The coordinates of the class of a point. -/
theorem coord_mk (p : Pieces) : coord (mk p) = p.2.1 := rfl

/-- Each coordinate is continuous. -/
theorem continuous_coord (k : Fin 4) : Continuous fun m => coord m k :=
  (continuous_apply k).comp
    (continuous_quot_lift _ (continuous_sigma fun _ => continuous_subtype_val) :
      Continuous coord)

/-- The truncated tetrahedron is compact. -/
theorem isCompact_trunc : IsCompact Trunc := by
  refine (isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset ?_ fun x hx => hx.1
  have : Trunc = stdSimplex ℝ (Fin 4) ∩ ⋂ k, {x : Fin 4 → ℝ | x k ≤ 2 / 3} := by
    ext x; simp [Trunc]
  rw [this]
  exact (isClosed_stdSimplex ℝ (Fin 4)).inter
    (isClosed_iInter fun k => isClosed_le (continuous_apply k) continuous_const)

/-- The manifold is compact. -/
instance : CompactSpace Manifold := by
  have : CompactSpace Trunc := isCompact_iff_compactSpace.1 isCompact_trunc
  exact ⟨by simpa [range_eq_univ.2 mk_surjective] using isCompact_range continuous_mk⟩

/-- Two coordinates above one half are the same coordinate. -/
theorem eq_of_half_lt {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {j k : Fin 4}
    (hj : 1 / 2 ≤ x j) (hk : 1 / 2 < x k) : j = k := by
  by_contra h
  have hs : x j + x k ≤ ∑ i, x i := by
    rw [← Finset.sum_pair h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hx.1 i
  rw [hx.2] at hs
  linarith

/-- The gluing relation of the hemisphere model. -/
def oneRel (p q : Σ _ : Fin 2, TruncatedDouble.Trunc) : Prop :=
  p.2.1 = q.2.1 ∧ p.1 ≠ q.1 ∧ ∃ j, p.2.1 j = 0

/-- The hemisphere model glues faces. -/
theorem gluesFaces_oneRel : TruncatedDouble.GluesFaces oneRel := fun _ _ => Iff.rfl

/-- The homeomorphism of the one-corner model with the hemisphere. -/
def hemi : Quot oneRel ≃ₜ TruncatedDouble.Hemisphere :=
  TruncatedDouble.spaceHomeo rfl gluesFaces_oneRel

/-- Exchanging the corners `0` and `k` keeps a point in the simplex. -/
theorem comp_swap_mem {x : Fin 4 → ℝ} (k : Fin 4) (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    x ∘ Equiv.swap 0 k ∈ stdSimplex ℝ (Fin 4) :=
  ⟨fun _ => hx.1 _, (Equiv.sum_comp (Equiv.swap 0 k) x).trans hx.2⟩

/-- The piece of the one-corner model that a piece becomes when the corner `k` is made the corner
`0`. -/
def toOne (k : Fin 4) (p : Pieces) : Σ _ : Fin 2, TruncatedDouble.Trunc :=
  ⟨p.1, p.2.1 ∘ Equiv.swap 0 k, comp_swap_mem k p.2.2.1, p.2.2.2 _⟩

/-- The map into the hemisphere that makes the corner `k` the boundary sphere. -/
def emb (k : Fin 4) : Manifold → TruncatedDouble.Hemisphere :=
  Quot.lift (fun p : Pieces => hemi (Quot.mk _ (toOne k p))) fun p q ⟨h, hne, j, hj⟩ =>
    congrArg hemi (Quot.sound ⟨congrArg (· ∘ Equiv.swap 0 k) h, hne,
      Equiv.swap 0 k j, by simpa [toOne] using hj⟩)

/-- The map into the hemisphere is continuous. -/
theorem continuous_emb (k : Fin 4) : Continuous (emb k) :=
  continuous_quot_lift _ (hemi.continuous.comp (continuous_quot_mk.comp
    (continuous_sigma fun t => (continuous_sigmaMk (i := t)).comp (Continuous.subtype_mk
      (continuous_pi fun i => (continuous_apply (Equiv.swap 0 k i)).comp
        continuous_subtype_val : Continuous fun x : Trunc => x.1 ∘ Equiv.swap 0 k) _))))

/-- Points with one class are equal, or lie on a face and have the same coordinates. -/
theorem eqvGen_oneRel {p q : Σ _ : Fin 2, TruncatedDouble.Trunc}
    (h : Quot.mk oneRel p = Quot.mk oneRel q) :
    p.2.1 = q.2.1 ∧ (p.1 = q.1 ∨ ∃ j, p.2.1 j = 0) := by
  have key : ∀ a b, Relation.EqvGen oneRel a b →
      a.2.1 = b.2.1 ∧ (a.1 = b.1 ∨ ∃ j, a.2.1 j = 0) := by
    intro a b hab
    induction hab with
    | rel a b hab => exact ⟨hab.1, Or.inr hab.2.2⟩
    | refl a => exact ⟨rfl, Or.inl rfl⟩
    | symm a b _ ih =>
      exact ⟨ih.1.symm, ih.2.imp Eq.symm fun ⟨j, hj⟩ => ⟨j, ih.1 ▸ hj⟩⟩
    | trans a b c _ _ ih1 ih2 =>
      refine ⟨ih1.1.trans ih2.1, ?_⟩
      rcases ih1.2 with h1 | h1
      · exact ih2.2.imp (h1.trans ·) fun ⟨j, hj⟩ => ⟨j, ih1.1 ▸ hj⟩
      · exact Or.inr h1
  exact key _ _ (Quot.eqvGen_exact h)

/-- The class of a point determines it up to the gluing. -/
theorem mk_eq_mk {p q : Pieces} (h : p.2.1 = q.2.1) (h' : p.1 = q.1 ∨ ∃ j, p.2.1 j = 0) :
    mk p = mk q := by
  by_cases ht : p.1 = q.1
  · obtain ⟨t, x⟩ := p
    obtain ⟨t', y⟩ := q
    obtain rfl : t = t' := ht
    obtain rfl : x = y := Subtype.ext h
    rfl
  · exact Quot.sound ⟨h, ht, h'.resolve_left ht⟩

/-- The map into the hemisphere is injective. -/
theorem emb_injective (k : Fin 4) : Injective (emb k) := by
  intro a b h
  obtain ⟨p, rfl⟩ := mk_surjective a
  obtain ⟨q, rfl⟩ := mk_surjective b
  obtain ⟨h1, h2⟩ := eqvGen_oneRel (hemi.injective h)
  refine mk_eq_mk ?_ (h2.imp id fun ⟨j, hj⟩ => ⟨_, hj⟩)
  funext i
  have := congrFun h1 (Equiv.swap 0 k i)
  simpa [toOne] using this

/-- The manifold is a Hausdorff space. -/
instance : T2Space Manifold :=
  T2Space.of_injective_continuous (emb_injective 0) (continuous_emb 0)

/-- The map into the hemisphere is an embedding. -/
theorem isEmbedding_emb (k : Fin 4) : IsEmbedding (emb k) :=
  ((continuous_emb k).isClosedEmbedding (emb_injective k)).isEmbedding

/-- The points off the truncation triangles of the corners other than `k`. -/
def nearCorner (k : Fin 4) : Set Manifold :=
  {m | ∀ j, j ≠ k → coord m j < 2 / 3}

/-- The neighbourhood of a corner is open. -/
theorem isOpen_nearCorner (k : Fin 4) : IsOpen (nearCorner k) := by
  have : nearCorner k = ⋂ j, ⋂ (_ : j ≠ k), {m | coord m j < 2 / 3} := by
    ext m; simp [nearCorner]
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_coord j) continuous_const

/-- The coordinates on the one-corner model. -/
def oneCoord : Quot oneRel → (Fin 4 → ℝ) :=
  Quot.lift (fun p => p.2.1) fun _ _ h => h.1

/-- The image of a neighbourhood of a corner in the hemisphere is open. -/
theorem isOpen_image_emb (k : Fin 4) : IsOpen (emb k '' nearCorner k) := by
  have : emb k '' nearCorner k =
      {h | ∀ j, j ≠ 0 → oneCoord (hemi.symm h) j < 2 / 3} := by
    ext h
    constructor
    · rintro ⟨m, hm, rfl⟩ j hj
      obtain ⟨p, rfl⟩ := mk_surjective m
      change oneCoord (hemi.symm (hemi (Quot.mk _ (toOne k p)))) j < 2 / 3
      rw [Homeomorph.symm_apply_apply]
      refine hm (Equiv.swap 0 k j) fun hjk => hj ?_
      simpa using congrArg (Equiv.swap 0 k) hjk
    · intro hh
      obtain ⟨⟨t, z, hz, hz0⟩, hzh⟩ := Quot.exists_rep (hemi.symm h)
      change ∀ j, j ≠ 0 → oneCoord (hemi.symm h) j < 2 / 3 at hh
      rw [← hzh] at hh
      have hx : z ∘ Equiv.swap 0 k ∈ Trunc := by
        refine ⟨comp_swap_mem k hz, fun j => ?_⟩
        change z (Equiv.swap 0 k j) ≤ 2 / 3
        by_cases hj : Equiv.swap 0 k j = 0
        · rw [hj]; exact hz0
        · exact (hh _ hj).le
      refine ⟨mk ⟨t, z ∘ Equiv.swap 0 k, hx⟩, fun j hj => hh _ fun h0 => hj ?_, ?_⟩
      · simpa using congrArg (Equiv.swap 0 k) h0
      · refine hemi.symm.injective ?_
        change hemi.symm (hemi _) = _
        rw [Homeomorph.symm_apply_apply, ← hzh]
        refine congrArg (Quot.mk _) ?_
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => ?_)))
        simp [toOne]
  rw [this]
  have : {h : TruncatedDouble.Hemisphere | ∀ j, j ≠ 0 → oneCoord (hemi.symm h) j < 2 / 3} =
      ⋂ j, ⋂ (_ : j ≠ 0), {h | oneCoord (hemi.symm h) j < 2 / 3} := by
    ext m; simp
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((continuous_apply j).comp ((continuous_quot_lift _ (continuous_sigma fun _ =>
      continuous_subtype_val) : Continuous oneCoord).comp hemi.symm.continuous)) continuous_const

/-- The centre of the manifold. -/
def centrePoint : Manifold :=
  mk ⟨0, fun _ => 1 / 4, ⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩

/-- The manifold is not empty. -/
instance : Nonempty Manifold := ⟨centrePoint⟩

/-- The chart of a neighbourhood of a corner into the hemisphere. -/
def chart (k : Fin 4) : OpenPartialHomeomorph Manifold TruncatedDouble.Hemisphere :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((emb_injective k).injOn.toPartialEquiv (emb k) (nearCorner k))
    (continuous_emb k).continuousOn
    (by
      intro V hV
      obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
      obtain ⟨W, hW, hW'⟩ := (isEmbedding_emb k).isInducing.isOpen_iff.1 hV'
      subst hW'
      have : (nearCorner k).domRestrict (emb k) '' (Subtype.val ⁻¹' (emb k ⁻¹' W)) =
          W ∩ emb k '' nearCorner k := by
        ext h
        constructor
        · rintro ⟨⟨m, hm⟩, hmW, rfl⟩
          exact ⟨hmW, m, hm, rfl⟩
        · rintro ⟨hW, m, hm, rfl⟩
          exact ⟨⟨m, hm⟩, hW, rfl⟩
      change IsOpen ((nearCorner k).domRestrict (emb k) '' (Subtype.val ⁻¹' (emb k ⁻¹' W)))
      rw [this]
      exact hW.inter (isOpen_image_emb k))
    (isOpen_nearCorner k)

open Classical in
/-- The corner whose neighbourhood gives the chart at a point. -/
def cornerAt (m : Manifold) : Fin 4 :=
  if h : ∃ j, coord m j = 2 / 3 then h.choose else 0

/-- A point lies in its corner's neighbourhood. -/
theorem mem_nearCorner (m : Manifold) : m ∈ nearCorner (cornerAt m) := by
  obtain ⟨p, rfl⟩ := mk_surjective m
  intro j hj
  refine lt_of_le_of_ne (p.2.2.2 j) fun he => ?_
  have hex : ∃ j, coord (mk p) j = 2 / 3 := ⟨j, he⟩
  refine hj ?_
  have hc := hex.choose_spec
  have hdef : cornerAt (mk p) = hex.choose := dif_pos hex
  rw [hdef]
  exact eq_of_half_lt p.2.2.1 (by change 1 / 2 ≤ coord (mk p) j; rw [he]; norm_num)
    (by change 1 / 2 < coord (mk p) _; rw [hc]; norm_num)

/-- The manifold is charted over the hemisphere. -/
instance chartedHemisphere : ChartedSpace TruncatedDouble.Hemisphere Manifold where
  atlas := range chart
  chartAt m := chart (cornerAt m)
  mem_chart_source := mem_nearCorner
  chart_mem_atlas _ := mem_range_self _

/-- The manifold is charted over the half-space. -/
instance chartedHalfSpace : ChartedSpace (EuclideanHalfSpace 3) Manifold :=
  ChartedSpace.comp (EuclideanHalfSpace 3) TruncatedDouble.Hemisphere Manifold

/-- The boundary consists of the truncation triangles. -/
theorem boundary_eq : (𝓡∂ 3).boundary Manifold = {m | ∃ k, coord m k = 2 / 3} := by
  ext m
  have hb := Set.ext_iff.1 TruncatedDouble.boundary_hemisphere (emb (cornerAt m) m)
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    extChartAt_coe] at hb ⊢
  refine Iff.trans (Iff.trans (Iff.rfl : _ ↔ _) hb) ?_
  obtain ⟨p, rfl⟩ := mk_surjective m
  change (hemi (Quot.mk _ (toOne (cornerAt (mk p)) p))).1 0 = 0 ↔ _
  rw [hemi, TruncatedDouble.spaceHomeo_zero_eq_zero_iff]
  simp only [toOne, comp_apply, Equiv.swap_apply_left]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro h
    have hdef : cornerAt (mk p) = h.choose := dif_pos h
    rw [hdef]
    exact h.choose_spec

/-- The truncated tetrahedron is convex. -/
theorem convex_trunc : Convex ℝ Trunc := by
  have : Trunc = stdSimplex ℝ (Fin 4) ∩ ⋂ k, {x : Fin 4 → ℝ | x k ≤ 2 / 3} := by
    ext x; simp [Trunc]
  rw [this]
  exact (convex_stdSimplex ℝ (Fin 4)).inter (convex_iInter fun k =>
    convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).isLinear _)

/-- The image in the manifold of a preconnected set of points of one tetrahedron. -/
theorem isPreconnected_image_piece (t : Fin 2) {S : Set (Fin 4 → ℝ)} (hS : IsPreconnected S)
    (hST : S ⊆ Trunc) : IsPreconnected {m | ∃ p : Pieces, p.1 = t ∧ p.2.1 ∈ S ∧ mk p = m} := by
  have : {m | ∃ p : Pieces, p.1 = t ∧ p.2.1 ∈ S ∧ mk p = m} =
      (fun x : Trunc => mk ⟨t, x⟩) '' (Subtype.val ⁻¹' S) := by
    ext m
    constructor
    · rintro ⟨⟨t', x⟩, rfl, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨t, x⟩, rfl, hx, rfl⟩
  rw [this]
  refine IsPreconnected.image ?_ _ (continuous_mk.comp (continuous_sigmaMk (i := t))).continuousOn
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hST]

/-- The manifold is connected. -/
instance : ConnectedSpace Manifold := by
  have key : (univ : Set Manifold) = {m | ∃ p : Pieces, p.1 = 0 ∧ p.2.1 ∈ Trunc ∧ mk p = m} ∪
      {m | ∃ p : Pieces, p.1 = 1 ∧ p.2.1 ∈ Trunc ∧ mk p = m} := by
    refine (eq_univ_of_forall fun m => ?_).symm
    obtain ⟨p, rfl⟩ := mk_surjective m
    by_cases h : p.1 = 0
    · exact Or.inl ⟨p, h, p.2.2, rfl⟩
    · exact Or.inr ⟨p, by omega, p.2.2, rfl⟩
  have hx : (![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) ∈ Trunc :=
    ⟨⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_four]; norm_num⟩,
      fun i => by fin_cases i <;> norm_num⟩
  have : PreconnectedSpace Manifold := ⟨key ▸ IsPreconnected.union (mk ⟨0, _, hx⟩)
    (show mk ⟨0, _, hx⟩ ∈ _ from ⟨⟨0, _, hx⟩, rfl, hx, rfl⟩)
    (show mk ⟨0, _, hx⟩ ∈ _ from ⟨⟨1, _, hx⟩, rfl, hx,
      mk_eq_mk rfl (Or.inr ⟨2, rfl⟩)⟩)
    (isPreconnected_image_piece 0 convex_trunc.isPreconnected subset_rfl)
    (isPreconnected_image_piece 1 convex_trunc.isPreconnected subset_rfl)⟩
  exact ⟨inferInstance⟩

/-- The truncation triangle at the corner `k`. -/
def triangle (k : Fin 4) : Set (Fin 4 → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin 4) ∧ x k = 2 / 3}

/-- The truncation triangle lies in the truncated tetrahedron. -/
theorem triangle_subset (k : Fin 4) : triangle k ⊆ Trunc := by
  rintro x ⟨hx, hk⟩
  refine ⟨hx, fun j => le_of_not_gt fun hj => ?_⟩
  have := eq_of_half_lt (j := j) (k := k) hx (by linarith) (by linarith)
  subst this
  linarith

/-- Boundary points at one corner are in one boundary component. -/
theorem mem_component {a b : Manifold} {k : Fin 4} (ha : coord a k = 2 / 3)
    (hb : coord b k = 2 / 3) :
    b ∈ connectedComponentIn ((𝓡∂ 3).boundary Manifold) a := by
  have hconv : Convex ℝ (triangle k) :=
    (convex_stdSimplex ℝ (Fin 4)).inter (convex_hyperplane
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).isLinear _)
  set S := fun t : Fin 2 => {m | ∃ p : Pieces, p.1 = t ∧ p.2.1 ∈ triangle k ∧ mk p = m}
  obtain ⟨z, hz, j, hj⟩ : ∃ z, z ∈ triangle k ∧ ∃ j, z j = 0 := by
    refine ⟨fun i => if i = k then 2 / 3 else if i = k + 1 then 1 / 3 else 0,
      ⟨⟨fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩, by simp⟩, k + 2, ?_⟩
    · rw [Fin.sum_univ_four]; fin_cases k <;> simp <;> norm_num
    · fin_cases k <;> simp
  have hS : IsPreconnected (S 0 ∪ S 1) :=
    IsPreconnected.union (mk ⟨0, z, triangle_subset k hz⟩) ⟨⟨0, z, triangle_subset k hz⟩, rfl, hz, rfl⟩
      ⟨⟨1, z, triangle_subset k hz⟩, rfl, hz, mk_eq_mk rfl (Or.inr ⟨j, hj⟩)⟩
      (isPreconnected_image_piece 0 hconv.isPreconnected (triangle_subset k))
      (isPreconnected_image_piece 1 hconv.isPreconnected (triangle_subset k))
  have hmem : ∀ m, coord m k = 2 / 3 → m ∈ S 0 ∪ S 1 := by
    intro m hm
    obtain ⟨p, rfl⟩ := mk_surjective m
    by_cases h : p.1 = 0
    · exact Or.inl ⟨p, h, ⟨p.2.2.1, hm⟩, rfl⟩
    · exact Or.inr ⟨p, by omega, ⟨p.2.2.1, hm⟩, rfl⟩
  refine hS.subset_connectedComponentIn (hmem a ha) ?_ (hmem b hb)
  rintro m (⟨p, -, hp, rfl⟩ | ⟨p, -, hp, rfl⟩) <;> (rw [boundary_eq]; exact ⟨k, hp.2⟩)

/-- One boundary component stays at one corner. -/
theorem coord_eq_of_mem_component {a b : Manifold} {k : Fin 4} (ha : coord a k = 2 / 3)
    (hb : b ∈ connectedComponentIn ((𝓡∂ 3).boundary Manifold) a) : coord b k = 2 / 3 := by
  by_contra hne
  have hbd : ∀ c ∈ (𝓡∂ 3).boundary Manifold, coord c k = 2 / 3 ∨ coord c k < 1 / 2 := by
    intro c hc
    rw [boundary_eq] at hc
    obtain ⟨j, hj⟩ := hc
    by_cases hjk : j = k
    · exact Or.inl (hjk ▸ hj)
    · obtain ⟨p, rfl⟩ := mk_surjective c
      refine Or.inr (lt_of_not_ge fun hge => hjk ?_)
      exact (eq_of_half_lt (j := k) (k := j) p.2.2.1 hge
        (by change 1 / 2 < coord (mk p) j; rw [hj]; norm_num)).symm
  have hab : a ∈ (𝓡∂ 3).boundary Manifold := by rw [boundary_eq]; exact ⟨k, ha⟩
  have hlt := (hbd b (connectedComponentIn_subset _ _ hb)).resolve_left hne
  have hiv := isPreconnected_connectedComponentIn.intermediate_value hb
    (mem_connectedComponentIn hab) (continuous_coord k).continuousOn
  obtain ⟨c, hc, hc'⟩ := hiv (show (1 / 2 : ℝ) ∈ Icc (coord b k) (coord a k) from
    ⟨hlt.le, by rw [ha]; norm_num⟩)
  rcases hbd c (connectedComponentIn_subset _ _ hc) with h | h <;>
    (rw [show coord c k = 1 / 2 from hc'] at h; norm_num at h)

/-- The unnormalised collapsing map: `xᵢ ∏_{j ≠ i} (2/3 - xⱼ)`. -/
def numer (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  x i * ∏ j ∈ Finset.univ.erase i, (2 / 3 - x j)

/-- The unnormalised collapsing map has nonnegative coordinates. -/
theorem numer_nonneg {x : Fin 4 → ℝ} (hx : x ∈ Trunc) (i : Fin 4) : 0 ≤ numer x i :=
  mul_nonneg (hx.1.1 i) (Finset.prod_nonneg fun j _ => sub_nonneg.2 (hx.2 j))

/-- At a truncation triangle only its corner has a nonzero coordinate. -/
theorem numer_eq_zero_of_ne {x : Fin 4 → ℝ} {i k : Fin 4} (hk : x k = 2 / 3) (h : i ≠ k) :
    numer x i = 0 := by
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := k) ?_ (sub_eq_zero.2 hk.symm))
  exact Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ k⟩

/-- The total of the unnormalised map is positive. -/
theorem sum_numer_pos {x : Fin 4 → ℝ} (hx : x ∈ Trunc) : 0 < ∑ i, numer x i := by
  refine Finset.sum_pos' (fun i _ => numer_nonneg hx i) ?_
  by_cases h : ∃ k, x k = 2 / 3
  · obtain ⟨k, hk⟩ := h
    refine ⟨k, Finset.mem_univ k, mul_pos (by rw [hk]; norm_num)
      (Finset.prod_pos fun j hj => sub_pos.2 (lt_of_le_of_ne (hx.2 j) fun he => ?_))⟩
    exact (Finset.mem_erase.1 hj).1
      (eq_of_half_lt hx.1 (by rw [he]; norm_num) (by rw [hk]; norm_num))
  · obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : Fin 4 => (0 : ℝ))
      (g := x) (by simp [hx.1.2])
    exact ⟨i, Finset.mem_univ i, mul_pos hi
      (Finset.prod_pos fun j _ => sub_pos.2 (lt_of_le_of_ne (hx.2 j) fun he => h ⟨j, he⟩))⟩

/-- The collapsing map on one tetrahedron. -/
def squeeze (x : Trunc) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => numer x.1 i / ∑ j, numer x.1 j,
    fun i => div_nonneg (numer_nonneg x.2 i) (sum_numer_pos x.2).le,
    by rw [← Finset.sum_div, div_self (sum_numer_pos x.2).ne']⟩

/-- The collapsing map is continuous. -/
theorem continuous_squeeze : Continuous squeeze := by
  have hcoord : ∀ i, Continuous fun x : Trunc => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hc : ∀ i, Continuous fun x : Trunc => numer x.1 i := fun i =>
    (hcoord i).mul (continuous_finsetProd _ fun j _ => continuous_const.sub (hcoord j))
  exact Continuous.subtype_mk (continuous_pi fun i =>
    (hc i).div (continuous_finsetSum _ fun j _ => hc j) fun x => (sum_numer_pos x.2).ne') _

/-- Two points of the doubled tetrahedron with one class. -/
theorem eqvGen_double {p q : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk doubleGluing.Glued p = Quot.mk doubleGluing.Glued q) :
    p.2.1 = q.2.1 ∧ (p.1 = q.1 ∨ ∃ j, p.2.1 j = 0) := by
  have key : ∀ a b, Relation.EqvGen doubleGluing.Glued a b →
      a.2.1 = b.2.1 ∧ (a.1 = b.1 ∨ ∃ j, a.2.1 j = 0) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨j, hj, -, hc⟩ := hab
      exact ⟨funext fun c => (hc c).symm, Or.inr ⟨j, hj⟩⟩
    | refl a => exact ⟨rfl, Or.inl rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, ih.2.imp Eq.symm fun ⟨j, hj⟩ => ⟨j, ih.1 ▸ hj⟩⟩
    | trans a b c _ _ ih1 ih2 =>
      refine ⟨ih1.1.trans ih2.1, ?_⟩
      rcases ih1.2 with h1 | h1
      · exact ih2.2.imp (h1.trans ·) fun ⟨j, hj⟩ => ⟨j, ih1.1 ▸ hj⟩
      · exact Or.inr h1
  exact key _ _ (Quot.eqvGen_exact h)

/-- Points with the same coordinates, on one side or on a face, are one point of the double. -/
theorem double_mk_eq {t t' : Fin 2} (y : stdSimplex ℝ (Fin 4))
    (h : t = t' ∨ ∃ j, y.1 j = 0) :
    Quot.mk doubleGluing.Glued ⟨t, y⟩ = Quot.mk doubleGluing.Glued ⟨t', y⟩ := by
  by_cases ht : t = t'
  · rw [ht]
  · obtain ⟨j, hj⟩ := h.resolve_left ht
    refine Quot.sound ⟨j, hj, ?_, fun _ => rfl⟩
    change t.rev = t'
    fin_cases t <;> fin_cases t' <;> simp_all

/-- The map from the manifold to the doubled tetrahedron. -/
def squash : Manifold → doubleGluing.space :=
  Quot.lift (fun p : Pieces => Quot.mk _ ⟨p.1, squeeze p.2⟩) fun ⟨t, x⟩ ⟨t', y⟩ ⟨h, _, j, hj⟩ => by
    obtain rfl : x = y := Subtype.ext h
    refine double_mk_eq _ (Or.inr ⟨j, ?_⟩)
    change numer x.1 j / _ = 0
    rw [numer, show x.1 j = 0 from hj, zero_mul, zero_div]

/-- The squashing map is continuous. -/
theorem continuous_squash : Continuous squash :=
  continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_sigma fun t => (continuous_sigmaMk (i := t)).comp continuous_squeeze))

/-- A truncation triangle goes to its vertex. -/
theorem squash_of_corner {m : Manifold} {k : Fin 4} (h : coord m k = 2 / 3) :
    squash m = doubleGluing.vertex 0 k := by
  obtain ⟨⟨t, x⟩, rfl⟩ := mk_surjective m
  have he : squeeze x = ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩ := by
    refine Subtype.ext (funext fun i => ?_)
    change x.1 k = 2 / 3 at h
    change numer x.1 i / _ = _
    rw [Finset.sum_eq_single k (fun j _ hj => numer_eq_zero_of_ne h hj) (by simp)]
    by_cases hi : i = k
    · subst hi
      have : numer x.1 i ≠ 0 := by
        have := sum_numer_pos x.2
        rwa [Finset.sum_eq_single i (fun j _ hj => numer_eq_zero_of_ne h hj) (by simp),
          lt_iff_le_and_ne, ne_comm, and_iff_right (numer_nonneg x.2 i)] at this
      rw [div_self this]; exact (Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) i 1).symm
    · rw [numer_eq_zero_of_ne h hi, zero_div]
      exact (Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ) hi 1).symm
  change Quot.mk _ _ = Quot.mk _ _
  rw [he]
  refine double_mk_eq _ (Or.inr ⟨k + 1, Pi.single_eq_of_ne ?_ _⟩)
  fin_cases k <;> decide

/-- The map from the collapsed manifold to the doubled tetrahedron. -/
def collapse : BoundaryCollapse Manifold → doubleGluing.space :=
  Quot.lift squash fun a b ⟨ha, hb⟩ => by
    rw [boundary_eq] at ha
    obtain ⟨k, hk⟩ := ha
    rw [squash_of_corner hk, squash_of_corner (coord_eq_of_mem_component hk hb)]

/-- Off the triangles the coordinate `xᵢ` is recovered from the squeezed point. -/
theorem eq_of_squeeze_eq {x x' : Trunc} (hx : ∀ k, x.1 k < 2 / 3) (hx' : ∀ k, x'.1 k < 2 / 3)
    (h : squeeze x = squeeze x') : x.1 = x'.1 := by
  set P := fun z : Trunc => ∏ j, (2 / 3 - z.1 j)
  set μ := (∑ j, numer x.1 j) * P x' / ((∑ j, numer x'.1 j) * P x) with hμ
  have hP : ∀ z : Trunc, (∀ k, z.1 k < 2 / 3) → 0 < P z := fun z hz =>
    Finset.prod_pos fun j _ => sub_pos.2 (hz j)
  have hpx := hP x hx
  have hpx' := hP x' hx'
  have hsx := sum_numer_pos x.2
  have hsx' := sum_numer_pos x'.2
  have hn : ∀ (z : Trunc) i, numer z.1 i * (2 / 3 - z.1 i) = z.1 i * P z := by
    intro z i
    simp only [numer, P]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  have key : ∀ i, x.1 i * (2 / 3 - x'.1 i) = μ * (x'.1 i * (2 / 3 - x.1 i)) := by
    intro i
    have h' : numer x.1 i * (∑ j, numer x'.1 j) = numer x'.1 i * ∑ j, numer x.1 j :=
      (div_eq_div_iff hsx.ne' hsx'.ne').1 (congrFun (congrArg Subtype.val h) i)
    rw [hμ, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination (-(2 / 3 - x'.1 i) * (∑ j, numer x'.1 j)) * hn x i +
      ((2 / 3 - x.1 i) * (∑ j, numer x.1 j)) * hn x' i +
      ((2 / 3 - x.1 i) * (2 / 3 - x'.1 i)) * h'
  have hμ1 : μ = 1 := by
    have hμpos : 0 < μ := by positivity
    have hz : ∑ i, (x.1 i - x'.1 i) = 0 := by
      rw [Finset.sum_sub_distrib, x.2.1.2, x'.2.1.2, sub_self]
    have hd : ∀ i, (x.1 i - x'.1 i) * (2 / 3) = (μ - 1) * (x'.1 i * (2 / 3 - x.1 i)) := fun i => by
      linear_combination key i
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ : Fin 4 => (0 : ℝ)) (g := x'.1) (by simp [x'.2.1.2])
    have hsum : (μ - 1) * ∑ j, x'.1 j * (2 / 3 - x.1 j) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_congr rfl fun j _ => hd j, ← Finset.sum_mul, hz, zero_mul]
    have hpos : 0 < ∑ j, x'.1 j * (2 / 3 - x.1 j) :=
      Finset.sum_pos' (fun j _ => mul_nonneg (x'.2.1.1 j) (sub_pos.2 (hx j)).le)
        ⟨i, Finset.mem_univ i, mul_pos hi (sub_pos.2 (hx i))⟩
    linarith [(mul_eq_zero.1 hsum).resolve_right hpos.ne']
  funext i
  have := key i
  rw [hμ1, one_mul] at this
  linarith

/-- A squeezed vertex comes from its truncation triangle. -/
theorem corner_of_squeeze_eq {x : Trunc} {k : Fin 4} (h : ∀ i, i ≠ k → (squeeze x).1 i = 0) :
    x.1 k = 2 / 3 := by
  by_contra hne
  have hz : ∀ i, i ≠ k → x.1 i = 0 ∨ ∃ j, j ≠ i ∧ x.1 j = 2 / 3 := fun i hi => by
    have := (div_eq_zero_iff.1 (h i hi)).resolve_right (sum_numer_pos x.2).ne'
    rcases mul_eq_zero.1 this with h0 | h0
    · exact Or.inl h0
    · obtain ⟨j, hj, hj'⟩ := Finset.prod_eq_zero_iff.1 h0
      exact Or.inr ⟨j, (Finset.mem_erase.1 hj).1, (sub_eq_zero.1 hj').symm⟩
  by_cases hex : ∃ j, x.1 j = 2 / 3
  · obtain ⟨j, hj⟩ := hex
    have hjk : j ≠ k := fun e => hne (e ▸ hj)
    rcases hz j hjk with h0 | ⟨l, hl, hl'⟩
    · rw [h0] at hj; norm_num at hj
    · exact hl (eq_of_half_lt x.2.1 (by rw [hl']; norm_num) (by rw [hj]; norm_num))
  · have hall : ∀ i, i ≠ k → x.1 i = 0 := fun i hi =>
      (hz i hi).resolve_right fun ⟨j, _, hj⟩ => hex ⟨j, hj⟩
    have hs := x.2.1.2
    rw [Finset.sum_eq_single k (fun j _ hj => hall j hj) (by simp)] at hs
    linarith [x.2.2 k]

/-- The collapsed manifold maps injectively. -/
theorem collapse_injective : Injective collapse := by
  rintro ⟨a⟩ ⟨b⟩ h
  change squash a = squash b at h
  obtain ⟨⟨t, x⟩, rfl⟩ := mk_surjective a
  obtain ⟨⟨t', x'⟩, rfl⟩ := mk_surjective b
  obtain ⟨h1, h2⟩ := eqvGen_double h
  change (squeeze x).1 = (squeeze x').1 at h1
  change t = t' ∨ ∃ j, (squeeze x).1 j = 0 at h2
  have zeroes : ∀ {z : Trunc} {k : Fin 4}, z.1 k = 2 / 3 → ∀ i, i ≠ k → (squeeze z).1 i = 0 :=
    fun hk i hi => by
      change numer _ i / _ = 0
      rw [numer_eq_zero_of_ne hk hi, zero_div]
  have main : ∀ {t t' : Fin 2} {x x' : Trunc} {k : Fin 4}, (squeeze x).1 = (squeeze x').1 →
      x.1 k = 2 / 3 →
      (Quot.mk _ (mk ⟨t, x⟩) : BoundaryCollapse Manifold) = Quot.mk _ (mk ⟨t', x'⟩) := by
    intro t t' x x' k h1 hk
    have hk' : x'.1 k = 2 / 3 := corner_of_squeeze_eq fun i hi => h1 ▸ zeroes hk i hi
    exact Quot.sound ⟨by rw [boundary_eq]; exact ⟨k, hk⟩, mem_component (k := k) hk hk'⟩
  by_cases hc : ∃ k, x.1 k = 2 / 3
  · exact main h1 hc.choose_spec
  by_cases hc' : ∃ k, x'.1 k = 2 / 3
  · exact (main h1.symm hc'.choose_spec).symm
  have hlt : ∀ k, x.1 k < 2 / 3 := fun k => lt_of_le_of_ne (x.2.2 k) fun e => hc ⟨k, e⟩
  have hlt' : ∀ k, x'.1 k < 2 / 3 := fun k => lt_of_le_of_ne (x'.2.2 k) fun e => hc' ⟨k, e⟩
  refine congrArg (Quot.mk _) (mk_eq_mk (eq_of_squeeze_eq hlt hlt' (Subtype.ext h1))
    (h2.imp id fun ⟨j, hj⟩ => ⟨j, ?_⟩))
  have := (div_eq_zero_iff.1 hj).resolve_right (sum_numer_pos x.2).ne'
  exact (mul_eq_zero.1 this).resolve_right
    (Finset.prod_pos fun i _ => sub_pos.2 (hlt i)).ne'

/-- Every point of the tetrahedron other than a vertex is a squeezed point. -/
theorem exists_squeeze_eq {y : stdSimplex ℝ (Fin 4)} (hk : ∀ k, y.1 k ≠ 1) :
    ∃ x : Trunc, squeeze x = y := by
  obtain ⟨i, hi, j, hij, hj⟩ : ∃ i, 0 < y.1 i ∧ ∃ j, i ≠ j ∧ 0 < y.1 j := by
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ : Fin 4 => (0 : ℝ)) (g := y.1) (by simp [y.2.2])
    refine ⟨i, hi, ?_⟩
    by_contra h
    push Not at h
    refine hk i ?_
    have hs := y.2.2
    rwa [Finset.sum_eq_single i (fun j _ hj => le_antisymm (h j (Ne.symm hj)) (y.2.1 j))
      (by simp)] at hs
  set f := fun l : ℝ => ∑ a, 2 / 3 * (l * y.1 a) / (1 + l * y.1 a)
  set L := 3 / y.1 i + 3 / y.1 j
  have hL : 0 ≤ L := by positivity
  have hf : ContinuousOn f (Icc 0 L) := continuousOn_finsetSum _ fun a _ =>
    ContinuousOn.div (by fun_prop) (by fun_prop) fun l hl => by
      have := mul_nonneg hl.1 (y.2.1 a); positivity
  have hbig : 1 ≤ f L := by
    have term : ∀ a, 3 ≤ L * y.1 a → 1 / 2 ≤ 2 / 3 * (L * y.1 a) / (1 + L * y.1 a) := by
      intro a ha
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h3 : ∀ a, 0 < y.1 a → 3 / y.1 a ≤ L → 3 ≤ L * y.1 a := fun a ha hle => by
      rw [div_le_iff₀ ha] at hle; linarith
    calc (1 : ℝ) ≤ ∑ a ∈ ({i, j} : Finset (Fin 4)), 2 / 3 * (L * y.1 a) / (1 + L * y.1 a) := by
          rw [Finset.sum_pair hij]
          have := term i (h3 i hi (le_add_of_nonneg_right (by positivity)))
          have := term j (h3 j hj (le_add_of_nonneg_left (by positivity)))
          linarith
      _ ≤ f L := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => by
          have := mul_nonneg hL (y.2.1 a); positivity
  obtain ⟨l, hl, hl1⟩ := intermediate_value_Icc hL hf
    (show (1 : ℝ) ∈ Icc (f 0) (f L) from ⟨by simp [f], hbig⟩)
  have hd : ∀ a, 0 < 1 + l * y.1 a := fun a => by have := mul_nonneg hl.1 (y.2.1 a); linarith
  let x : Trunc := ⟨fun a => 2 / 3 * (l * y.1 a) / (1 + l * y.1 a),
    ⟨fun a => div_nonneg (by have := mul_nonneg hl.1 (y.2.1 a); positivity) (hd a).le, hl1⟩,
    fun a => by rw [div_le_iff₀ (hd a)]; linarith⟩
  refine ⟨x, Subtype.ext (funext fun a => ?_)⟩
  have hxa : ∀ b, 2 / 3 - x.1 b = 2 / 3 / (1 + l * y.1 b) := fun b => by
    have := (hd b).ne'
    simp only [x]; field_simp; ring
  have hn : ∀ b, numer x.1 b = l * y.1 b * ∏ c, (2 / 3 - x.1 c) := fun b => by
    rw [numer, ← Finset.mul_prod_erase Finset.univ (fun c => 2 / 3 - x.1 c) (Finset.mem_univ b),
      ← mul_assoc]
    congr 1
    rw [hxa b]
    simp only [x]
    ring
  have hsum : ∑ b, numer x.1 b = l * ∏ c, (2 / 3 - x.1 c) := by
    rw [Finset.sum_congr rfl fun b _ => hn b, ← Finset.sum_mul, ← Finset.mul_sum, y.2.2, mul_one]
  have hne : l * ∏ c, (2 / 3 - x.1 c) ≠ 0 := hsum ▸ (sum_numer_pos x.2).ne'
  change numer x.1 a / _ = y.1 a
  rw [hsum, div_eq_iff hne, hn a]
  ring

/-- The collapsed manifold maps onto the doubled tetrahedron. -/
theorem collapse_surjective : Surjective collapse := by
  rintro ⟨t, y⟩
  by_cases hk : ∃ k, y.1 k = 1
  · obtain ⟨k, hk⟩ := hk
    have hy : ∀ i, i ≠ k → y.1 i = 0 := fun i hi => by
      have hs : y.1 i + y.1 k ≤ ∑ j, y.1 j := by
        rw [← Finset.sum_pair hi]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => y.2.1 j
      rw [y.2.2, hk] at hs
      linarith [y.2.1 i]
    let x : Trunc := ⟨fun i => if i = k then 2 / 3 else 1 / 9,
      triangle_subset k ⟨⟨fun i => by dsimp only; split_ifs <;> norm_num, by
        rw [Fin.sum_univ_four]; fin_cases k <;> simp <;> norm_num⟩, by simp⟩⟩
    refine ⟨Quot.mk _ (mk ⟨t, x⟩), ?_⟩
    refine (squash_of_corner (m := mk ⟨t, x⟩) (k := k) (by simp [coord_mk, x])).trans ?_
    have he : y = ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩ := by
      refine Subtype.ext (funext fun i => ?_)
      by_cases hi : i = k
      · subst hi; simp [hk]
      · simp [hy i hi, hi]
    rw [he]
    refine double_mk_eq _ (Or.inr ⟨k + 1, Pi.single_eq_of_ne ?_ _⟩)
    fin_cases k <;> decide
  push Not at hk
  obtain ⟨x, hx⟩ := exists_squeeze_eq hk
  subst hx
  exact ⟨Quot.mk _ (mk ⟨t, x⟩), rfl⟩

/-- The collapsed manifold is homeomorphic to the space of the doubled tetrahedron. -/
def collapseHomeo : BoundaryCollapse Manifold ≃ₜ doubleGluing.space :=
  haveI : T2Space doubleGluing.space := kHomeoSphere.symm.t2Space
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective collapse ⟨collapse_injective, collapse_surjective⟩)
    (continuous_quot_lift _ continuous_squash)

/-- The doubled tetrahedron is an ideal triangulation of the manifold. -/
def triangulation : CollapsedIdealTriangulation Manifold where
  n := 2
  gluing := doubleGluing
  injectiveOnInteriors _ x y _ he :=
    congrArg (Quot.lift (fun p : Σ _ : Fin 2, stdSimplex ℝ (Fin 4) => p.2) fun p q hpq => by
      obtain ⟨a, -, -, hc⟩ := hpq
      exact Subtype.ext (funext fun c => (hc c).symm)) he
  homeo := collapseHomeo.symm
  image_vertices := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨t, k⟩, rfl⟩, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : Manifold, collapseHomeo.symm (doubleGluing.vertex t k) =
          Quot.mk _ w := ⟨_, (Quot.out_eq _).symm⟩
      rw [hw]
      refine ⟨w, ?_, rfl⟩
      obtain ⟨⟨s, x⟩, rfl⟩ := mk_surjective w
      have h : squash (mk ⟨s, x⟩) = doubleGluing.vertex t k := by
        have := congrArg collapseHomeo hw
        rw [Homeomorph.apply_symm_apply] at this
        exact this.symm
      obtain ⟨h1, -⟩ := eqvGen_double h
      rw [boundary_eq]
      refine ⟨k, corner_of_squeeze_eq fun i hi => ?_⟩
      exact (congrFun h1 i).trans (Pi.single_eq_of_ne hi _)
    · rintro ⟨w, hw, rfl⟩
      rw [boundary_eq] at hw
      obtain ⟨k, hk⟩ := hw
      refine ⟨doubleGluing.vertex 0 k, ⟨(0, k), rfl⟩, collapseHomeo.injective ?_⟩
      rw [Homeomorph.apply_symm_apply]
      exact (squash_of_corner hk).symm

end TruncatedDoubleFour
