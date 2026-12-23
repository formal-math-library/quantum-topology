/-
Exteriors of solid tori in the sphere, seen in space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Unsplit
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Exteriors of solid tori in the sphere

Disjoint solid tori are given in space, and a homeomorphism of the sphere carries a set `M` of
space onto the complement of their interiors, keeping every solid torus in itself and sending
infinity into one of them.  Then `M` is a connected manifold whose frontier consists of tori, and
it is irreducible when the tori surround unsplit polygons.

## Main definitions

* `LowDimensionalTopology.Tower.SolidTori`: disjoint solid tori with room around them.
* `LowDimensionalTopology.Tower.IsSphereExterior`.

## Main results

* `LowDimensionalTopology.Tower.IsSphereExterior.isTopologicalManifold`, `isConnected`, `frontier_tori`.
* `LowDimensionalTopology.Tower.IsSphereExterior.isIrreducible`.
-/

open Set Metric Topology Reidemeister OnePoint

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Disjoint solid tori in space, each the core part of an embedded open one. -/
structure SolidTori (k : ℕ) where
  /-- The parametrisations. -/
  map : Fin k → Circle × ℂ → EuclideanSpace ℝ (Fin 3)
  isOpenEmbedding : ∀ i, IsOpenEmbedding (map i)
  disjoint : ∀ i j, i ≠ j → Disjoint (range (map i)) (range (map j))

namespace SolidTori

variable {k : ℕ} (τ : SolidTori k)

/-- The open solid torus of one component. -/
def openPart (i : Fin k) : Set (EuclideanSpace ℝ (Fin 3)) :=
  τ.map i '' (univ ×ˢ ball 0 1)

/-- The open solid tori. -/
def openSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i, τ.openPart i

theorem isOpen_openPart (i : Fin k) : IsOpen (τ.openPart i) :=
  (τ.isOpenEmbedding i).isOpenMap _ (isOpen_univ.prod isOpen_ball)

theorem isOpen_openSet : IsOpen τ.openSet :=
  isOpen_iUnion τ.isOpen_openPart

theorem isCompact_closedPart (i : Fin k) : IsCompact (τ.map i '' (univ ×ˢ closedBall 0 1)) :=
  (isCompact_univ.prod (isCompact_closedBall _ _)).image (τ.isOpenEmbedding i).continuous

theorem isPreconnected_openPart (i : Fin k) : IsPreconnected (τ.openPart i) :=
  (isPreconnected_univ.prod (convex_ball (0 : ℂ) 1).isPreconnected).image _
    (τ.isOpenEmbedding i).continuous.continuousOn

theorem eq_of_mem_openPart {i j : Fin k} {x : EuclideanSpace ℝ (Fin 3)} (hi : x ∈ τ.openPart i)
    (hj : x ∈ τ.openPart j) : i = j :=
  by_contra fun h => disjoint_left.1 (τ.disjoint i j h) (image_subset_range _ _ hi)
    (image_subset_range _ _ hj)

theorem map_mem_openSet_iff {i : Fin k} {q : Circle × ℂ} :
    τ.map i q ∈ τ.openSet ↔ ‖q.2‖ < 1 := by
  constructor
  · intro h
    obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 h
    obtain rfl : i = j := by_contra fun hne =>
      disjoint_left.1 (τ.disjoint i j hne) (mem_range_self q) ⟨p, he⟩
    rw [← (τ.isOpenEmbedding i).injective he]
    exact mem_ball_zero_iff.1 hp.2
  · exact fun h => mem_iUnion.2 ⟨i, q, ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, rfl⟩

theorem closure_openPart (i : Fin k) :
    closure (τ.openPart i) = τ.map i '' (univ ×ˢ closedBall 0 1) := by
  refine Subset.antisymm (closure_minimal (image_mono (prod_mono le_rfl ball_subset_closedBall))
    (τ.isCompact_closedPart i).isClosed) ?_
  refine Subset.trans ?_ (image_closure_subset_closure_image (τ.isOpenEmbedding i).continuous)
  rw [closure_prod_eq, closure_univ, closure_ball _ one_ne_zero]

theorem closure_openSet : closure τ.openSet = ⋃ i, τ.map i '' (univ ×ˢ closedBall 0 1) := by
  rw [openSet, closure_iUnion_of_finite]
  simp only [closure_openPart]

theorem isCompact_closure_openSet : IsCompact (closure τ.openSet) :=
  τ.closure_openSet ▸ isCompact_iUnion τ.isCompact_closedPart

/-- The frontier consists of the tori. -/
theorem frontier_openSet : frontier τ.openSet = ⋃ i, τ.map i '' (univ ×ˢ sphere 0 1) := by
  rw [τ.isOpen_openSet.frontier_eq, closure_openSet]
  ext x
  simp only [mem_sdiff, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
    mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨⟨i, q, hq, rfl⟩, hn⟩
    exact ⟨i, q, hq.antisymm (not_lt.1 fun h => hn (τ.map_mem_openSet_iff.2 h)), rfl⟩
  · rintro ⟨i, q, hq, rfl⟩
    exact ⟨⟨i, q, hq.le, rfl⟩, fun h => (τ.map_mem_openSet_iff.1 h).ne hq⟩

theorem isPreconnected_torus (i : Fin k) : IsPreconnected (τ.map i '' (univ ×ˢ sphere 0 1)) := by
  refine IsPreconnected.image ?_ _ (τ.isOpenEmbedding i).continuous.continuousOn
  exact isPreconnected_univ.prod (isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank]; simp [Complex.finrank_real_complex]) _ _)

/-- Each component of the frontier is a torus. -/
theorem frontier_component {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ frontier τ.openSet) :
    Nonempty (connectedComponentIn (frontier τ.openSet) x ≃ₜ Circle × Circle) := by
  rw [frontier_openSet] at hx ⊢
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  have hcomp : connectedComponentIn (⋃ j, τ.map j '' (univ ×ˢ sphere 0 1)) x =
      τ.map i '' (univ ×ˢ sphere 0 1) := by
    refine Subset.antisymm ?_ ((τ.isPreconnected_torus i).subset_connectedComponentIn hi
      (subset_iUnion (fun j => τ.map j '' (univ ×ˢ sphere 0 1)) i))
    intro y hy
    by_contra hyi
    have hne := (isPreconnected_connectedComponentIn
      (F := ⋃ j, τ.map j '' (univ ×ˢ sphere 0 1)) (x := x)).subset_or_subset
      (u := range (τ.map i)) (v := ⋃ j ∈ ({i}ᶜ : Set (Fin k)), range (τ.map j))
      (τ.isOpenEmbedding i).isOpen_range
      (isOpen_biUnion fun j _ => (τ.isOpenEmbedding j).isOpen_range)
      (disjoint_iUnion₂_right.2 fun j hj => τ.disjoint i j (Ne.symm hj))
      ((connectedComponentIn_subset _ _).trans (iUnion_subset fun j => by
        refine (image_subset_range _ _).trans ?_
        by_cases hji : j = i
        · subst hji; exact subset_union_left
        · exact subset_union_of_subset_right
            (subset_biUnion_of_mem (u := fun j => range (τ.map j)) hji) _))
    rcases hne with h | h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
      obtain rfl : j = i := by_contra fun hji =>
        disjoint_left.1 (τ.disjoint j i hji) (image_subset_range _ _ hj) (h hy)
      exact hyi hj
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h (mem_connectedComponentIn hx))
      exact disjoint_left.1 (τ.disjoint i j (Ne.symm hj)) (image_subset_range _ _ hi) hxj
  rw [hcomp]
  exact ⟨((τ.isOpenEmbedding i).isEmbedding.homeomorphImage _).symm.trans
    (((Homeomorph.Set.prod _ _)).trans ((Homeomorph.Set.univ Circle).prodCongr
      (Homeomorph.setCongr (s := sphere (0 : ℂ) 1) (t := {z | z ∈ Submonoid.unitSphere ℂ}) rfl)))⟩

/-- The complement of the open solid tori is connected. -/
theorem isPreconnected_compl : IsPreconnected τ.openSetᶜ := by
  classical
  rw [isPreconnected_closed_iff]
  intro u v hu hv hcov hnu hnv
  by_contra hemp
  have hout : ∀ i, τ.map i '' (univ ×ˢ sphere 0 1) ⊆ τ.openSetᶜ := by
    rintro i _ ⟨q, hq, rfl⟩ h
    exact (τ.map_mem_openSet_iff.1 h).ne (mem_sphere_zero_iff_norm.1 hq.2)
  have hside : ∀ i,
      τ.map i '' (univ ×ˢ sphere 0 1) ⊆ u ∧ Disjoint (τ.map i '' (univ ×ˢ sphere 0 1)) v
      ∨ τ.map i '' (univ ×ˢ sphere 0 1) ⊆ v ∧
        Disjoint (τ.map i '' (univ ×ˢ sphere 0 1)) u := by
    intro i
    rcases (τ.map i '' (univ ×ˢ sphere 0 1) ∩ v).eq_empty_or_nonempty with h | hv'
    · exact Or.inl ⟨fun x hx => (hcov (hout i hx)).resolve_right fun hxv =>
        (h ▸ (⟨hx, hxv⟩ : x ∈ _ ∩ v) : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 3)))),
        disjoint_iff_inter_eq_empty.2 h⟩
    rcases (τ.map i '' (univ ×ˢ sphere 0 1) ∩ u).eq_empty_or_nonempty with h | hu'
    · exact Or.inr ⟨fun x hx => (hcov (hout i hx)).resolve_left fun hxu =>
        (h ▸ (⟨hx, hxu⟩ : x ∈ _ ∩ u) : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 3)))),
        disjoint_iff_inter_eq_empty.2 h⟩
    obtain ⟨x, hx, hxuv⟩ := (isPreconnected_closed_iff.1 (τ.isPreconnected_torus i)) u v hu hv
      ((hout i).trans hcov) hu' hv'
    exact absurd ⟨x, hout i hx, hxuv⟩ hemp
  let S : Set (Fin k) := {i | τ.map i '' (univ ×ˢ sphere 0 1) ⊆ u ∧
    Disjoint (τ.map i '' (univ ×ˢ sphere 0 1)) v}
  let K : Fin k → Set (EuclideanSpace ℝ (Fin 3)) := fun i => τ.map i '' (univ ×ˢ closedBall 0 1)
  have hK : ∀ i, IsClosed (K i) := fun i => (τ.isCompact_closedPart i).isClosed
  have hKout : ∀ i x, x ∈ K i → x ∈ τ.openSetᶜ → x ∈ τ.map i '' (univ ×ˢ sphere 0 1) := by
    rintro i _ ⟨q, hq, rfl⟩ hn
    exact ⟨q, ⟨hq.1, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hq.2).antisymm
      (not_lt.1 fun h => hn (τ.map_mem_openSet_iff.2 h)))⟩, rfl⟩
  have key := isPreconnected_closed_iff.1 (isPreconnected_univ (α := (EuclideanSpace ℝ (Fin 3))))
    (τ.openSetᶜ ∩ u ∪ ⋃ i ∈ S, K i) (τ.openSetᶜ ∩ v ∪ ⋃ i ∈ Sᶜ, K i)
    ((τ.isOpen_openSet.isClosed_compl.inter hu).union ((Set.toFinite S).isClosed_biUnion
      fun i _ => hK i))
    ((τ.isOpen_openSet.isClosed_compl.inter hv).union ((Set.toFinite Sᶜ).isClosed_biUnion
      fun i _ => hK i))
    (fun x _ => by
      by_cases hx : x ∈ τ.openSet
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        have hxK : x ∈ K i := image_mono (prod_mono le_rfl ball_subset_closedBall) hi
        by_cases hS : i ∈ S
        · exact Or.inl (Or.inr (mem_biUnion hS hxK))
        · exact Or.inr (Or.inr (mem_biUnion (show i ∈ Sᶜ from hS) hxK))
      · exact (hcov hx).imp (fun h => Or.inl ⟨hx, h⟩) fun h => Or.inl ⟨hx, h⟩)
    (hnu.mono fun x hx => ⟨mem_univ x, Or.inl hx⟩)
    (hnv.mono fun x hx => ⟨mem_univ x, Or.inl hx⟩)
  obtain ⟨x, -, hx⟩ := key
  rcases hx.1 with ⟨h1, h2⟩ | h <;> rcases hx.2 with ⟨h3, h4⟩ | h'
  · exact hemp ⟨x, h1, h2, h4⟩
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h'
    rcases hside i with h5 | h5
    · exact hi h5
    · exact disjoint_left.1 h5.2 (hKout i x hxi h1) h2
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 hi.2 (hKout i x hxi h3) h4
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h'
    obtain rfl : i = j := by_contra fun hne =>
      disjoint_left.1 (τ.disjoint i j hne) (image_subset_range _ _ hxi)
        (image_subset_range _ _ hxj)
    exact hj hi

/-- The complement of the open solid tori has charts in the half space. -/
theorem exists_chart (y : ↥τ.openSetᶜ) :
    ∃ Φ : OpenPartialHomeomorph ↥τ.openSetᶜ (EuclideanHalfSpace 3), y ∈ Φ.source := by
  by_cases hy : (y : (EuclideanSpace ℝ (Fin 3))) ∈ closure τ.openSet
  · rw [closure_openSet] at hy
    obtain ⟨i, ⟨t₀, w₀⟩, hw, hyw⟩ := mem_iUnion.1 hy
    have hw₀ : ‖w₀‖ = 1 := (mem_closedBall_zero_iff.1 hw.2).antisymm
      (not_lt.1 fun h => y.2 (hyw ▸ τ.map_mem_openSet_iff.2 h))
    let V : Set (closedBall (0 : ℂ) 1 × Circle) := {p | (p.1 : ℂ) ≠ 0}
    have hV : IsOpen V :=
      isOpen_compl_singleton.preimage (continuous_subtype_val.comp continuous_fst)
    let g : V → Circle × ℂ := fun p => (p.1.2, (p.1.1 : ℂ)⁻¹)
    have hgc : Continuous g :=
      Continuous.prodMk (by fun_prop) (Continuous.inv₀ (by fun_prop) fun p => p.2)
    have hg : IsEmbedding g := by
      have hh : ContinuousOn (fun q : Circle × ℂ => (q.2⁻¹, q.1)) {q | q.2 ≠ 0} :=
        (continuousOn_inv₀.comp continuous_snd.continuousOn fun q hq => hq).prodMk
          continuous_fst.continuousOn
      let g' : V → {q : Circle × ℂ | q.2 ≠ 0} := fun p => ⟨g p, inv_ne_zero p.2⟩
      have hcomp : (fun q : {q : Circle × ℂ | q.2 ≠ 0} => ((q : Circle × ℂ).2⁻¹,
          (q : Circle × ℂ).1)) ∘ g' =
          (Prod.map Subtype.val id) ∘ (Subtype.val : V → closedBall (0 : ℂ) 1 × Circle) := by
        funext p
        exact Prod.ext (inv_inv _) rfl
      have : IsEmbedding g' := by
        refine IsEmbedding.of_comp (hgc.subtype_mk _) hh.domRestrict ?_
        show IsEmbedding ((fun q : {q : Circle × ℂ | q.2 ≠ 0} => ((q : Circle × ℂ).2⁻¹,
          (q : Circle × ℂ).1)) ∘ g')
        rw [hcomp]
        exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
      exact IsEmbedding.subtypeVal.comp this
    have hge : ∀ p, 1 ≤ ‖(g p).2‖ := fun p => by
      show 1 ≤ ‖((p.1.1 : ℂ))⁻¹‖
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.2 p.2)).2 (mem_closedBall_zero_iff.1 p.1.1.2)
    let j : V → ↥τ.openSetᶜ := fun p =>
      ⟨τ.map i (g p), fun h => (τ.map_mem_openSet_iff.1 h).not_ge (hge p)⟩
    have hr : range j = Subtype.val ⁻¹' (τ.map i '' {q | q.2 ≠ 0}) := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨g p, inv_ne_zero p.2, rfl⟩
      · rintro ⟨q, hq0, hq⟩
        have hq1 : 1 ≤ ‖q.2‖ := not_lt.1 fun h => z.2 (hq ▸ τ.map_mem_openSet_iff.2 h)
        refine ⟨⟨(⟨q.2⁻¹, mem_closedBall_zero_iff.2 ?_⟩, q.1), inv_ne_zero hq0⟩, Subtype.ext ?_⟩
        · rw [norm_inv]; exact inv_le_one_of_one_le₀ hq1
        · show τ.map i (q.1, (q.2⁻¹)⁻¹) = z
          rw [inv_inv]; exact hq
    have hj : IsOpenEmbedding j :=
      ⟨IsEmbedding.of_comp (((τ.isOpenEmbedding i).continuous.comp hgc).subtype_mk _)
        continuous_subtype_val ((τ.isOpenEmbedding i).isEmbedding.comp hg),
        hr ▸ ((τ.isOpenEmbedding i).isOpenMap _ (isOpen_compl_singleton.preimage continuous_snd)
          ).preimage continuous_subtype_val⟩
    have hy' : y ∈ range j := hr ▸ ⟨(t₀, w₀), (norm_pos_iff.1 (hw₀ ▸ one_pos) : w₀ ≠ 0), hyw⟩
    obtain ⟨p, rfl⟩ := hy'
    obtain ⟨Φ, hΦ⟩ := ((TopManifold.isTopologicalManifold_complexClosedBall.prod_one
      TopManifold.isTopologicalManifold_circle).of_isOpen hV).exists_halfSpace_chart p
    have : Nonempty V := ⟨p⟩
    refine ⟨(hj.toOpenPartialHomeomorph _).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨mem_range_self p, ?_⟩
    rw [mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact hΦ
  · have hsub : (closure τ.openSet)ᶜ ⊆ τ.openSetᶜ := compl_subset_compl.2 subset_closure
    have hU : IsOpen (closure τ.openSet)ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨Φ, hΦ⟩ := ((TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace (n := 3)
      (X := EuclideanSpace ℝ (Fin 3))).of_isOpen hU).exists_halfSpace_chart ⟨y.1, hy⟩
    have : Nonempty ↥(closure τ.openSet)ᶜ := ⟨⟨(y : (EuclideanSpace ℝ (Fin 3))), hy⟩⟩
    have hf := IsOpenEmbedding.inclusion hsub (hU.preimage continuous_subtype_val)
    refine ⟨(hf.toOpenPartialHomeomorph _).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨⟨⟨(y : (EuclideanSpace ℝ (Fin 3))), hy⟩, rfl⟩, ?_⟩
    rw [mem_preimage, show y = inclusion hsub ⟨(y : (EuclideanSpace ℝ (Fin 3))), hy⟩ from rfl,
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact hΦ

end SolidTori

/-- `M` is carried by a homeomorphism of the sphere onto the complement of open solid tori, each
solid torus being kept in itself and infinity going into one of them. -/
structure IsSphereExterior {k : ℕ} (τ : SolidTori k) (M : Set (EuclideanSpace ℝ (Fin 3)))
    (e : OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 3))) : Prop where
  mem_iff : ∀ x, x ∈ M ↔ e ↑x ∉ OnePoint.some '' τ.openSet
  infty_mem : e ∞ ∈ OnePoint.some '' τ.openSet
  keep : ∀ i, ∀ x ∈ τ.openPart i, e ↑x ∈ OnePoint.some '' τ.openPart i

namespace IsSphereExterior

/-- Components of a set of space and of its copy in the sphere. -/
theorem connectedComponentIn_image_coe {X : Type*} [TopologicalSpace X] {S : Set X} {x : X}
    (hx : x ∈ S) : connectedComponentIn (OnePoint.some '' S) ↑x =
      OnePoint.some '' connectedComponentIn S x := by
  refine Subset.antisymm ?_ ((isPreconnected_connectedComponentIn.image _
    OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hx))
      (image_mono (connectedComponentIn_subset _ _)))
  intro p hp
  obtain ⟨z, hz, rfl⟩ := connectedComponentIn_subset _ _ hp
  refine mem_image_of_mem _ ?_
  have hpre : IsPreconnected (OnePoint.some ⁻¹' connectedComponentIn (OnePoint.some '' S)
      (↑x : OnePoint X)) :=
    isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective
      OnePoint.isOpenEmbedding_coe.isOpenMap
      ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))
  exact hpre.subset_connectedComponentIn (mem_connectedComponentIn (mem_image_of_mem _ hx))
    (fun w hw => OnePoint.coe_injective.mem_set_image.1 (connectedComponentIn_subset _ _ hw)) hp

variable {k : ℕ} {τ : SolidTori k} {M : Set (EuclideanSpace ℝ (Fin 3))}
  {e : OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 3))}

theorem coe_image (h : IsSphereExterior τ M e) :
    OnePoint.some '' M = e ⁻¹' (OnePoint.some '' τ.openSet)ᶜ := by
  ext p
  induction p using OnePoint.rec with
  | infty => exact iff_of_false OnePoint.infty_notMem_image_coe fun hp => hp h.infty_mem
  | coe x => rw [OnePoint.coe_injective.mem_set_image, h.mem_iff]; rfl

/-- The exterior is compact. -/
theorem isCompact (h : IsSphereExterior τ M e) : IsCompact M := by
  rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff, h.coe_image]
  exact ((OnePoint.isOpen_image_coe.2 τ.isOpen_openSet).isClosed_compl.preimage
    e.continuous).isCompact

/-- The frontier corresponds to the tori. -/
theorem coe_image_frontier (h : IsSphereExterior τ M e) :
    OnePoint.some '' frontier M = e ⁻¹' (OnePoint.some '' frontier τ.openSet) := by
  have hcl : closure (OnePoint.some '' τ.openSet) = OnePoint.some '' closure τ.openSet :=
    Subset.antisymm (closure_minimal (image_mono subset_closure)
      ((τ.isCompact_closure_openSet.image OnePoint.continuous_coe).isClosed))
      (image_closure_subset_closure_image OnePoint.continuous_coe)
  have hM : IsClosed (OnePoint.some '' M) :=
    (h.isCompact.image OnePoint.continuous_coe).isClosed
  have hint : interior (OnePoint.some '' M) = OnePoint.some '' interior M :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap.image_interior_subset M).antisymm' <| by
      rintro p hp
      obtain ⟨x, hx, rfl⟩ := interior_subset hp
      exact ⟨x, interior_maximal (s := M) (t := OnePoint.some ⁻¹' interior (OnePoint.some '' M))
        (fun y hy => OnePoint.coe_injective.mem_set_image.1 (interior_subset hy))
        (isOpen_interior.preimage OnePoint.continuous_coe) hp, rfl⟩
  rw [frontier, h.isCompact.isClosed.closure_eq, image_sdiff OnePoint.coe_injective, ← hint,
    ← hM.closure_eq, hM.closure_eq, h.coe_image, ← e.preimage_interior, interior_compl,
    ← preimage_sdiff, compl_sdiff_compl, hcl, τ.isOpen_openSet.frontier_eq,
    image_sdiff OnePoint.coe_injective]

/-- The finite points of the complement of the open tori, taken into the exterior. -/
theorem exists_isOpenEmbedding (h : IsSphereExterior τ M e) :
    ∃ g : ↥τ.openSetᶜ → M, IsOpenEmbedding g ∧ (∀ y, e ↑(g y).1 = ↑y.1) ∧
      ∀ x : M, x ∈ range g ↔ e ↑x.1 ≠ ∞ := by
  have hex : ∀ y : ↥τ.openSetᶜ, ∃ x : M, e.symm ↑(y : (EuclideanSpace ℝ (Fin 3))) = ↑x.1 := by
    intro y
    have : e.symm ↑(y : (EuclideanSpace ℝ (Fin 3))) ∈ OnePoint.some '' M := by
      rw [h.coe_image, mem_preimage, e.apply_symm_apply, mem_compl_iff,
        OnePoint.coe_injective.mem_set_image]
      exact y.2
    obtain ⟨x, hx, hxy⟩ := this
    exact ⟨⟨x, hx⟩, hxy.symm⟩
  choose g hg using hex
  have hge : ∀ y, e ↑(g y).1 = ↑y.1 := fun y => by rw [← hg, e.apply_symm_apply]
  have hcomp : (fun x : M => (↑x.1 : OnePoint (EuclideanSpace ℝ (Fin 3)))) ∘ g =
      e.symm ∘ OnePoint.some ∘ Subtype.val := funext fun y => (hg y).symm
  have hM : IsEmbedding fun x : M => (↑x.1 : OnePoint (EuclideanSpace ℝ (Fin 3))) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
  have hemb : IsEmbedding g := by
    refine IsEmbedding.of_comp (hM.continuous_iff.2 ?_) hM.continuous ?_
    · rw [hcomp]
      exact e.symm.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val)
    · rw [hcomp]
      exact e.symm.isEmbedding.comp
        (OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal)
  have hrange : ∀ x : M, x ∈ range g ↔ e ↑x.1 ≠ ∞ := by
    intro x
    refine ⟨fun ⟨y, hy⟩ => hy ▸ hge y ▸ OnePoint.coe_ne_infty _, fun hx => ?_⟩
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hx
    have hyO : y ∈ τ.openSetᶜ := fun hyO => (h.mem_iff x.1).1 x.2 (hy ▸ mem_image_of_mem _ hyO)
    exact ⟨⟨y, hyO⟩, Subtype.ext (OnePoint.coe_injective ((hg _).symm.trans (by
      rw [show (⟨y, hyO⟩ : ↥τ.openSetᶜ).1 = y from rfl, hy, e.symm_apply_apply])))⟩
  refine ⟨g, ⟨hemb, ?_⟩, hge, hrange⟩
  have : range g = (fun x : M => e ↑x.1) ⁻¹' {∞}ᶜ := Set.ext hrange
  rw [this]
  exact isClosed_singleton.isOpen_compl.preimage
    (e.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val))

/-- The point over infinity is interior. -/
theorem mem_interior_of_eq_infty (h : IsSphereExterior τ M e) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ M) (he : e ↑x = ∞) : x ∈ interior M := by
  by_contra hi
  have : (↑x : OnePoint (EuclideanSpace ℝ (Fin 3))) ∈ OnePoint.some '' frontier M :=
    mem_image_of_mem _ ⟨subset_closure hx, hi⟩
  rw [h.coe_image_frontier, mem_preimage, he] at this
  exact OnePoint.infty_notMem_image_coe this

/-- **The exterior is a manifold.** -/
theorem isTopologicalManifold (h : IsSphereExterior τ M e) :
    TopManifold.IsTopologicalManifold 3 M := by
  obtain ⟨g, hg, hge, hrange⟩ := h.exists_isOpenEmbedding
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_
  by_cases hx : x ∈ range g
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨Φ, hΦ⟩ := τ.exists_chart y
    have : Nonempty ↥τ.openSetᶜ := ⟨y⟩
    refine ⟨(hg.toOpenPartialHomeomorph g).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨mem_range_self y, ?_⟩
    rw [mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact hΦ
  · have hi := h.mem_interior_of_eq_infty x.2 (not_not.1 ((hrange x).not.1 hx))
    have hsub : interior M ⊆ M := interior_subset
    have hf := IsOpenEmbedding.inclusion hsub (isOpen_interior.preimage continuous_subtype_val)
    obtain ⟨Φ, hΦ⟩ := ((TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace (n := 3)
      (X := EuclideanSpace ℝ (Fin 3))).of_isOpen (isOpen_interior (s := M))).exists_halfSpace_chart
      ⟨x.1, hi⟩
    have : Nonempty (interior M) := ⟨⟨x.1, hi⟩⟩
    refine ⟨(hf.toOpenPartialHomeomorph _).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨⟨⟨x.1, hi⟩, rfl⟩, ?_⟩
    rw [mem_preimage, show x = inclusion hsub ⟨x.1, hi⟩ from rfl,
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact hΦ

/-- The exterior is connected. -/
theorem isConnected (h : IsSphereExterior τ M e) : IsConnected M := by
  obtain ⟨g, hg, hge, hrange⟩ := h.exists_isOpenEmbedding
  obtain ⟨y₀, hy₀⟩ : (τ.openSetᶜ).Nonempty := by
    by_contra hne
    exact noncompact_univ (EuclideanSpace ℝ (Fin 3))
      (τ.isCompact_closure_openSet.of_isClosed_subset isClosed_univ
      fun x _ => subset_closure (not_not.1 fun hx => hne ⟨x, hx⟩))
  have : PreconnectedSpace ↥τ.openSetᶜ :=
    isPreconnected_iff_preconnectedSpace.1 τ.isPreconnected_compl
  have hpre : IsPreconnected (range g) := isPreconnected_range hg.continuous
  have hdense : closure (range g) = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ range g
    · exact subset_closure hx
    have hxe := not_not.1 ((hrange x).not.1 hx)
    refine mem_closure_iff.2 fun U hU hxU => ?_
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨z, hz, hzx⟩ := (dense_compl_singleton x.1).exists_mem_open
      (hW.inter isOpen_interior) ⟨x.1, hxU, h.mem_interior_of_eq_infty x.2 hxe⟩
    exact ⟨⟨z, interior_subset hzx.2⟩, hzx.1, (hrange _).2 fun he => hz
      (OnePoint.coe_injective (e.injective (he.trans hxe.symm)))⟩
  refine ⟨⟨(g ⟨y₀, hy₀⟩).1, (g _).2⟩, isPreconnected_iff_preconnectedSpace.2 ⟨?_⟩⟩
  exact hdense ▸ hpre.closure

/-- The components of the frontier are tori. -/
theorem frontier_tori (h : IsSphereExterior τ M e) :
    ∀ x ∈ frontier M, Nonempty (connectedComponentIn (frontier M) x ≃ₜ Circle × Circle) := by
  intro x hx
  have hxe : e ↑x ∈ OnePoint.some '' frontier τ.openSet :=
    h.coe_image_frontier.subset (mem_image_of_mem _ hx)
  obtain ⟨y, hy, hye⟩ := hxe
  obtain ⟨Θ⟩ := τ.frontier_component hy
  obtain ⟨T⟩ : Nonempty (connectedComponentIn (OnePoint.some '' frontier M) ↑x ≃ₜ
      connectedComponentIn (OnePoint.some '' frontier τ.openSet) ↑y) := by
    have hx' : (↑x : OnePoint (EuclideanSpace ℝ (Fin 3))) ∈
        e ⁻¹' (OnePoint.some '' frontier τ.openSet) :=
      h.coe_image_frontier.subset (mem_image_of_mem _ hx)
    rw [h.coe_image_frontier, hye]
    have himg : e '' connectedComponentIn (e ⁻¹' (OnePoint.some '' frontier τ.openSet)) ↑x =
        connectedComponentIn (OnePoint.some '' frontier τ.openSet) (e ↑x) := by
      rw [e.image_connectedComponentIn hx', image_preimage_eq _ e.surjective]
    exact ⟨(e.image _).trans (Homeomorph.setCongr himg)⟩
  rw [connectedComponentIn_image_coe hx, connectedComponentIn_image_coe hy] at T
  exact ⟨(OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _).trans
    (T.trans ((OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _).symm.trans Θ))⟩

/-- **The exterior of unsplit polygons is irreducible.** -/
theorem isIrreducible (h : IsSphereExterior τ M e) {m : ℕ}
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} (hcore : ∀ i, polyCurve v i 0 ∈ τ.openPart i)
    (hoff : ∀ i t, polyCurve v i t ∈ τ.openSet) (hu : IsUnsplit v) :
    Manifold3.IsIrreducible M := by
  intro c hc
  have hcE : IsOpenEmbedding fun q => (c q).1 := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    exact Manifold3.isOpenEmbedding_of_continuous_of_injective (F := (EuclideanSpace ℝ (Fin 3))) rfl
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩)
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective)
  obtain ⟨f, hf, hfo, hfS⟩ := Manifold3.exists_ball_of_bicollar_euclidean hcE
  have hsub : range f ⊆ M := by
    by_contra hsub
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := not_subset.1 hsub
    have hf' : IsEmbedding (OnePoint.some ∘ f) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.comp hf
    have hfo' : IsOpen ((OnePoint.some ∘ f) '' {x | ‖(x : (EuclideanSpace ℝ (Fin 3)))‖ < 1}) := by
      rw [image_comp]; exact OnePoint.isOpen_image_coe.2 hfo
    have hside : ∀ i, e ⁻¹' (OnePoint.some '' τ.openPart i) ⊆
        (OnePoint.some ∘ f) '' {x | ‖(x : (EuclideanSpace ℝ (Fin 3)))‖ < 1} ∨
        Disjoint (e ⁻¹' (OnePoint.some '' τ.openPart i)) (range (OnePoint.some ∘ f)) := by
      intro i
      refine Manifold3.subset_image_or_disjoint_range hf' hfo'
        (e.isPreconnected_preimage.2
          ((τ.isPreconnected_openPart i).image _ OnePoint.continuous_coe.continuousOn)) ?_
      rw [image_comp, hfS, disjoint_left]
      rintro p hp ⟨_, ⟨s, rfl⟩, rfl⟩
      exact (h.mem_iff _).1 (c (s, 0)).2 (image_mono (subset_iUnion _ i) hp)
    obtain ⟨i₀, hi₀⟩ : ∃ i, e ∞ ∈ OnePoint.some '' τ.openPart i := by
      obtain ⟨y, hy, hye⟩ := h.infty_mem
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact ⟨i, y, hi, hye⟩
    obtain ⟨i, hi⟩ : ∃ i, e ↑(f z) ∈ OnePoint.some '' τ.openPart i := by
      obtain ⟨y, hy, hye⟩ := not_not.1 ((h.mem_iff _).not.1 hz)
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact ⟨i, y, hi, hye⟩
    have hin : (↑(polyCurve v i 0) : OnePoint (EuclideanSpace ℝ (Fin 3))) ∈
        (OnePoint.some ∘ f) '' {x | ‖(x : (EuclideanSpace ℝ (Fin 3)))‖ < 1} :=
      ((hside i).resolve_right fun hd => disjoint_left.1 hd hi ⟨z, rfl⟩)
        (h.keep i _ (hcore i))
    have hout : (↑(polyCurve v i₀ 0) : OnePoint (EuclideanSpace ℝ (Fin 3))) ∉
        range (OnePoint.some ∘ f) := by
      refine disjoint_left.1 ((hside i₀).resolve_left fun hs => ?_) (h.keep i₀ _ (hcore i₀))
      obtain ⟨x, -, hx⟩ := hs hi₀
      exact OnePoint.coe_ne_infty _ hx
    rw [image_comp, OnePoint.coe_injective.mem_set_image] at hin
    rw [range_comp, OnePoint.coe_injective.mem_set_image] at hout
    have hS : ∀ j, ∀ x ∈ range (fun y => (c (y, 0)).1), ∀ t, polyCurve v j t ≠ x := by
      rintro j _ ⟨s, rfl⟩ t he
      obtain ⟨i', hi'⟩ := mem_iUnion.1 (hoff j t)
      have hk := image_mono (subset_iUnion τ.openPart i') (h.keep i' _ hi')
      rw [show polyCurve v j t = (c (s, 0)).1 from he] at hk
      exact (h.mem_iff _).1 (c (s, 0)).2 hk
    have hconn := hu _ hcE hS i₀ i
    have hD : connectedComponentIn (range fun y => (c (y, 0)).1)ᶜ (polyCurve v i₀ 0) ⊆
        (range f)ᶜ := by
      rcases Manifold3.subset_image_or_disjoint_range hf hfo isPreconnected_connectedComponentIn
        (by rw [hfS]; exact disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx)
        with hs | hd
      · have hmem : polyCurve v i₀ 0 ∈ connectedComponentIn
            (range fun y => (c (y, 0)).1)ᶜ (polyCurve v i₀ 0) :=
          mem_connectedComponentIn fun hx => hS i₀ _ hx 0 rfl
        exact absurd (image_subset_range _ _ (hs hmem)) hout
      · exact fun x hx => disjoint_left.1 hd hx
    exact hD hconn (image_subset_range _ _ hin)
  refine ⟨fun x => ⟨f x, hsub ⟨x, rfl⟩⟩, IsEmbedding.of_comp (hf.continuous.subtype_mk _)
    continuous_subtype_val hf, ?_, ?_⟩
  · convert hfo.preimage (continuous_subtype_val (p := (· ∈ M))) using 1
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, congrArg Subtype.val hxy⟩,
      fun ⟨x, hx, hxy⟩ => ⟨x, hx, Subtype.ext hxy⟩⟩
  · apply Subtype.val_injective.image_injective
    rw [← image_comp, ← range_comp]
    exact hfS

end IsSphereExterior

end LowDimensionalTopology.Tower
