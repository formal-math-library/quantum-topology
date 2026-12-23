/-
Corner arcs of marked surfaces cut off no half disc.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc.HalfDisc
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc.Puncture
import Canon.Other.Proofs.Lemmas.Skein.MarkedCapping.ExtraMarks

/-!
# Corner arcs of marked surfaces cut off no half disc

A marked surface may have boundary circles without marked points. With one more marked point on each
of them its punctured surface is a punctured bordered surface. The corner arcs at a marked point and
the half discs that they might cut off stay the same, as they do not meet these circles.

## Main results

* `Links5.exists_marks`: the additional marked points.
* `Links5.not_isTrivialArc_of_isOrientedCorner`: the corner arcs of a marked surface cut off no half
  disc.
-/

noncomputable section

open Set Function Skein
open Canon.Skein (IsCornerChart)
open scoped Manifold ContDiff

namespace Links5

variable {S : Canon.MarkedSurface} {p : S.carrier} {φ : EuclideanHalfSpace 2 → S.carrier}
  {ψ : EuclideanHalfSpace 2 → S.punctured}

/-- More marked points, one on each boundary circle without marked points. -/
theorem exists_marks (S : Canon.MarkedSurface) : ∃ M : Finset S.carrier, S.marked ⊆ M ∧
    (∀ x ∈ M, x ∉ S.marked → x ∈ S.boundary ∧
      Disjoint (S.marked : Set S.carrier) (connectedComponentIn S.boundary x)) ∧
    ∀ y ∈ S.boundary, ∃ q ∈ M, q ∈ connectedComponentIn S.boundary y := by
  classical
  obtain ⟨N, hN, hb⟩ : ∃ N : Finset S.carrier, (∀ q ∈ N, q ∈ S.boundary) ∧
      ∀ y ∈ S.boundary, ∃ q ∈ N, q ∈ connectedComponentIn S.boundary y := by
    have := S.finite_boundaryCircles.fintype
    choose q hq hC using
      fun C : {C | ∃ x ∈ S.boundary, C = connectedComponentIn S.boundary x} => C.2
    refine ⟨Finset.univ.image q, fun x hx => ?_, fun y hy => ⟨q ⟨_, y, hy, rfl⟩, by simp,
      (hC ⟨_, y, hy, rfl⟩).superset (mem_connectedComponentIn (hq _))⟩⟩
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hx
    exact hq C
  refine ⟨S.marked ∪ N.filter fun q => Disjoint (S.marked : Set S.carrier)
    (connectedComponentIn S.boundary q), Finset.subset_union_left, fun x hx hxS => ?_,
    fun y hy => ?_⟩
  · have := Finset.mem_filter.1 ((Finset.mem_union.1 hx).resolve_left hxS)
    exact ⟨hN x this.1, this.2⟩
  · by_cases hd : Disjoint (S.marked : Set S.carrier) (connectedComponentIn S.boundary y)
    · obtain ⟨q, hq, hqy⟩ := hb y hy
      exact ⟨q, Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨hq, by rwa [← connectedComponentIn_eq hqy]⟩), hqy⟩
    · obtain ⟨q, hq, hqy⟩ := Set.not_disjoint_iff.1 hd
      exact ⟨q, Finset.mem_union_left _ hq, hqy⟩

/-- A map of the half plane sends the boundary line to one component of the boundary. -/
theorem mem_connectedComponentIn_of_boundary {K : Type*} [TopologicalSpace K] {B : Set K}
    {g : EuclideanHalfSpace 2 → K} (hg : Continuous g) (hb : ∀ x, x.1 0 = 0 → g x ∈ B)
    {x y : EuclideanHalfSpace 2} (hx : x.1 0 = 0) (hy : y.1 0 = 0) :
    g x ∈ connectedComponentIn B (g y) := by
  have hpre : IsPreconnected (range fun s : ℝ => g (halfPlanePt 0 s)) := isPreconnected_range
    (hg.comp (continuous_halfPlanePt.comp (continuous_const.prodMk continuous_id)))
  have hm : ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → g z ∈ range fun s : ℝ => g (halfPlanePt 0 s) :=
    fun z hz => ⟨z.1 1, congrArg g (eq_halfPlanePt_zero hz rfl).symm⟩
  refine hpre.subset_connectedComponentIn (hm y hy) ?_ (hm x hx)
  rintro _ ⟨s, rfl⟩
  exact hb _ (by rw [halfPlanePt_val_zero, max_self])

/-- The surface with the marked points `M`. -/
abbrev withMarks (S : Canon.MarkedSurface) (M : Finset S.carrier) : Canon.MarkedSurface where
  carrier := S.carrier
  orientation := S.orientation
  marked := M

variable {M : Finset S.carrier}

/-- The inclusion of the surface with more punctures. -/
def puncturedInclusion (hM : S.marked ⊆ M) (z : (withMarks S M).punctured) : S.punctured :=
  ⟨z.1, fun h => z.2 (hM h)⟩

/-- The inclusion of the surface with more punctures is a marked embedding. -/
theorem isMarkedEmbedding_puncturedInclusion (hM : S.marked ⊆ M) :
    IsMarkedEmbedding (puncturedOrientation (withMarks S M)) (puncturedOrientation S) ∅ ∅
      (puncturedInclusion hM) := by
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (puncturedInclusion hM) :=
    Manifold.contMDiff_opens_iff.2 contMDiff_subtype_val
  exact ⟨hs, fun x y h => Subtype.ext (congrArg Subtype.val h :),
    fun z => (preserves_subtypeVal S (puncturedInclusion hM z)).of_comp_left
      (preserves_subtypeVal (withMarks S M) z)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hs.mdifferentiableAt (by simp)), fun z hz =>
        ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
          (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (x := z).1 hz),
    fun _ h => h.elim, fun _ h => h.elim⟩

/-- A corner arc of the punctured surface is one of the surface with more punctures. -/
theorem exists_isOrientedCorner_withMarks (hM : S.marked ⊆ M)
    (hψ : IsOrientedCorner (puncturedOrientation S) ψ)
    (h : ∀ x ≠ 0, (ψ x : S.carrier) ∈ (withMarks S M).punctured) :
    ∃ ψ' : EuclideanHalfSpace 2 → (withMarks S M).punctured,
      IsOrientedCorner (puncturedOrientation (withMarks S M)) ψ' ∧
        ∀ x ≠ 0, (ψ' x : S.carrier) = ψ x := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hψ
  obtain ⟨ψ', e, d₁, d₂, d₃, d₄⟩ := exists_opensChart (preserves_subtypeVal (withMarks S M))
    (g := fun x => (ψ x : S.carrier)) h (contMDiff_subtype_val.comp_contMDiffOn h₁)
    (fun x hx => (preserves_subtypeVal S (ψ x)).comp (h₂ x hx)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (((h₁ x hx).contMDiffAt (isOpen_compl_zero.mem_nhds hx)).mdifferentiableAt (by simp)))
    (Topology.IsEmbedding.subtypeVal.comp h₃.isEmbedding)
    (by
      convert h₃.isClosed_range.preimage
        (isMarkedEmbedding_puncturedInclusion hM).contMDiff.continuous using 1
      ext z
      exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, Subtype.ext e⟩,
        fun ⟨x, e⟩ => ⟨x, x.2, congrArg Subtype.val e⟩⟩) fun x hx =>
      (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val).symm.trans (h₄ x hx)
  refine ⟨ψ', ⟨d₁, d₂, d₃, d₄, fun ⟨φ, hφ, e'⟩ => h₅ ⟨_, hφ.mapEmbedding
    (isMarkedEmbedding_puncturedInclusion hM), ?_⟩⟩, e⟩
  rw [image_comp, e', ← image_comp]
  exact image_congr fun x hx => Subtype.ext (e x (PuncturedBoundary.ne_zero_of_mem_cornerCurve hx))

/-- A half disc of the punctured surface is one of the surface with more punctures. -/
theorem isTrivialArc_withMarks {ψ₀ : EuclideanHalfSpace 2 → S.punctured} (hc : Continuous ψ₀)
    (hi : InjOn ψ₀ standardHalfDisc) (hb : ∀ x, ψ₀ x ∈ (𝓡∂ 2).boundary S.punctured ↔ x.1 0 = 0)
    (h : ∀ x, (ψ₀ x : S.carrier) ∈ (withMarks S M).punctured) {β : Set (withMarks S M).punctured}
    (hβ : Subtype.val '' (ψ₀ '' cornerCurve) = Subtype.val '' β) : IsTrivialArc (𝓡∂ 2) β := by
  refine ⟨fun x => ⟨ψ₀ x, h x⟩, (continuous_subtype_val.comp hc).subtype_mk _,
    fun x hx y hy e => hi hx hy (Subtype.ext (congrArg Subtype.val e :)), fun x => ?_,
    Subtype.val_injective.image_injective (Eq.trans ?_ hβ)⟩
  · have h1 := ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (I := 𝓡∂ 2) (x := ψ₀ x)
    have h2 := ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (I := 𝓡∂ 2)
      (x := (⟨ψ₀ x, h x⟩ : (withMarks S M).punctured))
    exact (h2.trans h1.symm).trans (hb x)
  · rw [← image_comp, ← image_comp]
    rfl

/-- The boundary line of a chart at a marked point lies on one boundary circle. -/
theorem mem_connectedComponentIn_chart (hφ : IsCornerChart S p φ) {x : EuclideanHalfSpace 2}
    (hx : φ x ∈ S.boundary) : p ∈ connectedComponentIn S.boundary (φ x) := by
  have hO := isOrientedHalfDisc_cornerChart hφ
  have h := mem_connectedComponentIn_of_boundary hφ.chart.1.continuous
    (fun x hx => (hO.2.2.2 x).2 hx) (x := 0) rfl ((hO.2.2.2 x).1 hx)
  rwa [cornerChart_zero hφ] at h

/-- A boundary ray of a corner that meets the boundary line of a chart at a marked point lies on the
boundary circle of this point. -/
theorem mem_connectedComponentIn_ray (hψ : IsOrientedCorner (puncturedOrientation S) ψ)
    (hφ : IsCornerChart S p φ) {J : Set ℝ} {s t u : ℝ} (hJ : IsPreconnected J) (h0 : (0 : ℝ) ∉ J)
    (hs : s ∈ J) (ht : t ∈ J) (e : (ψ (halfPlanePt 0 t) : S.carrier) = φ (halfPlanePt 0 u)) :
    p ∈ connectedComponentIn S.boundary (ψ (halfPlanePt 0 s) : S.carrier) := by
  have hval : ∀ z ∈ (𝓡∂ 2).boundary S.punctured, (z : S.carrier) ∈ S.boundary := fun z hz =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hz
  have hb : ∀ s ∈ J, ψ (halfPlanePt 0 s) ∈ (𝓡∂ 2).boundary S.punctured := fun s hs =>
    (hψ.2.2.2.1 _ (halfPlanePt_zero_ne_zero fun h => h0 (h ▸ hs))).2
      (by rw [halfPlanePt_val_zero, max_self])
  have hm := (isPreconnected_connectedComponentIn.image Subtype.val
    continuous_subtype_val.continuousOn).subset_connectedComponentIn (F := S.boundary)
    (mem_image_of_mem _ (mem_connectedComponentIn (hb s hs)))
    (image_subset_iff.2 fun z hz => hval z (connectedComponentIn_subset _ _ hz))
    (mem_image_of_mem _ ((hψ.connectedComponentIn_boundary_eq hJ h0 hs ht).superset
      (mem_connectedComponentIn (hb t ht))))
  rw [connectedComponentIn_eq hm, e]
  exact mem_connectedComponentIn_chart hφ (e ▸ hval _ (hb t ht))

/-- A half disc that a corner arc cuts off meets the boundary in the circle of the corner. -/
theorem mem_connectedComponentIn_halfDisc (hφ : IsCornerChart S p φ)
    {ψ₀ : EuclideanHalfSpace 2 → S.punctured} (hc : Continuous ψ₀)
    (hb : ∀ x, ψ₀ x ∈ (𝓡∂ 2).boundary S.punctured ↔ x.1 0 = 0)
    (h : Subtype.val '' (ψ₀ '' cornerCurve) = φ '' cornerCurve) {x : EuclideanHalfSpace 2}
    (hx : (ψ₀ x : S.carrier) ∈ S.boundary) :
    p ∈ connectedComponentIn S.boundary (ψ₀ x : S.carrier) := by
  have hb' : ∀ x, (ψ₀ x : S.carrier) ∈ S.boundary ↔ x.1 0 = 0 := fun x =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.symm.trans (hb x)
  obtain ⟨_, ⟨u, -, rfl⟩, e⟩ := h.superset (mem_image_of_mem φ
    (show halfPlanePt 0 1 ∈ cornerCurve from by
      show 4 * (halfPlanePt 0 1).1 0 = 1 - (halfPlanePt 0 1).1 1 ^ 2
      rw [halfPlanePt_val_zero, halfPlanePt_val_one]
      norm_num))
  have hu : (ψ₀ u : S.carrier) ∈ S.boundary := by
    rw [e]
    exact ((isOrientedHalfDisc_cornerChart hφ).2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
  have h1 := mem_connectedComponentIn_of_boundary (g := fun x => (ψ₀ x : S.carrier))
    (continuous_subtype_val.comp hc) (fun x hx => (hb' x).2 hx) ((hb' u).1 hu) ((hb' x).1 hx)
  rw [connectedComponentIn_eq h1, e]
  rw [e] at hu
  exact mem_connectedComponentIn_chart hφ hu

/-- **Corner arcs of marked surfaces cut off no half disc.** -/
theorem not_isTrivialArc_of_isOrientedCorner (hψ : IsOrientedCorner (puncturedOrientation S) ψ)
    (hb : ∀ s ≠ 0, p ∈ connectedComponentIn S.boundary (ψ (halfPlanePt 0 s) : S.carrier))
    (hφ : IsCornerChart S p φ) {x y : EuclideanHalfSpace 2} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : (ψ x : S.carrier) = φ y) {α : Set S.punctured}
    (hα : Subtype.val '' α = φ '' cornerCurve) : ¬IsTrivialArc (𝓡∂ 2) α := by
  rintro ⟨ψ₀, hc, hi, hb₀, rfl⟩
  obtain ⟨M, hM, hMS, hMb⟩ := exists_marks S
  have hM' : ∀ z : S.punctured, ((z : S.carrier) ∈ S.boundary →
      p ∈ connectedComponentIn S.boundary (z : S.carrier)) →
        (z : S.carrier) ∈ (withMarks S M).punctured := fun z hz hzM => by
    obtain ⟨h1, h2⟩ := hMS z hzM z.2
    exact Set.disjoint_left.1 h2 hφ.mem (hz h1)
  have hφ' : IsCornerChart (withMarks S M) p φ := ⟨hM hφ.mem, hφ.chart, hφ.origin, fun x hx =>
    of_not_not fun h => hM' ⟨φ x, fun h' => h (hφ.isolated x h')⟩
      (mem_connectedComponentIn_chart hφ) hx⟩
  obtain ⟨χ, hχ, c1, -, c3, c4⟩ := exists_puncturedChart hφ'
  obtain ⟨ψ', hψ', e⟩ := exists_isOrientedCorner_withMarks hM hψ fun x hx =>
    hM' (ψ x) fun hxb => by
      have h0 := (hψ.2.2.2.1 x hx).1
        (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 hxb)
      rw [eq_halfPlanePt_zero h0 rfl]
      exact hb _ fun h => hx (PuncturedHalfPlane.ext_val h0 h)
  have hβ : (Subtype.val '' (χ '' cornerCurve) : Set S.carrier) = φ '' cornerCurve := by
    rw [← image_comp]
    exact image_congr fun x hx => hχ x (PuncturedBoundary.ne_zero_of_mem_cornerCurve hx)
  have hT : Surface.IsPuncturedBordered (puncturedOrientation (withMarks S M)) :=
    isPuncturedBordered_punctured ⟨⟨p, hM hφ.mem⟩, hMb⟩
  exact not_isTrivialArc_of_isPuncturedBordered hT hψ' ⟨c1.continuousOn, c3, c4⟩ hx hy
    (Subtype.ext ((e x hx).trans (hxy.trans (hχ y hy).symm)))
    (isTrivialArc_withMarks hc hi hb₀
      (fun x => hM' _ (mem_connectedComponentIn_halfDisc hφ hc hb₀ hα)) (hα.trans hβ.symm))

end Links5
