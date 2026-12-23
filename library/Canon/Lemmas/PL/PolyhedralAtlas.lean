import Canon.Lemmas.Links2.PiecewiseLinear.Chart
import Canon.PL.Map
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The atlas of a piecewise-linear manifold in a vector space

A subset of a normed space that is near each of its points piecewise linearly the half-space has an
atlas in which the maps from polyhedra to it are piecewise linear when they are so as maps to the
normed space.

## Main results

* `PL.exists_isPLMap_iff_isPL`: this atlas.
-/

open Set Topology
open scoped Manifold

namespace PL

open Published2.PiecewiseLinear (Chart IsManifold)

/-- A selection among affine maps may be tested on an open part. -/
theorem IsAffineSelectionAt.of_isOpenMap {X Y V W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {ι : X → V}
    {f : X → W} {i : Y → X} (hi : IsOpenMap i) {y : Y}
    (h : IsAffineSelectionAt (ι ∘ i) (f ∘ i) y) : IsAffineSelectionAt ι f (i y) := by
  obtain ⟨u, hu, A, hA⟩ := h
  exact ⟨i '' u, hi.image_mem_nhds hu, A, forall_mem_image.2 hA⟩

variable {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V}

/-- A chart of a subset of a vector space, with values in the half-space model. -/
theorem exists_openPartialHomeomorph_of_chart (c : Chart n P) {x : P} (hx : x.1 ∈ c.source) :
    ∃ e : OpenPartialHomeomorph P (EuclideanHalfSpace n), x ∈ e.source ∧
      (∀ y ∈ e.source, IsAffineSelectionAt Subtype.val ((𝓡∂ n) ∘ e) y) ∧
      ∀ z ∈ e.target, IsAffineSelectionAt (𝓡∂ n) (Subtype.val ∘ e.symm) z := by
  let φ := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).symm
  let H : Set (Fin n → ℝ) := {y | ∀ i : Fin n, i.val = 0 → 0 ≤ y i}
  let i : ↥(P ∩ c.source) → P := inclusion inter_subset_left
  let j : ↥(H ∩ c.target) → EuclideanHalfSpace n := fun y => ⟨φ y, y.2.1 0 rfl⟩
  have hi : IsOpenEmbedding i := .inclusion _ <| by
    rw [Subtype.preimage_coe_self_inter]
    exact c.isOpen_source.preimage continuous_subtype_val
  have hj : IsOpenEmbedding j := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val
      (φ.toHomeomorph.isEmbedding.comp .subtypeVal), ?_⟩
    have : range j = (φ.symm ∘ Subtype.val) ⁻¹' c.target := Subset.antisymm
      (range_subset_iff.2 fun y => y.2.2) fun z hz =>
        ⟨⟨φ.symm z.1, fun i hi => (Fin.ext hi : i = 0) ▸ z.2, hz⟩, rfl⟩
    exact this ▸ c.isOpen_target.preimage (φ.symm.continuous.comp continuous_subtype_val)
  let p := c.toPLHomeo
  have : Nonempty ↥(P ∩ c.source) := ⟨⟨x, x.2, hx⟩⟩
  let a := hi.toOpenPartialHomeomorph i
  let b := (hj.comp p.toHomeomorph.isOpenEmbedding).toOpenPartialHomeomorph _
  have ha (y) : a.symm (i y) = y := a.left_inv (mem_univ y)
  have hb (z) : b.symm (j z) = p.symm z := by simpa [b] using b.left_inv (mem_univ (p.symm z))
  refine ⟨a.symm.trans b, ⟨⟨⟨x, x.2, hx⟩, trivial, rfl⟩, trivial⟩, ?_, ?_⟩
  · rintro _ ⟨⟨y, -, rfl⟩, -⟩
    refine .of_isOpenMap hi.isOpenMap (.congr_of_eventuallyEq (.comp (κ := Subtype.val)
      (isAffineSelectionAt_of_eventually_eq_affine φ.toLinearMap.toAffineMap
        (.of_forall fun _ => rfl)) ((PLBlob.isPL_iff.1 p.isPL).2 y)
          p.isPL.continuous.continuousAt) (.of_forall fun y => ?_))
    exact congrArg (fun y => φ (p y)) (ha y)
  · rintro _ ⟨⟨y, -, rfl⟩, -⟩
    refine .of_isOpenMap hj.isOpenMap (.congr_of_eventuallyEq (.comp (κ := Subtype.val)
      ((PLBlob.isPL_iff.1 p.symm.isPL).2 (p y)) (isAffineSelectionAt_of_eventually_eq_affine
        φ.symm.toLinearMap.toAffineMap (.of_forall fun _ => rfl)) continuousAt_id)
          (.of_forall fun z => ?_))
    exact congrArg (fun y : ↥(P ∩ c.source) => y.1) (hb z)

/-- **The atlas of a piecewise-linear manifold in a vector space.**  A map from a polyhedron is
piecewise linear in the charts exactly when it is so as a map to the vector space. -/
theorem exists_isPLMap_iff_isPL (hP : IsManifold n P) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace n) P) (_ : HasGroupoid P (plGroupoid (𝓡∂ n))),
      ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {Q : Set W} (g : Q → P),
        IsPLMap (𝓡∂ n) g ↔ PLBlob.IsPL g := by
  choose c hc using fun x : P => hP x.1 x.2
  choose e he hes het using fun x : P => exists_openPartialHomeomorph_of_chart (c x) (hc x)
  let C : ChartedSpace (EuclideanHalfSpace n) P :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  have h (x y : P) : ∀ z ∈ ((e x).symm.trans (e y)).source,
      IsAffineSelectionAt (𝓡∂ n) ((𝓡∂ n) ∘ (e x).symm.trans (e y)) z := fun z hz =>
    (hes y _ hz.2).comp (het x z hz.1) ((e x).symm.continuousAt hz.1)
  have hG : HasGroupoid P (plGroupoid (𝓡∂ n)) := ⟨by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact mem_plGroupoid.2 ⟨h x y, fun z hz => h y x z (by simpa using hz)⟩⟩
  refine ⟨C, hG, fun {W _ _ Q} g => ⟨fun hg => PLBlob.isPL_iff.2 ⟨hg.1, fun p => ?_⟩,
    fun hg => ⟨hg.continuous, fun e' he' p hp => ?_⟩⟩⟩
  · have h1 := hg.2 (e (g p)) (StructureGroupoid.subset_maximalAtlas _ (mem_range_self _)) p
      (he (g p))
    refine ((het (g p) _ ((e (g p)).map_source (he (g p)))).comp (f' := fun q => e (g p) (g q)) h1
      (((e (g p)).continuousAt (he _)).comp hg.1.continuousAt)).congr_of_eventuallyEq ?_
    filter_upwards [hg.1.continuousAt.preimage_mem_nhds
      ((e (g p)).open_source.mem_nhds (he (g p)))] with q hq
    exact congrArg Subtype.val ((e (g p)).left_inv hq).symm
  · have h1 := (StructureGroupoid.compatible_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ (mem_range_self (g p))) he').1 (e (g p) (g p))
        ⟨(e _).map_source (he _), mem_preimage.2 (mem_of_eq_of_mem ((e _).left_inv (he _)) hp)⟩
    have h2 := (hes (g p) _ (he _)).comp (κ := Subtype.val) ((PLBlob.isPL_iff.1 hg).2 p)
      hg.continuous.continuousAt
    refine (h1.comp (f' := fun q => e (g p) (g q)) h2
      (((e (g p)).continuousAt (he _)).comp hg.continuous.continuousAt)).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds
      ((e (g p)).open_source.mem_nhds (he (g p)))] with q hq
    exact congrArg (fun z => (𝓡∂ n) (e' z)) ((e (g p)).left_inv hq).symm

end PL
