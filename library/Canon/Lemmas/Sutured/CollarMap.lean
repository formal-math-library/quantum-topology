/-
Motions of the boundary of a sutured manifold supported in the collars of its annuli.
-/
import Canon.Lemmas.Sutured.CollarLift

/-!
# Motions in the collars

A map of the cylinder for each annulus, the identity for large `|t|`, moves the boundary of a
sutured manifold.  Unlike `collarLift` the maps may differ between the annuli and turn the
circles.

## Main definitions

* `Sutured.SuturedManifold.collarMap`

## Main results

* `Sutured.SuturedManifold.continuous_collarMap`, `Sutured.SuturedManifold.bijective_collarMap`
-/

open scoped Manifold ContDiff
open Set Filter Function
open Topology

noncomputable section

namespace Sutured.SuturedManifold

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

open Classical in
/-- A map of the cylinder applied in the collar of each annulus, the identity off the collars. -/
def collarMap (Q : Fin γ.numAnnuli → Circle × ℝ → Circle × ℝ) (y : (𝓡∂ 3).boundary M) :
    (𝓡∂ 3).boundary M :=
  if h : ∃ (i : Fin γ.numAnnuli) (p : Circle × ℝ), γ.collarToBoundary i p = y then
    γ.collarToBoundary h.choose (Q h.choose h.choose_spec.choose)
  else y

theorem collarMap_apply (Q : Fin γ.numAnnuli → Circle × ℝ → Circle × ℝ) (i : Fin γ.numAnnuli)
    (p : Circle × ℝ) :
    γ.collarMap Q (γ.collarToBoundary i p) = γ.collarToBoundary i (Q i p) := by
  have h : ∃ (j : Fin γ.numAnnuli) (q : Circle × ℝ),
      γ.collarToBoundary j q = γ.collarToBoundary i p := ⟨i, p, rfl⟩
  obtain ⟨hj, hp⟩ := γ.eq_of_collarToBoundary_eq h.choose_spec.choose_spec
  rw [collarMap, dif_pos h, hp]
  exact congrArg (fun j => γ.collarToBoundary j (Q j p)) hj

theorem collarMap_of_notMem (Q : Fin γ.numAnnuli → Circle × ℝ → Circle × ℝ)
    {y : (𝓡∂ 3).boundary M} (h : ∀ i, y ∉ range (γ.collarToBoundary i)) :
    γ.collarMap Q y = y :=
  dif_neg fun ⟨i, p, hp⟩ => h i ⟨p, hp⟩

theorem collarMap_collarMap (Q R : Fin γ.numAnnuli → Circle × ℝ → Circle × ℝ)
    (y : (𝓡∂ 3).boundary M) :
    γ.collarMap Q (γ.collarMap R y) = γ.collarMap (fun i => Q i ∘ R i) y := by
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, p, rfl⟩ := hy
    simp only [collarMap_apply, comp_apply]
  · push Not at hy
    rw [γ.collarMap_of_notMem R hy, γ.collarMap_of_notMem Q hy, γ.collarMap_of_notMem _ hy]

theorem collarMap_eq_self {Q : Fin γ.numAnnuli → Circle × ℝ → Circle × ℝ}
    {y : (𝓡∂ 3).boundary M} (hQ : ∀ i p, γ.collarToBoundary i p = y → Q i p = p) :
    γ.collarMap Q y = y := by
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, p, rfl⟩ := hy
    rw [collarMap_apply, hQ i p rfl]
  · push Not at hy
    exact γ.collarMap_of_notMem Q hy

/-- A continuous family of maps that are the identity for large `|t|` moves the boundary
continuously. -/
theorem continuous_collarMap {Y : Type*} [TopologicalSpace Y]
    {Q : Fin γ.numAnnuli → Y → Circle × ℝ → Circle × ℝ} (hQ : ∀ i, Continuous (uncurry (Q i)))
    {K : ℝ} (hK : ∀ i u p, K ≤ |p.2| → Q i u p = p) :
    Continuous fun a : Y × (𝓡∂ 3).boundary M => γ.collarMap (fun i => Q i a.1) a.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨u, y⟩ => ?_
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, p, rfl⟩ := hy
    refine ((IsOpenEmbedding.id.prodMap
      (γ.isOpenEmbedding_collarToBoundary i)).continuousAt_iff (x := (u, p))).1 ?_
    refine (show Continuous fun q : Y × Circle × ℝ => γ.collarMap (fun i => Q i q.1)
      (γ.collarToBoundary i q.2) from ?_).continuousAt
    refine ((γ.contMDiff_collarToBoundary i).continuous.comp (hQ i)).congr fun q => ?_
    exact (γ.collarMap_apply (fun i => Q i q.1) i q.2).symm
  · refine continuousAt_snd.congr ?_
    have hmem : y ∈ (⋃ i, γ.collarToBoundary i '' (univ ×ˢ Icc (-K) K))ᶜ := fun h => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
      exact hy ⟨i, p, hp⟩
    filter_upwards [(γ.isClosed_collarPart K).isOpen_compl.preimage continuous_snd |>.mem_nhds
      hmem] with q hq
    refine (γ.collarMap_eq_self fun i p h => hK i _ _ ?_).symm
    by_contra ht
    obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 ht)
    exact hq (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, h1.le, h2.le⟩, h⟩)

/-- Bijections of the cylinder give a bijection of the boundary. -/
theorem bijective_collarMap {Q : Fin γ.numAnnuli → Circle × ℝ → Circle × ℝ}
    (hQ : ∀ i, Bijective (Q i)) : Bijective (γ.collarMap Q) :=
  bijective_iff_has_inverse.2 ⟨γ.collarMap fun i => (Equiv.ofBijective _ (hQ i)).symm,
    fun y => (γ.collarMap_collarMap _ _ y).trans (γ.collarMap_eq_self fun i p _ =>
      Equiv.ofBijective_symm_apply_apply (Q i) (hQ i) p),
    fun y => (γ.collarMap_collarMap _ _ y).trans (γ.collarMap_eq_self fun i p _ =>
      Equiv.ofBijective_apply_symm_apply (Q i) (hQ i) p)⟩

/-- A motion along the collars is a motion in the collars. -/
theorem collarLift_eq_collarMap (g : ℝ → ℝ) (y : (𝓡∂ 3).boundary M) :
    γ.collarLift g y = γ.collarMap (fun _ p => (p.1, g p.2)) y := by
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
    rw [collarLift_apply, collarMap_apply]
  · push Not at hy
    rw [γ.collarLift_of_notMem g hy, γ.collarMap_of_notMem _ hy]

end Sutured.SuturedManifold
