/-
The connected components of a smooth relative multicurve.
-/
import Canon.Lemmas.Surface.SmoothRelMulticurve

/-!
# The components of a smooth relative multicurve

A smooth relative multicurve (`Surface.IsSmoothRelMulticurve`) is a finite disjoint union of
smooth simple closed curves and smooth properly embedded arcs.  This file shows that these curves
and arcs are its connected components.

## Main results

* `Surface.BoundsSmoothDisk.isInteriorPoint`: a curve that bounds a smooth disc lies in the
  interior of the surface.
* `Surface.IsSmoothRelMulticurve.connectedComponentIn`: each connected component of a smooth
  relative multicurve is open in it, and it is a smooth simple closed curve that does not bound a
  smooth disc or a smooth properly embedded arc.
* `Surface.IsSmoothRelMulticurve.not_boundsSmoothDisk_connectedComponentIn`: no component of a
  smooth relative multicurve bounds a smooth disc.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

open Skein Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Curves that bound a smooth disc -/

/-- A curve that bounds a smooth disc lies in the interior of the surface. -/
theorem BoundsSmoothDisk.isInteriorPoint {C : Set F} (h : BoundsSmoothDisk C) {p : F}
    (hp : p ∈ C) : (𝓡∂ 2).IsInteriorPoint p := by
  obtain ⟨e, he, he', hball, rfl⟩ := h
  obtain ⟨x, hx, rfl⟩ := hp
  exact isInteriorPoint_of_isSmoothChart ⟨he, he'⟩
    (e.map_target (hball (Metric.sphere_subset_closedBall hx)))

/-! ### Components -/

omit [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- In the union of a finite family of pairwise disjoint closed sets, each set of the family is
open: near a point of one of the sets, the union is that set. -/
theorem exists_isOpen_inter_iUnion_eq {ι : Type*} [Finite ι] {c : ι → Set F}
    (hcl : ∀ i, IsClosed (c i)) (hdis : Pairwise (Function.onFun Disjoint c)) {i : ι} {p : F}
    (hp : p ∈ c i) : ∃ U : Set F, IsOpen U ∧ p ∈ U ∧ c i ∩ U = (⋃ j, c j) ∩ U := by
  have hcl' : IsClosed (⋃ j ∈ ({i}ᶜ : Set ι), c j) :=
    (toFinite _).isClosed_biUnion fun j _ => hcl j
  refine ⟨(⋃ j ∈ ({i}ᶜ : Set ι), c j)ᶜ, hcl'.isOpen_compl, fun hx => ?_, ?_⟩
  · obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hx
    exact disjoint_left.1 (hdis (Ne.symm hj)) hp hpj
  · ext x
    constructor
    · rintro ⟨hx, hxU⟩
      exact ⟨mem_iUnion.2 ⟨i, hx⟩, hxU⟩
    · rintro ⟨hx, hxU⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.1 hx
      by_cases hji : j = i
      · exact ⟨hji ▸ hxj, hxU⟩
      · exact absurd (mem_iUnion₂.2 ⟨j, hji, hxj⟩) hxU

/-- **The components of a smooth relative multicurve.**  The connected component of a point `p`
in a smooth relative multicurve `C` is open in `C`, and it is either a smooth simple closed curve
that does not bound a smooth disc, or a smooth properly embedded arc: the image of `[0, 1]` under
a map which is smooth on `[0, 1]` with nowhere vanishing velocity, is injective on `[0, 1]`,
meets the boundary exactly at the parameters `0` and `1` and is transverse to the boundary
there. -/
theorem IsSmoothRelMulticurve.connectedComponentIn {P C : Set F} (h : IsSmoothRelMulticurve P C)
    {p : F} (hp : p ∈ C) :
    (∃ U : Set F, IsOpen U ∧ p ∈ U ∧ connectedComponentIn C p ∩ U = C ∩ U) ∧
    ((IsSmoothSimpleClosedCurve (connectedComponentIn C p) ∧
        ¬ BoundsSmoothDisk (connectedComponentIn C p)) ∨
      ∃ γ : ℝ → F, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t ≠ 0) ∧
        InjOn γ (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) ∧
        (∀ e ∈ ({0, 1} : Set ℝ), mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) e (1 : ℝ) ∉
          Manifold.boundaryTangentSpace (𝓡∂ 2) (γ e)) ∧
        connectedComponentIn C p = γ '' Icc 0 1) := by
  obtain ⟨n, m, c, γ, hc, hγ, hcd, hγd, hcγ, rfl, -⟩ := h
  -- the closed curves and the arcs as one family
  set K : Fin n ⊕ Fin m → Set F := Sum.elim c fun j => γ j '' Icc 0 1 with hK
  have hKU : (⋃ i, c i) ∪ ⋃ j, γ j '' Icc 0 1 = ⋃ k, K k := by
    rw [iUnion_sum]
    rfl
  have hKcl : ∀ k, IsClosed (K k) := by
    rintro (i | j)
    · exact (hc i).1.isCompact.isClosed
    · exact (isCompact_Icc.image_of_continuousOn (hγ j).1.continuousOn).isClosed
  have hKcon : ∀ k, IsPreconnected (K k) := by
    rintro (i | j)
    · exact (hc i).1.isPreconnected
    · exact isPreconnected_Icc.image _ (hγ j).1.continuousOn
  have hKdis : Pairwise (Function.onFun Disjoint K) := by
    rintro (i | j) (i' | j') hne
    · exact hcd fun h => hne (by rw [h])
    · exact hcγ i j'
    · exact (hcγ i' j).symm
    · exact hγd fun h => hne (by rw [h])
  rw [hKU] at hp ⊢
  obtain ⟨k, hpk⟩ := mem_iUnion.1 hp
  rw [connectedComponentIn_iUnion_of_mem hKcon hKcl hKdis hpk]
  refine ⟨exists_isOpen_inter_iUnion_eq hKcl hKdis hpk, ?_⟩
  rcases k with i | j
  · exact Or.inl (hc i)
  · exact Or.inr ⟨γ j, (hγ j).1, (hγ j).2.1, (hγ j).2.2.1, (hγ j).2.2.2.1, (hγ j).2.2.2.2, rfl⟩

/-- No component of a smooth relative multicurve bounds a smooth disc: a closed curve does not
by definition, and an arc has its ends on the boundary of the surface. -/
theorem IsSmoothRelMulticurve.not_boundsSmoothDisk_connectedComponentIn {P C : Set F}
    (h : IsSmoothRelMulticurve P C) {p : F} (hp : p ∈ C) :
    ¬ BoundsSmoothDisk (_root_.connectedComponentIn C p) := by
  rcases (h.connectedComponentIn hp).2 with h1 | ⟨γ, -, -, -, hb, -, hγ⟩
  · exact h1.2
  · intro hd
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hmem : γ 0 ∈ _root_.connectedComponentIn C p := hγ ▸ mem_image_of_mem γ h0
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hd.isInteriorPoint hmem)
      ((hb 0 h0).2 (Or.inl rfl))

end Surface
