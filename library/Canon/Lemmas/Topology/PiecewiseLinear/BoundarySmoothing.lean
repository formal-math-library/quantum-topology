/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.BoundarySmoothing

/-!
# Oriented smoothings of a boundary are piecewise differentiable

An oriented smoothing of the boundary of a combinatorial manifold is a piecewise differentiable
homeomorphism whose derivatives on the simplices of the boundary preserve orientation.

## Main results

* `Geometry.SimplicialComplex.Orientation.isBoundarySmoothing_iff`
-/

open Set Module
open scoped Manifold Topology ContDiff

namespace Geometry.SimplicialComplex.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The derivative in the directions of a convex set depends only on the values there. -/
theorem fderiv_sub_eq_of_eventuallyEq {K : Set E} (hK : Convex ℝ K) {g g' : E → G} {x y z : E}
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (hg : DifferentiableAt ℝ g x)
    (hg' : DifferentiableAt ℝ g' x) (h : g =ᶠ[𝓝[K] x] g') :
    fderiv ℝ g x (y - z) = fderiv ℝ g' x (y - z) := by
  have h1 : ∀ y ∈ K, fderiv ℝ g x (y - x) = fderiv ℝ g' x (y - x) := fun y hy =>
    hg.hasFDerivAt.hasFDerivWithinAt.unique_on
      (hg'.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq h (h.self_of_nhdsWithin hx))
      (mem_tangentConeAt_of_segment_subset (hK.segment_subset hx hy))
  rw [← sub_sub_sub_cancel_right y z x, (fderiv ℝ g x).map_sub, (fderiv ℝ g' x).map_sub, h1 y hy,
    h1 z hz]

variable [DecidableEq E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ G H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {W : SimplicialComplex ℝ E} {n : ℕ}

/-- Every simplex of the boundary lies in one that is listed next to the vertex behind it. -/
theorem exists_isOrderedFace_boundary {s : Finset E} (hs : s ∈ (W.boundary (n + 1)).faces) :
    ∃ (a : E) (u : Fin (n + 1) → E), (s : Set E) ⊆ range u ∧ (W.boundary (n + 1)).IsOrderedFace u ∧
      W.IsOrderedFace (Fin.cons a u : Fin (n + 2) → E) := by
  obtain ⟨-, t, ht, hst, htc, htw⟩ := hs
  obtain ⟨w, ⟨hw, hwt, hwc⟩, -⟩ := id htw
  obtain ⟨a, ha, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hwt, by rw [htc, hwc]⟩
  let u : Fin (n + 1) → E := fun i => (t.equivFinOfCardEq htc).symm i
  have hu : Function.Injective u :=
    Subtype.val_injective.comp (t.equivFinOfCardEq htc).symm.injective
  have hr : Finset.univ.image u = t := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact ((t.equivFinOfCardEq htc).symm i).2
    · rw [htc, Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
  have hr' : range u = t := by rw [← hr, Finset.coe_image, Finset.coe_univ, image_univ]
  refine ⟨a, u, hr' ▸ Finset.coe_subset.2 hst, ⟨hu, ?_⟩, ?_, ?_⟩
  · rw [hr]
    exact ⟨ht, t, ht, subset_rfl, htc, htw⟩
  · exact Fin.cons_injective_iff.2 ⟨fun h => ha (by rwa [hr'] at h), hu⟩
  · have h : Finset.univ.image (Fin.cons a u : Fin (n + 2) → E) = insert a t :=
      Finset.coe_injective (by simp [Fin.range_cons, hr'])
    rwa [h]

/-- **Oriented smoothings are piecewise differentiable.**  A homeomorphism `h` of the boundary with
a smooth manifold is an oriented smoothing exactly when it is piecewise differentiable and its
derivative on each simplex, that is, the derivative `fderiv ℝ g x` of any smooth extension `g` near
a point `x`, preserves orientation, the outward normal first. -/
theorem isBoundarySmoothing_iff [FiniteDimensional ℝ G] {oW : W.Orientation (n + 1)}
    {h : (W.boundary (n + 1)).space ≃ₜ M} {o : Manifold.Orientation I M} :
    oW.IsBoundarySmoothing h o ↔
      (W.boundary (n + 1)).IsPiecewiseDifferentiable I h ∧ ∃ hn : finrank ℝ G = n,
        ∀ (a : E) (u : Fin (n + 1) → E), (W.boundary (n + 1)).IsOrderedFace u →
          W.IsOrderedFace (Fin.cons a u : Fin (n + 2) → E) → ∀ x : (W.boundary (n + 1)).space,
            (x : E) ∈ convexHull ℝ (range u) → ∀ (g : E → G), ContDiffAt ℝ ∞ g x →
              (∀ᶠ y : (W.boundary (n + 1)).space in 𝓝 x, (y : E) ∈ convexHull ℝ (range u) →
                g y = extChartAt I (h x) (h y)) →
              ∀ b : Basis (Fin (finrank ℝ G)) ℝ (TangentSpace I (h x)),
                (∀ i, b i = fderiv ℝ g x (u (Fin.cast hn i).succ - u 0)) → b.orientation =
                  if oW.toFun (Fin.cons a u : Fin (n + 2) → E) = 1 then o.toFun (h x)
                    else -o.toFun (h x) := by
  have hsp : ∀ {u : Fin (n + 1) → E}, (W.boundary (n + 1)).IsOrderedFace u →
      convexHull ℝ (range u) ⊆ (W.boundary (n + 1)).space := fun hu y hy =>
    convexHull_subset_space hu.2 (by simpa using hy)
  have hspan : ∀ (u : Fin (n + 1) → E) (hn : finrank ℝ G = n), vectorSpan ℝ (range u) =
      Submodule.span ℝ (range fun i : Fin (finrank ℝ G) => u (Fin.cast hn i).succ - u 0) := by
    rintro u rfl
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ u 0]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro - ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero => simp
      | succ i => exact Submodule.subset_span ⟨i, rfl⟩
    · rintro - ⟨i, rfl⟩
      exact ⟨i.succ, rfl⟩
  constructor
  · rintro ⟨hn, ho⟩
    refine ⟨fun s hs x hx => ?_, hn, fun a u hu ha x hx g' hg' hgh b' hb' => ?_⟩
    · obtain ⟨a, u, hsu, hu, ha⟩ := exists_isOrderedFace_boundary hs
      obtain ⟨g, U, hU, hg, hval, b, hb, -⟩ := ho a u hu ha x (convexHull_mono hsu hx)
      refine ⟨g, U, hU, hg, fun y hy => hval y ⟨hy.1, convexHull_mono hsu hy.2⟩, fun v hv hv0 => ?_⟩
      let b₀ : Basis (Fin (finrank ℝ G)) ℝ G := b
      have hb₀ : ⇑b₀ = (fderiv ℝ g x : E →ₗ[ℝ] G) ∘
          fun i : Fin (finrank ℝ G) => u (Fin.cast hn i).succ - u 0 := funext hb
      exact Submodule.disjoint_def.1 (Submodule.range_ker_disjoint (hb₀ ▸ b₀.linearIndependent)) v
        (hspan u hn ▸ vectorSpan_mono ℝ hsu hv) hv0
    · obtain ⟨g, U, hU, hg, hval, b, hb, hbo⟩ := ho a u hu ha x hx
      obtain ⟨V, hV, hVg⟩ := (mem_nhds_subtype _ _ _).1 hgh
      have hgg : g' =ᶠ[𝓝[convexHull ℝ (range u)] (x : E)] g := by
        filter_upwards [nhdsWithin_le_nhds hU, nhdsWithin_le_nhds hV, self_mem_nhdsWithin]
          with y hyU hyV hy
        exact (hVg (show (⟨y, hsp hu hy⟩ : (W.boundary (n + 1)).space) ∈ _ from hyV) hy).trans
          (hval ⟨y, hsp hu hy⟩ ⟨hyU, hy⟩).2.symm
      have hvert : ∀ k, u k ∈ convexHull ℝ (range u) := fun k =>
        subset_convexHull ℝ _ (mem_range_self k)
      rw [← hbo, show b' = b from Basis.eq_of_apply_eq fun i => (hb' i).trans
        ((fderiv_sub_eq_of_eventuallyEq (convex_convexHull ℝ _) hx (hvert _) (hvert _)
          (hg'.differentiableAt (by simp)) ((hg.contDiffAt hU).differentiableAt (by simp))
          hgg).trans (hb i).symm)]
  · rintro ⟨hpd, hn, ho⟩
    refine ⟨hn, fun a u hu ha x hx => ?_⟩
    obtain ⟨g, U, hU, hg, hval, hinj⟩ := hpd _ hu.2 x (by simpa using hx)
    refine ⟨g, U, hU, hg, fun y hy => hval y (by simpa using hy), ?_⟩
    have hi : AffineIndependent ℝ u := ((W.boundary (n + 1)).indep hu.2).comp_embedding
      ⟨fun i => (⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩ : Finset.univ.image u),
        fun _ _ h => hu.1 (congrArg Subtype.val h)⟩
    have hli : LinearIndependent ℝ fun i : Fin (finrank ℝ G) => u (Fin.cast hn i).succ - u 0 :=
      ((affineIndependent_iff_linearIndependent_vsub ℝ u 0).1 hi).comp
        (fun i => ⟨(Fin.cast hn i).succ, Fin.succ_ne_zero _⟩) fun i j h => by simpa using h
    have hli' : LinearIndependent ℝ fun i : Fin (finrank ℝ G) =>
        fderiv ℝ g x (u (Fin.cast hn i).succ - u 0) := hli.map (f := (fderiv ℝ g x : E →ₗ[ℝ] G))
      (Submodule.disjoint_def.2 fun v hv hv0 => hinj v (by simpa [hspan u hn] using hv) hv0)
    let b : Basis (Fin (finrank ℝ G)) ℝ G :=
      .mk hli' (hli'.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge
    have hb : ∀ i, b i = fderiv ℝ g x (u (Fin.cast hn i).succ - u 0) := fun i => Basis.mk_apply ..
    refine ⟨b, hb, ho a u hu ha x hx g (hg.contDiffAt hU) ?_ b hb⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hU] with y hyU hy
    exact (hval y ⟨hyU, by simpa using hy⟩).2

end Geometry.SimplicialComplex.Orientation
