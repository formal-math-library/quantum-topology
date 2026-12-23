/-
The lines of a flow through a surface and through the boundary of a three-manifold.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.RimFlow

/-!
# Lines through a surface and through the boundary

The lines of a flow that crosses a surface and the boundary of a three-manifold do not meet for
short times, and they are coordinates near the boundary and near the interior of the surface.

## Main results

* `Manifold3.IsRimFlow.injOn_boundary`, `Manifold3.IsRimFlow.injOn_surface`: the lines do not meet.
* `Manifold3.IsRimFlow.isLocalDiffeomorph_boundary`,
  `Manifold3.IsRimFlow.isLocalDiffeomorphAt_surface`: they are coordinates.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {i : S → M} {R : Set M} {e : M → M} {φ : ℝ → M → M} {ε : ℝ}

local instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
  Manifold.BoundaryChart.boundaryChartedSpace 3 M

local instance : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) :=
  Manifold.BoundaryChart.isManifold_boundary 3 M

/-- The inclusion of the boundary is smooth. -/
theorem contMDiff_boundary_val :
    ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : (𝓡∂ 3).boundary M → M) :=
  Manifold.BoundaryChart.contMDiff_subtypeVal _
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)

namespace IsRimFlow

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The lines of a flow through the points of a set to which no line comes back for some time do not
meet for half of it. -/
theorem eq_of_flow_eq {X : Type*} {a : X → M} (hφ0 : ∀ p, φ 0 p = p)
    (hφ : ∀ s t p, φ (s + t) p = φ s (φ t p)) (ha : Injective a)
    (hn : ∀ x y, ∀ s ∈ Ioo 0 ε, φ s (a x) ≠ a y) {p q : ℝ × X} (hp : |p.1| < ε / 2)
    (hq : |q.1| < ε / 2) (h : φ p.1 (a p.2) = φ q.1 (a q.2)) : p = q := by
  have key : ∀ p q : ℝ × X, |p.1| < ε / 2 → |q.1| < ε / 2 → φ p.1 (a p.2) = φ q.1 (a q.2) →
      ¬ q.1 < p.1 := fun p q hp hq h hlt => by
    refine hn p.2 q.2 (p.1 - q.1) ⟨sub_pos.2 hlt, ?_⟩ ?_
    · linarith [(abs_lt.1 hp).2, (abs_lt.1 hq).1]
    · rw [sub_eq_neg_add, hφ, h, ← hφ, neg_add_cancel, hφ0]
  have h1 : p.1 = q.1 := le_antisymm (not_lt.1 (key p q hp hq h)) (not_lt.1 (key q p hq hp h.symm))
  refine Prod.ext h1 (ha ?_)
  have := congrArg (φ (-q.1)) h
  rwa [h1, ← hφ, ← hφ, neg_add_cancel, hφ0, hφ0] at this

/-- The lines through the boundary do not meet for short times. -/
theorem injOn_boundary (hf : IsRimFlow i R e φ ε) :
    InjOn (fun q : ℝ × (𝓡∂ 3).boundary M => φ q.1 (e q.2)) {q | |q.1| < ε / 2} :=
  fun _ hp _ hq h => eq_of_flow_eq (a := fun y : (𝓡∂ 3).boundary M => e y) hf.flow_zero hf.flow_add
    (hf.injective_push.comp Subtype.val_injective) (fun x y s hs h => by
      obtain ⟨z, hz, hzs⟩ := hf.flow_boundary x x.2 s hs
      rw [hf.injective_push (hzs.trans h)] at hz
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hz y.2) hp hq h

/-- The lines through the surface do not meet for short times. -/
theorem injOn_surface (hf : IsRimFlow i R e φ ε) (hi : Injective i) (hR : range i ⊆ R) :
    InjOn (fun q : ℝ × S => φ q.1 (e (i q.2))) {q | |q.1| < ε / 2} :=
  fun _ hp _ hq h => eq_of_flow_eq (a := fun x => e (i x)) hf.flow_zero hf.flow_add
    (hf.injective_push.comp hi) (fun x y s hs h => hf.flow_surface x s hs
      (h ▸ mem_image_of_mem e (hR (mem_range_self y)))) hp hq h

/-- The lines through the boundary are coordinates. -/
theorem isLocalDiffeomorph_boundary (hf : IsRimFlow i R e φ ε) :
    IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞
      fun q : ℝ × (𝓡∂ 3).boundary M => φ q.1 (e q.2) := fun q => by
  have hc : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞
      fun q : ℝ × (𝓡∂ 3).boundary M => φ q.1 (e q.2) :=
    hf.contMDiff_flow.comp (contMDiff_fst.prodMk
      ((hf.contMDiff_push.comp contMDiff_boundary_val).comp contMDiff_snd))
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun y => hc y)
    ⟨hf.injective_mfderiv_boundary q, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (show
    ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ 3)
        (fun q : ℝ × (𝓡∂ 3).boundary M => φ q.1 (e q.2)) q).toLinearMap) (by simp)).1
    (hf.injective_mfderiv_boundary q)

/-- The lines through the surface are coordinates near its interior. -/
theorem isLocalDiffeomorphAt_surface [IsManifold (𝓡∂ 2) ∞ S] (hf : IsRimFlow i R e φ ε)
    (hi : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ i) {q : ℝ × S} (hq : (𝓡∂ 2).IsInteriorPoint q.2) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞
      (fun q : ℝ × S => φ q.1 (e (i q.2))) q := by
  have hc : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ fun q : ℝ × S => φ q.1 (e (i q.2)) :=
    hf.contMDiff_flow.comp (contMDiff_fst.prodMk
      ((hf.contMDiff_push.comp hi).comp contMDiff_snd))
  have hq' : (𝓘(ℝ).prod (𝓡∂ 2)).IsInteriorPoint q := by
    show q ∈ (𝓘(ℝ).prod (𝓡∂ 2)).interior (ℝ × S)
    rw [ModelWithCorners.interior_prod, ModelWithCorners.interior_eq_univ]
    exact ⟨trivial, hq⟩
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hq'
    (.of_forall fun y => hc y) ⟨hf.injective_mfderiv_surface q, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (show
    ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 3)
        (fun q : ℝ × S => φ q.1 (e (i q.2))) q).toLinearMap) (by simp)).1
    (hf.injective_mfderiv_surface q)

end IsRimFlow

end Manifold3
