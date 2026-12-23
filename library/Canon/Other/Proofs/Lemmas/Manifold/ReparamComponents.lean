import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Shift

/-!
# Reparametrisations keep components

A shift along a side collar keeps every point in its component, and absorbing a glued cylinder
sends a point to the component of its image in the glued manifold.
-/

open scoped Manifold Topology ContDiff
open Function Set Filter

noncomputable section

namespace Canon

/-- Points with images under a continuous map of a preconnected space share a component. -/
theorem connectedComponents_mk_eq_of_preconnected {C M : Type*} [TopologicalSpace C]
    [TopologicalSpace M] [PreconnectedSpace C] {f : C → M} (hf : Continuous f) (a b : C) :
    ConnectedComponents.mk (f a) = ConnectedComponents.mk (f b) :=
  ConnectedComponents.coe_eq_coe'.2
    ((isPreconnected_range hf).subset_connectedComponent ⟨b, rfl⟩ ⟨a, rfl⟩)

namespace Manifold

section Along

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E H} {I : ModelWithCorners ℝ E' H'} {Z M : Type*} [TopologicalSpace Z]
  [ChartedSpace H Z] [CompactSpace Z] [TopologicalSpace M] [ChartedSpace H' M] [T2Space M]
  (g : IntervalShift) {S : (Z × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1 → M} (hS : Injective S)
  (hS' : IsLocalDiffeomorph ((J.prod (𝓡∂ 1)).prod (𝓡∂ 1)) I ∞ S)

/-- A shift along a side keeps every point in its component. -/
theorem IntervalShift.mk_along (x : M) :
    ConnectedComponents.mk (g.along hS hS' x) = ConnectedComponents.mk x := by
  by_cases hx : x ∈ S '' g.support
  · obtain ⟨⟨⟨z, u⟩, s⟩, -, rfl⟩ := hx
    rw [IntervalShift.along, extendDiffeomorph_apply]
    exact connectedComponents_mk_eq_of_preconnected
      (f := fun v : Icc (0 : ℝ) 1 ↦ S ((z, v), s))
      (hS'.contMDiff.continuous.comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)) _ u
  · rw [(g.along_eventuallyEq_id hS hS' hx).self_of_nhds, id]

/-- The inverse of a shift along a side keeps every point in its component. -/
theorem IntervalShift.mk_along_symm (x : M) :
    ConnectedComponents.mk ((g.along hS hS').symm x) = ConnectedComponents.mk x := by
  conv_rhs => rw [← (g.along hS hS').apply_symm_apply x, g.mk_along hS hS']

end Along

namespace CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold J ∞ Y] [CompactSpace Y] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W] [IsManifold (J.prod (𝓡∂ 1)) ∞ W]
  [T2Space W] {δ : ℝ}

/-- Absorbing a cylinder at the bottom keeps components. -/
theorem mk_absorbInl (G : CollarGluing J Y W (Y × Icc (0 : ℝ) 1))
    (hG : G.collar₂ = cylinderCollarBot Y) (hδ : 0 < δ) (w : W) :
    ConnectedComponents.mk (G.absorbInl hG hδ w) = ConnectedComponents.mk (G.inl w) := by
  by_cases hw : ∃ p, G.collar₁ p = w
  · obtain ⟨⟨y, s⟩, rfl⟩ := hw
    have hc : Continuous fun t : EuclideanHalfSpace 1 ↦ G.collar₁ (y, t) :=
      G.isLocalDiffeomorph₁.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
    have e₀ := (G.eventually_absorbInl_collar hG hδ y).self_of_nhds
    calc ConnectedComponents.mk (G.absorbInl hG hδ (G.collar₁ (y, s)))
        = ConnectedComponents.mk (G.absorbInl hG hδ (G.collar₁ (y, 0))) :=
          connectedComponents_mk_eq_of_preconnected ((G.absorbInl hG hδ).continuous.comp hc) s 0
      _ = ConnectedComponents.mk (G.inr (y, ⟨0, by norm_num⟩)) := by
          rw [e₀]
          exact connectedComponents_mk_eq_of_preconnected (f := fun t ↦ G.inr (y, t))
            (G.continuous_inr.comp (continuous_const.prodMk continuous_id))
            (cylinderCollarTop Y (y, 0)).2 _
      _ = ConnectedComponents.mk (G.inl (G.collar₁ (y, 0))) := by
          rw [G.inl_collar_zero, hG, cylinderCollarBot_zero]
      _ = ConnectedComponents.mk (G.inl (G.collar₁ (y, s))) :=
          connectedComponents_mk_eq_of_preconnected (G.continuous_inl.comp hc) 0 s
  · have h : ¬∃ p, (G.shrink₁ hδ).collar₁ p = w := fun ⟨p, hp⟩ ↦ hw ⟨_, hp⟩
    show ConnectedComponents.mk (G.shrink₁Diffeomorph hδ
      (absorbMap (G.shrink₁ hδ).collar₁ _ _ _ w)) = _
    rw [absorbMap, Function.extend_apply' _ _ _ h]
    rfl

/-- Absorbing a cylinder at the top keeps components. -/
theorem mk_absorbInr (G : CollarGluing J Y (Y × Icc (0 : ℝ) 1) W)
    (hG : G.collar₁ = cylinderCollarTop Y) (hδ : 0 < δ) (w : W) :
    ConnectedComponents.mk (G.absorbInr hG hδ w) = ConnectedComponents.mk (G.inr w) := by
  by_cases hw : ∃ p, G.collar₂ p = w
  · obtain ⟨⟨y, s⟩, rfl⟩ := hw
    have hc : Continuous fun t : EuclideanHalfSpace 1 ↦ G.collar₂ (y, t) :=
      G.isLocalDiffeomorph₂.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
    have e₀ := (G.eventually_absorbInr_collar hG hδ y).self_of_nhds
    calc ConnectedComponents.mk (G.absorbInr hG hδ (G.collar₂ (y, s)))
        = ConnectedComponents.mk (G.absorbInr hG hδ (G.collar₂ (y, 0))) :=
          connectedComponents_mk_eq_of_preconnected ((G.absorbInr hG hδ).continuous.comp hc) s 0
      _ = ConnectedComponents.mk (G.inl (y, ⟨1, by norm_num⟩)) := by
          rw [e₀]
          exact connectedComponents_mk_eq_of_preconnected (f := fun t ↦ G.inl (y, t))
            (G.continuous_inl.comp (continuous_const.prodMk continuous_id))
            (cylinderCollarBot Y (y, 0)).2 _
      _ = ConnectedComponents.mk (G.inr (G.collar₂ (y, 0))) := by
          rw [← G.inl_collar_zero, hG, cylinderCollarTop_zero]
      _ = ConnectedComponents.mk (G.inr (G.collar₂ (y, s))) :=
          connectedComponents_mk_eq_of_preconnected (G.continuous_inr.comp hc) 0 s
  · have h : ¬∃ p, (G.shrink₂ hδ).collar₂ p = w := fun ⟨p, hp⟩ ↦ hw ⟨_, hp⟩
    show ConnectedComponents.mk (G.shrink₂Diffeomorph hδ
      (absorbMap (G.shrink₂ hδ).collar₂ _ _ _ w)) = _
    rw [absorbMap, Function.extend_apply' _ _ _ h]
    rfl

end CollarGluing

end Manifold

end Canon
