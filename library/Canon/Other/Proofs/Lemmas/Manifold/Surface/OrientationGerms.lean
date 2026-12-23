import Canon.Other.Proofs.Lemmas.Manifold.Plane.OrientationAxes
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationConj

/-!
# Comparing the signs of embedded planes

An orientation is pulled back by a homeomorphism. An embedded plane is positive at the origin
exactly if its composite with conjugation is not. Two embedded planes that agree on the half axes
up to positive reparametrisations have the same sign, and so do two planes that are read off one
injection of a connected open set of the plane through maps that preserve orientation.

## Main definitions

* `Canon.SurfaceOrientation.comap`

## Main results

* `Canon.SurfaceOrientation.isPositiveAt_conj_iff`
* `Canon.SurfaceOrientation.isPositiveAt_iff_of_axes`
* `Canon.SurfaceOrientation.isPositiveAt_comp_iff`
-/

noncomputable section

open Set Filter Metric Topology
open scoped ComplexConjugate

namespace Canon.SurfaceOrientation

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- The orientation pulled back by a homeomorphism. -/
def comap (o : SurfaceOrientation T) (φ : S ≃ₜ T) : SurfaceOrientation S where
  charts := (φ.toOpenPartialHomeomorph.trans ·) '' o.charts
  exists_chart x hx := by
    obtain ⟨c, hc, hxc⟩ := o.exists_chart (φ x) (image_manifoldInterior φ ▸ mem_image_of_mem φ hx)
    exact ⟨_, mem_image_of_mem _ hc, mem_univ _, hxc⟩
  compatible := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ x ⟨⟨-, hx⟩, -, hx'⟩
    exact (o.compatible c hc c' hc' (φ x) ⟨hx, hx'⟩).congr
      (Eventually.of_forall fun y => by simp)

/-- A map is positive for the pulled back orientation if its image is positive. -/
theorem isPositiveAt_comap_iff (o : SurfaceOrientation T) (φ : S ≃ₜ T) {h : ℂ → S} {p : ℂ} :
    (o.comap φ).IsPositiveAt h p ↔ o.IsPositiveAt (φ ∘ h) p := by
  have hint : h p ∈ manifoldInterior 2 S ↔ φ (h p) ∈ manifoldInterior 2 T := by
    rw [← image_manifoldInterior φ, φ.injective.mem_set_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hint.1 h1, φ.continuous.continuousAt.comp h2, fun c hc hp => ?_⟩
    exact (h3 (φ.toOpenPartialHomeomorph.trans c) (mem_image_of_mem _ hc) ⟨mem_univ _, hp⟩).congr
      (Eventually.of_forall fun y => by simp)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hint.2 h1, φ.comp_continuousAt_iff h p |>.1 h2, ?_⟩
    rintro _ ⟨c, hc, rfl⟩ ⟨-, hp⟩
    exact (h3 c hc hp).congr (Eventually.of_forall fun y => by simp)

/-- An embedded plane is positive at the origin if and only if its composite with conjugation is
not. -/
theorem isPositiveAt_conj_iff (o : SurfaceOrientation S) {f : ℂ → S} (hf : IsOpenEmbedding f) :
    o.IsPositiveAt (f ∘ conj) 0 ↔ ¬ o.IsPositiveAt f 0 := by
  refine ⟨fun hc h => not_isPlaneOrientationPreservingAt_conj 0 ?_, fun h =>
    ((o.isPositiveAt_or_conj hf).resolve_left fun h' => h (h' 0)) 0⟩
  set e := (hf.toOpenPartialHomeomorph f).symm
  have he : ∀ z, e (f z) = z := fun z => (hf.toOpenPartialHomeomorph f).left_inv (by simp)
  refine (isPlaneOrientationPreservingAt_chart_comp (e := e) ?_ hc (by simp [e])).congr
    (Eventually.of_forall fun z => he _)
  simpa [e, he] using h

/-- Embedded planes with one origin that agree on the half axes up to positive changes of
parameter have the same sign there. -/
theorem isPositiveAt_iff_of_axes (o : SurfaceOrientation S) {u v : ℂ → S}
    (hu : IsOpenEmbedding u) (hv : IsOpenEmbedding v) (h0 : u 0 = v 0)
    (hre : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → ∃ s : ℝ, 0 < s * t ∧ u t = v s)
    (him : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 → ∃ s : ℝ, 0 < s * t ∧
      u (t * Complex.I) = v (s * Complex.I)) :
    o.IsPositiveAt u 0 ↔ o.IsPositiveAt v 0 := by
  set U := hu.toOpenPartialHomeomorph u with hU
  set V := hv.toOpenPartialHomeomorph v with hV
  set G := U.trans V.symm with hG
  have hvs : ∀ z, V.symm (v z) = z := fun z => V.left_inv (by simp [hV])
  have hG0 : (0 : ℂ) ∈ G.source := ⟨by simp [hU], by simp [hU, hV, h0]⟩
  have hG0' : G 0 = 0 := by simp [hG, hU, h0, hvs]
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.1 (G.open_source.mem_nhds hG0)
  obtain ⟨ε₂, hε₂, hax⟩ := Metric.eventually_nhds_iff.1 (hre.and him)
  have hGop : IsPlaneOrientationPreservingAt G 0 := by
    refine isPlaneOrientationPreservingAt_of_axes (lt_min hε₁ hε₂)
      (G.continuousOn.mono fun z hz => hball (ball_subset_ball (min_le_left _ _) hz))
      (G.injOn.mono fun z hz => hball (ball_subset_ball (min_le_left _ _) hz)) hG0'
      (fun t ht hlt => ?_) fun t ht hlt => ?_
    · obtain ⟨s, hs, e⟩ := (hax (by simpa using lt_of_lt_of_le hlt (min_le_right _ _))).1 ht
      have : G (t : ℂ) = s := by simp [hG, hU, e, hvs]
      simpa [this] using hs
    · obtain ⟨s, hs, e⟩ := (hax (by simpa using lt_of_lt_of_le hlt (min_le_right _ _))).2 ht
      have : G (t * Complex.I) = s * Complex.I := by simp [hG, hU, e, hvs]
      simpa [this] using hs
  constructor <;> intro h
  · have hs := isPlaneOrientationPreservingAt_symm G hG0 hGop
    have hm := G.map_source hG0
    rw [hG0'] at hs hm
    have e0 : G.symm 0 = 0 := by simpa [hG0'] using G.left_inv hG0
    refine (IsPositiveAt.comp (e0.symm ▸ h) hs (G.continuousAt_symm hm) univ_mem
      hu.continuous.continuousOn hu.injective.injOn).congr ?_
    filter_upwards [G.open_target.mem_nhds hm] with z hz
    have : V.symm (u (G.symm z)) = z := G.right_inv hz
    have e := V.right_inv (G.map_target hz).2
    show u (G.symm z) = v z
    simp only [hU, hV] at e this ⊢
    exact e.symm.trans (congrArg v this)
  · refine (IsPositiveAt.comp (hG0'.symm ▸ h) hGop (G.continuousAt hG0) univ_mem
      hv.continuous.continuousOn hv.injective.injOn).congr ?_
    filter_upwards [G.open_source.mem_nhds hG0] with z hz
    exact V.right_inv hz.2

/-- A continuous injection of an open set of the plane is positive where it is composed, through a
map that preserves orientation, to a positive map, and conversely. -/
theorem isPositiveAt_comp_left_iff (o : SurfaceOrientation S) {Λ : ℂ → S} {W : Set ℂ}
    (hW : IsOpen W) (hc : ContinuousOn Λ W) (hi : InjOn Λ W) {a : ℂ → ℂ}
    (ha : IsOpenEmbedding a) (ha0 : a 0 ∈ W) (hop : IsPlaneOrientationPreservingAt a 0) :
    o.IsPositiveAt (Λ ∘ a) 0 ↔ o.IsPositiveAt Λ (a 0) := by
  refine ⟨fun h => ?_,
    fun h => h.comp hop ha.continuous.continuousAt (hW.mem_nhds ha0) hc hi⟩
  set A := ha.toOpenPartialHomeomorph a with hA
  have hs := isPlaneOrientationPreservingAt_symm A (by simp [hA]) hop
  have hm : A 0 ∈ A.target := A.map_source (by simp [hA])
  have e0 : A.symm (a 0) = 0 := A.left_inv (by simp [hA])
  have hU : a ⁻¹' W ∈ 𝓝 (A.symm (a 0)) := by
    rw [e0]; exact (hW.preimage ha.continuous).mem_nhds ha0
  refine (IsPositiveAt.comp (e0.symm ▸ h) hs (A.continuousAt_symm hm) hU
    (hc.comp ha.continuous.continuousOn fun z hz => hz) fun x hx y hy e =>
      ha.injective (hi hx hy e)).congr ?_
  filter_upwards [A.open_target.mem_nhds hm] with z hz
  exact congrArg Λ (A.right_inv hz)

/-- Embedded planes read off one injection of a connected open set through maps that preserve
orientation have the same sign. -/
theorem isPositiveAt_comp_iff (o : SurfaceOrientation S) {Λ : ℂ → S} {W : Set ℂ}
    (hW : IsOpen W) (hW' : IsPreconnected W) (hc : ContinuousOn Λ W) (hi : InjOn Λ W)
    (hint : ∀ z ∈ W, Λ z ∈ manifoldInterior 2 S) {a b : ℂ → ℂ} (ha : IsOpenEmbedding a)
    (hb : IsOpenEmbedding b) (ha0 : a 0 ∈ W) (hb0 : b 0 ∈ W)
    (hop : IsPlaneOrientationPreservingAt a 0) (hop' : IsPlaneOrientationPreservingAt b 0) :
    o.IsPositiveAt (Λ ∘ a) 0 ↔ o.IsPositiveAt (Λ ∘ b) 0 := by
  rw [isPositiveAt_comp_left_iff o hW hc hi ha ha0 hop,
    isPositiveAt_comp_left_iff o hW hc hi hb hb0 hop']
  exact ⟨IsPositiveAt.of_isPreconnected hW hW' hc hi hint ha0 hb0,
    IsPositiveAt.of_isPreconnected hW hW' hc hi hint hb0 ha0⟩

end Canon.SurfaceOrientation

end
