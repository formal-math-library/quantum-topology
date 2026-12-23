/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.Push

/-!
# Relative framed links under invertible maps of a region

A smooth map of a manifold `W` with a smooth inverse which carries a region `N` onto itself
preserves the boundary of the region.  If it also fixes the framed points, it carries a
parametrisation of a relative framed link of `N` to a parametrisation of a relative framed link:
this is a case of `Skein.IsRelLinkParam.comp_left`.

## Main results

* `Skein.mem_regionBoundary_iff_of_inverse`: an invertible smooth map of a region preserves its
  boundary.
* `Skein.IsRelLinkParam.comp_of_inverse`: the image under an invertible smooth map of the region.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

omit [T2Space W] [IsManifold I ∞ W] in
/-- A smooth map `Φ` of `W` with a smooth two-sided inverse `Ψ` which carries the region `N`
onto itself carries the boundary of the region onto itself. -/
theorem mem_regionBoundary_iff_of_inverse {Φ Ψ : W → W} (hΦ : ContMDiff I I ∞ Φ)
    (hΨ : ContMDiff I I ∞ Ψ) (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦΨ : ∀ x, Φ (Ψ x) = x)
    (hN : ∀ x, Φ x ∈ N ↔ x ∈ N) (x : W) :
    Φ x ∈ regionBoundary I N ↔ x ∈ regionBoundary I N := by
  let e : W ≃ₜ W := ⟨⟨Φ, Ψ, hΨΦ, hΦΨ⟩, hΦ.continuous, hΨ.continuous⟩
  have hpre : e ⁻¹' N = N := Set.ext fun x => hN x
  have hfr : Φ x ∈ frontier N ↔ x ∈ frontier N := by
    have h1 := e.preimage_frontier N
    rw [hpre] at h1
    exact Set.ext_iff.1 h1 x
  have hΦd : MDifferentiable I I Φ := hΦ.mdifferentiable (by simp)
  have hΨd : MDifferentiable I I Ψ := hΨ.mdifferentiable (by simp)
  have hintp : I.IsInteriorPoint (Φ x) ↔ I.IsInteriorPoint x :=
    ⟨fun hx => by
      have := isInteriorPoint_of_rightInverse hΨd hΦd hΦΨ hΨΦ hx
      rwa [hΨΦ] at this,
      fun hx => isInteriorPoint_of_rightInverse hΦd hΨd hΨΦ hΦΨ hx⟩
  have hbdry : Φ x ∈ I.boundary W ↔ x ∈ I.boundary W := by
    change I.IsBoundaryPoint (Φ x) ↔ I.IsBoundaryPoint x
    rw [I.isBoundaryPoint_iff_not_isInteriorPoint, I.isBoundaryPoint_iff_not_isInteriorPoint,
      hintp]
  simp only [regionBoundary, mem_union, mem_inter_iff, hfr, hN, hbdry]

/-- **The image of a relative framed link under an invertible smooth map of the region.**  Let
`Φ` be a smooth map of `W` with a smooth two-sided inverse `Ψ`, which carries the region `N`
onto itself and fixes the points of the framed points.  Then the images under `Φ` of the bands of
a parametrisation of a relative framed link parametrise a relative framed link. -/
theorem IsRelLinkParam.comp_of_inverse (h : IsRelLinkParam I N ξ b a) {Φ Ψ : W → W}
    (hΦ : ContMDiff I I ∞ Φ) (hΨ : ContMDiff I I ∞ Ψ) (hΨΦ : ∀ x, Ψ (Φ x) = x)
    (hΦΨ : ∀ x, Φ (Ψ x) = x) (hN : ∀ x, Φ x ∈ N ↔ x ∈ N)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Φ (ξ i t) = ξ i t) :
    IsRelLinkParam I N ξ (fun i p => Φ (b i p)) (fun j p => Φ (a j p)) := by
  have hrb := mem_regionBoundary_iff_of_inverse (I := I) hΦ hΨ hΨΦ hΦΨ hN
  exact h.comp_left hΦ (Function.LeftInverse.injective hΨΦ).injOn
    (fun x _ => injective_mfderiv_of_leftInverse (hΦ.mdifferentiableAt (by simp))
      (hΨ.mdifferentiableAt (by simp)) hΨΦ)
    (fun x hx hx' => ⟨(hN x).2 (h.subset hx), fun hb => hx' ((hrb x).1 hb)⟩)
    (fun x hx hx' => ⟨(hN x).2 (h.subset hx), (hrb x).2 hx'⟩)
    fun i t ht _ _ => hξ i t ht

end Skein
