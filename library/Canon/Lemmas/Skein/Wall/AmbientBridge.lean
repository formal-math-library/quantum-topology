/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Skein.Wall.Ambient

/-!
# Sources of interior diffeotopies

Interior diffeotopies (`Skein.IsInteriorDiffeotopy`) are the ambient moves of boundary tangles.
This file gives the three ways in which they arise: as composites of interior diffeotopies, from
smooth families of diffeomorphisms which fix the boundary, and by implanting a smooth family of
self-maps of a vector space through a parametrisation of an open set of the manifold.

## Main results

* `Skein.IsInteriorDiffeotopy.comp`: the composition of two interior diffeotopies, time by time.
* `Skein.isInteriorDiffeotopy_of_diffeomorph`: a smooth family of diffeomorphisms which starts at
  the identity and fixes the boundary points.
* `Skein.isInteriorDiffeotopy_implantOn`: the implants (`Manifold.implantOn`) of a smooth family
  of injective local diffeomorphisms of a vector space with a common compact support.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Skein

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M]

/-- The composition of two interior diffeotopies, time by time. -/
theorem IsInteriorDiffeotopy.comp {Φ Ψ : ℝ → M → M} (hΦ : IsInteriorDiffeotopy J Φ)
    (hΨ : IsInteriorDiffeotopy J Ψ) : IsInteriorDiffeotopy J fun u => Φ u ∘ Ψ u := by
  refine ⟨hΦ.contMDiff.comp (contMDiff_fst.prodMk hΨ.contMDiff), ?_,
    fun u hu => (hΦ.injective u hu).comp (hΨ.injective u hu), fun u hu x => ?_,
    fun u hu x hx => ?_⟩
  · show Φ 0 ∘ Ψ 0 = id
    rw [hΦ.zero, hΨ.zero]
    rfl
  · have h1 : MDifferentiableAt J J (Ψ u) x :=
      (hΨ.contMDiff_apply u).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt J J (Φ u) (Ψ u x) :=
      (hΦ.contMDiff_apply u).mdifferentiableAt (by simp)
    rw [mfderiv_comp x h2 h1]
    exact (hΦ.injective_mfderiv u hu _).comp (hΨ.injective_mfderiv u hu x)
  · by_cases h : Ψ u x = x
    · have hx' : Φ u x ≠ x := fun h' => hx (by rw [comp_apply, h, h'])
      have h3 := hΦ.isInteriorPoint u hu x hx'
      rw [comp_apply, h]
      exact h3
    · obtain ⟨h1, h2⟩ := hΨ.isInteriorPoint u hu x h
      exact ⟨h1, (hΦ.isInteriorPoint_apply_iff hu).2 h2⟩

/-- A smooth family of diffeomorphisms which starts at the identity and fixes the boundary
points is an interior diffeotopy. -/
theorem isInteriorDiffeotopy_of_diffeomorph {Ψ : ℝ → M ≃ₘ⟮J, J⟯ M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × M => Ψ q.1 q.2) (h0 : ∀ x, Ψ 0 x = x)
    (hfix : ∀ v, ∀ x ∈ J.boundary M, Ψ v x = x) : IsInteriorDiffeotopy J fun v x => Ψ v x := by
  refine ⟨hΨ, funext h0, fun u _ => (Ψ u).injective, fun u _ x => ?_, fun u _ x hx => ?_⟩
  · exact ((Ψ u).mfderivToContinuousLinearEquiv (by simp) x).injective
  · constructor
    · by_contra h
      exact hx (hfix u x ((J.isBoundaryPoint_iff_not_isInteriorPoint x).2 h))
    · by_contra h
      have hb : Ψ u x ∈ J.boundary M := (J.isBoundaryPoint_iff_not_isInteriorPoint _).2 h
      exact hx ((Ψ u).injective (hfix u _ hb))

/-- **Implanted diffeotopies.**  Let `q` parametrise an open set of the manifold `M` by the open
set `W` of a vector space (`q` injective on `W` and a local diffeomorphism at its points), and
let `h (v, ·)` be a smooth family of injective local diffeomorphisms of the vector space which
preserve `W`, are the identity outside a compact subset `C` of `W`, and start at the identity.
Then the implanted maps (`Manifold.implantOn`) form an interior diffeotopy of `M`. -/
theorem isInteriorDiffeotopy_implantOn [T2Space M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : F → M} {W : Set F}
    (hW : IsOpen W) (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, F) J ∞ q z)
    (hinj : InjOn q W) {C : Set F} (hC : IsCompact C) (hCW : C ⊆ W) {h : ℝ × F → F}
    (hh : ContDiff ℝ ∞ h) (hid : ∀ v, ∀ z ∉ C, h (v, z) = z) (hmaps : ∀ v, ∀ z ∈ W, h (v, z) ∈ W)
    (h0 : ∀ z, h (0, z) = z) (hhinj : ∀ v ∈ Icc (0 : ℝ) 1, Injective fun z => h (v, z))
    (hloc : ∀ v ∈ Icc (0 : ℝ) 1, ∀ z,
      IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fun z => h (v, z)) z) :
    IsInteriorDiffeotopy J fun v => Manifold.implantOn q W fun z => h (v, z) := by
  have hint : ∀ z ∈ W, J.IsInteriorPoint (q z) := fun z hz =>
    ((hq z hz).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  refine ⟨Manifold.contMDiff_implantOn hW hq hinj hC hCW hh hid hmaps, ?_,
    fun v hv => Manifold.injective_implantOn hinj (hhinj v hv) (hmaps v), fun v hv x => ?_,
    fun v hv x hx => ?_⟩
  · funext x
    have h1 : (fun z => h (0, z)) = fun z => z := funext h0
    show Manifold.implantOn q W (fun z => h (0, z)) x = x
    rw [h1]
    exact Manifold.implantOn_id hinj x
  · exact ((Manifold.isLocalDiffeomorphAt_implantOn hW hq hinj hC hCW (hloc v hv) (hid v)
      (hmaps v) x).mfderivToContinuousLinearEquiv (by simp)).injective
  · have hxW : x ∈ q '' W := by
      by_contra hxW
      exact hx (Manifold.implantOn_of_notMem _ hxW)
    obtain ⟨z, hz, rfl⟩ := hxW
    refine ⟨hint z hz, ?_⟩
    rw [Manifold.implantOn_apply hinj _ hz]
    exact hint _ (hmaps v z hz)

end Skein
