/-
Indices and multiplicities of triangles under biholomorphisms of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FloerAnalysis.OneHandle.MappedDisc
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.PushedTriangles

/-!
# Triangles and biholomorphisms

A biholomorphism of surfaces carries the triangles of three families of curves to those of the
images of the curves.  A class of triangles and its image have the same indices, and the same
multiplicities at corresponding points.

## Main results

* `RefinedNotions.SignedNaturality.isTriangleIndex_symMap_iff`: the indices.
* `RefinedNotions.SignedNaturality.isTriangleMultiplicity_symMap_iff`: the multiplicities.
-/

open Set HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  (τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')

/-- The image of a triangle under a biholomorphism of surfaces has the same index. -/
theorem hasTriangleIndex_symMap {a b c : Fin d → Set S} {a' b' c' : Fin d → Set S'}
    (ha : ∀ k, MapsTo τ (a k) (a' k)) (hb : ∀ k, MapsTo τ (b k) (b' k))
    (hc : ∀ k, MapsTo τ (c k) (c' k)) {x y v : SymmetricProductSpace S d}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {μ : ℤ}
    (h : HasTriangleIndex SymmetricProductSpace.mk a b c x y v u μ) :
    HasTriangleIndex SymmetricProductSpace.mk a' b' c' (Transport.symMap τ x)
      (Transport.symMap τ y) (Transport.symMap τ v)
      (((Transport.symMap (d := d) τ).toHomeomorph :
        C(SymmetricProductSpace S d, SymmetricProductSpace S' d)).comp u) μ := by
  have he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω τ.toHomeomorph.toOpenPartialHomeomorph
      τ.toHomeomorph.toOpenPartialHomeomorph.source :=
    (Transport.contMDiff_omega (τ.mdifferentiable (by simp))).contMDiffOn
  have hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω τ.toHomeomorph.toOpenPartialHomeomorph.symm
      τ.toHomeomorph.toOpenPartialHomeomorph.target :=
    (Transport.contMDiff_omega (τ.symm.mdifferentiable (by simp))).contMDiffOn
  have hu : ∀ z, u z ∈ (Stab.mapPoints d τ.toHomeomorph.toOpenPartialHomeomorph).source :=
    fun _ _ _ => mem_univ _
  have hv : ∀ z, ((Transport.symMap (d := d) τ).toHomeomorph :
      C(SymmetricProductSpace S d, SymmetricProductSpace S' d)).comp u z =
        Stab.mapPoints d τ.toHomeomorph.toOpenPartialHomeomorph (u z) := fun _ => rfl
  have hs : ∀ {a : Fin d → Set S}, ∀ k, a k ⊆ τ.toHomeomorph.toOpenPartialHomeomorph.source :=
    fun _ => subset_univ _
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, h₁, h₂, h₃, h₄, h₅, h₆, hμ⟩ := h
  exact ⟨_, ϑa, ϑb, ϑc, Θx, Θy, Θv, OneHandle.isTrivialization_mapped he hes hu hv hΨ,
    OneHandle.isBoundaryAngle_mapped he hes hv hs ha h₁,
    OneHandle.isBoundaryAngle_mapped he hes hv hs hc h₂,
    OneHandle.isBoundaryAngle_mapped he hes hv hs hb h₃,
    OneHandle.isCornerAngle_mapped he hes hs ha hb h₄,
    OneHandle.isCornerAngle_mapped he hes hs hb hc h₅,
    OneHandle.isCornerAngle_mapped he hes hs ha hc h₆, hμ⟩

section Classes

variable {τ} {a b c : Fin d → Set S} {a' b' c' : Fin d → Set S'} (ha : ∀ k, a' k = τ '' a k)
  (hb : ∀ k, b' k = τ '' b k) (hc : ∀ k, c' k = τ '' c k)
  (hα : realDiffeomorph (Transport.symMap (d := d) τ) '' torus a = torus a')
  (hβ : realDiffeomorph (Transport.symMap (d := d) τ) '' torus b = torus b')
  (hγ : realDiffeomorph (Transport.symMap (d := d) τ) '' torus c = torus c')
  {x y v : SymmetricProductSpace S d} {x' y' v' : SymmetricProductSpace S' d}
  (hx : realDiffeomorph (Transport.symMap (d := d) τ) x = x')
  (hy : realDiffeomorph (Transport.symMap (d := d) τ) y = y')
  (hv : realDiffeomorph (Transport.symMap (d := d) τ) v = v')
  (ψ : TriangleClass (torus a) (torus b) (torus c) x y v)

include ha hb hc in
/-- **The index of the image of a class of triangles.** -/
theorem isTriangleIndex_symMap_iff (μ : ℤ) :
    IsTriangleIndex a' b' c' (triangleImage (realDiffeomorph (Transport.symMap τ)).toHomeomorph
      hα hβ hγ hx hy hv ψ) μ ↔ IsTriangleIndex a b c ψ μ := by
  subst hx hy hv
  constructor
  · rintro ⟨w, hw, e, hμ⟩
    have hs : ∀ {a : Fin d → Set S} {a' : Fin d → Set S'}, (∀ k, a' k = τ '' a k) →
        ∀ k, MapsTo τ.symm (a' k) (a k) := fun h k p hp => by
      obtain ⟨q, hq, rfl⟩ := h k ▸ hp
      exact (τ.symm_apply_apply q).symm ▸ hq
    have h := hasTriangleIndex_symMap τ.symm (hs ha) (hs hb) (hs hc) hμ
    have hp : ∀ q : SymmetricProductSpace S d,
        Transport.symMap τ.symm (realDiffeomorph (Transport.symMap τ) q) = q :=
      (Transport.symMap τ).symm_apply_apply
    rw [hp, hp, hp] at h
    let E := triangleImage (realDiffeomorph (Transport.symMap (d := d) τ)).toHomeomorph hα hβ hγ
      (x := x) (y := y) (v := v) rfl rfl rfl
    have e' : E.symm (Quot.mk _ ⟨w, hw⟩) = ψ := (congrArg E.symm e).trans (E.symm_apply_apply ψ)
    exact ⟨_, _, e', h⟩
  · rintro ⟨u, hu, rfl, hμ⟩
    have hs : ∀ {a : Fin d → Set S} {a' : Fin d → Set S'}, (∀ k, a' k = τ '' a k) →
        ∀ k, MapsTo τ (a k) (a' k) := fun h k p hp => h k ▸ mem_image_of_mem τ hp
    exact ⟨_, _, rfl, hasTriangleIndex_symMap τ (hs ha) (hs hb) (hs hc) hμ⟩

/-- **The multiplicities of the image of a class of triangles.** -/
theorem isTriangleMultiplicity_symMap_iff (p : S) (n : ℤ) :
    IsTriangleMultiplicity (τ p) (triangleImage (realDiffeomorph (Transport.symMap τ)).toHomeomorph
      hα hβ hγ hx hy hv ψ) n ↔ IsTriangleMultiplicity p ψ n := by
  subst hx hy hv
  constructor
  · rintro ⟨w, hw, e, hn⟩
    have h := Transport.hasMultiplicity_symMap (σ := τ.symm) hn
    rw [τ.symm_apply_apply] at h
    let E := triangleImage (realDiffeomorph (Transport.symMap (d := d) τ)).toHomeomorph hα hβ hγ
      (x := x) (y := y) (v := v) rfl rfl rfl
    have e' : E.symm (Quot.mk _ ⟨w, hw⟩) = ψ := (congrArg E.symm e).trans (E.symm_apply_apply ψ)
    exact ⟨_, _, e', h⟩
  · rintro ⟨u, hu, rfl, hn⟩
    exact ⟨_, _, rfl, Transport.hasMultiplicity_symMap hn⟩

end Classes

end RefinedNotions.SignedNaturality
