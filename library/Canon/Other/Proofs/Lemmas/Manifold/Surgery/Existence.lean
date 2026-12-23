import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Existence of the result of surgery

Open tubes around a link in space are a system of tubes in the sphere, and an exchange along them
is a surgery gluing on the link. So every framed link is a surgery presentation of a closed
connected oriented three-manifold.

## Main results

* `Canon.Link.IsOpenTubeFamily.exists_isSurgeryGluing`
* `Canon.SpatialFramedLink.exists_isSurgeryPresentation`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Link.IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  (h : L.IsOpenTubeFamily τ)

include h

/-- Tubes around a link in space are tubes in the sphere. -/
theorem isTubeSystem_toSphereThree :
    IsTubeSystem fun i p => toSphereThree (τ i p) where
  isLocalDiffeomorph i p :=
    (isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ (h.smooth i).contMDiff.contMDiffOn
      (mem_univ p) (by rw [mfderiv_eq_fderiv]; exact h.deriv_bijective i p)).comp _ _
      (isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
        toSphereThree_injective.injOn
        (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ _))
  periodic i t z := congrArg toSphereThree (h.periodic i t z)
  eq_imp i j p q e := h.eq_imp i j p q (toSphereThree_injective e)

/-- The cores of the tubes in the sphere are the link. -/
theorem tubeCores_toSphereThree :
    tubeCores (fun i p => toSphereThree (τ i p)) = L.sphereImage := by
  simp only [tubeCores, sphereImage, Link.image, image_iUnion, ← range_comp]
  exact iUnion_congr fun i => congrArg range (funext fun t => congrArg toSphereThree (h.core i t))

/-- An exchange along the tubes in the sphere is a surgery gluing on the link. -/
theorem isSurgeryGluing_of_isSurgeryExchange {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {σ : Fin L.numComponents → ℝ × ℂ → M} {ψ : SphereThree → M}
    (g : IsSurgeryExchange (ManifoldOrientation.sphere 3) o (fun i p => toSphereThree (τ i p))
      σ ψ) :
    L.IsSurgeryGluing o τ ψ σ := by
  have hc := h.tubeCores_toSphereThree
  exact
    { tubes := h
      exterior_localDiffeomorph := hc ▸ g.isLocalDiffeomorphAt
      exterior_injective := hc ▸ g.injOn
      exterior_oriented := fun x hx => by
        have hq : toSphereThree x ∉ tubeCores fun i p => toSphereThree (τ i p) :=
          hc ▸ fun ⟨y, hy, e⟩ => hx (toSphereThree_injective e ▸ hy)
        exact isPositiveFrame_differential_single ((g.preservesOrientationAt hq).comp
          (preservesOrientationAt_toSphereThree x)
          ((g.isLocalDiffeomorphAt _ hq).mdifferentiableAt (by simp))
          ((contMDiff_toSphereThree x).mdifferentiableAt (by simp)))
      solid_localDiffeomorph := fun i => g.target_tubes.isLocalDiffeomorph i
      solid_periodic := g.target_tubes.periodic
      gluing := g.exchange
      core_eq_imp := fun i j s t e =>
        ⟨(g.target_tubes.eq_imp i j _ _ e).1, (g.target_tubes.eq_imp i j _ _ e).2.2⟩
      core_notMem := fun i t => by
        rw [← hc, g.image_compl]
        exact not_not_intro (mem_iUnion.2 ⟨i, t, rfl⟩)
      cover := fun x => by
        rw [← hc, g.image_compl]
        by_cases hm : x ∈ tubeCores σ
        · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
          exact .inr ⟨i, t, ht⟩
        · exact .inl hm }

/-- Every family of open tubes around a link has a surgery gluing, whose result is a closed
oriented manifold. -/
theorem exists_isSurgeryGluing :
    ∃ (M : ClosedOrientedManifold 3) (ψ : SphereThree → M.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → M.carrier),
      L.IsSurgeryGluing M.orientation τ ψ σ := by
  obtain ⟨M, σ, ψ, g⟩ :=
    h.isTubeSystem_toSphereThree.exists_isSurgeryExchange (ManifoldOrientation.sphere 3)
  exact ⟨M, ψ, σ, h.isSurgeryGluing_of_isSurgeryExchange g⟩

end Canon.Link.IsOpenTubeFamily

namespace Canon.SpatialFramedLink

/-- Every framed link is a surgery presentation of a closed oriented three-manifold. -/
theorem exists_isSurgeryPresentation (L : SpatialFramedLink) :
    ∃ M : ClosedOrientedManifold 3, L.IsSurgeryPresentation M.orientation := by
  obtain ⟨τ, hτ⟩ := L.exists_hasTubeFramings
  obtain ⟨M, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
  exact ⟨M, L, isIsotopicUnoriented_refl L, τ, ψ, σ, hτ, g⟩

/-- A manifold presented by a framed link is connected. -/
theorem IsSurgeryPresentation.connectedSpace {L : SpatialFramedLink} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} (h : L.IsSurgeryPresentation o) : ConnectedSpace M := by
  obtain ⟨L', -, τ, ψ, σ, -, g⟩ := h
  exact g.connectedSpace

end Canon.SpatialFramedLink
