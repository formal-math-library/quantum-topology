import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CircleProduct
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Presentations of manifolds with a class on the first homology

Surgery on the empty link gives the sphere, which has no first homology. So a manifold with a
non-zero homomorphism on its first homology is presented only by links with components.

## Main results

* `Canon.Link.IsSurgeryGluing.numComponents_ne_zero`
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Link

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Surgery on a link without components has no first homology. -/
theorem IsSurgeryGluing.subsingleton_singularHomology_one (g : L.IsSurgeryGluing o τ ψ σ)
    (h : L.numComponents = 0) : Subsingleton (singularHomology 1 M) := by
  have := g.t2Space
  have he : ∀ q, q ∉ L.sphereImage := by
    rintro q ⟨x, hx, -⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact absurd i.isLt (by omega)
  have hψ : Continuous ψ := continuous_iff_continuousAt.2 fun q =>
    (g.exterior_localDiffeomorph q (he q)).contMDiffAt.continuousAt
  let e : SphereThree ≃ₜ M := hψ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ
    ⟨fun a b => g.exterior_injective (he a) (he b), fun x => by
      obtain ⟨q, -, hq⟩ | ⟨i, -⟩ := g.cover x
      · exact ⟨q, hq⟩
      · exact absurd i.isLt (by omega)⟩)
  have := (reducedHomology_sphere 3 (EuclideanSpace ℝ (Fin 4)) (by simp)).2 1 (by norm_num)
  have : Subsingleton (ReducedHomology M 1) :=
    (reducedEquivOfHomotopyEquiv e.toHomotopyEquiv 1).symm.injective.subsingleton
  exact (reducedHomologyEquiv M 0).symm.injective.subsingleton

/-- A manifold with a non-zero homomorphism on the first homology is presented only by links with
components. -/
theorem IsSurgeryGluing.numComponents_ne_zero (g : L.IsSurgeryGluing o τ ψ σ) {G : Type*}
    [AddCommGroup G] {c : singularHomology 1 M →+ G} (hc : c ≠ 0) : L.numComponents ≠ 0 :=
  fun h => hc <| by
    have := g.subsingleton_singularHomology_one h
    exact AddMonoidHom.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]

end Canon.Link
