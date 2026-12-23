import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBall
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Surgery seen in the orbits of a flow

A flow on a four-manifold exhibits surgery on a link when, among its orbits, those through a
section over the exterior of the link and those through new solid tori are glued as the pieces of
the surgery are. A level crossed once by each of these orbits is then the result of the surgery.

## Main definitions

* `Canon.FlowHandle.orbitSet`: the points of the orbits through given points.
* `Canon.FlowHandle.IsFlowSurgery`: the orbits through a section and solid tori exhibit surgery.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.FlowHandle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The points of the orbits through `A`. -/
def orbitSet (φ : ℝ → M → M) (A : Set M) : Set M := {x | ∃ y ∈ A, ∃ t, φ t y = x}

/-- Among the orbits of `φ`, those through the section `κ` over the exterior of `L` and those
through the solid tori `s` are glued as in surgery along the tubes `τ`, the two circle factors of
the punctured tori being exchanged, and the orbits of the cores are new. -/
structure IsFlowSurgery (φ : ℝ → M → M) (L : Link)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (κ : SphereThree → M)
    (s : Fin L.numComponents → ℝ × ℂ → M) : Prop where
  tubes : L.IsOpenTubeFamily τ
  exterior_localDiffeomorph : ∀ p ∉ L.sphereImage, ∀ t : ℝ,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ κ) (t, p)
  exterior_injective : InjOn (orbitMap φ κ) (univ ×ˢ L.sphereImageᶜ)
  solid_localDiffeomorph : ∀ i (q : ℝ × ℝ × ℂ),
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 4) ∞ (fun q => φ q.1 (s i q.2)) q
  solid_periodic : ∀ i t z, s i (t + 1, z) = s i (t, z)
  gluing : ∀ i t u, ∀ r : ℝ, 0 < r → ∃ a,
    s i (t, r * unitPoint u) = φ a (κ (toSphereThree (τ i (u, r * unitPoint t))))
  core_eq_imp : ∀ i j t u a, φ a (s i (t, 0)) = s j (u, 0) →
    a = 0 ∧ i = j ∧ ∃ k : ℤ, u = t + k
  core_notMem : ∀ i t a, φ a (s i (t, 0)) ∉ κ '' L.sphereImageᶜ

/-- The orbits of the surgery: those of the section and those of the cores. -/
def surgeryOrbits (φ : ℝ → M → M) (L : Link) (κ : SphereThree → M)
    (s : Fin L.numComponents → ℝ × ℂ → M) : Set M :=
  orbitSet φ (κ '' L.sphereImageᶜ ∪ ⋃ i, range fun t => s i (t, 0))

end Canon.FlowHandle

end
