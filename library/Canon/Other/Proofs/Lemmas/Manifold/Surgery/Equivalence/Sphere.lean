import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.OffPoints
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink

/-!
# Every surgery on the sphere is surgery on a framed link

Tubes in the three-sphere are moved off the north pole and read in `ℝ³`. Their cores form a link,
and their transversal velocities along the cores are framings for which the tubes realise the
framing numbers.

## Main results

* `Canon.IsSurgeryExchange.exists_isSurgeryGluing`
* `Canon.IsSurgeryEquivalent.exists_isSurgeryPresentation`
* `Canon.isSurgeryGood_orientedSphereThree`
-/

noncomputable section

open Set Function Topology Module
open scoped Manifold ContDiff

namespace Canon

open SphereThree

/-- An exchange along tubes missing the north pole is a surgery gluing on the link of their
cores, read in space. -/
theorem IsSurgeryExchange.exists_isSurgeryGluing {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {n : ℕ} {τ : Fin n → ℝ × ℂ → SphereThree}
    {σ : Fin n → ℝ × ℂ → M} {ψ : SphereThree → M}
    (g : IsSurgeryExchange (ManifoldOrientation.sphere 3) o τ σ ψ)
    (hav : ∀ i p, τ i p ≠ northPole) :
    ∃ (K : Link) (T : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σ' : Fin K.numComponents → ℝ × ℂ → M),
      K.IsSurgeryGluing o T ψ σ' ∧ K.sphereImage = tubeCores τ := by
  set T : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p => ofSphereThree (τ i p)
  have hT : ∀ i p, toSphereThree (T i p) = τ i p := fun i p =>
    toSphereThree_ofSphereThree (hav i p)
  have hTs : IsTubeSystem T := g.source_tubes.ofSphereThree hav
  let K : Link := hTs.coreLink
  have hK : K.IsOpenTubeFamily T := hTs.isOpenTubeFamily
  have e : (fun i p => toSphereThree (T i p)) = τ := funext fun i => funext (hT i)
  exact ⟨K, T, σ, hK.isSurgeryGluing_of_isSurgeryExchange
    (show IsSurgeryExchange _ _ (fun i p => toSphereThree (T i p)) σ ψ from e ▸ g),
    hK.tubeCores_toSphereThree.symm.trans (congrArg tubeCores e)⟩

/-- Every surgery on the three-sphere is surgery on a framed link. -/
theorem IsSurgeryEquivalent.exists_isSurgeryPresentation {N : ClosedOrientedManifold 3}
    (hN : IsSurgeryEquivalent orientedSphereThree N) :
    ∃ L : SpatialFramedLink, L.IsSurgeryPresentation N.orientation := by
  have : Nonempty orientedSphereThree.carrier := ⟨northPole⟩
  obtain ⟨n, τ, σ, ψ, g, hav⟩ := hN.exists_tubes_avoiding (finite_singleton northPole)
  obtain ⟨K, T, σ', hgl, -⟩ := g.exists_isSurgeryGluing hav
  let L : SpatialFramedLink := ⟨K, Link.tubeVector T, hgl.tubes.isFraming_tubeVector⟩
  exact ⟨L, L, L.isIsotopicUnoriented_refl, T, ψ, σ',
    Link.hasTubeFramings_of_hasPushOffLinking hgl.tubes
      fun i => L.hasPushOffLinking_framingNumber i, hgl⟩

/-- Every surgery on the three-sphere has a surgery presentation. -/
theorem isSurgeryGood_orientedSphereThree : IsSurgeryGood orientedSphereThree :=
  fun N hN => ⟨N, hN, .refl N⟩

end Canon
