/-
The pairing of the structure of a generator with a periodic domain, on a diagram and on the diagram
with the handlebodies exchanged.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.IND.IndexFormula
import Canon.Lemmas.FloerAnalysis.SpinClass.BallIndependence
import Canon.Lemmas.FloerAnalysis.SpinPairing.TuplePairing
import Canon.Lemmas.HeegaardFloer.ChernPairingNeg
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.SeibergWitten.OppositeField

/-!
# The pairing of a generator with a periodic domain

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Proposition 7.5, for a diagram with analytic data: the first Chern class of the structure of a
generator pairs with a periodic domain to its Euler measure plus twice its point measure at the
generator.  The structure of a generator is conjugated when the handlebodies and the two families of
circles change places, and the first Chern class changes sign; so for a structure that is read on the
exchanged diagram the pairing is the negative of that number.

## Main results

* `Supplements.ExchangedBodies.hasChernPairing_conj`: `⟨c₁(s̄), H(φ)⟩ = -⟨c₁(s), H(φ)⟩`.
* `Supplements.ExchangedBodies.pairing_eq_measures`: the pairing of the structure of a generator.
* `Supplements.ExchangedBodies.pairing_exchanged_eq_neg_measures`: with the handlebodies exchanged
  it has the opposite sign.
-/

open scoped Manifold ContDiff
open Set Function Manifold HeegaardFloer FloerAnalysis

noncomputable section

namespace Supplements.ExchangedBodies

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The pairing of the first Chern class with a domain changes sign when the structure is replaced
by its conjugate. -/
theorem hasChernPairing_conj [TopologicalSpace.MetrizableSpace M] {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {φ : M → ℤ} {s : Manifold.VectorFieldClass (𝓡 3) M} {k : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s k) :
    HasChernPairing o H₁ H₂ α β φ (SmoothEulerStructure.conj s) (-k) := by
  obtain ⟨e, he, u, hu, θ, ho, rfl, hus, hθ, hθ1, hd, hk⟩ := h
  refine ⟨e, he, fun x => -u x, hu.neg, θ, ho, (SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm,
    hus.neg_section, hθ, hθ1, hd, ?_⟩
  rw [SeibergWitten.degree_neg_field o he θ u]
  push_cast
  linarith

variable (D : AnalyticDiagram o) {q : Fin (D.genus + 1 - 1) → D.Surface}
  {s : Manifold.VectorFieldClass (𝓡 3) M} {P : D.Surface → ℤ} {k : ℤ}

/-- **The pairing of the structure of a generator** with a periodic domain is the Euler measure of
the domain plus twice its point measure at the generator, for a numbering of the generator in which
the `k`-th point lies on the `k`-th lower circle. -/
theorem pairing_eq_measures (hqa : ∀ k, q k ∈ range (D.lower k))
    (hqb : SymmetricProductSpace.mk q ∈ torus (range ∘ D.upper))
    (hs : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) (D.inclusion ∘ q) s)
    (hP : Manifold3.IsPeriodicDomain univ (⋃ i, range (D.lower i)) (⋃ i, range (D.upper i))
      {D.basepoint} P)
    (hk : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0) s k) :
    (k : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) P +
      2 * pointMeasure (range ∘ D.lower) (range ∘ D.upper) P (SymmetricProductSpace.mk q) := by
  have hD := D.isDiagram.isPointed
  have hι := D.isDiagram.complexStructure
  obtain ⟨ha, hb, hab⟩ :=
    DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
      fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨r, hrb, hrq⟩ := hqb
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r q).1 hrq
  obtain ⟨w, hw, v, hv, hball, rfl⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hs
  obtain ⟨e, he, -, -, -, ho, -⟩ := id hk
  obtain ⟨K, hK, hKe⟩ := SpinPairing.exists_hasChernPairing_tuple (n := D.genus) hD he ho
    hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq ha hb hab
    (fun i => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hι.isEmbedding
      hι.contMDiff hι.injective_mfderiv (fun _ => rfl) (D.isDiagram.lower_isSmoothEmbedding i)).1)
    (fun i => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hι.isEmbedding
      hι.contMDiff hι.injective_mfderiv (fun _ => rfl) (D.isDiagram.upper_isSmoothEmbedding i)).1)
    hw τ hqa (fun k => by simpa [hτ] using hrb (τ k)) hv hball hP
  rw [SpinAdmissible.hasChernPairing_unique hD hk hK, hKe, IND.pointMeasure_mk]

/-- **With the handlebodies exchanged the pairing changes sign**: the first Chern class of a
structure of a generator that is read on the diagram with the handlebodies and the families of
circles exchanged pairs with a periodic domain to the negative of its Euler measure less twice its
point measure at the generator. -/
theorem pairing_exchanged_eq_neg_measures
    (hx : SymmetricProductSpace.mk q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (hs : IsGeneratorSpinClass D.upperBody D.lowerBody (fun i => D.inclusion ∘ D.upper i)
      (fun i => D.inclusion ∘ D.lower i) (D.inclusion D.basepoint) (D.inclusion ∘ q) s)
    (hP : Manifold3.IsPeriodicDomain univ (⋃ i, range (D.lower i)) (⋃ i, range (D.upper i))
      {D.basepoint} P)
    (hk : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0) s k) :
    (k : ℚ) = -(eulerMeasure (range ∘ D.lower) (range ∘ D.upper) P +
      2 * pointMeasure (range ∘ D.lower) (range ∘ D.upper) P (SymmetricProductSpace.mk q)) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : TopologicalSpace.MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  obtain ⟨⟨r, hra, hrq⟩, hb⟩ := hx
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r q).1 hrq
  rw [← hrq] at hb ⊢
  have h := pairing_eq_measures D hra hb
    (hs.conjugate (Equiv.refl _) (Equiv.refl _) τ.symm (fun _ => rfl) (fun _ => rfl)
      fun k => by simp [hτ]) hP (hasChernPairing_conj hk)
  push_cast at h
  linarith

end Supplements.ExchangedBodies

end
