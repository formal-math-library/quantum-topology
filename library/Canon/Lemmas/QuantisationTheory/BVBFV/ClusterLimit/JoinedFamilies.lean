/-
Seam families of gauge data with a width at a collar.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.CutOffFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ModelLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CollarCentring
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RegularPropagator

/-!
# Seam families of gauge data with a width at a collar

Coordinates straight for the collar exist near every configuration, so families in all of them give
gauge data with seam families.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.GaugeWidth.hasWidthFamilies_of_collar`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Metric Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation QuantisationTheory.BVBFV.CrossPropagator

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m N : ℕ} {P : PolarisedManifold (n + 1)}

/-- The ends of a pair do not see its forms. -/
theorem seamEnds_pair {q q' : ℕ} (v₀ : Fin k) (p p' : Fin k ⊕ Fin m) (f : ℝ → P.PairForm q)
    (g : ℝ → P.PairForm q') :
    seamEnds v₀ (SeamFactor.pair p p' q f : SeamFactor P k m) =
      seamEnds v₀ (SeamFactor.pair p p' q' g : SeamFactor P k m) := by
  rcases p <;> rcases p' <;> rfl

variable {seam W : Set P.M} {t : P.M → ℝ} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → Coord N} {ν : Coord N} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] {pr : P.M → S} {G : GaugeData (n + 1) P.M P.N}

/-- **Gauge data with a width have seam families** when they have them in all coordinates straight
for the collar. -/
theorem GaugeWidth.hasWidthFamilies_of_collar [IsManifold (𝓡 (n + 1)) ∞ S] {D : GaugeWidth G}
    (hW : IsSeamHeight P seam W t) (hfr : IsSeamFrame A es t ν W)
    (heW : ∀ x ∈ W, A.e x = es x + t x • ν) {σ : S → P.M}
    (hσ : ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 2)) ∞ σ)
    (hp : ContMDiffOn (𝓡∂ (n + 2)) (𝓡 (n + 1)) ∞ pr W) (hes : ∀ x ∈ W, es x = es (σ (pr x)))
    (heta : ∀ (k m : ℕ) (c : Fin k → P.M) (e : Fin m → P.N)
      (s : Set (ConfigurationVector (n + 1) k m)) (K : SeamCentring P seam W t c e s),
      IsCompact s → IsCollarCentring K pr → ∀ v₀ p p', p ≠ p' →
        K.HasSeamFamily es ν (SeamFactor.pair p p' (n + 1) D.eta)
          (seamEnds v₀ (SeamFactor.pair p p' (n + 1) D.eta : SeamFactor P k m)))
    (hchi : ∀ (k m : ℕ) (c : Fin k → P.M) (e : Fin m → P.N)
      (s : Set (ConfigurationVector (n + 1) k m)) (K : SeamCentring P seam W t c e s),
      IsCompact s → IsCollarCentring K pr → ∀ (v₀ : Fin k) r p,
        K.HasSeamFamily es ν (SeamFactor.point p (G.deg r) fun h => D.chi h r) (v₀, v₀) ∧
          K.HasSeamFamily es ν
            (SeamFactor.point p (n + 1 + 1 - G.deg r) fun h => D.chiDual h r) (v₀, v₀)) :
    D.HasWidthFamilies seam W t es ν := by
  intro k m c e u₀ hb he
  obtain ⟨s, hs, hu, hsn, K, -, hK⟩ := exists_collarCentring hW hp
    (fun x hx v h1 h2 => mfderiv_retraction_height_injective hfr heW hσ hp hes (hW.subset hx) h1 h2)
    (c := c) (e := e) hb he
  exact ⟨s, hs, hu, hsn, K, heta k m c e s K hs hK,
    fun v₀ r p => (hchi k m c e s K hs hK v₀ r p).1,
    fun v₀ r p => (hchi k m c e s K hs hK v₀ r p).2⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
