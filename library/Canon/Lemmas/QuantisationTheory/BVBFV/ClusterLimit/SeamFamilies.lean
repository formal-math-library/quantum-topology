/-
Factors with flat parts at every stratum of coordinates at a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatPartsSum
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.GlobalLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamData
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamFamily

/-!
# Seam families

A factor has a seam family in coordinates at a seam if its forms there extend to a family with the
width varying which has flat parts at every stratum at the seam, with the data of the stratum.
A product of such factors with few loops has seam parts.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.HasSeamFamily`: the property.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.exists_hasSeamParts_of_seamFamilies`
* `QuantisationTheory.BVBFV.ClusterLimit.tendsto_configurationIntegral_of_seamFamilies`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}

/-- **A seam family of a factor**: its forms in the coordinates with the width varying, with flat
parts at every stratum at the seam. -/
def SeamCentring.HasSeamFamily (K : SeamCentring P seam W t c e s) (es : P.M → Coord N)
    (ν : Coord N) (j : SeamFactor P k m) (ends : Fin k × Fin k) : Prop :=
  ∃ ρ : ℝ → ConfigurationVector (n + 1) k m →
      (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin j.degree]→L[ℝ] ℝ,
    (∀ᶠ h in 𝓝[>] 0, ∀ w ∈ K.coords '' s, ∀ x : Fin j.degree → ConfigurationVector (n + 1) k m,
      ρ h w (fun l => (x l, 0)) = K.factorForm h w j x) ∧
    ∀ z ∈ K.coords '' s, (seamSet (coordsHeight n) z).Nonempty → ∃ S ∈ 𝓝 z,
      HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z
        seamHeights pointSeparations (S ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z)
        (K.seamShearing es ν z) ends ρ

variable {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → Coord N} {ν : Coord N}

/-- **Seam parts of a product** from seam families of its factors and few loops. -/
theorem SeamCentring.exists_hasSeamParts_of_seamFamilies (K : SeamCentring P seam W t c e s)
    (hW : IsSeamHeight P seam W t) (hfr : IsSeamFrame A es t ν W)
    (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (L : List (SeamFactor P k m))
    (ends : Fin L.length → Fin k × Fin k)
    (hloops : ∀ β : Finset (Fin k), β.Nonempty → HasLowLoops (List.finRange L.length) ends n β)
    (hfam : ∀ i : Fin L.length, K.HasSeamFamily es ν L[i] (ends i)) :
    ∃ η : ∀ i : Fin L.length, ℝ → ConfigurationVector (n + 1) k m →
        (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin L[i].degree]→L[ℝ] ℝ,
      (∀ᶠ h in 𝓝[>] 0, ∀ i : Fin L.length, ∀ w ∈ K.coords '' s,
        ∀ x : Fin L[i].degree → ConfigurationVector (n + 1) k m,
        η i h w (fun l => (x l, 0)) = K.factorForm h w L[i] x) ∧
      ∀ z ∈ K.coords '' s, (seamSet (coordsHeight n) z).Nonempty →
        HasSeamParts (fun v => K.base (Sum.inl v)) z (K.coords '' s) (List.finRange L.length)
          (fun i => L[i].degree) ends η := by
  choose η hη hparts using hfam
  refine ⟨η, eventually_all.2 hη, fun z hz hseam => K.hasSeamParts_of_flatParts hW hfr heW hz
    (fun v hv => hloops _ ⟨_, blockRoot_mem_blockSet hv⟩) fun i _ => hparts i z hz hseam⟩

/-- **The limit of configuration integrals from seam families.** -/
theorem tendsto_configurationIntegral_of_seamFamilies (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (G : GaugeData (n + 1) P.M P.N) (hincl : G.incl = P.incl) (L : List (SeamFactor P k m))
    (ends : Fin L.length → Fin k × Fin k) (ς : ℂ)
    (hloops : ∀ β : Finset (Fin k), β.Nonempty → HasLowLoops (List.finRange L.length) ends n β)
    {F₀ : (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1 + 1) + m * (n + 1)) → ConfigurationVector (n + 1) k m) → ℝ}
    (hint : ∀ᶠ h in 𝓝[>] 0, IsConfigurationIntegrable P.orientation P.boundaryOrientation
      fun x y w => (seamIntegrand G L h x y w : ℂ))
    (hoff : ∀ x y, (∀ v, x v ∉ seam) →
      ∃ O ∈ 𝓝 (x, y), ∀ᶠ h in 𝓝[>] 0, ∀ p ∈ O, seamIntegrand G L h p.1 p.2 = F₀ p.1 p.2)
    (hform : ∀ (x : Fin k → P.M) (y : Fin m → P.N), Injective x → Injective y →
      (∀ v, (𝓡∂ (n + 1 + 1)).IsInteriorPoint (x v)) → (∃ v, x v ∈ seam) →
      ∃ Ω : ConfigurationVector (n + 1) k m [⋀^Fin (k * (n + 1 + 1) + m * (n + 1))]→ₗ[ℝ] ℂ,
        ∀ w, (F₀ x y w : ℂ) = Ω w)
    (hfam : ∀ c e u₀, (∀ v, u₀.1 v ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).target) →
      (∀ b, u₀.2 b ∈ (extChartAt (𝓡 (n + 1)) (e b)).target) →
      ∃ s : Set (ConfigurationVector (n + 1) k m), IsCompact s ∧ u₀ ∈ s ∧
      s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}] u₀ ∧ ∃ K : SeamCentring P seam W t c e s,
      ∀ i : Fin L.length, K.HasSeamFamily es ν L[i] (ends i)) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (fun x y w => ς * (F₀ x y w : ℂ)) ∧
      Tendsto (fun h => configurationIntegral P.orientation P.boundaryOrientation
          fun x y w => ς * (seamIntegrand G L h x y w : ℂ)) (𝓝[>] 0)
        (𝓝 (configurationIntegral P.orientation P.boundaryOrientation
          fun x y w => ς * (F₀ x y w : ℂ))) := by
  refine tendsto_configurationIntegral_of_seamParts hW G hincl L ends ς hint hoff hform
    fun c e u₀ hb he => ?_
  obtain ⟨s, hs, hu₀, hsA, K, hK⟩ := hfam c e u₀ hb he
  exact ⟨s, hs, hu₀, hsA, K, K.exists_hasSeamParts_of_seamFamilies hW hfr heW L ends hloops hK⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
