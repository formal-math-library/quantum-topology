/-
Seam families from forms with a width.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamFamilies

/-!
# Seam families of forms with a width

The slices of a form on points, or on pairs of points, with a width have seam families as soon as
their readings with the width varying have flat parts at every stratum at the seam.  Seam families
of factors at the same points add, and only see the factor at small widths.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasSeamFamily_pointSlice`, `..._pairSlice`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasSeamFamily_point_add`, `..._pair_add`
-/

open Set Filter Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m N q : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {K : SeamCentring P seam W t c e s} {es : P.M → Coord N} {ν : Coord N} {ends : Fin k × Fin k}

/-- **A seam family of the slices of a form on points and widths.** -/
theorem SeamCentring.hasSeamFamily_pointSlice
    (σ : (x : P.M × ℝ) → TangentSpace ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ)
    (p : Fin k ⊕ Fin m) {f : ℝ → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hf : ∀ᶠ h in 𝓝[>] 0, f h =
      Manifold.pullback (𝓡∂ (n + 2)) ((𝓡∂ (n + 2)).prod 𝓘(ℝ)) (fun y : P.M => (y, h)) σ)
    (hparts : ∀ z ∈ K.coords '' s, (seamSet (coordsHeight n) z).Nonempty → ∃ S ∈ 𝓝 z,
      HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z
        seamHeights pointSeparations (S ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z)
        (K.seamShearing es ν z) ends (K.pointReading σ p)) :
    K.HasSeamFamily es ν (SeamFactor.point p q f) ends := by
  refine ⟨K.pointReading σ p, ?_, hparts⟩
  filter_upwards [hf] with h hh w hw x
  refine (SeamCentring.pointReading_fst (SeamCentring.symm_patchPosition_mem hw p) x).trans ?_
  simp only [SeamCentring.factorForm, hh]
  rfl

/-- **A seam family of the slices of a form on pairs and widths.** -/
theorem SeamCentring.hasSeamFamily_pairSlice
    (σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ)
    (p p' : Fin k ⊕ Fin m) {f : ℝ → P.PairForm q}
    (hf : ∀ᶠ h in 𝓝[>] 0, f h =
      Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) (fun y : P.M × P.M => (y, h)) σ)
    (hparts : ∀ z ∈ K.coords '' s, (seamSet (coordsHeight n) z).Nonempty → ∃ S ∈ 𝓝 z,
      HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z
        seamHeights pointSeparations (S ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z)
        (K.seamShearing es ν z) ends (K.pairReading σ p p')) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' q f) ends := by
  refine ⟨K.pairReading σ p p', ?_, hparts⟩
  filter_upwards [hf] with h hh w hw x
  refine (SeamCentring.pairReading_fst (SeamCentring.symm_patchPosition_mem hw p)
    (SeamCentring.symm_patchPosition_mem hw p') x).trans ?_
  simp only [SeamCentring.factorForm, hh]
  rfl

/-- **Seam families at one point add.** -/
theorem SeamCentring.hasSeamFamily_point_add {p : Fin k ⊕ Fin m}
    {f g : ℝ → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hf : K.HasSeamFamily es ν (SeamFactor.point p q f) ends)
    (hg : K.HasSeamFamily es ν (SeamFactor.point p q g) ends) :
    K.HasSeamFamily es ν (SeamFactor.point p q fun h x => f h x + g h x) ends := by
  obtain ⟨ρ, hρ, hρp⟩ := hf
  obtain ⟨ρ', hρ', hρp'⟩ := hg
  let r : ℝ → ConfigurationVector (n + 1) k m →
    (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin q]→L[ℝ] ℝ := ρ
  let r' : ℝ → ConfigurationVector (n + 1) k m →
    (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin q]→L[ℝ] ℝ := ρ'
  refine ⟨r + r', ?_, fun z hz hs => ?_⟩
  · filter_upwards [hρ, hρ'] with h h1 h2 w hw x
    refine (ContinuousAlternatingMap.add_apply _ _ _).trans ?_
    refine (congrArg₂ (· + ·) (h1 w hw x) (h2 w hw x)).trans ?_
    exact (ContinuousAlternatingMap.add_apply _ _ _).symm
  · obtain ⟨S, hS, h1⟩ := hρp z hz hs
    obtain ⟨S', hS', h2⟩ := hρp' z hz hs
    exact ⟨S ∩ S', inter_mem hS hS',
      (h1.mono (inter_subset_inter_left _ inter_subset_left)).add
        (h2.mono (inter_subset_inter_left _ inter_subset_right))⟩

/-- **Seam families at one pair add.** -/
theorem SeamCentring.hasSeamFamily_pair_add {p p' : Fin k ⊕ Fin m} {f g : ℝ → P.PairForm q}
    (hf : K.HasSeamFamily es ν (SeamFactor.pair p p' q f) ends)
    (hg : K.HasSeamFamily es ν (SeamFactor.pair p p' q g) ends) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' q fun h x => f h x + g h x) ends := by
  obtain ⟨ρ, hρ, hρp⟩ := hf
  obtain ⟨ρ', hρ', hρp'⟩ := hg
  let r : ℝ → ConfigurationVector (n + 1) k m →
    (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin q]→L[ℝ] ℝ := ρ
  let r' : ℝ → ConfigurationVector (n + 1) k m →
    (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin q]→L[ℝ] ℝ := ρ'
  refine ⟨r + r', ?_, fun z hz hs => ?_⟩
  · filter_upwards [hρ, hρ'] with h h1 h2 w hw x
    refine (ContinuousAlternatingMap.add_apply _ _ _).trans ?_
    refine (congrArg₂ (· + ·) (h1 w hw x) (h2 w hw x)).trans ?_
    exact (ContinuousAlternatingMap.add_apply _ _ _).symm
  · obtain ⟨S, hS, h1⟩ := hρp z hz hs
    obtain ⟨S', hS', h2⟩ := hρp' z hz hs
    exact ⟨S ∩ S', inter_mem hS hS',
      (h1.mono (inter_subset_inter_left _ inter_subset_left)).add
        (h2.mono (inter_subset_inter_left _ inter_subset_right))⟩

/-- **Multiples of seam families at one pair.** -/
theorem SeamCentring.hasSeamFamily_pair_smul (a : ℝ) {p p' : Fin k ⊕ Fin m} {f : ℝ → P.PairForm q}
    (hf : K.HasSeamFamily es ν (SeamFactor.pair p p' q f) ends) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' q fun h x => a • f h x) ends := by
  obtain ⟨ρ, hρ, hparts⟩ := hf
  refine ⟨a • ρ, hρ.mono fun h hh w hw x => ?_, fun z hz hz' => ?_⟩
  · exact (congrArg (a * ·) (hh w hw x)).trans rfl
  · obtain ⟨S, hS, hflat⟩ := hparts z hz hz'
    exact ⟨S, hS, hflat.smul a⟩

/-- **A seam family only sees the factor at small widths**: at a point. -/
theorem SeamCentring.hasSeamFamily_point_congr {p : Fin k ⊕ Fin m}
    {f g : ℝ → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hf : K.HasSeamFamily es ν (SeamFactor.point p q f) ends)
    (heq : ∀ᶠ h in 𝓝[>] 0, g h = f h) :
    K.HasSeamFamily es ν (SeamFactor.point p q g) ends := by
  obtain ⟨ρ, hρ, hρp⟩ := hf
  refine ⟨ρ, ?_, hρp⟩
  filter_upwards [hρ, heq] with h h1 h2 w hw x
  refine (h1 w hw x).trans ?_
  simp only [SeamCentring.factorForm, h2]
  rfl

/-- **A seam family only sees the factor at small widths**: at a pair. -/
theorem SeamCentring.hasSeamFamily_pair_congr {p p' : Fin k ⊕ Fin m} {f g : ℝ → P.PairForm q}
    (hf : K.HasSeamFamily es ν (SeamFactor.pair p p' q f) ends)
    (heq : ∀ᶠ h in 𝓝[>] 0, g h = f h) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' q g) ends := by
  obtain ⟨ρ, hρ, hρp⟩ := hf
  refine ⟨ρ, ?_, hρp⟩
  filter_upwards [hρ, heq] with h h1 h2 w hw x
  refine (h1 w hw x).trans ?_
  simp only [SeamCentring.factorForm, h2]
  rfl

end QuantisationTheory.BVBFV.ClusterLimit

end
