/-
Readings of sharp orders of forms on pairs near the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpStrata
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashRest

/-!
# Readings of less than half the orders

A form on pairs and its differential are read near a pair with a point on the seam, not on the
diagonal of the seam, by coordinates through the feet and by the heights, as forms of sharp orders
below one half.  Such forms are regular along the seam.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsHalfReading`: the reading near a point.
* `QuantisationTheory.BVBFV.SeamRegularisation.HasHalfReadings`: the readings near the seam.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.HasHalfReadings.isSeamRegular`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Reading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {Y : Type*}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- Near `x₀` the forms `R` and `R'` are the pull-backs, by coordinates through `foot` and the
heights `h`, of forms of sharp orders below one half, the second the differential of the first
off the strata. -/
def IsHalfReading (foot : N → Y) (R : (y : N) → TangentSpace I y [⋀^Fin p]→L[ℝ] ℝ)
    (R' : (y : N) → TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ) (x₀ : N) (h : ι → N → ℝ) : Prop :=
  ∃ (m : ℕ) (φ : N → EuclideanSpace ℝ (Fin m)) (Ω : Set N) (U : Set (EuclideanSpace ℝ (Fin m)))
    (δ δ' : ℝ)
    (F : EuclideanSpace ℝ (Fin m) × (ι → ℝ) →
      (EuclideanSpace ℝ (Fin m) × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ)
    (F' : EuclideanSpace ℝ (Fin m) × (ι → ℝ) →
      (EuclideanSpace ℝ (Fin m) × (ι → ℝ)) [⋀^Fin (p + 1)]→L[ℝ] ℝ),
    (IsOpen Ω ∧ x₀ ∈ Ω ∧ 0 < δ ∧ ∀ y ∈ Ω, ∀ i, |h i y| < δ) ∧
      (ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ φ Ω ∧ MapsTo φ Ω U ∧
        ∀ y ∈ Ω, ∀ y' ∈ Ω, foot y = foot y' → φ y = φ y') ∧
      (δ' < 1 / 2 ∧ IsSharp (finBasis ℝ (EuclideanSpace ℝ (Fin m))) U δ' F ∧
        IsSharp (finBasis ℝ (EuclideanSpace ℝ (Fin m))) U δ' F') ∧
      (ContDiffOn ℝ ∞ F (U ×ˢ univ.pi fun _ => {a : ℝ | a ≠ 0 ∧ |a| < δ}) ∧
        ∀ z ∈ U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < δ}, extDeriv F z = F' z) ∧
      (∀ y ∈ Ω, R y = Manifold.pullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (ι → ℝ))
        (fun y => (φ y, fun i => h i y)) F y) ∧
      ∀ y ∈ Ω, R' y = Manifold.pullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (ι → ℝ))
        (fun y => (φ y, fun i => h i y)) F' y

variable {I} {foot : N → Y} {R : (y : N) → TangentSpace I y [⋀^Fin p]→L[ℝ] ℝ}
  {R' : (y : N) → TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ} {x₀ : N} {h : ι → N → ℝ}

/-- A reading of half the orders is a reading regular along the strata. -/
theorem IsHalfReading.exists_strataReading (hR : IsHalfReading I foot R R' x₀ h) :
    ∃ (Ω : Set N) (δ : ℝ), IsOpen Ω ∧ x₀ ∈ Ω ∧ 0 < δ ∧ (∀ y ∈ Ω, ∀ i, |h i y| < δ) ∧
      IsStrataReading I R R' Ω (fun y i => h i y) δ := by
  obtain ⟨m, φ, Ω, U, δ, δ', F, F', ⟨hΩ, hx, hδ, hsmall⟩, ⟨hφ, hmap, -⟩, ⟨hδ', hF, hF'⟩,
    ⟨hoff, hd⟩, hread, hread'⟩ := hR
  exact ⟨Ω, δ, hΩ, hx, hδ, hsmall, m, φ, U, F, F', hF.isStrataRegular (by linarith),
    hF'.isStrataRegular (by linarith), hoff, hd, hmap,
    fun y hy => hφ.contMDiffAt (hΩ.mem_nhds hy), hread, hread'⟩

end Reading

variable {k q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]

/-- **Readings of less than half the orders near the seam**, by coordinates through the feet of
the points on it. -/
structure HasHalfReadings (seam : S → M) (p : M → S) (t : M → ℝ)
    (R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ)
    (R' : (x : M × M) →
      TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) : Prop where
  both : ∀ s s' : S, s ≠ s' → IsHalfReading ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (Prod.map p p) R R'
    (seam s, seam s') (![fun x => t x.1, fun x => t x.2] : Fin 2 → M × M → ℝ)
  fst : ∀ (s : S) (y : M), y ∉ range seam → IsHalfReading ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
    (Prod.map p id) R R' (seam s, y) fun (_ : Unit) x => t x.1
  snd : ∀ (x : M) (s : S), x ∉ range seam → IsHalfReading ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
    (Prod.map id p) R R' (x, seam s) fun (_ : Unit) x => t x.2

variable [IsManifold (𝓡∂ (k + 1)) ∞ M] {seam : S → M} {p : M → S} {t : M → ℝ}
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S] in
/-- **Forms with such readings are regular along the seam.** -/
theorem HasHalfReadings.isSeamRegular (hR : HasHalfReadings seam p t R R')
    (hs : Manifold.IsSmoothFormOn ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
      ((range seam)ᶜ ×ˢ (range seam)ᶜ) R)
    (hd : ∀ x ∈ (range seam)ᶜ ×ˢ (range seam)ᶜ,
      Manifold.extDeriv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) R x = R' x) :
    IsSeamRegular seam t R R' where
  isSmoothFormOn := hs
  extDeriv_eq := hd
  both s s' hne := by
    obtain ⟨Ω, δ, hΩ, hx, hδ, hsmall, hread⟩ := (hR.both s s' hne).exists_strataReading
    refine ⟨Ω, δ, hΩ, hx, hδ, fun y hy => ⟨hsmall y hy 0, hsmall y hy 1⟩, ?_⟩
    rwa [show (fun x : M × M => ![t x.1, t x.2]) =
      fun y i => (![fun x => t x.1, fun x => t x.2] : Fin 2 → M × M → ℝ) i y from
        funext fun x => funext fun i => by fin_cases i <;> rfl]
  fst s y hy := by
    obtain ⟨Ω, δ, hΩ, hx, hδ, hsmall, hread⟩ := (hR.fst s y hy).exists_strataReading
    exact ⟨Ω, δ, hΩ, hx, hδ, fun z hz => hsmall z hz (), hread⟩
  snd x s hx' := by
    obtain ⟨Ω, δ, hΩ, hx, hδ, hsmall, hread⟩ := (hR.snd x s hx').exists_strataReading
    exact ⟨Ω, δ, hΩ, hx, hδ, fun z hz => hsmall z hz (), hread⟩

end QuantisationTheory.BVBFV.SeamRegularisation
