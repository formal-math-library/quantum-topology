/-
The kernel of a product of regular factors along an embedded seam.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.BlockParts
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.FibreIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.PieceForm

/-!
# The kernel of one product of factors

The part of given degrees of the fibre form of a product of regular factors, pulled back along an
embedding of the seam, gives by integration over tuples of points of the seam the integral of the
product of fields of complementary degrees on the image with the factors.

## Main definitions

* `QuantisationTheory.BVBFV.termKernel`: the part.

## Main results

* `QuantisationTheory.BVBFV.isConfigurationIntegrable_frontIntegrand`
* `QuantisationTheory.BVBFV.IsSeamMap.configurationIntegral_termKernel`

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Function Manifold
open scoped Manifold ContDiff
open _root_.BVBFV (PolarisedManifold GaugeData PointFactor IsSmoothOnTwoPoints HomForm formsOn
  wedgeValue PowerVector ConfigurationVector configurationIntegral IsConfigurationIntegrable
  IsTopForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k K m : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}
  {L : List (PointFactor n K (k + m) P.M P.N)}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S]

variable (G L) in
/-- The part of degrees `deg` of the fibre form of a product, pulled back along `σ`, as a complex
form on tuples of points. -/
def termKernel (σ : S → P.N) (D : ℕ) (deg : Fin k → ℕ) :
    Σ r : ℕ, ((Fin k → S) → PowerVector n k [⋀^Fin r]→L[ℝ] ℝ) ×
      ((Fin k → S) → PowerVector n k [⋀^Fin r]→L[ℝ] ℝ) :=
  ⟨D, fun y => blockPart deg (pieceFibre σ id G L D y), 0⟩

/-- **Products of fields with regular factors are absolutely integrable.** -/
theorem isConfigurationIntegrable_frontIntegrand (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hL : ∀ j ∈ L, j.IsRegular) {q : Fin k → ℕ}
    {θ : ∀ r, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ}
    (hθ : ∀ r, IsSmoothForm (𝓡 n) (θ r)) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (frontIntegrand (factorForms G L) θ) := by
  have h := _root_.BVBFV.isConfigurationIntegrable_regular hincl heta
    (List.ofFn (fun r => PointFactor.boundary (Fin.castAdd m r) (q r) (θ r)) ++ L)
    (fun j hj => (List.mem_append.1 hj).elim
      (fun hj => by obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hj; exact hθ r) (hL j)) 1
  simp only [one_mul, List.map_append, List.map_ofFn] at h
  exact h

variable [T2Space S] [CompactSpace S] {oS : Manifold.Orientation (𝓡 n) S} {σ : S → P.N} {ε : ℝ}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
  [IsManifold (𝓡∂ (n + 1)) ∞ M'] [T2Space M'] [CompactSpace M']

/-- **The kernel of one product**: with fields of complementary degrees on the image it gives the
integral of the fields times the product, up to a constant. -/
theorem IsSeamMap.configurationIntegral_termKernel (h : IsSeamMap oS P.boundaryOrientation σ ε)
    (oM' : Manifold.Orientation (𝓡∂ (n + 1)) M') (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hL : ∀ j ∈ L, j.IsRegular) {u deg : Fin k → ℕ}
    (hq : ∀ r, u r + deg r = n) {D : ℕ} (hD : (∑ r, u r) + D = k * n)
    (β : ∀ r, formsOn P (Set.range σ) (u r))
    {F : (Fin 0 → M') → (Fin k → S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ}
    (hF : ∀ x y w, F x y w = (wedgeValue (List.ofFn (fun r => (⟨u r,
        (show EuclideanSpace ℝ (Fin n) [⋀^Fin (u r)]→L[ℝ] ℝ from
          Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1 (y r)).compContinuousLinearMap
          (ContinuousLinearMap.proj r)⟩ : HomForm (PowerVector n k))) ++
        [⟨D, (termKernel G L σ D deg).2.1 y⟩]) (fun a => (w a).2) : ℂ)) :
    IsConfigurationIntegrable oM' oS F ∧
      configurationIntegral P.orientation P.boundaryOrientation
          (frontIntegrand (factorForms G L) (q := u) fun r => (β r).1) =
        (frameConstant n k K m : ℂ) * (ε : ℂ) ^ k * configurationIntegral oM' oS F := by
  classical
  set f := fibreForm P.orientation P.boundaryOrientation (factorForms G L) D
  set T : (Fin 0 → M') → (Fin k → P.N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ :=
    tupleIntegrand (fun r => (β r).1) f
  obtain ⟨hT, hval⟩ := configurationIntegral_frontIntegrand (oM := P.orientation)
    (oN := P.boundaryOrientation) (R := factorForms G L) (θ := fun r => (β r).1) (D := D) oM'
    (fun q θ hθ => isConfigurationIntegrable_frontIntegrand hincl heta hL hθ)
    (fun r => (β r).2.1) (by simpa using hD)
  have htop : IsTopForm T := fun x y => by
    obtain ⟨Ω, hΩ⟩ := _root_.BVBFV.exists_alternatingMap_eq_wedgeValue
      (tupleFactors (fun r => (β r).1) y ++ [⟨D, f y⟩]) (0 * (n + 1) + k * n)
    exact ⟨((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).toLinearMap.compAlternatingMap
      (Ω.compLinearMap (LinearMap.snd ℝ _ _))), fun w => by simp [T, tupleIntegrand, hΩ]⟩
  have hsupp : ∀ x y, (∃ r, y r ∉ range σ) → ∀ w, T x y w = 0 := fun x y ⟨r, hr⟩ w => by
    simp only [T, tupleIntegrand]
    rw [_root_.BVBFV.wedgeValue_eq_zero_of_mem (q := u r) (List.mem_append_left _ ?_)]
    · simp
    · refine List.mem_ofFn.2 ⟨r, ?_⟩
      simp only [(β r).2.2 _ hr]
      rfl
  have hFT : F = powerPullback σ T := by
    funext x y w
    rw [hF]
    simp only [T, powerPullback, tupleIntegrand, termKernel]
    refine congrArg _ ((wedgeValue_front_blockPart hq _ _ _).trans ?_)
    rw [show (fun a => powerDeriv σ y (w a).2) = ⇑(powerDeriv σ y) ∘ fun a => (w a).2 from rfl,
      ← _root_.BVBFV.wedgeValue_map_comp, List.map_append, tupleFactors, List.map_ofFn]
    rfl
  obtain ⟨hint, heq⟩ := h.powerPullback_integral (oM := oM') (oM' := oM') htop hT hsupp
  rw [hFT]
  refine ⟨hint, ?_⟩
  have hε : (ε : ℂ) ^ k * (ε : ℂ) ^ k = 1 := by
    rw [← mul_pow, ← Complex.ofReal_mul, h.mul_self, Complex.ofReal_one, one_pow]
  rw [hval, heq, Complex.real_smul, Complex.ofReal_pow, mul_assoc, ← mul_assoc ((ε : ℂ) ^ k), hε,
    one_mul]

end QuantisationTheory.BVBFV
