/-
Moving the integral over one point of the seam from one form of a product into another.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.HeadIntegral
import Canon.Lemmas.FieldTheoryResults.BVBFV.PermutationIntegral

/-!
# One slot of a product of forms on configurations

A form `χ` at the `r`th of `k + 1` points and a form `μ` on all of them have a fibre integral `ν`
along the point `r`, on tuples of the other `k` points.  The integral over `k + 1` points of the
product of any forms at the other points with `χ` and `μ` is the integral over `k` points of their
product with `ν`.

## Main definitions

* `QuantisationTheory.BVBFV.slotIntegrand`: the product on `k + 1` points.
* `QuantisationTheory.BVBFV.pairIntegrand`: the product on `k` points.

## Main results

* `QuantisationTheory.BVBFV.exists_slotFibre`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function Manifold
open scoped Manifold ContDiff
open _root_.BVBFV (HomForm degreeSum wedgeValue PowerVector ConfigurationVector
  configurationIntegral IsConfigurationIntegrable)
open FieldTheoryResults.BVBFV (configurationPermute configurationIntegral_permute
  isConfigurationIntegrable_permute wedgeValue_comp_perm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k p D₂ D : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The points other than the `r`th, of a vector of tuples. -/
def slotRest (r : Fin (k + 1)) : PowerVector n (k + 1) →L[ℝ] PowerVector n k :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (r.succAbove j)

/-- The forms `χ` at the `r`th point and `μ` on all points. -/
def slotForms (χ : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ)
    (μ : (Fin (k + 1) → N) → PowerVector n (k + 1) [⋀^Fin D₂]→L[ℝ] ℝ) (r : Fin (k + 1))
    (y : Fin (k + 1) → N) : List (HomForm (PowerVector n (k + 1))) :=
  [⟨p, (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from χ (y r)).compContinuousLinearMap
      (ContinuousLinearMap.proj r)⟩, ⟨D₂, μ y⟩]

/-- The product of forms `F` at the points other than the `r`th with `χ` at it and with `μ`, as an
integrand on configurations of `k + 1` points. -/
def slotIntegrand (χ : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ)
    (μ : (Fin (k + 1) → N) → PowerVector n (k + 1) [⋀^Fin D₂]→L[ℝ] ℝ) (r : Fin (k + 1))
    (F : (Fin k → N) → List (HomForm (PowerVector n k))) :
    (Fin 0 → M) → (Fin (k + 1) → N) →
      (Fin (0 * (n + 1) + (k + 1) * n) → ConfigurationVector n 0 (k + 1)) → ℂ := fun _ y w =>
  (wedgeValue ((F (y ∘ r.succAbove)).map (·.comp (slotRest r)) ++ slotForms χ μ r y)
    (fun a => (w a).2) : ℂ)

/-- The product of forms `F` with a form `ν`, as an integrand on configurations of `k` points. -/
def pairIntegrand (F : (Fin k → N) → List (HomForm (PowerVector n k)))
    (ν : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    (Fin 0 → M) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun _ y w =>
  (wedgeValue (F y ++ [⟨D, ν y⟩]) (fun a => (w a).2) : ℂ)

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

open Classical in
/-- **The integral over one slot moves into a form on the other points.** -/
theorem exists_slotFibre (χ : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ)
    (μ : (Fin (k + 1) → N) → PowerVector n (k + 1) [⋀^Fin D₂]→L[ℝ] ℝ) (r : Fin (k + 1))
    (hD : p + D₂ = D + n)
    (hsmooth : ∀ (q : Fin k → ℕ)
      (θ : ∀ j, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q j)]→L[ℝ] ℝ),
      (∀ j, IsSmoothForm (𝓡 n) (θ j)) → (∑ j, q j) + D = k * n →
        IsConfigurationIntegrable oM oN (slotIntegrand χ μ r (tupleFactors θ))) :
    ∃ ν : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
      ∀ F : (Fin k → N) → List (HomForm (PowerVector n k)),
        (∀ y, degreeSum (F y) + D = 0 * (n + 1) + k * n) →
        IsConfigurationIntegrable oM oN (slotIntegrand χ μ r F) →
          IsConfigurationIntegrable oM oN (pairIntegrand F ν) ∧
            configurationIntegral oM oN (slotIntegrand χ μ r F) =
              configurationIntegral oM oN (pairIntegrand F ν) := by
  set σ : Equiv.Perm (Fin (k + 1)) :=
    (finSuccEquiv' (Fin.last k)).trans (finSuccEquiv' r).symm with hσ
  have hσlast : σ (Fin.last k) = r := by simp [hσ]
  have hσhead : ∀ j : Fin k, σ (Fin.castAdd 1 j) = r.succAbove j := fun j => by
    have : (Fin.castAdd 1 j : Fin (k + 1)) = (Fin.last k).succAbove j := by
      rw [Fin.succAbove_last]; rfl
    rw [this, hσ, Equiv.trans_apply, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
  set R : (Fin 0 → M) → (Fin (k + 1) → N) → List (HomForm (ConfigurationVector n 0 (k + 1))) :=
    fun _ y =>
      [⟨p, (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from
          χ (y (Fin.last k))).compContinuousLinearMap
        ((ContinuousLinearMap.proj (Fin.last k)).comp (ContinuousLinearMap.snd ℝ _ _))⟩,
      ⟨D₂, (μ (y ∘ σ.symm)).compContinuousLinearMap
        ((ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (σ.symm b)).comp
          (ContinuousLinearMap.snd ℝ _ _))⟩] with hRdef
  -- the product is the renumbered product with the slot last
  have key : ∀ F, slotIntegrand (M := M) χ μ r F = fun x y w =>
      headIntegrand R F x (y ∘ σ) (configurationPermute n 0 σ ∘ w) := by
    intro F
    funext x y w
    simp only [slotIntegrand, headIntegrand, hRdef]
    refine congrArg Complex.ofReal ?_
    rw [← _root_.BVBFV.wedgeValue_map_comp _ (configurationPermute n 0 σ), List.map_append,
      List.map_map, show (fun a => (w a).2) =
        ⇑(ContinuousLinearMap.snd ℝ (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))
          (Fin (k + 1) → EuclideanSpace ℝ (Fin n))) ∘ w from rfl,
      ← _root_.BVBFV.wedgeValue_map_comp, List.map_append, List.map_map]
    refine congrArg (wedgeValue · w) (congrArg₂ (· ++ ·) ?_ ?_)
    · rw [show (fun j => (y ∘ σ) (Fin.castAdd 1 j)) = y ∘ r.succAbove from
        funext fun j => congrArg y (hσhead j)]
      refine List.map_congr_left fun a _ => ?_
      refine congrArg (Sigma.mk a.1) (ContinuousAlternatingMap.ext fun v => ?_)
      refine congrArg a.2 (funext fun i => funext fun j => ?_)
      simp [slotRest, headVector, configurationPermute, hσhead]
    · simp only [slotForms, List.map_cons, List.map_nil, comp_apply, HomForm.comp,
        show (y ∘ σ) ∘ σ.symm = y from funext fun b => by simp]
      refine congrArg₂ (fun a b => [(⟨p, a⟩ : HomForm (ConfigurationVector n 0 (k + 1))), ⟨D₂, b⟩])
        (ContinuousAlternatingMap.ext fun v => ?_) (ContinuousAlternatingMap.ext fun v => ?_)
      · have e : ∀ b, b = r →
            (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from χ (y r)) (fun i => (v i).2 r) =
              (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from χ (y b))
                (fun i => (v i).2 b) := by
          rintro b rfl
          rfl
        exact e _ hσlast
      · refine congrArg (μ y) (funext fun i => funext fun b => ?_)
        simp [configurationPermute]
  have halt : ∀ F x y (π : Equiv.Perm (Fin (0 * (n + 1) + (k + 1) * n))) w,
      headIntegrand (m := 1) R F x y (w ∘ π) =
        ((Equiv.Perm.sign π : ℤ) : ℂ) * headIntegrand R F x y w := by
    intro F x y π w
    simp only [headIntegrand, wedgeValue_comp_perm]
    push_cast
    ring
  have hback : ∀ F, IsConfigurationIntegrable oM oN (slotIntegrand χ μ r F) →
      IsConfigurationIntegrable oM oN (headIntegrand R F) := by
    intro F hF
    have h := isConfigurationIntegrable_permute σ.symm
      (F := slotIntegrand (M := M) χ μ r F) (fun x y π w => by
        simp only [slotIntegrand]
        rw [show (fun a => ((w ∘ π) a).2) = (fun a => (w a).2) ∘ π from rfl, wedgeValue_comp_perm]
        push_cast
        ring) hF
    rwa [key, show (fun x y (w : Fin (0 * (n + 1) + (k + 1) * n) →
        ConfigurationVector n 0 (k + 1)) => (fun x y w =>
          headIntegrand R F x (y ∘ σ) (configurationPermute n 0 σ ∘ w)) x (y ∘ σ.symm)
            (configurationPermute n 0 σ.symm ∘ w)) = headIntegrand R F from
      funext fun x => funext fun y => funext fun w => by
        show headIntegrand R F x ((y ∘ σ.symm) ∘ σ) _ = _
        rw [show (y ∘ σ.symm) ∘ σ = y from funext fun b => by simp]
        refine congrArg (headIntegrand R F x y) (funext fun a => Prod.ext rfl (funext fun b => ?_))
        simp [configurationPermute]] at h
  have hR : ∀ (q : Fin k → ℕ) (θ : ∀ j, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q j)]→L[ℝ] ℝ),
      (∀ j, IsSmoothForm (𝓡 n) (θ j)) →
        IsConfigurationIntegrable oM oN (frontIntegrand R θ) := by
    intro q θ hθ
    rw [frontIntegrand_eq_headIntegrand]
    by_cases hq : (∑ j, q j) + D = k * n
    · exact hback _ (hsmooth q θ hθ hq)
    · have h0 : headIntegrand R (tupleFactors θ) = fun _ _ _ => 0 := by
        funext x y w
        simp only [headIntegrand, Complex.ofReal_eq_zero]
        refine _root_.BVBFV.wedgeValue_of_degree_ne _ ?_ _
        rw [_root_.BVBFV.degreeSum_append, show ∀ l : List (HomForm (PowerVector n k)),
            degreeSum (l.map (·.comp (headVector (K := 0) (m := 1)))) = degreeSum l from
              fun l => _root_.BVBFV.degreeSum_map_compContinuousLinearMap _ _,
          tupleFactors, List.ofFn_eq_map, _root_.BVBFV.degreeSum_map, ← List.ofFn_eq_map,
          List.sum_ofFn]
        simp only [hRdef, degreeSum, Nat.add_zero, Nat.zero_mul, Nat.zero_add, Nat.add_one_mul]
        omega
      rw [h0]
      exact Supplements.isConfigurationIntegrable_zero
  set s : ℝ := (((Equiv.Perm.sign σ ^ n : ℤˣ) : ℤ) : ℝ) * frameConstant n k 0 1 with hs
  refine ⟨fun y => s • fibreForm oM oN R D y, fun F hq hF => ?_⟩
  obtain ⟨hint, heq⟩ := configurationIntegral_headIntegrand hq hR oM (hback F hF)
  have hpair : pairIntegrand F (fun y => s • fibreForm oM oN R D y) =
      fun (_ : Fin 0 → M) y (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
        (s : ℂ) * (wedgeValue (F y ++ [⟨D, fibreForm oM oN R D y⟩]) (fun a => (w a).2) : ℂ) := by
    funext x y w
    simp [pairIntegrand, _root_.BVBFV.wedgeValue_smul (F y) []]
  refine ⟨hpair ▸ Supplements.isConfigurationIntegrable_const_mul _ hint, ?_⟩
  rw [key, configurationIntegral_permute oM oN σ _ (halt F), heq, hpair,
    Supplements.configurationIntegral_const_mul, hs]
  push_cast
  ring

end QuantisationTheory.BVBFV

end
