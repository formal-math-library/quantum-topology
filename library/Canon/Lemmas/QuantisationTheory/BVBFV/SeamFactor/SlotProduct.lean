/-
A product over one point times a product over the other points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.FirstPointIntegral
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.PairSplit
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.SlotTransfer
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.WedgeTools

/-!
# A product over one point times a product over the others

A form `χ` at the `r`th of `k + 1` points and a form `A` on the tuples of the other `k` points
make a form on all of them.  Against forms at each point it integrates to a sign times the
integral over the one point times the integral over the tuples of the others.

## Main definitions

* `QuantisationTheory.BVBFV.slotProductForm`: the form on `k + 1` points.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_slotProduct`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function Manifold Set Module
open scoped Manifold ContDiff
open _root_.BVBFV (HomForm degreeSum wedgeValue wedgeForm PowerVector ConfigurationVector
  configurationIntegral IsConfigurationIntegrable configurationIntegrand configurationTarget)
open FieldTheoryResults.BVBFV (configurationPermute configurationIntegral_permute
  isConfigurationIntegrable_permute wedgeValue_comp_perm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k D p : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- The form `χ` at the `r`th point times the form `A` on the others. -/
def slotProductForm (χ : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ)
    (A : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) (r : Fin (k + 1))
    (y : Fin (k + 1) → N) : PowerVector n (k + 1) [⋀^Fin (p + D)]→L[ℝ] ℝ :=
  wedgeForm (p + D) [(⟨p, (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from
      χ (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ : HomForm _),
    ⟨D, (A (y ∘ r.succAbove)).compContinuousLinearMap (slotRest r)⟩]

/-- **The product over one point and the others.** -/
theorem configurationIntegral_slotProduct (hn : n ≠ 0) {q : Fin (k + 1) → ℕ} (r : Fin (k + 1))
    (θ : ∀ j, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q j)]→L[ℝ] ℝ)
    (hθ : IsSmoothForm (𝓡 n) (θ r)) {χ : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin p]→L[ℝ] ℝ}
    (hχ : IsSmoothForm (𝓡 n) χ) (hq : q r + p = n)
    (A : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (hint : IsConfigurationIntegrable oM oN
      (pairIntegrand (tupleFactors fun j => θ (r.succAbove j)) A)) :
    IsConfigurationIntegrable oM oN (pairIntegrand (tupleFactors θ) (slotProductForm χ A r)) ∧
      configurationIntegral oM oN (pairIntegrand (tupleFactors θ) (slotProductForm χ A r)) =
        (-1 : ℂ) ^ (q r * (∑ j : Fin k, if r ≤ j.castSucc then q j.succ else 0) + n * D +
            k * n + r.1 * n) *
          ((Manifold.integral (𝓡 n) oN (wedgeForms (θ r) χ) : ℝ) : ℂ) *
          configurationIntegral oM oN
            (pairIntegrand (tupleFactors fun j => θ (r.succAbove j)) A) := by
  set σt := Manifold.LocalCohomology.castForm hq (wedgeForms (θ r) χ) with hσt
  have hσc : ContinuousInCharts (𝓡 n) σt := by
    have := (WedgeAlgebra.isSmoothForm_wedgeForms hθ hχ).continuousInCharts
    rw [hσt]
    clear_value σt
    subst hq
    exact this
  have hσi : Manifold.integral (𝓡 n) oN σt = Manifold.integral (𝓡 n) oN (wedgeForms (θ r) χ) :=
    Manifold.LocalCohomology.integral_congr_finCongr oN hq.symm fun z v => by
      rw [hσt, Manifold.LocalCohomology.castForm_apply]
  set B : (Fin k → N) → List (HomForm (ConfigurationVector n 0 k)) := fun ys =>
    (tupleFactors (fun j => θ (r.succAbove j)) ys ++
        [(⟨D, A ys⟩ : HomForm (PowerVector n k))]).map fun a : HomForm (PowerVector n k) =>
      a.comp (ContinuousLinearMap.snd ℝ (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) (PowerVector n k))
  let Φ : (Fin 0 → M) → (Fin k → N) →
      ConfigurationVector n 0 k [⋀^Fin (0 * (n + 1) + k * n)]→L[ℝ] ℝ := fun _ ys =>
    wedgeForm _ (B ys)
  have hΦ : (fun x ys w => ((Φ x ys w : ℝ) : ℂ)) =
      pairIntegrand (M := M) (tupleFactors fun j => θ (r.succAbove j)) A := by
    funext x ys w
    refine congrArg Complex.ofReal ((_root_.BVBFV.wedgeForm_apply _ w).trans ?_)
    exact _root_.BVBFV.wedgeValue_map_comp _
      (ContinuousLinearMap.snd ℝ (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) (PowerVector n k)) w
  set τ : Equiv.Perm (Fin (k + 1)) := r.cycleRange.symm with hτ
  have hτ0 : τ 0 = r := Fin.cycleRange_symm_zero r
  have hτs : ∀ j, τ j.succ = r.succAbove j := Fin.cycleRange_symm_succ r
  set E := q r * (∑ j : Fin k, if r ≤ j.castSucc then q j.succ else 0) + n * D with hE
  -- the product is the renumbered product of the first point and the others
  have key : pairIntegrand (M := M) (tupleFactors θ) (slotProductForm χ A r) = fun x y w =>
      (-1 : ℂ) ^ E * _root_.BVBFV.firstPointProduct Φ σt x (y ∘ τ)
        (configurationPermute n 0 τ ∘ w) := by
    funext x y w
    set C : List (HomForm (EuclideanSpace ℝ (Fin n))) :=
      [⟨q r, θ r (y r)⟩, ⟨p, χ (y r)⟩] with hC
    have hCf : wedgeForm n C = σt (y r) := by
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [_root_.BVBFV.wedgeForm_apply, hC]
      refine (_root_.BVBFV.wedgeValue_pair _ _ hq v).trans ?_
      rw [hσt]
      exact (Manifold.LocalCohomology.castForm_apply hq (wedgeForms (θ r) χ) (y r) v).symm
    have hfirst : _root_.BVBFV.firstPointProduct Φ σt x (y ∘ τ) (configurationPermute n 0 τ ∘ w) =
        (wedgeValue ((tupleFactors (fun j => θ (r.succAbove j)) (y ∘ r.succAbove) ++
            [(⟨D, A (y ∘ r.succAbove)⟩ : HomForm (PowerVector n k))]).map
              (fun a : HomForm (PowerVector n k) => a.comp (slotRest r)) ++
          C.map (fun a : HomForm (EuclideanSpace ℝ (Fin n)) => a.comp
            (ContinuousLinearMap.proj r : PowerVector n (k + 1) →L[ℝ] EuclideanSpace ℝ (Fin n))))
          (fun a => (w a).2) : ℂ) := by
      rw [_root_.BVBFV.firstPointProduct, show Fin.tail (y ∘ τ) = y ∘ r.succAbove from
          funext fun j => congrArg y (hτs j), show (y ∘ τ) 0 = y r from congrArg y hτ0]
      refine congrArg Complex.ofReal ?_
      rw [show (show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from σt (y r)) = wedgeForm n C
        from hCf.symm]
      refine (wedgeValue_tail_firstPoint (B (y ∘ r.succAbove)) C _).symm.trans ?_
      rw [← _root_.BVBFV.wedgeValue_map_comp _ (configurationPermute n 0 τ),
        show (fun a => (w a).2) = ⇑(ContinuousLinearMap.snd ℝ
          (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) (Fin (k + 1) → EuclideanSpace ℝ (Fin n))) ∘ w
          from rfl,
        ← _root_.BVBFV.wedgeValue_map_comp]
      simp only [B, List.map_append, List.map_map]
      refine congrArg (wedgeValue · w) (congrArg₂ (· ++ ·) ?_ ?_)
      · rw [← List.map_append, ← List.map_append]
        refine List.map_congr_left fun a _ => ?_
        refine congrArg (Sigma.mk a.1) (ContinuousAlternatingMap.ext fun v => ?_)
        refine congrArg a.2 (funext fun i => funext fun j => ?_)
        simp [configurationPermute, _root_.BVBFV.configurationTail, slotRest, hτs]
      · refine List.map_congr_left fun a _ => ?_
        refine congrArg (Sigma.mk a.1) (ContinuousAlternatingMap.ext fun v => ?_)
        refine congrArg a.2 (funext fun i => ?_)
        simp [configurationPermute, _root_.BVBFV.boundaryProjection, hτ0]
    rw [hfirst, pairIntegrand, show ((-1 : ℂ)) = ((-1 : ℝ) : ℂ) by simp, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ?_
    set fs : Fin (k + 1) → HomForm (PowerVector n (k + 1)) := fun j =>
      ⟨q j, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q j)]→L[ℝ] ℝ from
        θ j (y j)).compContinuousLinearMap (ContinuousLinearMap.proj j)⟩ with hfs
    rw [show tupleFactors θ y = List.ofFn fs from rfl, slotProductForm,
      wedgeValue_wedgeForm_block _ _ [] (by simp [degreeSum]), List.append_nil,
      ← List.append_nil (List.ofFn fs), List.append_assoc, List.nil_append,
      ← List.nil_append (List.ofFn fs), wedgeValue_ofFn_succAbove fs r [], List.nil_append]
    simp only [List.map_append, List.map_cons, List.map_nil, hC]
    rw [show List.ofFn (fs ∘ r.succAbove) = (tupleFactors (fun j => θ (r.succAbove j))
        (y ∘ r.succAbove)).map (·.comp (slotRest r)) by
      simp only [tupleFactors, List.map_ofFn]
      rfl]
    set T := (tupleFactors (fun j => θ (r.succAbove j)) (y ∘ r.succAbove)).map (·.comp (slotRest r))
    set a : HomForm (PowerVector n (k + 1)) :=
      ⟨D, (A (y ∘ r.succAbove)).compContinuousLinearMap (slotRest r)⟩
    set c : HomForm (PowerVector n (k + 1)) :=
      ⟨p, (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from
        χ (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩
    have hswap : wedgeValue (T ++ fs r :: [c, a]) (fun i => (w i).2) =
        (-1 : ℝ) ^ (n * D) * wedgeValue (T ++ a :: [fs r, c]) (fun i => (w i).2) := by
      have h1 := wedgeValue_move_right (T ++ [fs r]) c [a] [] fun i => (w i).2
      have h2 := wedgeValue_move_right T (fs r) [a] [c] fun i => (w i).2
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h1 h2
      rw [h1, h2, ← mul_assoc, ← pow_add]
      refine congrArg₂ (fun (e : ℕ) z => (-1 : ℝ) ^ e * z) ?_ rfl
      simp only [c, a, fs, degreeSum]
      rw [← Nat.add_mul, Nat.add_comm p, hq]
      ring
    rw [hswap, ← mul_assoc, ← pow_add, List.append_assoc]
    rfl
  have halt : ∀ x y (π : Equiv.Perm (Fin (0 * (n + 1) + (k + 1) * n))) w,
      _root_.BVBFV.firstPointProduct Φ σt x y (w ∘ π) =
        ((Equiv.Perm.sign π : ℤ) : ℂ) * _root_.BVBFV.firstPointProduct Φ σt x y w := by
    intro x y π w
    simp only [_root_.BVBFV.firstPointProduct, wedgeValue_comp_perm]
    push_cast
    ring
  have hfi : IsConfigurationIntegrable oM oN (_root_.BVBFV.firstPointProduct Φ σt) :=
    _root_.BVBFV.isConfigurationIntegrable_firstPointProduct oM oN hσc (hΦ ▸ hint)
  refine ⟨?_, ?_⟩
  · rw [key]
    exact Supplements.isConfigurationIntegrable_const_mul _
      (isConfigurationIntegrable_permute τ halt hfi)
  · have hsgn : (((Equiv.Perm.sign τ ^ n : ℤˣ) : ℤ) : ℂ) = (-1) ^ (r.1 * n) := by
      rw [hτ, Equiv.Perm.sign_symm, Fin.sign_cycleRange, ← pow_mul]
      simp
    rw [key, BVBFV.configurationIntegral_mul_left, configurationIntegral_permute oM oN τ _ halt,
      hsgn, show configurationIntegral oM oN (_root_.BVBFV.firstPointProduct Φ σt) =
        (-1 : ℂ) ^ (k * n * n) * ((Manifold.integral (𝓡 n) oN σt : ℝ) : ℂ) *
          configurationIntegral oM oN (fun x ys w => (Φ x ys w : ℂ)) from
        _root_.BVBFV.configurationIntegral_firstPoint oM oN hn (hΦ ▸ hint) hfi, hΦ, hσi]
    have hpow : ∀ u v : ℕ, (-1 : ℂ) ^ (u + k * n + v) = (-1) ^ u * (-1) ^ v * (-1) ^ (k * n * n) := by
      intro u v
      rw [← pow_add, ← pow_add]
      refine neg_one_pow_congr ?_
      by_cases hk : Even k <;> by_cases hn : Even n <;>
        simp [Nat.even_add, Nat.even_mul, -Nat.not_even_iff_odd, hk, hn]
      tauto
    rw [hpow]
    ring

end QuantisationTheory.BVBFV

end
