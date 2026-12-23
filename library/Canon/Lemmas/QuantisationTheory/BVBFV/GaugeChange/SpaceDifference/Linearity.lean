/-
Linearity of the products and changes of primitives on one complex.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Products

/-!
# Linearity in the primitives

Reading a form in a degree, the changes made by primitives and the sums of products are linear.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair

variable {n : ℕ} {P : PolarisedManifold n}

/-- Reading in a degree is additive. -/
theorem degreeCast_add {p q : ℕ}
    (η η' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) :
    degreeCast q (η + η') = degreeCast q η + degreeCast q η' := by
  by_cases h : p = q
  · subst h
    simp only [degreeCast_self]
  · simp only [degreeCast_of_ne h, add_zero]

/-- Reading in a degree is homogeneous. -/
theorem degreeCast_smul {p q : ℕ} (c : ℝ)
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) :
    degreeCast q (c • η) = c • degreeCast q η := by
  by_cases h : p = q
  · subst h
    simp only [degreeCast_self]
  · simp only [degreeCast_of_ne h, smul_zero]

/-- The derivative of a form read in a degree. -/
theorem extDeriv_degreeCast {p q : ℕ}
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (degreeCast q η) =
      degreeCast (q + 1) (Manifold.extDeriv (𝓡∂ (n + 1)) η) := by
  by_cases h : p = q
  · subst h
    simp only [degreeCast_self]
  · rw [degreeCast_of_ne h, degreeCast_of_ne (by omega)]
    exact map_zero (extDerivLinear (𝓡∂ (n + 1)) P.M q)

/-- Values on pairs are additive on the left. -/
theorem crossValue_add_left {p q N : ℕ}
    (a a' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue ((a + a') y) b w = crossValue (a y) b w + crossValue (a' y) b w := by
  by_cases h : p + q = N
  · refine (crossLeft_apply h _ (fun _ => b) (y, y) w).symm.trans ((map_add _ a a').trans ?_)
    exact congrArg₂ (· + ·) (crossLeft_apply h a (fun _ => b) (y, y) w)
      (crossLeft_apply h a' (fun _ => b) (y, y) w)
  · exact (crossValue_eq_zero_of_ne h _ _ _).trans ((congrArg₂ (· + ·)
      (crossValue_eq_zero_of_ne h _ _ _) (crossValue_eq_zero_of_ne h _ _ _)).trans
        (add_zero 0)).symm

/-- Values on pairs are additive on the right. -/
theorem crossValue_add_right {p q N : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b b' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a ((b + b') y) w = crossValue a (b y) w + crossValue a (b' y) w := by
  by_cases h : p + q = N
  · refine (crossRight_apply h (fun _ => a) _ (y, y) w).symm.trans ((map_add _ b b').trans ?_)
    exact congrArg₂ (· + ·) (crossRight_apply h (fun _ => a) b (y, y) w)
      (crossRight_apply h (fun _ => a) b' (y, y) w)
  · exact (crossValue_eq_zero_of_ne h _ _ _).trans ((congrArg₂ (· + ·)
      (crossValue_eq_zero_of_ne h _ _ _) (crossValue_eq_zero_of_ne h _ _ _)).trans
        (add_zero 0)).symm

/-- Values on pairs are homogeneous on the left. -/
theorem crossValue_smul_left {p q N : ℕ} (c : ℝ)
    (a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue ((c • a) y) b w = c * crossValue (a y) b w := by
  by_cases h : p + q = N
  · exact (crossLeft_apply h _ (fun _ => b) (y, y) w).symm.trans ((map_smul _ c a).trans
      (congrArg (c * ·) (crossLeft_apply h a (fun _ => b) (y, y) w)))
  · exact (crossValue_eq_zero_of_ne h _ _ _).trans
      (mul_eq_zero_of_right c (crossValue_eq_zero_of_ne h _ _ _)).symm

/-- Values on pairs are homogeneous on the right. -/
theorem crossValue_smul_right {p q N : ℕ} (c : ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a ((c • b) y) w = c * crossValue a (b y) w := by
  by_cases h : p + q = N
  · exact (crossRight_apply h (fun _ => a) _ (y, y) w).symm.trans ((map_smul _ c b).trans
      (congrArg (c * ·) (crossRight_apply h (fun _ => a) b (y, y) w)))
  · exact (crossValue_eq_zero_of_ne h _ _ _).trans
      (mul_eq_zero_of_right c (crossValue_eq_zero_of_ne h _ _ _)).symm

/-- Values on pairs with the zero form on the left. -/
theorem crossValue_zero_form_left {p q N : ℕ}
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue ((0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) y) b w = 0 := by
  have h := crossValue_add_left (n := n) (P := P)
    (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) 0 b y w
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- Products are additive in the first family. -/
theorem productSum_add_left {R : Type} [Fintype R] {p q : R → ℕ} (c : R → ℝ)
    (A A' : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (p r))
    (B : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (q r)) (N : ℕ) :
    productSum c (A + A') B N = productSum c A B N + productSum c A' B N := by
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine (productSum_apply c (A + A') B N x w).trans (Eq.trans ?_
    (congrArg₂ (· + ·) (productSum_apply c A B N x w) (productSum_apply c A' B N x w)).symm)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (congrArg (c r * ·) (crossValue_add_left (A r).1 (A' r).1 ((B r).1 x.2) x.1 w)).trans
    (mul_add _ _ _)

variable {W : ResidualSpace P}

/-- The changes are additive in the primitives. -/
theorem changeFormA_add (a a' : PrimitivesA W) (r : W.Res) :
    changeFormA (a + a') r = changeFormA a r + changeFormA a' r := by
  refine Subtype.ext ?_
  have e : Manifold.extDeriv (𝓡∂ (n + 1)) ((a r).1 + (a' r).1) =
      Manifold.extDeriv (𝓡∂ (n + 1)) (a r).1 + Manifold.extDeriv (𝓡∂ (n + 1)) (a' r).1 :=
    funext fun x => ((a r).2.1.isSmoothFormOn _).extDeriv_add ((a' r).2.1.isSmoothFormOn _)
      (Set.mem_univ x)
  show degreeCast _ (Manifold.extDeriv _ ((a r).1 + (a' r).1)) +
      ∑ s, W.differential r s • degreeCast _ ((a s).1 + (a' s).1) =
    (degreeCast _ (Manifold.extDeriv _ (a r).1) + ∑ s, W.differential r s • degreeCast _ (a s).1) +
      (degreeCast _ (Manifold.extDeriv _ (a' r).1) +
        ∑ s, W.differential r s • degreeCast _ (a' s).1)
  simp only [e, degreeCast_add, smul_add, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

end QuantisationTheory.BVBFV

end
