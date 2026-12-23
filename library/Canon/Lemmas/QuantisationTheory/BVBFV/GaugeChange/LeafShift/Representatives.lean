/-
A space of residual fields with representatives moved by exact forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.GluingExact
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.AcyclicPair

/-!
# Moving representatives by exact forms

For a space of residual fields with zero differential, adding exact forms with Dirichlet conditions
to the representatives, and to the propagator a smooth form whose derivative is the change of the
kernel, gives again such a space, with the same classes.

## Main definitions

* `QuantisationTheory.BVBFV.moveRepresentatives`: the space.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair

variable {n : ℕ} {P : PolarisedManifold n}

/-- An exact form with Dirichlet conditions on a union of components is closed. -/
theorem extDeriv_eq_zero_of_exact {s : Set P.N} {q : ℕ}
    {η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (h : η ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q) :
    Manifold.extDeriv (𝓡∂ (n + 1)) η = 0 := by
  cases q with
  | zero =>
    obtain rfl := (Submodule.mem_bot ℝ).1 h
    exact map_zero (extDerivLinear (𝓡∂ (n + 1)) P.M 0)
  | succ q =>
    obtain ⟨ν, rfl⟩ := h
    exact Manifold.extDeriv_extDeriv ν.2.1

/-- A closed form with conditions on `∂₂M` is orthogonal to exact ones with conditions on
`∂₁M`. -/
theorem wedgeIntegral_exact_right {i j : ℕ} (hij : i + j = n + 1)
    (b : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart i)
    (hb : Manifold.extDeriv (𝓡∂ (n + 1)) b.1 = 0)
    {η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ}
    (hη : η ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart j) :
    P.wedgeIntegral b.1 η = 0 := by
  cases j with
  | zero =>
    obtain rfl := (Submodule.mem_bot ℝ).1 hη
    exact wedgeIntegral_zero_right _
  | succ j =>
    obtain ⟨ν, rfl⟩ := hη
    have h := wedgeIntegral_extDeriv (show i + j = n by omega) b ν
    rw [hb, wedgeIntegral_zero_left] at h
    exact (mul_eq_zero.1 (neg_eq_zero.1 h.symm)).resolve_left (by simp)

/-- A closed form with conditions on `∂₁M` is orthogonal to exact ones with conditions on
`∂₂M`. -/
theorem wedgeIntegral_exact_left {i j : ℕ} (hij : i + j = n + 1)
    (a : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart j)
    (ha : Manifold.extDeriv (𝓡∂ (n + 1)) a.1 = 0)
    {η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hη : η ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart i) :
    P.wedgeIntegral η a.1 = 0 := by
  cases i with
  | zero =>
    obtain rfl := (Submodule.mem_bot ℝ).1 hη
    exact wedgeIntegral_zero_left _
  | succ i =>
    obtain ⟨ν, rfl⟩ := hη
    refine (wedgeIntegral_extDeriv (show i + j = n by omega) ν a).trans ?_
    rw [ha, wedgeIntegral_zero_right, mul_zero, neg_zero]

/-- Renaming the degree keeps exactness. -/
theorem castForm_mem_relativeExactForms {s : Set P.N} {i j : ℕ} (h : i = j)
    {η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hη : η ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s i) :
    castForm h η ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s j := by
  subst h
  exact hη

variable (W : ResidualSpace P)
  (δA : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r))

/-- The change of a combination of degree `q`. -/
def moveTerm (q : ℕ) (r : W.Res) : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q :=
  if h : W.deg r = q then ⟨castForm h (δA r).1, castForm_mem_relativeForms h (δA r)⟩ else 0

/-- The change of a combination is exact. -/
theorem sum_moveTerm_mem
    (hA : ∀ r, (δA r).1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r))
    (q : ℕ) (a : W.Res → ℝ) :
    (∑ r, a r • moveTerm W δA q r).1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q := by
  rw [Submodule.coe_sum]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  unfold moveTerm
  split
  next h => exact castForm_mem_relativeExactForms h (hA r)
  next => exact Submodule.zero_mem _

/-- The values of a moved combination. -/
theorem sum_wedgeValue_moved (q : ℕ) (a : W.Res → ℝ) (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ r, a r * wedgeValue [⟨W.deg r, (W.chi r + δA r).1 x⟩] w =
      (formA W q a).1 x w + (∑ r, a r • moveTerm W δA q r).1 x w := by
  show _ = _ + evaluation x w (∑ r, a r • moveTerm W δA q r)
  rw [formA_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul, ← mul_add]
  refine congrArg (a r * ·) ?_
  show _ = _ + (moveTerm W δA q r).1 x w
  unfold moveTerm
  split
  next h =>
    subst h
    refine (wedgeValue_singleton_apply _ w).trans ?_
    exact congrArg₂ (· + ·)
      (wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1))) ((W.chi r).1 x) w).symm rfl
  next h =>
    refine (wedgeValue_singleton_of_ne h _ w).trans (Eq.symm ?_)
    exact (congrArg₂ (· + ·) (wedgeValue_singleton_of_ne h _ w) rfl).trans (zero_add 0)

variable (δB : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r))
  (hW : ∀ r s, W.differential r s = 0)
  (hA : ∀ r, (δA r).1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r))
  (hB : ∀ r, (δB r).1 ∈
    relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r))

include hW hA hB in
/-- The moved families are dual. -/
theorem moved_duality (r s : W.Res) (h : W.deg r = W.deg s) :
    P.wedgeIntegral (W.chiDual r + δB r).1 (W.chi s + δA s).1 =
      P.wedgeIntegral (W.chiDual r).1 (W.chi s).1 := by
  have hij : n + 1 - W.deg r + W.deg s = n + 1 := by have := W.deg_le r; omega
  have hd : Manifold.extDeriv (𝓡∂ (n + 1)) (δA s).1 = 0 := extDeriv_eq_zero_of_exact (hA s)
  rw [Submodule.coe_add, Submodule.coe_add, P.wedgeIntegral_add_left (W.chiDual r).2.1 (δB r).2.1
    ((W.chi s).2.1.add (δA s).2.1), P.wedgeIntegral_add_right (W.chiDual r).2.1 (W.chi s).2.1
    (δA s).2.1, P.wedgeIntegral_add_right (δB r).2.1 (W.chi s).2.1 (δA s).2.1,
    wedgeIntegral_exact_right hij (W.chiDual r) (extDeriv_chiDual_of_zero W hW r) (hA s),
    wedgeIntegral_exact_left hij (W.chi s) (extDeriv_chi_of_zero W hW s) (hB r),
    wedgeIntegral_exact_left hij (δA s) hd (hB r), add_zero, add_zero, add_zero]

include hW hA in
/-- Moved representatives of the `A`-fields are closed. -/
theorem extDeriv_moved_chi (r : W.Res) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (W.chi r + δA r).1 = 0 :=
  (map_add (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart _) (W.chi r)
    (δA r)).trans ((congrArg₂ (· + ·) (extDeriv_chi_of_zero W hW r)
      (extDeriv_eq_zero_of_exact (hA r))).trans (add_zero _))

include hW hB in
/-- Moved representatives of the `B`-fields are closed. -/
theorem extDeriv_moved_chiDual (r : W.Res) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (W.chiDual r + δB r).1 = 0 :=
  (map_add (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart _) (W.chiDual r)
    (δB r)).trans ((congrArg₂ (· + ·) (extDeriv_chiDual_of_zero W hW r)
      (extDeriv_eq_zero_of_exact (hB r))).trans (add_zero _))

include hA in
/-- Moved cycles represent every class. -/
theorem moved_exists_cycle (q : ℕ) (θ : P.closedA q) : ∃ a : W.Res → ℝ,
    (∀ r, W.deg r ≠ q → a r = 0) ∧ (∀ s, ∑ r, a r * W.differential r s = 0) ∧
      ∃ θ' : P.closedA q, P.classA q θ' = P.classA q θ ∧
        ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
          θ'.1.1 x w = ∑ r, a r * wedgeValue [⟨W.deg r, (W.chi r + δA r).1 x⟩] w := by
  obtain ⟨a, ha, ha', θ', hθ', hv⟩ := W.exists_cycle q θ
  set E := ∑ r, a r • moveTerm W δA q r
  have hE := sum_moveTerm_mem W δA hA q a
  have hker : θ'.1 + E ∈
      LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q) := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 θ'.2, zero_add]
    exact extDeriv_eq_zero_of_exact hE
  refine ⟨a, ha, ha', ⟨θ'.1 + E, hker⟩, Eq.trans ?_ hθ', fun x w => ?_⟩
  · refine (Submodule.Quotient.eq _).2 ?_
    show (θ'.1 + E).1 - θ'.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q
    rw [Submodule.coe_add, add_sub_cancel_left]
    exact hE
  · rw [sum_wedgeValue_moved W δA q a x w, formA_apply, ← hv x w]
    rfl

include hW hA in
/-- An exact moved cycle is zero. -/
theorem moved_exists_primitive (q : ℕ) (a : W.Res → ℝ) (θ : P.closedA q)
    (ha : ∀ r, W.deg r ≠ q → a r = 0)
    (hv : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      θ.1.1 x w = ∑ r, a r * wedgeValue [⟨W.deg r, (W.chi r + δA r).1 x⟩] w)
    (h0 : P.classA q θ = 0) : ∃ c : W.Res → ℝ, ∀ s, ∑ r, c r * W.differential r s = a s := by
  refine ⟨0, fun s => ?_⟩
  rw [eq_zero_of_classA_formA W hW (q := q) (b := a) ha ?_]
  · simp
  refine ((Submodule.Quotient.eq _ (x := θ) (y := ⟨_, formA_mem_ker W hW ha⟩)).2 ?_).symm.trans
    h0
  show θ.1.1 - (formA W q a).1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q
  convert sum_moveTerm_mem W δA hA q a using 1
  funext x
  exact ContinuousAlternatingMap.ext fun w => sub_eq_iff_eq_add'.2
    ((hv x w).trans (sum_wedgeValue_moved W δA q a x w))

variable (ν : P.PairForm n)
  (hν : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν)
  (hν₁ : ∀ z ∈ P.aPart, ∀ y : P.M, ∀ (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
    ν (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0)
  (hν₂ : ∀ z ∈ P.bPart, ∀ x : P.M, ∀ (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
    ν (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0)
  (hdν : ∀ (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν x w =
      ∑ r, (-1) ^ (n + (n + 1) * W.deg r) *
        (crossValue ((W.chi r + δA r).1 x.1) ((W.chiDual r + δB r).1 x.2) w -
          crossValue ((W.chi r).1 x.1) ((W.chiDual r).1 x.2) w))

/-- **The space with moved representatives.** -/
@[reducible]
def moveRepresentatives : ResidualSpace P :=
  { W with
    chi := fun r => W.chi r + δA r
    chiDual := fun r => W.chiDual r + δB r
    duality := fun r s h => by
      rw [moved_duality W δA δB hW hA hB r s h]
      exact W.duality r s h
    extDeriv_chi := fun r x w => by
      rw [Finset.sum_eq_zero fun s _ => by rw [hW r s, zero_mul]]
      exact congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (W.deg r + 1)]→L[ℝ] ℝ => f w)
        (congrFun (extDeriv_moved_chi W δA hW hA r) x)
    extDeriv_chiDual := fun s x w => by
      rw [Finset.sum_eq_zero fun r _ => by rw [hW r s, mul_zero, zero_mul]]
      exact congrArg
        (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - W.deg s + 1)]→L[ℝ] ℝ => f w)
        (congrFun (extDeriv_moved_chiDual W δB hW hB s) x)
    exists_cycle := moved_exists_cycle W δA hA
    exists_primitive := moved_exists_primitive W δA hW hA
    propagator := W.propagator + ν
    smooth_propagator := by
      have h := W.smooth_propagator.sub (isSmoothOnTwoPoints_of_isSmoothForm hν.neg)
      rwa [sub_neg_eq_add] at h
    propagator_aPart := fun z hz y hne u w =>
      (congrArg₂ (· + ·) (W.propagator_aPart z hz y hne u w) (hν₁ z hz y u w)).trans (add_zero _)
    propagator_bPart := fun z hz x hne u w =>
      (congrArg₂ (· + ·) (W.propagator_bPart z hz x hne u w) (hν₂ z hz x u w)).trans (add_zero _)
    extDeriv_propagator := fun x hx w => by
      rw [Manifold.extDeriv_add_apply
        ((W.smooth_propagator.contDiffWithinAt x hx).differentiableWithinAt (by simp))
        (((isSmoothOnTwoPoints_of_isSmoothForm hν).contDiffWithinAt x hx).differentiableWithinAt
          (by simp))]
      refine (congrArg₂ (· + ·) (W.extDeriv_propagator x hx w) (hdν x w)).trans ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [← mul_add, add_sub_cancel]
    propagator_sphere := fun y hy => by
      have h := tendsto_integral_spherePair_sub W.smooth_propagator hν.neg hy
        (W.propagator_sphere y hy)
      rwa [sub_neg_eq_add] at h }

end QuantisationTheory.BVBFV
