/-
The sums of products of primitives with representatives on one complex.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.PairSum
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Forms

/-!
# Products of primitives on one complex

For families `a`, `b` of forms one degree below the representatives, `d a + a D` and the same with
the transposed differential are the changes of the representatives.  The sums of products of `a`
with the dual representatives and of the representatives with `b` have as derivatives the changes
of the kernel, and for two changes they differ by the derivative of the products of `a` and `b`.

## Main definitions

* `QuantisationTheory.BVBFV.changeFormA`, `QuantisationTheory.BVBFV.changeFormB`: the changes.
* `QuantisationTheory.BVBFV.firstSum`, `QuantisationTheory.BVBFV.secondSum`,
  `QuantisationTheory.BVBFV.middleSum`: the sums of products.

## Main results

* `QuantisationTheory.BVBFV.extDeriv_firstSum`, `QuantisationTheory.BVBFV.extDeriv_secondSum`.
* `QuantisationTheory.BVBFV.extDeriv_middleSum`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair

section Values

variable {n : ℕ} {P : PolarisedManifold n}

/-- The values of a form read in a degree. -/
theorem degreeCast_apply {p q : ℕ}
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    degreeCast q η x w = wedgeValue [⟨p, η x⟩] w := by
  by_cases h : p = q
  · subst h
    rw [degreeCast_self]
    exact (wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1))) (η x) w).symm
  · rw [degreeCast_of_ne h]
    exact (wedgeValue_singleton_of_ne h _ w).symm

/-- The value of a form at a point, as a linear function. -/
def formEval {q : ℕ} (x : P.M) (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ((x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun η := η x w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forms of degrees that do not add up have no value on pairs. -/
theorem crossValue_eq_zero_of_ne {p q N : ℕ} (h : p + q ≠ N)
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b w = 0 :=
  dif_neg (by simpa [degreeSum] using h)

/-- A sum of forms read in one degree, on the left of a value on pairs. -/
theorem crossValue_sum_degreeCast_left {κ : Type} [Fintype κ] {p : κ → ℕ} {q j N : ℕ} (c : κ → ℝ)
    (ζ : ∀ i, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p i)]→L[ℝ] ℝ)
    (hp : ∀ i, c i ≠ 0 → q + j = N ∨ p i = q)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin j]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue ((∑ i, c i • degreeCast q (ζ i)) y) b w = ∑ i, c i * crossValue (ζ i y) b w := by
  by_cases h : q + j = N
  · refine (crossLeft_apply h _ (fun _ => b) (y, y) w).symm.trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg (c i * ·) ((crossLeft_apply h _ (fun _ => b) (y, y) w).trans
      (crossValue_degreeCast_left h (ζ i) b y w))
  · refine (crossValue_eq_zero_of_ne h _ _ _).trans (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases hc : c i = 0
    · exact mul_eq_zero_of_left hc _
    · exact mul_eq_zero_of_right _
        (crossValue_eq_zero_of_ne (by rw [(hp i hc).resolve_left h]; exact h) _ _ _)

/-- A sum of forms read in one degree, on the right of a value on pairs. -/
theorem crossValue_sum_degreeCast_right {κ : Type} [Fintype κ] {p : κ → ℕ} {q i N : ℕ}
    (c : κ → ℝ) (ζ : ∀ k, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p k)]→L[ℝ] ℝ)
    (hp : ∀ k, c k ≠ 0 → i + q = N ∨ p k = q)
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin i]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a ((∑ k, c k • degreeCast q (ζ k)) y) w = ∑ k, c k * crossValue a (ζ k y) w := by
  by_cases h : i + q = N
  · refine (crossRight_apply h (fun _ => a) _ (y, y) w).symm.trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg (c k * ·) ((crossRight_apply h (fun _ => a) _ (y, y) w).trans
      (crossValue_degreeCast_right h a (ζ k) y w))
  · refine (crossValue_eq_zero_of_ne h _ _ _).trans (Finset.sum_eq_zero fun k _ => ?_).symm
    by_cases hc : c k = 0
    · exact mul_eq_zero_of_left hc _
    · exact mul_eq_zero_of_right _
        (crossValue_eq_zero_of_ne (by rw [(hp k hc).resolve_left h]; exact h) _ _ _)

end Values

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- The sign of a product in the kernel. -/
abbrev kernelSign (r : W.Res) : ℝ :=
  (-1) ^ (n + (n + 1) * W.deg r)

/-- The sign of the transposed differential. -/
abbrev dualSign (r : W.Res) : ℝ :=
  (-1) ^ (n + 1 + W.deg r)

/-- Forms of the `A`-side one degree below the representatives. -/
abbrev PrimitivesA :=
  ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r - 1)

/-- Forms of the `B`-side one degree below the dual representatives. -/
abbrev PrimitivesB :=
  ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n - W.deg r)

variable {W} in
/-- The change `d a + a D` of the representatives of the `A`-fields. -/
def changeFormA (a : PrimitivesA W) (r : W.Res) :
    relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r) :=
  ⟨degreeCast (W.deg r) (Manifold.extDeriv (𝓡∂ (n + 1)) (a r).1) +
      ∑ s, W.differential r s • degreeCast (W.deg r) (a s).1,
    Submodule.add_mem _
      (degreeCast_mem_relativeForms _
        ⟨_, extDeriv_mem_relativeForms P.isClopen_aPart (a r)⟩)
      (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
        (degreeCast_mem_relativeForms _ (a s)))⟩

variable {W} in
/-- The change of the representatives of the `B`-fields, with the transposed differential. -/
def changeFormB (b : PrimitivesB W) (s : W.Res) :
    relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg s) :=
  ⟨degreeCast (n + 1 - W.deg s) (Manifold.extDeriv (𝓡∂ (n + 1)) (b s).1) +
      ∑ r, (dualSign W r * W.differential r s) • degreeCast (n + 1 - W.deg s) (b r).1,
    Submodule.add_mem _
      (degreeCast_mem_relativeForms _
        ⟨_, extDeriv_mem_relativeForms P.isClopen_aPart.compl (b s)⟩)
      (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _
        (degreeCast_mem_relativeForms _ (b r)))⟩

variable {W}

/-- The values on pairs of a change on the left. -/
theorem crossValue_changeFormA (a : PrimitivesA W) (r : W.Res) {j N : ℕ}
    (hj : W.deg r + j = N ∨ 1 ≤ W.deg r)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin j]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue ((changeFormA a r).1 y) b w =
      crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (a r).1 y) b w +
        ∑ s, W.differential r s * crossValue ((a s).1 y) b w := by
  classical
  let p : Option W.Res → ℕ := fun k => k.elim (W.deg r - 1 + 1) fun s => W.deg s - 1
  let c : Option W.Res → ℝ := fun k => k.elim 1 fun s => W.differential r s
  let ζ : ∀ k, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p k)]→L[ℝ] ℝ
    | none => Manifold.extDeriv (𝓡∂ (n + 1)) (a r).1
    | some s => (a s).1
  have e : (changeFormA a r).1 = ∑ k, c k • degreeCast (W.deg r) (ζ k) := by
    rw [Fintype.sum_option]
    show degreeCast _ _ + _ = (1 : ℝ) • _ + _
    rw [one_smul]
    rfl
  rw [e, crossValue_sum_degreeCast_left c ζ (fun k hk => ?_) b y w, Fintype.sum_option]
  · exact congrArg₂ (· + ·) (one_mul _) rfl
  · cases k with
    | none => exact hj.imp_right fun h => show W.deg r - 1 + 1 = W.deg r by omega
    | some s =>
      refine Or.inr ?_
      show W.deg s - 1 = W.deg r
      have hs : W.deg s = W.deg r + 1 := not_imp_comm.1 (W.differential_eq_zero r s) hk
      omega

/-- The values on pairs of a change on the right. -/
theorem crossValue_changeFormB (b : PrimitivesB W) (s : W.Res) {i N : ℕ}
    (hi : i + (n + 1 - W.deg s) = N ∨ W.deg s ≤ n)
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin i]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a ((changeFormB b s).1 y) w =
      crossValue a (Manifold.extDeriv (𝓡∂ (n + 1)) (b s).1 y) w +
        ∑ r, dualSign W r * W.differential r s * crossValue a ((b r).1 y) w := by
  classical
  let p : Option W.Res → ℕ := fun k => k.elim (n - W.deg s + 1) fun r => n - W.deg r
  let c : Option W.Res → ℝ := fun k => k.elim 1 fun r => dualSign W r * W.differential r s
  let ζ : ∀ k, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p k)]→L[ℝ] ℝ
    | none => Manifold.extDeriv (𝓡∂ (n + 1)) (b s).1
    | some r => (b r).1
  have e : (changeFormB b s).1 = ∑ k, c k • degreeCast (n + 1 - W.deg s) (ζ k) := by
    rw [Fintype.sum_option]
    show degreeCast _ _ + _ = (1 : ℝ) • _ + _
    rw [one_smul]
    rfl
  rw [e, crossValue_sum_degreeCast_right c ζ (fun k hk => ?_) a y w, Fintype.sum_option]
  · exact congrArg₂ (· + ·) (one_mul _) rfl
  · cases k with
    | none =>
      exact hi.imp_right fun h => show n - W.deg s + 1 = n + 1 - W.deg s by omega
    | some r =>
      refine Or.inr ?_
      show n - W.deg r = n + 1 - W.deg s
      have hr : W.deg s = W.deg r + 1 :=
        not_imp_comm.1 (W.differential_eq_zero r s) (right_ne_zero_of_mul hk)
      omega

variable (W)

/-- The products of primitives with forms of the `B`-side. -/
abbrev firstSum (a : PrimitivesA W)
    (B : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r)) :
    P.PairForm n :=
  productSum (kernelSign W) a B n

/-- The products of forms of the `A`-side with primitives. -/
abbrev secondSum (A : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r))
    (b : PrimitivesB W) : P.PairForm n :=
  productSum (fun r => kernelSign W r * (-1) ^ W.deg r) A b n

/-- The products of the two families of primitives. -/
abbrev middleSum {m : ℕ} {P : PolarisedManifold (m + 1)} (W : ResidualSpace P)
    (a : PrimitivesA W) (b : PrimitivesB W) : P.PairForm m :=
  productSum (fun r => kernelSign W r * (-1) ^ W.deg r) a b m

/-- The sign passing the transposed differential through the kernel. -/
theorem kernelSign_mul_dualSign {r s : W.Res} (h : W.differential r s ≠ 0) :
    kernelSign W s * dualSign W r = kernelSign W r * (-1) ^ W.deg r := by
  rw [kernelSign, not_imp_comm.1 (W.differential_eq_zero r s) h, ← pow_add, ← pow_add,
    show n + (n + 1) * (W.deg r + 1) + (n + 1 + W.deg r) =
      2 * (n + 1) + (n + (n + 1) * W.deg r + W.deg r) by ring, pow_add, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- The value of the derivative of a dual family. -/
theorem crossValue_extDeriv_right
    (B : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r))
    (hB : ∀ s x (w : Fin (n + 1 - W.deg s + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (B s).1 x w =
        ∑ r, dualSign W r * W.differential r s * wedgeValue [⟨n + 1 - W.deg r, (B r).1 x⟩] w)
    (s : W.Res) {i N : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin i]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a (Manifold.extDeriv (𝓡∂ (n + 1)) (B s).1 y) w =
      ∑ r, dualSign W r * W.differential r s * crossValue a ((B r).1 y) w := by
  have e : Manifold.extDeriv (𝓡∂ (n + 1)) (B s).1 =
      ∑ r, (dualSign W r * W.differential r s) • degreeCast (n + 1 - W.deg s + 1) (B r).1 :=
    funext fun x => ContinuousAlternatingMap.ext fun v => by
      refine (hB s x v).trans (Eq.trans ?_ (map_sum (formEval x v) _ _).symm)
      refine Finset.sum_congr rfl fun r _ => ?_
      exact (congrArg (_ * ·) (degreeCast_apply (B r).1 x v)).symm
  rw [e]
  refine crossValue_sum_degreeCast_right _ (fun r => (B r).1) (fun r hr => Or.inr ?_) a y w
  have hr' : W.deg s = W.deg r + 1 :=
    not_imp_comm.1 (W.differential_eq_zero r s) (right_ne_zero_of_mul hr)
  have := W.deg_le s
  omega

/-- The value of the derivative of a family. -/
theorem crossValue_extDeriv_left
    (A : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r))
    (hA : ∀ r x (w : Fin (W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (A r).1 x w =
        ∑ s, W.differential r s * wedgeValue [⟨W.deg s, (A s).1 x⟩] w)
    (r : W.Res) {j N : ℕ} (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin j]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) (A r).1 y) b w =
      ∑ s, W.differential r s * crossValue ((A s).1 y) b w := by
  have e : Manifold.extDeriv (𝓡∂ (n + 1)) (A r).1 =
      ∑ s, W.differential r s • degreeCast (W.deg r + 1) (A s).1 :=
    funext fun x => ContinuousAlternatingMap.ext fun v => by
      refine (hA r x v).trans (Eq.trans ?_ (map_sum (formEval x v) _ _).symm)
      refine Finset.sum_congr rfl fun s _ => ?_
      exact (congrArg (_ * ·) (degreeCast_apply (A s).1 x v)).symm
  rw [e]
  exact crossValue_sum_degreeCast_left _ (fun s => (A s).1)
    (fun s hs => Or.inr (not_imp_comm.1 (W.differential_eq_zero r s) hs)) b y w

/-- **The derivative of the first sum is the change of the kernel on the `A`-side.** -/
theorem extDeriv_firstSum (a : PrimitivesA W)
    (B : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r))
    (hB : ∀ s x (w : Fin (n + 1 - W.deg s + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (B s).1 x w =
        ∑ r, dualSign W r * W.differential r s * wedgeValue [⟨n + 1 - W.deg r, (B r).1 x⟩] w)
    (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (firstSum W a B) x w =
      ∑ r, kernelSign W r * crossValue ((changeFormA a r).1 x.1) ((B r).1 x.2) w := by
  refine (extDeriv_productSum _ _ _ _ x w).trans ((Finset.sum_congr rfl fun r _ =>
    congrArg (kernelSign W r * ·) (congrArg₂ (· + ·) rfl (congrArg ((-1) ^ (W.deg r - 1) * ·)
      (crossValue_extDeriv_right W B hB r ((a r).1 x.1) x.2 w)))).trans (Eq.trans ?_
    (Finset.sum_congr rfl fun r _ => congrArg (kernelSign W r * ·)
      (crossValue_changeFormA a r (Or.inl (by have := W.deg_le r; omega)) ((B r).1 x.2)
        x.1 w)).symm))
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h : W.differential r s = 0
  · rw [h]; ring
  · have hs := not_imp_comm.1 (W.differential_eq_zero r s) h
    have e₁ : W.deg s - 1 = W.deg r := by omega
    have e₂ : kernelSign W s * (-1) ^ (W.deg s - 1) * dualSign W r = kernelSign W r := by
      rw [mul_right_comm, kernelSign_mul_dualSign W h, e₁, mul_assoc, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, mul_one]
    linear_combination (W.differential r s * crossValue ((a s).1 x.1) ((B r).1 x.2) w) * e₂

/-- **The derivative of the second sum is the change of the kernel on the `B`-side.** -/
theorem extDeriv_secondSum
    (A : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r))
    (hA : ∀ r x (w : Fin (W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (A r).1 x w =
        ∑ s, W.differential r s * wedgeValue [⟨W.deg s, (A s).1 x⟩] w)
    (b : PrimitivesB W) (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (secondSum W A b) x w =
      ∑ r, kernelSign W r * crossValue ((A r).1 x.1) ((changeFormB b r).1 x.2) w := by
  refine (extDeriv_productSum _ _ _ _ x w).trans ((Finset.sum_congr rfl fun r _ =>
    congrArg (kernelSign W r * (-1) ^ W.deg r * ·) (congrArg₂ (· + ·)
      (crossValue_extDeriv_left W A hA r ((b r).1 x.2) x.1 w) rfl)).trans (Eq.trans ?_
    (Finset.sum_congr rfl fun r _ => congrArg (kernelSign W r * ·)
      (crossValue_changeFormB b r (Or.inl (by have := W.deg_le r; omega)) ((A r).1 x.1)
        x.2 w)).symm))
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_) (Finset.sum_comm.trans ?_)
  · rw [← mul_assoc, mul_assoc (kernelSign W r), ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, mul_one]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases h : W.differential r s = 0
  · rw [h]; ring
  · linear_combination -(W.differential r s * crossValue ((A s).1 x.1) ((b r).1 x.2) w) *
      kernelSign_mul_dualSign W h

section Middle

variable {m : ℕ} {P : PolarisedManifold (m + 1)} (W : ResidualSpace P)

/-- **The two sums for two changes differ by a derivative.** -/
theorem extDeriv_middleSum (a : PrimitivesA W) (b : PrimitivesB W) (x : P.M × P.M)
    (w : Fin (m + 1) →
      EuclideanSpace ℝ (Fin (m + 1 + 1)) × EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (middleSum W a b) x w =
      secondSum W (changeFormA a) b x w - firstSum W a (changeFormB b) x w := by
  refine (extDeriv_productSum _ _ _ _ x w).trans
    (Eq.trans ?_ (congrArg₂ (· - ·) (productSum_apply _ _ _ _ x w)
      (productSum_apply _ _ _ _ x w)).symm)
  have hj : ∀ r, W.deg r + (m + 1 - W.deg r) = m + 1 ∨ 1 ≤ W.deg r := fun r => by
    have := W.deg_le r; omega
  have hi : ∀ r, W.deg r - 1 + (m + 1 + 1 - W.deg r) = m + 1 ∨ W.deg r ≤ m + 1 := fun r => by
    have := W.deg_le r; omega
  refine Eq.trans ?_ (congrArg₂ (· - ·)
    (Finset.sum_congr rfl fun r _ => congrArg (kernelSign W r * (-1) ^ W.deg r * ·)
      (crossValue_changeFormA a r (hj r) ((b r).1 x.2) x.1 w))
    (Finset.sum_congr rfl fun r _ => congrArg (kernelSign W r * ·)
      (crossValue_changeFormB b r (hi r) ((a r).1 x.1) x.2 w))).symm
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_sub_add_comm]
  have hD : ∑ r, ∑ s, kernelSign W r * (-1) ^ W.deg r *
      (W.differential r s * crossValue ((a s).1 x.1) ((b r).1 x.2) w) =
      ∑ s, ∑ r, kernelSign W s *
        (dualSign W r * W.differential r s * crossValue ((a s).1 x.1) ((b r).1 x.2) w) :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by
      by_cases h : W.differential r s = 0
      · rw [h]; ring
      · linear_combination -(W.differential r s * crossValue ((a s).1 x.1) ((b r).1 x.2) w) *
          kernelSign_mul_dualSign W h
  rw [hD, sub_self, add_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r _ => ?_)
  rcases Nat.eq_zero_or_pos (W.deg r) with h0 | h0
  · have hz : crossValue ((a r).1 x.1) (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (b r).1 x.2) w = 0 :=
      crossValue_eq_zero_of_ne (by omega) _ _ _
    linear_combination
      (kernelSign W r * (-1) ^ W.deg r * (-1) ^ (W.deg r - 1) + kernelSign W r) * hz
  · obtain ⟨d, hd⟩ : ∃ d, W.deg r = d + 1 := ⟨W.deg r - 1, by omega⟩
    have e : (-1 : ℝ) ^ W.deg r * (-1) ^ (W.deg r - 1) = -1 := by
      rw [hd, Nat.add_sub_cancel, ← pow_add, show d + 1 + d = 2 * d + 1 by ring, pow_succ,
        pow_mul, neg_one_sq, one_pow, one_mul]
    linear_combination (kernelSign W r *
      crossValue ((a r).1 x.1) (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (b r).1 x.2) w) * e

end Middle

end QuantisationTheory.BVBFV

end
