import Canon.Lemmas.Soergel.Singular.Step.Retract
import Canon.Lemmas.Soergel.Singular.Step.Source
import Canon.Lemmas.Soergel.Singular.Step.Target

/-!
# The maps between the two crossings in a row and the single crossing

`Ψ1` and `(-1) ^ i • Ψ2` assemble to a map from the crossing of colours `a` and `c + 1` over three
blocks to the two crossings in a row (`Soergel.Singular.intoSource`), `Φ1` and `(-1) ^ i • Φ2` to a
map back (`Soergel.Singular.ontoTarget`).  Both are linear over both ends and the second is a left
inverse of the first.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.intoSource_single`, `ontoTarget_zero`, `ontoTarget_one`: the values.
* `Soergel.Singular.ontoTarget_intoSource`: the composite is the identity.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open GradedBimoduleComplex

variable (k : Type) [CommRing k] (e : Bool) (a c : ℕ)

/-- The sign `(-1) ^ i` in the scalars. -/
def stepSign (i : ℕ) : k := (-1) ^ i

theorem stepSign_mul_self (i : ℕ) : stepSign k i * stepSign k i = 1 := by
  rw [stepSign, ← mul_pow]
  simp

theorem stepSign_succ (i : ℕ) : stepSign k (i + 1) = -stepSign k i := by
  rw [stepSign, stepSign, pow_succ, mul_neg_one]

/-- `Ψ1` into the composite, zero where there is no term. -/
def intoZero (i : ℕ) : StepTarget k a c i →ₗ[k] (sourceComplex k e a c).carrier :=
  if h : i ≤ min a c then
    sourceSingleZero k e a c ⟨i, by omega⟩ ∘ₗ (psiOne (show i ≤ c by omega)).toLinearMap
  else 0

/-- `(-1) ^ i • Ψ2` into the composite, zero where there is no term. -/
def intoOne (i : ℕ) : StepTarget k a c (i + 1) →ₗ[k] (sourceComplex k e a c).carrier :=
  if h : i < a ∧ i ≤ c then
    stepSign k i • (sourceSingleOne k e a c ⟨i, by omega⟩ (by omega) ∘ₗ psiTwo h.1 h.2)
  else 0

/-- The two maps out of a term of the single crossing. -/
def intoTerm : ∀ i : ℕ, StepTarget k a c i →ₗ[k] (sourceComplex k e a c).carrier
  | 0 => intoZero k e a c 0
  | i + 1 => intoZero k e a c (i + 1) + intoOne k e a c i

/-- The single crossing into the two crossings in a row. -/
def intoSource : (targetComplex k e a c).carrier →ₗ[k] (sourceComplex k e a c).carrier :=
  ∑ i : Fin (min a (c + 1) + 1), intoTerm k e a c i ∘ₗ targetProj k e i

/-- `(-1) ^ i • Φ2` into the single crossing, zero where there is no term. -/
def ontoOne (i : Fin (min a c + 1)) : StepOne k a c i →ₗ[k] (targetComplex k e a c).carrier :=
  if h : (i : ℕ) < a then
    stepSign k i • (targetSingle k e (⟨i + 1, by omega⟩ : Fin (min a (c + 1) + 1)) ∘ₗ
      phiTwo h (show (i : ℕ) ≤ c by omega))
  else 0

/-- `Φ1` into the single crossing. -/
def ontoZero (i : Fin (min a c + 1)) : StepZero k a c i →ₗ[k] (targetComplex k e a c).carrier :=
  targetSingle k e (⟨i, by omega⟩ : Fin (min a (c + 1) + 1)) ∘ₗ phiOne (show (i : ℕ) ≤ c by omega)

/-- The two crossings in a row onto the single crossing. -/
def ontoTarget (ha : 0 < a) :
    (sourceComplex k e a c).carrier →ₗ[k] (targetComplex k e a c).carrier :=
  ∑ i, (ontoZero k e a c i ∘ₗ sourceProjZero k e a c i +
    ontoOne k e a c i ∘ₗ sourceProjOne k e a c i ha)

variable {k e a c}

/-- Linear maps out of the single crossing agree when they agree on its terms. -/
theorem target_ext {N : Type*} [AddCommGroup N] [Module k N]
    {f g : (targetComplex k e a c).carrier →ₗ[k] N}
    (h : ∀ i t, f (targetSingle k e i t) = g (targetSingle k e i t)) : f = g := by
  refine LinearMap.ext fun m => ?_
  rw [← sum_targetSingle m, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i _

/-- Linear maps out of the composite agree when they agree on its terms. -/
theorem source_ext (ha : 0 < a) {N : Type*} [AddCommGroup N] [Module k N]
    {f g : (sourceComplex k e a c).carrier →ₗ[k] N}
    (h₀ : ∀ i t, f (sourceSingleZero k e a c i t) = g (sourceSingleZero k e a c i t))
    (h₁ : ∀ i t, f (sourceSingleOne k e a c i ha t) = g (sourceSingleOne k e a c i ha t)) :
    f = g := by
  refine LinearMap.ext fun m => ?_
  rw [← sum_sourceSingle ha m, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_add, h₀, h₁]

theorem intoSource_single (i : Fin (min a (c + 1) + 1)) (t : StepTarget k a c i) :
    intoSource k e a c (targetSingle k e i t) = intoTerm k e a c i t := by
  rw [intoSource, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [LinearMap.comp_apply, targetProj_targetSingle]
  · intro j _ hj
    rw [LinearMap.comp_apply, targetProj_targetSingle_of_ne hj, map_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem ontoTarget_zero (ha : 0 < a) (i : Fin (min a c + 1)) (t : StepZero k a c i) :
    ontoTarget k e a c ha (sourceSingleZero k e a c i t) = ontoZero k e a c i t := by
  rw [ontoTarget, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      sourceProjZero_sourceSingleZero, sourceProjOne_sourceSingleZero, map_zero, add_zero]
  · intro j _ hj
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      sourceProjZero_sourceSingleZero_of_ne hj, sourceProjOne_sourceSingleZero, map_zero,
      map_zero, add_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem ontoTarget_one (ha : 0 < a) (i : Fin (min a c + 1)) (t : StepOne k a c i) :
    ontoTarget k e a c ha (sourceSingleOne k e a c i ha t) = ontoOne k e a c i t := by
  rw [ontoTarget, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      sourceProjZero_sourceSingleOne, sourceProjOne_sourceSingleOne, map_zero, zero_add]
  · intro j _ hj
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      sourceProjZero_sourceSingleOne, sourceProjOne_sourceSingleOne_of_ne ha hj, map_zero,
      map_zero, add_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem intoZero_apply {i : ℕ} (h : i ≤ min a c) (t : StepTarget k a c i) :
    intoZero k e a c i t =
      sourceSingleZero k e a c ⟨i, by omega⟩ (psiOne (show i ≤ c by omega) t) := by
  rw [intoZero, dif_pos h]
  rfl

theorem intoZero_eq_zero {i : ℕ} (h : min a c < i) (t : StepTarget k a c i) :
    intoZero k e a c i t = 0 := by
  rw [intoZero, dif_neg (by omega), LinearMap.zero_apply]

theorem intoOne_apply {i : ℕ} (ha : i < a) (hc : i ≤ c) (t : StepTarget k a c (i + 1)) :
    intoOne k e a c i t = stepSign k i •
      sourceSingleOne k e a c ⟨i, by omega⟩ (by omega) (psiTwo ha hc t) := by
  rw [intoOne, dif_pos ⟨ha, hc⟩]
  rfl

theorem ontoOne_apply {i : Fin (min a c + 1)} (h : (i : ℕ) < a) (t : StepOne k a c i) :
    ontoOne k e a c i t = stepSign k i •
      targetSingle k e (⟨i + 1, by omega⟩ : Fin (min a (c + 1) + 1))
        (phiTwo h (show (i : ℕ) ≤ c by omega) t) := by
  rw [ontoOne, dif_pos h]
  rfl

theorem ontoOne_eq_zero {i : Fin (min a c + 1)} (h : a ≤ (i : ℕ)) (t : StepOne k a c i) :
    ontoOne k e a c i t = 0 := by
  rw [ontoOne, dif_neg (by omega), LinearMap.zero_apply]

/-- **The composite is the identity.** -/
theorem ontoTarget_intoSource (ha : 0 < a) (m : (targetComplex k e a c).carrier) :
    ontoTarget k e a c ha (intoSource k e a c m) = m := by
  refine LinearMap.congr_fun (f := ontoTarget k e a c ha ∘ₗ intoSource k e a c)
    (g := LinearMap.id) (target_ext fun i t => ?_) m
  rw [LinearMap.comp_apply, intoSource_single, LinearMap.id_apply]
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero =>
    rw [intoTerm, intoZero_apply (Nat.zero_le _), ontoTarget_zero, ontoZero, LinearMap.comp_apply,
      phiOne_psiOne_zero]
  | succ i =>
    have hia : i < a := by omega
    have hic : i ≤ c := by omega
    rw [intoTerm, LinearMap.add_apply, map_add, intoOne_apply hia hic, map_smul, ontoTarget_one,
      ontoOne_apply hia, phiTwo_psiTwo, smul_smul, stepSign_mul_self, one_smul]
    rcases lt_or_eq_of_le hic with hlt | heq
    · rw [intoZero_apply (show i + 1 ≤ min a c by omega), ontoTarget_zero, ontoZero,
        LinearMap.comp_apply, phiOne_psiOne_succ hia hlt, map_zero, zero_add]
    · rw [intoZero_eq_zero (show min a c < i + 1 by omega), map_zero, zero_add]

/-! ### Both maps are linear over both ends -/

/-- A map linear over the values of the variables is linear over those at the end. -/
theorem map_tripleValue_mul {U V : Type*} [CommRing U] [Algebra k U] [CommRing V] [Algebra k V]
    (f : U →ₗ[k] V) {s : StepVar a c → U} {t : StepVar a c → V}
    (h : ∀ x y, f (s x * y) = t x * f y) (z : (Fin c ⊕ Fin 1) ⊕ Fin a) (y : U) :
    f (tripleValue s z * y) = tripleValue t z * f y := by
  rcases z with (r | r) | r <;>
    simp only [tripleValue_first, tripleValue_single, tripleValue_last, neg_mul, map_neg, h]

/-- The variables of both ends on a term of the single crossing. -/
theorem intoTerm_scalar {i : ℕ} (x : Fin a ⊕ Fin (c + 1)) (t : StepTarget k a c i) :
    intoTerm k e a c i (targetScalar k a c i (.inl x) * t) =
      (sourceComplex k e a c).xl x (intoTerm k e a c i t) := by
  have h₀ : ∀ i (t : StepTarget k a c i),
      intoZero k e a c i (targetScalar k a c i (.inl x) * t) =
        (sourceComplex k e a c).xl x (intoZero k e a c i t) := fun i t => by
    by_cases h : i ≤ min a c
    · rw [intoZero_apply h, intoZero_apply h, psiOne_scalar_mul, xl_sourceSingleZero]
    · rw [intoZero_eq_zero (by omega), intoZero_eq_zero (by omega), map_zero]
  cases i with
  | zero => exact h₀ 0 t
  | succ i =>
    rw [intoTerm, LinearMap.add_apply, LinearMap.add_apply, h₀, map_add]
    refine congrArg _ ?_
    by_cases h : i < a ∧ i ≤ c
    · rw [intoOne_apply h.1 h.2, intoOne_apply h.1 h.2, psiTwo_scalar, map_smul,
        xl_sourceSingleOne]
    · rw [intoOne, dif_neg h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- The variables at the end on a term of the single crossing. -/
theorem intoTerm_tripleValue {i : ℕ} (y : (Fin c ⊕ Fin 1) ⊕ Fin a) (t : StepTarget k a c i) :
    intoTerm k e a c i (tripleValue (targetScalar k a c i) y * t) =
      (sourceComplex k e a c).xr y (intoTerm k e a c i t) := by
  have h₀ : ∀ i (t : StepTarget k a c i),
      intoZero k e a c i (tripleValue (targetScalar k a c i) y * t) =
        (sourceComplex k e a c).xr y (intoZero k e a c i t) := fun i t => by
    by_cases h : i ≤ min a c
    · rw [intoZero_apply h, intoZero_apply h, xr_sourceSingleZero]
      exact congrArg _ (map_tripleValue_mul (psiOne (show i ≤ c by omega)).toLinearMap
        (psiOne_scalar_mul (show i ≤ c by omega)) y t)
    · rw [intoZero_eq_zero (by omega), intoZero_eq_zero (by omega), map_zero]
  cases i with
  | zero => exact h₀ 0 t
  | succ i =>
    rw [intoTerm, LinearMap.add_apply, LinearMap.add_apply, h₀, map_add]
    refine congrArg _ ?_
    by_cases h : i < a ∧ i ≤ c
    · rw [intoOne_apply h.1 h.2, intoOne_apply h.1 h.2, map_smul, xr_sourceSingleOne]
      exact congrArg _ (congrArg _ (map_tripleValue_mul _ (psiTwo_scalar h.1 h.2) y t))
    · rw [intoOne, dif_neg h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem intoSource_xl (x : Fin a ⊕ Fin (c + 1)) (m : (targetComplex k e a c).carrier) :
    intoSource k e a c ((targetComplex k e a c).xl x m) =
      (sourceComplex k e a c).xl x (intoSource k e a c m) :=
  LinearMap.congr_fun (f := intoSource k e a c ∘ₗ (targetComplex k e a c).xl x)
    (g := (sourceComplex k e a c).xl x ∘ₗ intoSource k e a c) (target_ext fun i t => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, xl_targetSingle, intoSource_single,
        intoSource_single, intoTerm_scalar]) m

theorem intoSource_xr (y : (Fin c ⊕ Fin 1) ⊕ Fin a) (m : (targetComplex k e a c).carrier) :
    intoSource k e a c ((targetComplex k e a c).xr y m) =
      (sourceComplex k e a c).xr y (intoSource k e a c m) :=
  LinearMap.congr_fun (f := intoSource k e a c ∘ₗ (targetComplex k e a c).xr y)
    (g := (sourceComplex k e a c).xr y ∘ₗ intoSource k e a c) (target_ext fun i t => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, xr_targetSingle, intoSource_single,
        intoSource_single, intoTerm_tripleValue]) m

theorem ontoTarget_xl (ha : 0 < a) (x : Fin a ⊕ Fin (c + 1))
    (m : (sourceComplex k e a c).carrier) :
    ontoTarget k e a c ha ((sourceComplex k e a c).xl x m) =
      (targetComplex k e a c).xl x (ontoTarget k e a c ha m) := by
  refine LinearMap.congr_fun (f := ontoTarget k e a c ha ∘ₗ (sourceComplex k e a c).xl x)
    (g := (targetComplex k e a c).xl x ∘ₗ ontoTarget k e a c ha)
    (source_ext ha (fun i t => ?_) (fun i t => ?_)) m
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, xl_sourceSingleZero, ontoTarget_zero,
      ontoTarget_zero, ontoZero, LinearMap.comp_apply, LinearMap.comp_apply, phiOne_scalar,
      xl_targetSingle]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, xl_sourceSingleOne, ontoTarget_one,
      ontoTarget_one]
    by_cases h : (i : ℕ) < a
    · rw [ontoOne_apply h, ontoOne_apply h, phiTwo_scalar, map_smul, xl_targetSingle]
    · rw [ontoOne_eq_zero (by omega), ontoOne_eq_zero (by omega), map_zero]

theorem ontoTarget_xr (ha : 0 < a) (y : (Fin c ⊕ Fin 1) ⊕ Fin a)
    (m : (sourceComplex k e a c).carrier) :
    ontoTarget k e a c ha ((sourceComplex k e a c).xr y m) =
      (targetComplex k e a c).xr y (ontoTarget k e a c ha m) := by
  refine LinearMap.congr_fun (f := ontoTarget k e a c ha ∘ₗ (sourceComplex k e a c).xr y)
    (g := (targetComplex k e a c).xr y ∘ₗ ontoTarget k e a c ha)
    (source_ext ha (fun i t => ?_) (fun i t => ?_)) m
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, xr_sourceSingleZero, ontoTarget_zero,
      ontoTarget_zero, ontoZero, LinearMap.comp_apply, LinearMap.comp_apply, xr_targetSingle]
    exact congrArg _ (map_tripleValue_mul _ (phiOne_scalar _) y t)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, xr_sourceSingleOne, ontoTarget_one,
      ontoTarget_one]
    by_cases h : (i : ℕ) < a
    · rw [ontoOne_apply h, ontoOne_apply h, map_smul, xr_targetSingle]
      exact congrArg _ (congrArg _ (map_tripleValue_mul _ (phiTwo_scalar h _) y t))
    · rw [ontoOne_eq_zero (by omega), ontoOne_eq_zero (by omega), map_zero]

end Soergel.Singular
