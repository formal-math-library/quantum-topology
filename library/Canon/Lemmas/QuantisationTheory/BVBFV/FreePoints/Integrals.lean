/-
Smooth forms on compactified configurations with points integrated out.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Placed
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.FreeForm

/-!
# Points without a field

A regular functional is a combination of integrals of smooth forms on compactified configurations,
some of whose points may carry no field.  Integrated over these points the forms have logarithmic
corners, so the functional is a combination of terms in which every point carries a field.
Conversely a form obtained from smooth ones by integrating points out gives a regular functional,
wherever the fields are placed.

## Main definitions

* `QuantisationTheory.BVBFV.placedValue`: the integral with fields at given points.

## Main results

* `QuantisationTheory.BVBFV.isLogSum_of_isConfigurationSum`: **the other points are integrated out.**
* `QuantisationTheory.BVBFV.isConfigurationSum_placed`: **such forms give regular functionals.**

This file contains lemmas and auxiliary definitions only.
-/

open Module Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- **A regular functional is a combination of integrals of forms with logarithmic corners in which
every point carries a field.** -/
theorem isLogSum_of_isConfigurationSum {c : Fin k → WordKind ι} {Φ : FieldFunction n N aPart c}
    (h : IsConfigurationSum oN c Φ) : IsLogSum oN c Φ := by
  obtain ⟨ts, hts⟩ := h
  rw [show Φ = _ from funext₂ hts]
  clear hts
  induction ts with
  | nil => exact isLogSum_zero oN c
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (isLogSum_placed t.place (isLogForm_of_isSmoothOnCompactification t.isSmooth) c
      t.weight).add ih

variable (oN) in
/-- The integral of the form `γ` wedged with fields at given points, with the Koszul sign that puts
their parameters on the left. -/
def placedValue (place : Fin k → Fin m)
    (γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ)
    (c : Fin k → WordKind ι) : FieldFunction n N aPart c := fun q β =>
  ((((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
      ((m * n + d + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b : ℕ) : ℤ)).negOnePow :
        ℤˣ) : ℤ) : ℂ) *
    configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue (⟨d, γ y⟩ :: List.ofFn fun a =>
        (⟨q a, pointForm (place a) (β a).1 y⟩ : HomForm (PowerVector n m)))
          (fun r => (w r).2) : ℂ)

/-- The value is zero unless the degrees add up to the dimension of the configurations. -/
theorem placedValue_eq_zero_of_degree_ne (place : Fin k → Fin m)
    (γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ)
    (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) (h : d + ∑ a, q a ≠ m * n) :
    placedValue oN place γ c q β = 0 := by
  refine mul_eq_zero_of_right _ (Eq.trans (congrArg _ (show _ = 0 from funext fun x =>
    funext fun y => funext fun w => Complex.ofReal_eq_zero.2 (wedgeValue_of_degreeSum_ne ?_ _))) ?_)
  · rw [degreeSum, List.ofFn_eq_map, degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn]
    simpa using h
  · simp [configurationIntegral, configurationIntegrand]

/-- The value depends on the form at distinct points only. -/
theorem placedValue_congr (place : Fin k → Fin m)
    {γ δ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ}
    (h : ∀ y, Injective y → δ y = γ y) (c : Fin k → WordKind ι) :
    placedValue (aPart := aPart) oN place δ c = placedValue oN place γ c := by
  funext q β
  refine congrArg (_ * ·) (configurationIntegral_congr fun x y _ hy _ w => ?_).2
  rw [h y hy]

/-- The integrand of a form with logarithmic corners is integrable for all fields. -/
theorem isConfigurationIntegrable_placed (place : Fin k → Fin m)
    {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    (c : Fin k → FieldKind ι) (β : ∀ a, KindForms n N aPart (c a)) :
    IsConfigurationIntegrable (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y
        (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
      ((wedgeValue (⟨d, γ y⟩ :: List.ofFn fun a =>
        (⟨(c a).2.2, pointForm (place a) (β a).1 y⟩ : HomForm (PowerVector n m)))
          (fun r => (w r).2) : ℝ) : ℂ) := by
  convert isConfigurationIntegrable_wedgeValue oN
    (⟨d, γ⟩ :: List.ofFn fun a => ⟨(c a).2.2, pointForm (place a) (β a).1⟩) ?_ using 5
  · rw [List.map_cons, List.map_ofFn]
    rfl
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hγ
    · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 ha
      exact isLogForm_pointForm _ (β b).2.1

/-- The value is additive in forms with logarithmic corners. -/
theorem placedValue_add (place : Fin k → Fin m)
    {γ δ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ}
    (hγ : IsLogForm γ) (hδ : IsLogForm δ) (c : Fin k → WordKind ι) :
    placedValue (aPart := aPart) oN place (γ + δ) c =
      fun q β => placedValue oN place γ c q β + placedValue oN place δ c q β := by
  funext q β
  rw [placedValue, placedValue, placedValue, ← mul_add, ← configurationIntegral_add
    (isConfigurationIntegrable_placed place hγ (fun a => (c a).inDegree (q a)) β)
    (isConfigurationIntegrable_placed place hδ (fun a => (c a).inDegree (q a)) β)]
  refine congrArg (_ * ·) (congrArg _ (funext fun _ => funext fun y => funext fun w => ?_))
  rw [← Complex.ofReal_add]
  exact congrArg _ (wedgeValue_add [] _ _ _ _)

/-- **The last point integrated out**, up to a sign that depends on the degree of the form only. -/
theorem placedValue_lastPointIntegral {r : ℕ} (place : Fin k → Fin m)
    {γ : (Fin (m + 1) → N) → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ}
    (hγ : IsLogForm γ) (c : Fin k → WordKind ι) :
    placedValue (aPart := aPart) oN place (lastPointIntegral oN γ) c = fun q β =>
      (-1) ^ ((m * n - r) * n) * placedValue oN (fun a => (place a).castSucc) γ c q β := by
  funext q β
  by_cases hd : r + ∑ a, q a = m * n
  swap
  · rw [placedValue_eq_zero_of_degree_ne _ _ _ _ _ hd,
      placedValue_eq_zero_of_degree_ne _ _ _ _ _ (by rw [add_mul]; omega), mul_zero]
  have h := configurationIntegral_forgetLastPoint oN hγ
    (List.ofFn fun a => (place a, ⟨q a, (β a).1⟩)) fun f hf => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf
      exact (β a).2.1
  simp only [List.map_ofFn, Function.comp_def] at h
  have hone : ((-1 : ℂ) ^ ((m * n - r) * n)) * (-1) ^ ((m * n - r) * n) = 1 := by
    rw [← mul_pow]; simp
  rw [placedValue, placedValue, h, mul_left_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · congr 2
    refine negOnePow_eq_of_cast ?_
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    linear_combination -((compositeDegree n (c a).1 (c a).2.1.length : ZMod 2) - (q a : ZMod 2)) *
      (n : ZMod 2) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
  · rw [← configurationIntegral_mul_left]
    refine congrArg _ (funext fun _ => funext fun y => funext fun w => ?_)
    rw [show wedgeValue (⟨r, ((-1 : ℝ) ^ ((m * n - r) * n)) • lastPointIntegral oN γ y⟩ :: _) _ = _
      from wedgeValue_smul [] _ _ _ _, Complex.ofReal_mul, ← mul_assoc]
    push_cast
    rw [hone, one_mul]
    rfl

/-- **A form obtained from smooth ones by integrating points out is a sum of terms**, the same for
all words of the fields. -/
theorem exists_terms_placed {place : Fin k → Fin m}
    {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ}
    (hγ : IsFreeForm oN γ) : ∃ ts : List (ConfigurationTerm n N k), ∀ (c : Fin k → WordKind ι) q β,
      placedValue (aPart := aPart) oN place γ c q β = (ts.map fun t => t.value oN c q β).sum := by
  induction hγ with
  | smooth h => exact ⟨[⟨1, _, place, _, _, h⟩], fun c q β => by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (one_mul (placedValue oN place _ c q β)).symm.trans (mul_assoc _ _ _).symm⟩
  | @integral m r _ h ih =>
    obtain ⟨ts, hts⟩ := ih (place := fun a => (place a).castSucc)
    refine ⟨ts.map fun t => { t with weight := (-1) ^ ((m * n - r) * n) * t.weight },
      fun c q β => ?_⟩
    rw [placedValue_lastPointIntegral place h.isLogForm, List.map_map]
    refine (congrArg (_ * ·) (hts c q β)).trans ?_
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [ConfigurationTerm.value, Function.comp_apply, mul_assoc]
    rfl
  | add h h' ih ih' =>
    obtain ⟨ts, hts⟩ := ih (place := place)
    obtain ⟨us, hus⟩ := ih' (place := place)
    refine ⟨ts ++ us, fun c q β => ?_⟩
    rw [placedValue_add place h.isLogForm h'.isLogForm, List.map_append, List.sum_append]
    exact congrArg₂ (· + ·) (hts c q β) (hus c q β)
  | congr he _ ih =>
    obtain ⟨ts, hts⟩ := ih (place := place)
    exact ⟨ts, fun c q β => by rw [placedValue_congr place he, hts]⟩

/-- **Such a form gives a regular functional,** wherever the fields are placed. -/
theorem isConfigurationSum_placed {place : Fin k → Fin m}
    {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ}
    (hγ : IsFreeForm oN γ) (c : Fin k → WordKind ι) :
    IsConfigurationSum oN c (placedValue (aPart := aPart) oN place γ c) :=
  let ⟨ts, hts⟩ := exists_terms_placed hγ
  ⟨ts, hts c⟩

end QuantisationTheory.BVBFV

end
