/-
Integrals in which some points carry no field.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.AnyPoint
import Canon.Lemmas.QuantisationTheory.BVBFV.TermProduct

/-!
# A form placed on configurations with points free of fields

The integral of a form with logarithmic corners wedged with fields at given points is the integral
of such a form in which every point carries a field: the other points are integrated out.

## Main results

* `QuantisationTheory.BVBFV.exists_cornerTerm_placed`: **the points free of fields are integrated
  out**, which leaves one term.
* `QuantisationTheory.BVBFV.isLogSum_placed`: the functional is regular.
-/

open Module Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}


/-- **A form with logarithmic corners and fields at some of its points** is one term in which every
point carries a field: the others are integrated out.  The same fields sit at one point. -/
theorem exists_cornerTerm_placed {m D : ℕ} (place : Fin k → Fin m)
    {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin D]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    (c : Fin k → WordKind ι) (z : ℂ) :
    ∃ t : CornerTerm n N k, IsLogForm t.kernel ∧
      (∀ a a', t.place a = t.place a' ↔ place a = place a') ∧
      ∀ q (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))), t.value oN c q β =
        z * ((((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
            ((m * n + D + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b : ℕ) : ℤ)).negOnePow :
              ℤˣ) : ℤ) : ℂ) *
          configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
            (wedgeValue (⟨D, γ y⟩ :: List.ofFn fun a =>
              (⟨q a, pointForm (place a) (β a).1 y⟩ : HomForm (PowerVector n m)))
                (fun r => (w r).2) : ℂ) := by
  induction m generalizing D with
  | zero => exact ⟨⟨z, 0, place, fun v => v.elim0, D, γ⟩, hγ, fun _ _ => Iff.rfl, fun _ _ => rfl⟩
  | succ m ih =>
  by_cases hsurj : Surjective place
  · exact ⟨⟨z, m + 1, place, hsurj, D, γ⟩, hγ, fun _ _ => Iff.rfl, fun _ _ => rfl⟩
  obtain ⟨v, hv⟩ := not_forall.1 hsurj
  have hne : ∀ a, place a ≠ v := fun a h => hv ⟨a, h⟩
  choose place' hplace using fun a => Fin.exists_succAbove_eq (hne a)
  obtain ⟨γ', hγ', heq⟩ := exists_forgetPoint oN hγ v
  obtain ⟨t, ht, htp, htv⟩ := ih place' hγ'
  refine ⟨t, ht, fun a a' => ?_, fun q β => (htv q β).trans ?_⟩
  · rw [htp, ← hplace a, ← hplace a', Fin.succAbove_right_inj]
  have h := heq (List.ofFn fun a => (place' a, ⟨q a, (β a).1⟩)) (fun f hf => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf
    exact (β a).2.1)
  simp only [List.map_ofFn, Function.comp_def, hplace] at h
  rw [h]
  have hdeg : ∀ {M E : ℕ} (Γ : (Fin M → N) → (Fin M → EuclideanSpace ℝ (Fin n)) [⋀^Fin E]→L[ℝ] ℝ)
      (pl : Fin k → Fin M), E + ∑ a, q a ≠ M * n →
        configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
          (wedgeValue (⟨E, Γ y⟩ :: List.ofFn fun a =>
            (⟨q a, pointForm (pl a) (β a).1 y⟩ : HomForm (PowerVector n M)))
              (fun r => (w r).2) : ℂ)) = 0 := by
    intro M E Γ pl hM
    refine Eq.trans (congrArg _ (show _ = 0 from funext fun x => funext fun y => funext fun w =>
      Complex.ofReal_eq_zero.2 (wedgeValue_of_degreeSum_ne ?_ _))) ?_
    · rw [degreeSum, List.ofFn_eq_map, degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn]
      simpa using hM
    · simp [configurationIntegral, configurationIntegrand]
  by_cases hd : D + ∑ a, q a = (m + 1) * n ∧ D - n + ∑ a, q a = m * n
  · refine congrArg₂ (fun (a b : ℂ) => z * a * b) ?_ rfl
    congr 2
    refine negOnePow_eq_of_cast ?_
    obtain ⟨e, rfl⟩ : ∃ e, D = e + n := ⟨D - n, by rw [add_mul] at hd; omega⟩
    push_cast [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun a _ => ?_
    linear_combination -((compositeDegree n (c a).1 (c a).2.1.length : ZMod 2) - (q a : ZMod 2)) *
      (n : ZMod 2) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
  · rcases not_and_or.1 hd with hd | hd
    · have h0 := hdeg γ place hd
      rw [h] at h0
      rw [h0, mul_zero, mul_zero]
    · rw [hdeg γ' place' hd, mul_zero, mul_zero]

/-- **A form with logarithmic corners and fields at some of its points**: the points free of fields
are integrated out. -/
theorem isLogSum_placed {m D : ℕ} (place : Fin k → Fin m)
    {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin D]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    (c : Fin k → WordKind ι) (z : ℂ) :
    IsLogSum (aPart := aPart) oN c fun q β =>
      z * ((((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
          ((m * n + D + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b : ℕ) : ℤ)).negOnePow :
            ℤˣ) : ℤ) : ℂ) *
        configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
          (wedgeValue (⟨D, γ y⟩ :: List.ofFn fun a =>
            (⟨q a, pointForm (place a) (β a).1 y⟩ : HomForm (PowerVector n m)))
              (fun r => (w r).2) : ℂ) := by
  obtain ⟨t, ht, -, hv⟩ := exists_cornerTerm_placed (aPart := aPart) (oN := oN) place hγ c z
  refine ⟨[t], fun u hu => ?_, fun q β => ?_⟩
  · obtain rfl := List.mem_singleton.1 hu
    exact ⟨ht.1, ht.2, fun q β => isConfigurationIntegrable_integrand ht _ β⟩
  · rw [List.map_singleton, List.sum_singleton, hv]

end QuantisationTheory.BVBFV

end
