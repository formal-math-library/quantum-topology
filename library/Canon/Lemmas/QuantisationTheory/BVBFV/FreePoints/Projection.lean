/-
Points integrated out of a product of two forms on configurations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.AnyPoint
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.FreeAlgebra

/-!
# The projection formula for configurations

The integral over configurations of a form times a second form that depends on some of the points
alone is an integral over the configurations of these points: the other points can be integrated
out of the first form.

## Main definitions

* `QuantisationTheory.BVBFV.productIntegral`: the integral of the product of two forms.

## Main results

* `QuantisationTheory.BVBFV.exists_productIntegral_pointsPullback`: **the projection formula.**

This file contains lemmas and auxiliary definitions only.
-/

open Function Manifold Module
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m r s d : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oN : Manifold.Orientation (𝓡 n) N)

/-- The integral over configurations of the product of two forms. -/
def productIntegral (α : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ)
    (β : (Fin m → N) → PowerVector n m [⋀^Fin s]→L[ℝ] ℝ) : ℂ :=
  configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
    (wedgeValue [⟨r, α y⟩, ⟨s, β y⟩] fun a => (w a).2 : ℂ)

/-- **Forms at the other points pass the integral over the last point.** -/
theorem lastPointIntegral_wedgeAt
    {γ : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    (η : (Fin m → N) → PowerVector n m [⋀^Fin s]→L[ℝ] ℝ) {y : Fin m → N} (hy : Injective y) :
    lastPointIntegral oN (fun z => recastForm (Nat.add_assoc s r n).symm
      (wedgeAt (pointsPullback Fin.castSucc η z) (γ z))) y =
        wedgeAt (η y) (lastPointIntegral oN γ y) := by
  obtain ⟨B, hB⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt (A := ℝ)
    (E := PowerVector n m) (p := s) (q := r)
  rw [← hB]
  refine lastPointIntegral_eq_apply hγ hy (B (η y)) fun x _ =>
    ContinuousAlternatingMap.ext fun v => ?_
  have h : (η y).compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin n))) =
      (pointsPullback Fin.castSucc η (Fin.snoc y x)).compContinuousLinearMap
        (appendLast m (EuclideanSpace ℝ (Fin n))) := by
    ext v
    simp [pointsPullback, appendLast_apply, Function.comp_def]
  rw [hB, lastSlot_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, recastForm_apply]
  refine Eq.trans ?_ (wedgeAt_fst_secondSlot (η y) ((γ (Fin.snoc y x)).compContinuousLinearMap
    (appendLast m (EuclideanSpace ℝ (Fin n)))) v fun j => EuclideanSpace.single j 1)
  rw [h, WedgeAlgebra.wedgeAt_compContinuousLinearMap]
  rfl

/-- **The last point integrated out** of the second form. -/
theorem productIntegral_castSucc
    {γ : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    {η : (Fin m → N) → PowerVector n m [⋀^Fin s]→L[ℝ] ℝ} (hη : IsLogForm η) :
    productIntegral oN (pointsPullback Fin.castSucc η) γ =
      productIntegral oN η (lastPointIntegral oN γ) := by
  have hrecast : ∀ {a b k : ℕ} (h : a = b) (κ : (Fin k → N) → PowerVector n k [⋀^Fin a]→L[ℝ] ℝ),
      (IsLogForm κ → IsLogForm fun y => recastForm h (κ y)) ∧
        ∀ y, (⟨b, recastForm h (κ y)⟩ : HomForm (PowerVector n k)) = ⟨a, κ y⟩ := by
    rintro a _ k rfl κ
    exact ⟨id, fun y => rfl⟩
  obtain ⟨hlog, hval⟩ := hrecast (Nat.add_assoc s r n).symm
    fun z => wedgeAt (pointsPullback Fin.castSucc η z) (γ z)
  have h := configurationIntegral_forgetLastPoint oN
    (hlog ((hη.pointsPullback (Fin.castSucc_injective m)).wedge hγ)) [] (by simp)
  simp only [List.map_nil, hval] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (configurationIntegral _ oN) (funext fun x => funext fun y => funext fun w =>
      congrArg Complex.ofReal (wedgeValue_wedgeAt_cons ⟨s, pointsPullback Fin.castSucc η y⟩
        ⟨r + n, γ y⟩ [] _).symm)
  · refine (configurationIntegral_congr fun x y _ hy _ w => congrArg Complex.ofReal ?_).2
    by_cases hd : s + r = 0 * (n + 1) + m * n
    · rw [lastPointIntegral_wedgeAt oN hγ η hy, show m * n - (s + r) = 0 by omega, zero_mul,
        pow_zero, one_smul]
      exact wedgeValue_wedgeAt_cons ⟨s, η y⟩ ⟨r, lastPointIntegral oN γ y⟩ [] _
    · exact (wedgeValue_of_degreeSum_ne (by exact hd) _).trans
        (wedgeValue_of_degreeSum_ne (by exact hd) _).symm

/-- **Renumbering the points** changes the integral of a product by a sign. -/
theorem productIntegral_perm (σ : Equiv.Perm (Fin m))
    (α : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ)
    (β : (Fin m → N) → PowerVector n m [⋀^Fin s]→L[ℝ] ℝ) :
    productIntegral oN (pointsPullback σ α) (pointsPullback σ β) =
      (((Equiv.Perm.sign σ ^ n : ℤˣ) : ℤ) : ℂ) * productIntegral oN α β := by
  refine Eq.trans ?_ (configurationIntegral_permute (emptyOrientation n) oN σ _
    fun x y π w => ?_)
  · refine congrArg (configurationIntegral _ oN) (funext fun x => funext fun y => funext fun w =>
      congrArg Complex.ofReal ?_)
    exact wedgeValue_map_comp [⟨r, α (y ∘ σ)⟩, ⟨s, β (y ∘ σ)⟩] (pointPermute n σ) fun a => (w a).2
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul]
    exact congrArg _ (wedgeValue_comp_perm _ π fun a => (w a).2)

/-- The two forms exchanged. -/
theorem productIntegral_comm (α : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ)
    (β : (Fin m → N) → PowerVector n m [⋀^Fin s]→L[ℝ] ℝ) :
    productIntegral oN α β = (-1) ^ (r * s) * productIntegral oN β α := by
  rw [productIntegral, productIntegral, ← configurationIntegral_mul_left]
  refine congrArg (configurationIntegral _ oN) (funext fun x => funext fun y => funext fun w => ?_)
  rw [wedgeValue_swap]
  push_cast
  rfl

/-- Constants in front of the first form. -/
theorem productIntegral_smul (c : ℝ) (α : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ)
    (β : (Fin m → N) → PowerVector n m [⋀^Fin s]→L[ℝ] ℝ) :
    productIntegral oN (c • α) β = c * productIntegral oN α β := by
  rw [productIntegral, productIntegral, ← configurationIntegral_mul_left]
  refine congrArg (configurationIntegral _ oN) (funext fun x => funext fun y => funext fun w => ?_)
  rw [← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (wedgeValue_smul [] [⟨s, β y⟩] c (α y) _)

theorem productIntegral_zero (β : (Fin m → N) → PowerVector n m [⋀^Fin s]→L[ℝ] ℝ) :
    productIntegral oN (0 : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ) β = 0 := by
  simpa using productIntegral_smul oN 0 (0 : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ) β

/-- The integral of a product is zero if its degree is not the dimension. -/
theorem productIntegral_eq_zero (h : r + s ≠ m * n)
    (α : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ)
    (β : (Fin m → N) → PowerVector n m [⋀^Fin s]→L[ℝ] ℝ) : productIntegral oN α β = 0 := by
  refine (configurationIntegral_congr (F' := fun _ _ _ => 0) fun x y _ _ _ w => ?_).2.trans
    Supplements.configurationIntegral_zero
  exact Complex.ofReal_eq_zero.2 (wedgeValue_of_degreeSum_ne
    (by exact fun h' : r + (s + 0) = 0 * (n + 1) + m * n => h (by omega)) _)

/-- **The last points integrated out** of the second form. -/
theorem exists_productIntegral_castAdd (j : ℕ) :
    ∀ {d : ℕ} {γ : (Fin (m + j) → N) → PowerVector n (m + j) [⋀^Fin d]→L[ℝ] ℝ}, IsLogForm γ →
      ∃ (r : ℕ) (γ' : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ), IsLogForm γ' ∧
        ∀ {s : ℕ} {η : (Fin m → N) → PowerVector n m [⋀^Fin s]→L[ℝ] ℝ}, IsLogForm η →
          productIntegral oN (pointsPullback (Fin.castAdd j) η) γ = productIntegral oN η γ' := by
  induction j with
  | zero => exact fun {d γ} hγ => ⟨d, γ, hγ, fun _ => rfl⟩
  | succ j ih =>
    intro d γ hγ
    rcases lt_or_ge d n with hd | hd
    · refine ⟨0, 0, isLogForm_zero, fun {s η} hη => ?_⟩
      rw [productIntegral_comm oN η, productIntegral_zero, mul_zero]
      by_cases hs : s + d = (m + (j + 1)) * n
      · have hη : pointsPullback (Fin.castAdd (j + 1)) η = 0 := funext fun y =>
          ContinuousAlternatingMap.ext fun v => by
            have hd : finrank ℝ (Fin m → EuclideanSpace ℝ (Fin n)) < s := by
              rw [finrank_pi_fintype]
              simp
              nlinarith
            rw [pointsPullback, ContinuousAlternatingMap.eq_zero_of_finrank_lt hd (η _)]
            rfl
        rw [hη, productIntegral_zero]
      · exact productIntegral_eq_zero oN hs _ _
    · obtain ⟨r, rfl⟩ : ∃ r, d = r + n := ⟨d - n, (Nat.sub_add_cancel hd).symm⟩
      obtain ⟨r', γ', hγ', h⟩ := ih (isLogForm_lastPointIntegral oN hγ)
      exact ⟨r', γ', hγ', fun hη => (productIntegral_castSucc oN hγ
        (hη.pointsPullback (Fin.castAdd_injective m j))).trans (h hη)⟩

/-- **The projection formula**: the integral of a form times a form that depends on some of the
points alone is the integral over these points of a form that does not depend on the second one,
times the second one. -/
theorem exists_productIntegral_pointsPullback {l : ℕ} {φ : Fin m → Fin l} (hφ : Injective φ)
    {γ : (Fin l → N) → PowerVector n l [⋀^Fin d]→L[ℝ] ℝ} (hγ : IsLogForm γ) :
    ∃ (r : ℕ) (γ' : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ), IsLogForm γ' ∧
      ∀ {s : ℕ} {η : (Fin m → N) → PowerVector n m [⋀^Fin s]→L[ℝ] ℝ}, IsLogForm η →
        productIntegral oN γ (pointsPullback φ η) = productIntegral oN γ' η := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, l = m + j :=
    ⟨l - m, (Nat.add_sub_cancel' (by simpa using Fintype.card_le_of_injective φ hφ)).symm⟩
  let e := (Equiv.ofInjective _ (Fin.castAdd_injective m j)).symm.trans (Equiv.ofInjective φ hφ)
  let σ : Equiv.Perm (Fin (m + j)) := e.extendSubtype
  have hσ : σ ∘ Fin.castAdd j = φ := funext fun i => by
    refine (e.extendSubtype_apply_of_mem _ ⟨i, rfl⟩).trans ?_
    simp [e]
  obtain ⟨r, γ', hγ', h⟩ :=
    exists_productIntegral_castAdd oN j (hγ.pointsPullback (φ := σ.symm) σ.symm.injective)
  refine ⟨r, ((-1) ^ ((d + r) * (m * n - r)) * ((Equiv.Perm.sign σ ^ n : ℤˣ) : ℤ) : ℝ) • γ',
    hγ'.smul _, fun {s η} hη => ?_⟩
  have h1 : pointsPullback φ η = pointsPullback σ (pointsPullback (Fin.castAdd j) η) := by
    rw [← hσ]
    rfl
  have h2 : γ = pointsPullback σ (pointsPullback σ.symm γ) := funext fun y =>
    ContinuousAlternatingMap.ext fun v => by simp [pointsPullback, Function.comp_def]
  rw [productIntegral_smul, productIntegral_comm, h1]
  conv_lhs => rw [h2]
  rw [productIntegral_perm, h hη, productIntegral_comm oN η γ']
  by_cases hs : r + s = m * n
  · obtain rfl : s = m * n - r := by omega
    rw [add_mul, pow_add, mul_comm (m * n - r) r]
    push_cast
    ring
  · rw [productIntegral_eq_zero oN hs, mul_zero, mul_zero, mul_zero, mul_zero]

end QuantisationTheory.BVBFV

end
