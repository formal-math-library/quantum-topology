/-
States of one field.
-/
import Canon.Lemmas.FieldTheory.BVBFV.OnePointIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductState
import Canon.Lemmas.QuantisationTheory.BVBFV.PrincipalKernelUnique
import Canon.Lemmas.FieldTheoryResults.BVBFV.PointFunctionals
import Canon.Lemmas.FieldTheoryResults.BVBFV.WordValue
import Canon.Lemmas.Manifold.Integral.BoundaryParts
import Canon.Lemmas.Manifold.CechDeRham.IntegralForms
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# States of one field

On a closed manifold the integral of a smooth form wedged with one composite field, weighted by
the word of the field, is a state: the derivation of the fields is moved to the form by Stokes.
The integrals against smooth forms separate fields, so on a finite-dimensional space of fields
every linear functional is such an integral.

## Main definitions

* `QuantisationTheory.BVBFV.formPairing`: the integral of a product of two forms.
* `QuantisationTheory.BVBFV.singleFunctional`: the functional of one field.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_onePointTerm`: it is a configuration integral.
* `QuantisationTheory.BVBFV.singleFunctional_mem_stateSpace`: **it is a state**.
* `QuantisationTheory.BVBFV.exists_formPairing_eq`: functionals on finitely many fields.
-/

open Module Function Manifold
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n p q : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  (oN : Manifold.Orientation (𝓡 n) N)

/-- The integral over the manifold of the product of two forms. -/
def formPairing (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) : ℝ :=
  Manifold.integral (𝓡 n) oN (Manifold.wedgeForms γ α)

/-- It vanishes unless the degrees are complementary. -/
theorem formPairing_of_degree_ne (h : p + q ≠ n)
    (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) : formPairing oN γ α = 0 := by
  rw [formPairing, Manifold.integral, dif_neg (by rw [finrank_euclideanSpace_fin]; exact h)]

/-- It is linear in the second form. -/
theorem formPairing_add_smul {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    {α β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 n) γ)
    (hα : IsSmoothForm (𝓡 n) α) (hβ : IsSmoothForm (𝓡 n) β) (r : ℝ) :
    formPairing oN γ (α + r • β) = formPairing oN γ α + r * formPairing oN γ β := by
  by_cases h : p + q = n
  · subst h
    have e : Manifold.wedgeForms γ (α + r • β) =
        Manifold.wedgeForms γ α + r • Manifold.wedgeForms γ β := funext fun x =>
      (WedgeAlgebra.wedgeAt_add_right _ _ _).trans
        (congrArg _ (WedgeAlgebra.wedgeAt_smul_right _ _ _))
    rw [formPairing, e]
    exact CechDeRham.integral_add_smul oN (WedgeAlgebra.isSmoothForm_wedgeForms hγ hα)
      (WedgeAlgebra.isSmoothForm_wedgeForms hγ hβ) r
  · simp [formPairing_of_degree_ne oN h]

/-- It is linear in the first form. -/
theorem formPairing_add_smul_left {γ δ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 n) γ)
    (hδ : IsSmoothForm (𝓡 n) δ) (hα : IsSmoothForm (𝓡 n) α) (r : ℝ) :
    formPairing oN (γ + r • δ) α = formPairing oN γ α + r * formPairing oN δ α := by
  by_cases h : p + q = n
  · subst h
    have e : Manifold.wedgeForms (γ + r • δ) α =
        Manifold.wedgeForms γ α + r • Manifold.wedgeForms δ α := funext fun x =>
      (WedgeAlgebra.wedgeAt_add_left _ _ _).trans
        (congrArg _ (WedgeAlgebra.wedgeAt_smul_left _ _ _))
    rw [formPairing, e]
    exact CechDeRham.integral_add_smul oN (WedgeAlgebra.isSmoothForm_wedgeForms hγ hα)
      (WedgeAlgebra.isSmoothForm_wedgeForms hδ hα) r
  · simp [formPairing_of_degree_ne oN h]

/-- **Stokes' theorem for the pairing.** -/
theorem formPairing_extDeriv {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 n) γ)
    (hα : IsSmoothForm (𝓡 n) α) :
    formPairing oN γ (extDeriv (𝓡 n) α) =
      -(-1 : ℝ) ^ p * formPairing oN (extDeriv (𝓡 n) γ) α := by
  by_cases h : p + q + 1 = n
  · have h0 := integral_extDeriv_wedgeForms oN (h.trans finrank_euclideanSpace_fin.symm) hγ hα
    rw [integral_extDeriv_eq_zero oN (h.trans finrank_euclideanSpace_fin.symm)
      (WedgeAlgebra.isSmoothForm_wedgeForms hγ hα)] at h0
    have hs : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
    simp only [formPairing] at *
    linear_combination (-(-1 : ℝ) ^ p) * h0 -
      Manifold.integral (𝓡 n) oN (Manifold.wedgeForms γ (extDeriv (𝓡 n) α)) * hs
  · rw [formPairing_of_degree_ne oN (by omega), formPairing_of_degree_ne oN (by omega), mul_zero]

variable {oN}

/-- **The configuration integral of a form with one field at the only point** is their pairing. -/
theorem configurationIntegral_onePointTerm
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 n) γ)
    (c : FieldKind ι) (α : KindForms n N aPart c) :
    configurationIntegral (emptyOrientation n) oN
        ((formTerm (pointForm (0 : Fin 1) γ)).integrand (fun _ => c) fun _ => α) =
      (formPairing oN γ α.1 : ℂ) := by
  by_cases h : p + c.2.2 = n
  · refine Eq.trans ?_ (configurationIntegral_onlyPoint (emptyOrientation n) oN (0 : Fin 1) rfl h
      (WedgeAlgebra.isSmoothForm_wedgeForms hγ α.2.1).continuousInCharts)
    refine congrArg _ (funext fun x => funext fun y => funext fun w => congrArg Complex.ofReal ?_)
    simp only [List.ofFn_succ, List.ofFn_zero]
    erw [wedgeValue_oneEntry _ _ (show p + c.2.2 = 0 * (n + 1) + 1 * n by omega)]
    rfl
  · have h0 : (formTerm (pointForm (0 : Fin 1) γ)).integrand (fun _ => c) (fun _ => α) = 0 := by
      funext x y w
      refine Complex.ofReal_eq_zero.2 (wedgeValue_of_degreeSum_ne ?_ _)
      simp [degreeSum]
      omega
    rw [h0, formPairing_of_degree_ne oN h, Complex.ofReal_zero]
    exact Supplements.configurationIntegral_zero

/-- A list with one entry has nothing around it. -/
theorem eq_nil_of_length_eq_one {β : Type*} {pre post : List β} {x : β}
    (h : (pre ++ x :: post).length = 1) : pre = [] ∧ post = [] := by
  simp only [List.length_append, List.length_cons] at h
  exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩

variable (oN) in
/-- **The functional of one field**: its pairing with `γ` times the coefficient `z` of its
representation and word. -/
def singleFunctional (z : WordKind ι → ℂ) (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) :
    List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ
  | [⟨Sum.inr c, α⟩] => HahnSeries.C (z (c.1, c.2.1) * (formPairing oN γ α.1 : ℂ))
  | _ => 0

/-- It sees lists of one field only. -/
theorem singleFunctional_of_length_ne (z : WordKind ι → ℂ)
    (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    {l : List (boundarySpace n N ι aPart).Point} (hl : l.length ≠ 1) :
    singleFunctional oN z γ l = 0 := by
  rcases l with _ | ⟨⟨⟨_, _, r⟩ | c, α⟩, _ | ⟨y, l⟩⟩
  · rfl
  · exact r.elim
  · exact r.elim
  · simp at hl
  · rfl

/-- It is a formal functional. -/
theorem singleFunctional_mem_formalFunctionals (z : WordKind ι → ℂ)
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 n) γ) :
    singleFunctional oN z γ ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ) := by
  have hlen := fun {l : List (boundarySpace n N ι aPart).Point} (hl : l.length ≠ 1) =>
    singleFunctional_of_length_ne (oN := oN) z γ hl
  refine ⟨fun pre post i v v' => ?_, fun pre post i r v => ?_, fun pre post x y => ?_⟩
  · rcases i with ⟨_, _, e⟩ | c
    · exact e.elim
    by_cases hl : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := hl
      show HahnSeries.C _ = HahnSeries.C _ + HahnSeries.C _
      rw [← map_add, ← mul_add, ← Complex.ofReal_add]
      congr 3
      have h := formPairing_add_smul oN hγ v.2.1 v'.2.1 1
      rw [one_smul, one_mul] at h
      exact h
    · have hne : ∀ w, (pre ++ ⟨Sum.inr c, w⟩ :: post :
          List (boundarySpace n N ι aPart).Point).length ≠ 1 := fun w h => hl (eq_nil_of_length_eq_one h)
      rw [hlen (hne _), hlen (hne _), hlen (hne _), add_zero]
  · rcases i with ⟨_, _, e⟩ | c
    · exact e.elim
    by_cases hl : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := hl
      refine Eq.trans ?_ (Algebra.smul_def r _).symm
      rw [PointFunctional.algebraMap_eq_single, ← HahnSeries.C_apply]
      show HahnSeries.C _ = HahnSeries.C _ * HahnSeries.C _
      rw [← map_mul]
      refine congrArg _ ?_
      have hz : IsSmoothForm (𝓡 n)
          (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin c.2.2]→L[ℝ] ℝ) := isSmoothForm_zero
      have h : formPairing oN γ (r • v.1) = r * formPairing oN γ v.1 := by
        have h₁ := formPairing_add_smul oN hγ hz v.2.1 r
        have h₀ := formPairing_add_smul oN hγ hz hz 1
        simp only [one_smul, add_zero, one_mul, zero_add] at h₀ h₁
        linarith
      show _ * ((formPairing oN γ (r • v.1) : ℝ) : ℂ) = _
      rw [h, Complex.ofReal_mul]
      exact mul_left_comm _ _ _
    · have hne : ∀ w, (pre ++ ⟨Sum.inr c, w⟩ :: post :
          List (boundarySpace n N ι aPart).Point).length ≠ 1 := fun w h => hl (eq_nil_of_length_eq_one h)
      rw [hlen (hne _), hlen (hne _)]
      exact ((Algebra.smul_def r (0 : LaurentSeries ℂ)).trans (mul_zero _)).symm
  · rw [hlen (by simp; omega), hlen (by simp; omega), mul_zero]

/-- It is symmetric in the letters when the coefficient is. -/
theorem isLetterSymmetric_singleFunctional {z : WordKind ι → ℂ}
    (hz : ∀ (inA : Bool) (u v : List ι) (a b : ι), z (inA, ⟨u ++ a :: b :: v, by simp⟩) =
      koszulSign ℂ (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
        z (inA, ⟨u ++ b :: a :: v, by simp⟩))
    (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) :
    IsLetterSymmetric (singleFunctional oN (aPart := aPart) z γ) := by
  intro pre post inA u v a b q α
  by_cases hl : pre = [] ∧ post = []
  · obtain ⟨rfl, rfl⟩ := hl
    show HahnSeries.C _ = _ * HahnSeries.C _
    rw [hz inA u v a b, mul_assoc, map_mul]
    refine congrArg (· * _) ?_
    simp only [koszulSign, map_intCast]
  · have hne : ∀ w : (boundarySpace n N ι aPart).Point, (pre ++ w :: post).length ≠ 1 :=
      fun w h => hl (eq_nil_of_length_eq_one h)
    rw [singleFunctional_of_length_ne z γ (hne _), singleFunctional_of_length_ne z γ (hne _),
      mul_zero]

/-- The integral of a smooth form wedged with one field is a regular functional. -/
theorem isRegularState_singleFunctional (z : WordKind ι → ℂ)
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 n) γ) :
    IsRegularState oN (singleFunctional oN (aPart := aPart) z γ) := by
  intro r k c
  obtain rfl : r = [] := by
    rcases r with _ | ⟨x, r⟩
    exacts [rfl, x.1.2.2.elim]
  by_cases hk : k = 1
  swap
  · have h0 : ∀ e, orderCoefficient (singleFunctional oN (aPart := aPart) z γ) [] c e = fun _ _ => 0 :=
      fun e => by
        funext q β
        rw [orderCoefficient, singleFunctional_of_length_ne z γ (by simpa [variableList] using hk)]
        rfl
    simp only [h0]
    exact ⟨⟨0, fun _ _ _ _ => trivial⟩, fun _ => isConfigurationSum_zero oN c⟩
  subst hk
  have hval : ∀ (e : ℤ) (q : Fin 1 → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      orderCoefficient (singleFunctional oN (aPart := aPart) z γ) [] c e q β =
        if e = 0 then z (c 0) * (formPairing oN γ (β 0).1 : ℂ) else 0 := by
    intro e q β
    simp only [orderCoefficient, variableList, List.map_nil, List.nil_append, List.ofFn_succ,
      List.ofFn_zero]
    show (HahnSeries.C _).coeff e = _
    by_cases he : e = 0 <;> simp [he, HahnSeries.C_apply]
  refine ⟨⟨0, fun e he q β => by rw [hval, if_neg he.ne]⟩, fun e => ?_⟩
  by_cases he : e = 0
  swap
  · rw [show orderCoefficient (singleFunctional oN (aPart := aPart) z γ) [] c e = fun _ _ => 0 from
      funext fun q => funext fun β => by rw [hval, if_neg he]]
    exact isConfigurationSum_zero oN c
  let u : ℤ := (compositeDegree n (c 0).1 (c 0).2.1.length - ((n : ℤ) - p)) * ((n + p : ℕ) : ℤ)
  let t : ConfigurationTerm n N 1 := ⟨z (c 0) * ((u.negOnePow : ℤˣ) : ℤ), 1, id, p,
    pointForm (0 : Fin 1) γ, isSmoothOnCompactification_pointForm 0 hγ⟩
  refine ⟨[t], fun q β => ?_⟩
  rw [hval, if_pos he, List.map_singleton, List.sum_singleton, ConfigurationTerm.value]
  have hI : configurationIntegral (emptyOrientation n) oN
      (t.integrand (fun a => (c a).inDegree (q a)) β) = (formPairing oN γ (β 0).1 : ℂ) := by
    rw [← configurationIntegral_onePointTerm hγ ((c 0).inDegree (q 0)) (β 0)]
    refine congrArg _ (funext fun x => funext fun y => funext fun w => congrArg Complex.ofReal ?_)
    simp only [t, List.ofFn_succ, List.ofFn_zero]
  rw [hI]
  by_cases hq : p + q 0 = n
  · have hu : t.parameterExponent c q = u := by
      simp [ConfigurationTerm.parameterExponent, t, u, ← hq]
    rw [hu]
    simp only [t, mul_assoc]
    rw [← mul_assoc (((u.negOnePow : ℤˣ) : ℤ) : ℂ), ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self]
    simp
  · rw [formPairing_of_degree_ne oN hq]
    simp

/-- **The functional of one field is a state**, whatever the polarisation. -/
theorem singleFunctional_mem_stateSpace {z : WordKind ι → ℂ}
    (hz : ∀ (inA : Bool) (u v : List ι) (a b : ι), z (inA, ⟨u ++ a :: b :: v, by simp⟩) =
      koszulSign ℂ (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
        z (inA, ⟨u ++ b :: a :: v, by simp⟩))
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 n) γ) :
    singleFunctional oN (aPart := aPart) z γ ∈ stateSpace ι aPart Empty Empty.elim oN :=
  ⟨singleFunctional_mem_formalFunctionals z hγ, isLetterSymmetric_singleFunctional hz γ,
    isRegularState_singleFunctional z hγ⟩

variable (oN)

/-- **The pairings with smooth forms separate forms.** -/
theorem eq_zero_of_forall_formPairing_eq_zero (hpq : p + q = n)
    {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α)
    (h : ∀ γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) γ →
      formPairing oN γ α = 0) : α = 0 := by
  funext z
  have hhom : ∀ (y : Fin 1 → N) (a : Fin 1 → ℝ) (w : Fin q → PowerVector n 1),
      pointForm (0 : Fin 1) α y (fun i r => a r • w i r) =
        (∏ r, a r ^ q) * pointForm (0 : Fin 1) α y w := fun y a w => by
    refine ((α (y 0)).map_smul_univ (fun _ => a 0) fun i => w i 0).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.prod_univ_one]
    rfl
  have hz0 := eq_zero_of_forall_disjoint_integral_eq_zero (k := 1) oN (deg := fun _ => q)
    (q := fun _ => p) (fun _ => hpq) (pointForm (0 : Fin 1) α) (fun _ => 0)
    (fun y a w => ⟨hhom y a w, by simp⟩) (isLogForm_pointForm 0 hα).1
    isLogForm_zero.1 (s := fun _ => Set.univ) (fun _ => isOpen_univ) (fun β _ => ?_)
    (y := fun _ => z) (injective_of_subsingleton _) fun _ => Set.mem_univ _
  · ext w
    exact congrArg (fun δ : PowerVector n 1 [⋀^Fin q]→L[ℝ] ℝ => δ fun i _ => w i) hz0.1
  · let t : CornerTerm n N 1 := formTerm (pointForm (0 : Fin 1) (β 0).1)
    let a : KindForms n N (Set.univ : Set N)
        ((true, ⟨[()], List.cons_ne_nil () []⟩, q) : FieldKind Unit) :=
      ⟨α, hα, fun y hy => absurd (Set.mem_univ y) hy⟩
    set F : (Fin 0 → Empty) → (Fin 1 → N) →
        (Fin (0 * (n + 1) + 1 * n) → ConfigurationVector n 0 1) → ℂ := t.integrand
          (fun _ => ((true, ⟨[()], List.cons_ne_nil () []⟩, q) : FieldKind Unit)) (fun _ => a)
      with hF
    have e : kernelPairing (n := n) (N := N) (fun y => List.ofFn fun r =>
          (⟨p, (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from
            (β r).1 (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ :
              HomForm (PowerVector n 1))) ⟨q, pointForm (0 : Fin 1) α, fun _ => 0⟩ =
        fun x y w => (-1 : ℂ) ^ (q * p) * F x y w := by
      funext x y w
      rw [kernelPairing_eq_append, degreeSum_fields, Fin.sum_univ_one]
      congr 1
      simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
      rw [wedgeValue_eq_zero_of_mem (q := q)
        (l := [_, (⟨q, 0⟩ : HomForm (PowerVector n 1))]) (by simp)]
      simp only [Complex.ofReal_zero, mul_zero, add_zero]
      rfl
    have hi : IsConfigurationIntegrable (emptyOrientation n) oN F :=
      isConfigurationIntegrable_integrand (isLogForm_pointForm 0 (β 0).2.1) _ _
    have h0 : configurationIntegral (emptyOrientation n) oN F = 0 := by
      rw [hF]
      erw [configurationIntegral_onePointTerm (β 0).2.1 _ a, h _ (β 0).2.1, Complex.ofReal_zero]
    erw [e]
    exact ⟨Supplements.isConfigurationIntegrable_const_mul _ hi,
      (Supplements.configurationIntegral_const_mul _ F).trans (by rw [h0, mul_zero])⟩

/-- **A linear functional on finitely many fields is the pairing with a smooth form.** -/
theorem exists_formPairing_eq (hpq : p + q = n) {u : Set N}
    (W : Submodule ℝ (sideForms n N u q)) [FiniteDimensional ℝ W] (f : W →ₗ[ℝ] ℝ) :
    ∃ γ : sideForms n N (Set.univ : Set N) p, ∀ α : W,
      formPairing oN γ.1 (α : sideForms n N u q).1 = f α := by
  have hz : ∀ γ : sideForms n N (Set.univ : Set N) p,
      formPairing oN γ.1 (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) = 0 := fun γ => by
    have := formPairing_add_smul oN γ.2.1 (isSmoothForm_zero (k := q))
      (isSmoothForm_zero (k := q)) 1
    simp only [one_smul, add_zero, one_mul] at this
    linarith
  let B : W →ₗ[ℝ] sideForms n N (Set.univ : Set N) p →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun α γ => formPairing oN γ.1 (α : sideForms n N u q).1)
      (fun α β γ => by
        simpa using formPairing_add_smul oN γ.2.1 α.1.2.1 β.1.2.1 1)
      (fun r α γ => by
        have := formPairing_add_smul oN γ.2.1 (isSmoothForm_zero (k := q)) α.1.2.1 r
        simpa [hz] using this)
      (fun α γ δ => by
        simpa using formPairing_add_smul_left oN γ.2.1 δ.2.1 α.1.2.1 1)
      (fun r α γ => by
        have h₀ := formPairing_add_smul_left oN (isSmoothForm_zero (k := p))
          (isSmoothForm_zero (k := p)) α.1.2.1 1
        have h₁ := formPairing_add_smul_left oN (isSmoothForm_zero (k := p)) γ.2.1 α.1.2.1 r
        simp only [one_smul, add_zero, one_mul, zero_add] at h₀ h₁
        simp only [Submodule.coe_smul, smul_eq_mul, h₁]
        linarith)
  have hB : Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun α hα => Subtype.ext (Subtype.ext ?_)
    refine eq_zero_of_forall_formPairing_eq_zero oN hpq α.1.2.1 fun γ hγ => ?_
    exact LinearMap.congr_fun hα ⟨γ, hγ, fun y hy => absurd (Set.mem_univ y) hy⟩
  obtain ⟨γ, hγ⟩ := LinearMap.flip_surjective_iff₁.2 hB f
  exact ⟨γ, fun α => LinearMap.congr_fun hγ α⟩

end QuantisationTheory.BVBFV

end
