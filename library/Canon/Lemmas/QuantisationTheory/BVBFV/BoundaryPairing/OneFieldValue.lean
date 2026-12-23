/-
The pairing of two states of one field in every dimension.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Nondegenerate

/-!
# The pairing of two states of one field

Let `γ` and `γ'` be smooth forms of complementary degrees `p` and `p'` on a closed manifold of
dimension `n`, all of it in the `𝔹`-representation for the first functional.  The functional
`∫ γ ∧ 𝔹` and, on the reversed manifold, `∫ γ' ∧ 𝔸` pair in degree one to
`i (-1) ^ (p (n + 1)) ħ ∫ γ ∧ γ'`, and to nothing else.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_pointForms`
* `QuantisationTheory.BVBFV.isDegreePairing_singleFunctional_iff`
* `QuantisationTheory.BVBFV.exists_isDegreePairing_singleFunctional_ne_zero`: a value that is not
  zero on every non-empty manifold.
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n p p' : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]

/-- **Two forms at the only point** integrate to the integral of their product. -/
theorem configurationIntegral_pointForms (oN : Manifold.Orientation (𝓡 n) N)
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    (α : sideForms n N univ p') :
    configurationIntegral (emptyOrientation n) oN
        (fun _ y (v : Fin (0 * (n + 1) + 1 * n) → ConfigurationVector n 0 1) =>
          ((wedgeValue [(⟨p, pointForm 0 γ y⟩ : HomForm (PowerVector n 1)),
            ⟨p', pointForm 0 α.1 y⟩] fun r => (v r).2 : ℝ) : ℂ)) =
      (formPairing oN γ α.1 : ℂ) := by
  rw [← configurationIntegral_onePointTerm (aPart := (univ : Set N)) (oN := oN) hγ
    ((true, (⟨[()], List.cons_ne_nil _ _⟩ : {I : List Unit // I ≠ []}), p') : FieldKind Unit) α]
  refine congrArg _ (funext fun x => funext fun y => funext fun v => ?_)
  simp only [CornerTerm.integrand, List.ofFn_succ, List.ofFn_zero]
  rfl

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- The part of the form of one point of its own degree is the form. -/
theorem blockPart_pointForm (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (y : Fin 1 → N) : blockPart (fun _ : Fin 1 => p) (pointForm 0 γ y) = pointForm 0 γ y := by
  refine blockPart_eq_self fun c v => ?_
  rw [Fin.prod_univ_one]
  let g : EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ := γ (y 0)
  show g (fun i => c 0 • v i 0) = _ * g fun i => v i 0
  refine (g.toMultilinearMap.map_smul_univ (fun _ => c 0) fun i => v i 0).trans ?_
  rw [Finset.prod_const, Finset.card_fin]
  rfl

variable {oN : Manifold.Orientation (𝓡 n) N}

/-- The kernel of the functional of one field. -/
theorem isPrincipalKernel_singleFunctional {aPart : Set N} (hA : IsClopen aPart)
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    (z : WordKind Unit → ℂ) (b : Fin 1 → Bool) (q : Fin 1 → Fin (n + 1)) (e : ℤ) :
    IsPrincipalKernel aPart oN (singleFunctional oN (aPart := aPart) z γ) b (fun _ => ()) q e
      (combinedKernel (fun _ : Fin 1 => p) (fun _ => pointForm 0 γ) aPart b
        (fun r => n - (q r : ℕ)) fun _ => if e = 0 then
          z (b 0, ⟨[()], List.cons_ne_nil _ _⟩) * (-1) ^ (p * (q 0 : ℕ)) else 0) := by
  refine isPrincipalKernel_combinedKernel hA oN (fun _ => isLogForm_pointForm 0 hγ) fun β _ => ?_
  rw [Fin.sum_univ_one, List.ofFn_succ, List.ofFn_zero]
  show (HahnSeries.C _).coeff e = _
  by_cases he : e = 0
  swap
  · simp [he, HahnSeries.C_apply]
  subst he
  simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same, if_true]
  rw [← configurationIntegral_pointForms oN hγ
      ⟨(β 0).1, (β 0).2.1, fun y hy => absurd (mem_univ y) hy⟩, mul_assoc]
  refine congrArg _ (Eq.trans (congrArg _ (funext fun x => funext fun y => funext fun v => ?_))
    (Supplements.configurationIntegral_const_mul _ _))
  simp only [fieldFactors, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
  erw [wedgeValue_swap]
  simp only [oneLetter, pointForm]
  push_cast
  rw [Nat.mul_comm p]

/-- **The pairing of two functionals of one field** of complementary degrees, the first seeing
`𝔹`-fields on the whole manifold: `i (-1) ^ (p (n + 1)) ħ` times the integral of the product of
their forms, and nothing else. -/
theorem isDegreePairing_singleFunctional_iff
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    {γ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p']→L[ℝ] ℝ} (hγ' : Manifold.IsSmoothForm (𝓡 n) γ')
    (hp : p + p' = n) (z z' : WordKind Unit → ℂ) (w : ℕ → LaurentSeries ℂ) :
    IsDegreePairing (∅ : Set N) oN (singleFunctional oN (aPart := (∅ : Set N)) z γ)
        (singleFunctional oN (aPart := (∅ : Set N)ᶜ) z' γ') w ↔
      w = Pi.single (1 : ℕ) (HahnSeries.single (1 : ℤ) (Complex.I * (-1) ^ (p * (n + 1)) *
        (z (false, ⟨[()], List.cons_ne_nil _ _⟩) * z' (true, ⟨[()], List.cons_ne_nil _ _⟩)) *
        (formPairing oN γ γ' : ℂ))) := by
  classical
  set P : ℂ := z (false, ⟨[()], List.cons_ne_nil _ _⟩) * z' (true, ⟨[()], List.cons_ne_nil _ _⟩)
  suffices h : IsDegreePairing (∅ : Set N) oN (singleFunctional oN (aPart := (∅ : Set N)) z γ)
      (singleFunctional oN (aPart := (∅ : Set N)ᶜ) z' γ') (Pi.single (1 : ℕ)
      (HahnSeries.single (1 : ℤ) (Complex.I * (-1) ^ (p * (n + 1)) * P * (formPairing oN γ γ' : ℂ)))) from
    ⟨fun hw => PrincipalKernel.isDegreePairing_unique isClopen_empty hw h, fun hw => hw ▸ h⟩
  intro k
  rcases eq_or_ne k 1 with rfl | hk
  swap
  · have hzero : ∀ {s : Set N} (c : WordKind Unit → ℂ) {r : ℕ}
        (δ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ) (b : Fin k → Bool)
        (i : Fin k → Unit) (q : Fin k → Fin (n + 1)) (e : ℤ),
        IsPrincipalKernel s oN (singleFunctional oN (aPart := s) c δ) b i q e
          ⟨∑ a, (n - (q a : ℕ)), 0, 0⟩ := fun c _ δ b i q e =>
      PrincipalKernel.isPrincipalKernel_zero fun β _ => by
        rw [singleFunctional_of_length_ne c δ (by simpa using hk), HahnSeries.coeff_zero]
    have hprod : ∀ (D D' : ℕ) (x : Fin 0 → Empty) (y : Fin k → N)
        (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k),
        kernelsProduct (⟨D, 0, 0⟩ : ComplexKernel n N k) ⟨D', 0, 0⟩ x y v = 0 := fun D D' x y v => by
      simp only [kernelsProduct, kernelPairing, Pi.zero_apply]
      rw [wedgeValue_eq_zero_of_mem (q := D) (by simp)]
      simp
    refine ⟨fun b i q e => ⟨∑ a, (n - (q a : ℕ)), 0, 0⟩,
      fun b i q e => ⟨∑ a, (n - ((q a).rev : ℕ)), 0, 0⟩,
      fun b i q e => ⟨hzero _ _ _ _ _ _, hzero _ _ _ _ _ _⟩, fun i e e' => ?_, fun e => ?_⟩
    · simp only [hprod, mul_zero, Finset.sum_const_zero]
      exact Supplements.isConfigurationIntegrable_zero
    · simp [hprod, Pi.single_eq_of_ne hk, Supplements.configurationIntegral_zero]
  let κ : (Fin 1 → Bool) → (Fin 1 → Unit) → (Fin 1 → Fin (n + 1)) → ℤ → ComplexKernel n N 1 :=
    fun b _ q e => combinedKernel (fun _ : Fin 1 => p) (fun _ => pointForm 0 γ) ∅ b
      (fun r => n - (q r : ℕ)) fun _ => if e = 0 then
        z (b 0, ⟨[()], List.cons_ne_nil _ _⟩) * (-1) ^ (p * (q 0 : ℕ)) else 0
  let κ' : (Fin 1 → Bool) → (Fin 1 → Unit) → (Fin 1 → Fin (n + 1)) → ℤ → ComplexKernel n N 1 :=
    fun b _ q e => combinedKernel (fun _ : Fin 1 => p') (fun _ => pointForm 0 γ') (∅ : Set N)ᶜ
      (fun a => !b a) (fun r => n - ((q r).rev : ℕ)) fun _ => if e = 0 then
        z' (!b 0, ⟨[()], List.cons_ne_nil _ _⟩) * (-1) ^ (p' * ((q 0).rev : ℕ)) else 0
  set q₀ : Fin 1 → Fin (n + 1) := fun _ => ⟨p', by omega⟩ with hq₀
  set wv : (Fin 0 → Empty) → (Fin 1 → N) →
      (Fin (0 * (n + 1) + 1 * n) → ConfigurationVector n 0 1) → ℂ := fun _ y v =>
    ((wedgeValue [(⟨p, pointForm 0 γ y⟩ : HomForm (PowerVector n 1)), ⟨p', pointForm 0 γ' y⟩]
      fun r => (v r).2 : ℝ) : ℂ) with hwv
  have hsum : ∀ (i : Fin 1 → Unit) (e e' : ℤ),
      (fun x y v => ∑ b : Fin 1 → Bool, ∑ q : Fin 1 → Fin (n + 1),
        pairingSign n b q * kernelsProduct (κ b i q e) (κ' b i q e') x y v) = fun x y v =>
      (if e = 0 ∧ e' = 0 then pairingSign n (fun _ => false) q₀ * P else 0) * wv x y v := by
    intro i e e'
    funext x y v
    simp (disch := (intro r; (try simp only [Fin.val_rev]); omega)) only
      [κ, κ', kernelsProduct_combinedKernel, Fin.sum_univ_one]
    rw [Fintype.sum_eq_single (fun _ : Fin 1 => false) (fun b hb => ?_),
      Fintype.sum_eq_single q₀ fun q hq => ?_]
    rotate_left
    · have hv : p ≠ ∑ r : Fin 1, (n - (q r : ℕ)) := fun h => hq <| funext fun a => by
        obtain rfl : a = 0 := Subsingleton.elim _ _
        refine Fin.ext ?_
        have := (q 0).isLt
        rw [Fin.sum_univ_one] at h
        simp only [q₀]
        omega
      rw [wedgeValue_eq_zero_of_mem (q := p) (by simp [blockPart_eq_zero_of_sum_ne hv])]
      simp
    · have hb0 : b 0 = true := Bool.eq_true_of_not_eq_false fun h =>
        hb (funext fun a => by rw [Subsingleton.elim a 0, h])
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [partsIndicator_of_notMem fun h => by simpa [hb0] using h 0]
      simp
    have hd : (fun r : Fin 1 => n - ((q₀ r : Fin (n + 1)) : ℕ)) = fun _ => p :=
      funext fun _ => by simp only [q₀]; omega
    have hd' : (fun r : Fin 1 => n - ((q₀ r).rev : ℕ)) = fun _ => p' :=
      funext fun _ => by simp only [q₀, Fin.val_rev]; omega
    rw [partsIndicator_of_mem fun a => by simp, hd, hd', blockPart_pointForm, blockPart_pointForm,
      Complex.ofReal_one, one_mul, hwv]
    by_cases he : e = 0 <;> by_cases he' : e' = 0 <;> simp [he, he']
    simp only [q₀]
    rw [show n - p' = p by omega, Nat.mul_comm p' p]
    have hsq : ((-1 : ℂ) ^ (p * p')) * (-1) ^ (p * p') = 1 := by
      rw [← pow_add, Even.neg_one_pow (Even.add_self _)]
    linear_combination (pairingSign n (fun _ => false) (fun _ => (⟨p', by omega⟩ : Fin (n + 1))) *
      P * wv x y v) * hsq
  have hint : ∀ c : ℂ,
      IsConfigurationIntegrable (emptyOrientation n) oN fun x y v => c * wv x y v := by
    intro c
    exact Supplements.isConfigurationIntegrable_const_mul c (isConfigurationIntegrable_wedgeValue
      oN [⟨_, pointForm (0 : Fin 1) γ⟩, ⟨_, pointForm (0 : Fin 1) γ'⟩] (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        exacts [isLogForm_pointForm 0 hγ, isLogForm_pointForm 0 hγ']))
  have hval : ∀ c : ℂ, configurationIntegral (emptyOrientation n) oN
      (fun x y v => c * wv x y v) = c * (formPairing oN γ γ' : ℂ) := fun c => by
    rw [← configurationIntegral_pointForms oN hγ ⟨γ', hγ', fun y hy => absurd (mem_univ y) hy⟩]
    exact Supplements.configurationIntegral_const_mul c wv
  refine ⟨κ, κ', fun b i q e => ⟨?_, ?_⟩, fun i e e' => ?_, fun e => ?_⟩
  · obtain rfl : i = fun _ => () := Subsingleton.elim _ _
    exact isPrincipalKernel_singleFunctional isClopen_empty hγ z b q e
  · obtain rfl : i = fun _ => () := Subsingleton.elim _ _
    exact isPrincipalKernel_singleFunctional isClopen_empty.compl hγ' z' (fun a => !b a)
      (fun a => (q a).rev) e
  · rw [hsum i]
    exact hint _
  rw [Fintype.sum_unique, finsum_eq_single _ 0 fun e₁ he => ?_]
  swap
  · rw [hsum default, hval, if_neg fun h => he h.1, zero_mul]
  rw [Pi.single_eq_same, hsum default, hval, HahnSeries.coeff_single, sub_zero, Nat.factorial_one, Nat.cast_one]
  by_cases he : e = 1
  swap
  · rw [if_neg he, if_neg (by omega), zero_mul, mul_zero]
  subst he
  rw [if_pos rfl, if_pos (by simp), pow_one, div_one]
  have hsign : (-1 : ℂ) ^ (n + 1) * pairingSign n (fun _ : Fin 1 => false) q₀ =
      (-1) ^ (p * (n + 1)) := by
    have hs : pairingSign n (fun _ : Fin 1 => false) q₀ =
        (-1 : ℂ) ^ ((n + 1 + p') * (1 + p')) := by
      rw [← Int.cast_negOnePow_natCast]
      simp [pairingSign, pairingParity, interleavingSign, q₀, Finset.filter_singleton]
    rw [hs, ← pow_add]
    refine neg_one_pow_congr ?_
    subst hp
    rcases Nat.even_or_odd p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases Nat.even_or_odd p' with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> simp [parity_simps]
  linear_combination -(Complex.I * P * (formPairing oN γ γ' : ℂ)) * hsign

/-- **On every non-empty manifold some pairing of two functionals of one field is `i ħ`**: a form
of top degree of integral one against the constant one. -/
theorem exists_isDegreePairing_singleFunctional_ne_zero [Nonempty N] :
    ∃ (γ : sideForms n N (univ : Set N) n) (γ' : sideForms n N (univ : Set N) 0),
      IsDegreePairing (∅ : Set N) oN (singleFunctional oN (aPart := (∅ : Set N)) (ι := Unit) 1 γ.1)
        (singleFunctional oN (aPart := (∅ : Set N)ᶜ) (ι := Unit) 1 γ'.1)
        (Pi.single (1 : ℕ) (HahnSeries.single (1 : ℤ) Complex.I)) := by
  obtain ⟨y₀⟩ := ‹Nonempty N›
  let one : sideForms n N (univ : Set N) 0 :=
    ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) y) (Fin 0) (1 : ℝ),
      (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_const, fun y hy => absurd (mem_univ y) hy⟩
  let f : (ℝ ∙ one) →ₗ[ℝ] ℝ :=
    { toFun := fun α => (α : sideForms n N (univ : Set N) 0).1 y₀ ![]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨γ, hγ⟩ := exists_formPairing_eq (oN := oN) (Nat.add_zero n) (ℝ ∙ one) f
  refine ⟨γ, one, (isDegreePairing_singleFunctional_iff γ.2.1 one.2.1 (Nat.add_zero n) 1 1 _).2 ?_⟩
  have h1 : formPairing oN γ.1 one.1 = 1 := hγ ⟨one, Submodule.mem_span_singleton_self one⟩
  rw [h1, Even.neg_one_pow (Nat.even_mul_succ_self n)]
  simp

end QuantisationTheory.BVBFV

end
