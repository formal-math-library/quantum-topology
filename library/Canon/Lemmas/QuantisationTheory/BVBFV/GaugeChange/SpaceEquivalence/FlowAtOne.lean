/-
The value at one of the formal path exponential as a constant times the flow of the generators.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedPathSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.ScalarFlow
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.AtOne
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.SeriesFlow
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Pushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Order

/-!
# The value at one of the path exponential

Let the operators `T i` on vertex series act on Laurent series as the simple operators of a
polynomial family of coefficients plus the products with constant series `z i`.  Then the formal
path exponential of `∑ t ^ i T i` carries a series with a weight bound to one with the same bound,
and at one the value of the result is the flow of the simple operators times the constant series
which is the value at time one of the flow of the `z i`.

## Main definitions

* `QuantisationTheory.BVBFV.constantImage`: a series as the image of the unit functional.

## Main results

* `QuantisationTheory.BVBFV.coeff_constantSeries_eq_zero`: the constant series have positive order.
* `QuantisationTheory.BVBFV.exists_isValueAtOne_pathExponential`: **the value at one.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {G : GaugeData n P.M P.N}

/-- A series as the image of the unit functional: its multiple by the value on the empty list. -/
def constantImage (ψ : List (G.variables ι).Point → StateRing)
    (f : List (G.variables ι).Point → StateRing) : List (G.variables ι).Point → StateRing :=
  f [] • ψ

/-- On one order it multiplies the coefficients by the value on the empty list. -/
theorem coeff_constantImage_orderPart (ψ : List (G.variables ι).Point → StateRing)
    (F : List (G.variables ι).Point → LaurentSeries ℂ) (a e : ℤ) (j : ℕ)
    (l : List (G.variables ι).Point) :
    (PowerSeries.coeff j (constantImage ψ (orderPart F a) l)).coeff e =
      (F []).coeff a * (PowerSeries.coeff j (ψ l)).coeff (e - a) := by
  simp only [constantImage, orderPart, Pi.smul_apply, smul_eq_mul, constantCoefficient,
    PowerSeries.coeff_C_mul, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
  exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (e - a) fun m _ =>
    ⟨fun h => by omega, fun h => by omega⟩

/-- With a weight bound it raises the order with the vertices. -/
theorem isVertexRaising_constantImage {ψ : List (G.variables ι).Point → StateRing}
    (hψ : IsSymmetricFunctional ψ) {c : ℤ} (hc : HasWeightBound variableWeight c ψ) :
    IsVertexRaising (-c) (constantImage ψ) where
  mem f _ := hψ.smul (f [])
  combinations K l := ⟨[(ψ l, [])], fun f _ j _ => by
    simp [constantImage, listKernelValue, mul_comm]⟩
  range j l := by
    refine ⟨∑ b ∈ (PowerSeries.coeff j (ψ l)).coeff.support, |b|, fun F _ a e hne => ?_⟩
    rw [coeff_constantImage_orderPart] at hne
    exact Finset.single_le_sum (f := fun b : ℤ => |b|) (fun b _ => abs_nonneg b)
      (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hne))
  raise F _ d hd a j l e hne := by
    rw [coeff_constantImage_orderPart] at hne
    have h := hc l j (e - a) (right_ne_zero_of_mul hne)
    rw [← listWeight_eq_variableWeightSum] at h
    have h' : ¬ 2 * a + listWeight ([] : List (G.variables ι).Point) < d := fun hlt =>
      left_ne_zero_of_mul hne (hd [] a hlt)
    simp only [listWeight, List.map_nil, List.sum_nil] at h h' ⊢
    omega

/-- **A value at one is the image of the unit functional.** -/
theorem isFormalImage_constantImage {ψ : List (G.variables ι).Point → StateRing}
    {φ : List (G.variables ι).Point → LaurentSeries ℂ} (h : IsValueAtOne ψ φ) :
    IsFormalImage (constantImage ψ) (unitFunctional (G.variables ι)) φ := fun l e => by
  have hval : ∀ p : ℤ × ℕ, (PowerSeries.coeff p.2
      (constantImage ψ (orderPart (unitFunctional (G.variables ι)) p.1) l)).coeff e =
      if p.1 = 0 then (PowerSeries.coeff p.2 (ψ l)).coeff e else 0 := fun p => by
    rw [coeff_constantImage_orderPart, unitFunctional, if_pos rfl, HahnSeries.coeff_one]
    split_ifs with hp <;> simp [*]
  have hsub : {p : ℤ × ℕ | (PowerSeries.coeff p.2
      (constantImage ψ (orderPart (unitFunctional (G.variables ι)) p.1) l)).coeff e ≠ 0} ⊆
      ↑((h l e).1.toFinset.image fun K => ((0 : ℤ), K)) := fun p hp => by
    simp only [Set.mem_ofPred_eq, hval] at hp
    obtain ⟨hp0, hne⟩ := ite_ne_right_iff.1 hp
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨p.2, (h l e).1.mem_toFinset.2 hne, Prod.ext hp0.symm rfl⟩)
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  refine (h l e).2.trans ((finsum_eq_sum_of_support_toFinset_subset _ (h l e).1 subset_rfl).trans
    (Eq.symm ?_))
  refine (finsum_eq_finsetSum_of_support_subset _ hsub).trans ?_
  rw [Finset.sum_image fun K _ K' _ hK => (Prod.ext_iff.1 hK).2]
  exact Finset.sum_congr rfl fun K _ => by rw [hval, if_pos rfl]

/-- The image of the unit functional under such a composite is a value at one. -/
theorem isValueAtOne_of_isFormalImage_unit
    {S : (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing}
    {f : List (G.variables ι).Point → StateRing}
    {φ : List (G.variables ι).Point → LaurentSeries ℂ}
    (hS : ∀ a, S (orderPart (unitFunctional (G.variables ι)) a) = if a = 0 then f else 0)
    (h : IsFormalImage S (unitFunctional (G.variables ι)) φ) : IsValueAtOne f φ := fun l e => by
  have hval : ∀ p : ℤ × ℕ, (PowerSeries.coeff p.2
      (S (orderPart (unitFunctional (G.variables ι)) p.1) l)).coeff e =
      if p.1 = 0 then (PowerSeries.coeff p.2 (f l)).coeff e else 0 := fun p => by
    rw [hS]
    split_ifs <;> simp
  have hfin : {K : ℕ | (PowerSeries.coeff K (f l)).coeff e ≠ 0}.Finite :=
    ((h l e).1.image Prod.snd).subset fun K hK => ⟨(0, K), by
      simp only [Set.mem_ofPred_eq, hval]
      exact hK, rfl⟩
  refine ⟨hfin, ?_⟩
  rw [(h l e).2, finsum_eq_sum_of_support_toFinset_subset _ hfin subset_rfl,
    finsum_eq_finsetSum_of_support_subset (s := hfin.toFinset.image fun K => ((0 : ℤ), K)) _
      fun p hp => ?_, Finset.sum_image fun K _ K' _ hK => (Prod.ext_iff.1 hK).2]
  · exact Finset.sum_congr rfl fun K _ => by rw [hval, if_pos rfl]
  · simp only [Function.mem_support, hval] at hp
    obtain ⟨hp0, hne⟩ := ite_ne_right_iff.1 hp
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨p.2, hfin.mem_toFinset.2 hne, Prod.ext hp0.symm rfl⟩)

variable {oN : Manifold.Orientation (𝓡 n) P.N}
  {T : ℕ → (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing}
  {Z : (List (G.variables ι).Point → PowerSeries (Polynomial (LaurentPolynomial ℂ))) →ₗ[
    PowerSeries (Polynomial (LaurentPolynomial ℂ))]
    (List (G.variables ι).Point → PowerSeries (Polynomial (LaurentPolynomial ℂ)))}
  (hmem : ∀ F ∈ timeFunctionals ι G, Z F ∈ timeFunctionals ι G)
  (hT : ∀ i, IsVertexRaising 0 (T i))
  (hval : ∀ (l : List (G.variables ι).Point) (j : ℕ), ∃ B : ℕ,
    (∀ i, B ≤ i → ∀ f, IsSymmetricFunctional f → PowerSeries.coeff j (T i f l) = 0) ∧
      ∀ (r : ℕ) (f : List (G.variables ι).Point → StateRing), IsSymmetricFunctional f →
        PowerSeries.coeff j (timeValue Z (r : LaurentPolynomial ℂ) f l) =
          ∑ i ∈ Finset.range B, (r : LaurentPolynomial ℂ) ^ i * PowerSeries.coeff j (T i f l))
  (hZ : ∀ F l, PowerSeries.constantCoeff (Z F l) = 0)
  {L : ℕ → OperatorCoefficients n P.N ι} (hL : IsPolynomialGenerator G.aPart L)
  {z : ℕ → LaurentSeries ℂ}
  (himage : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg,
    IsFormalImage (T i) F (functionalOfValues (seriesOperator oN (L i) F) + z i • F))

include hval hZ in
/-- The operators have no term without vertices. -/
theorem coeff_zero_apply_eq_zero {f : List (G.variables ι).Point → StateRing}
    (hf : IsSymmetricFunctional f) (i : ℕ) (l : List (G.variables ι).Point) :
    PowerSeries.coeff 0 (T i f l) = 0 := by
  obtain ⟨B, hB, hev⟩ := hval l 0
  by_cases hi : B ≤ i
  · exact hB i hi f hf
  have h0 : ∑ k ∈ Finset.range B, Polynomial.monomial k (PowerSeries.coeff 0 (T k f l)) = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun r : ℕ => (r : LaurentPolynomial ℂ)) natCast_laurentPolynomial_injective
      fun r => ?_)
    have h : PowerSeries.coeff 0 (timeValue Z (r : LaurentPolynomial ℂ) f l) = 0 := by
      show PowerSeries.coeff 0 (evalTime (r : LaurentPolynomial ℂ) (Z (constTime ∘ f) l)) = 0
      rw [coeff_evalTime, PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ, Polynomial.eval_zero]
    rw [hev r f hf] at h
    show (∑ k ∈ Finset.range B, Polynomial.monomial k (PowerSeries.coeff 0 (T k f l))).eval _ =
      (0 : Polynomial (LaurentPolynomial ℂ)).eval _
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum, ← h]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.eval_monomial, mul_comm]
  have h := congrArg (fun p : Polynomial (LaurentPolynomial ℂ) => p.coeff i) h0
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, not_le.1 hi] using h

include hT hval hZ hL himage in
/-- **The constant series have positive order**, and late ones high order. -/
theorem coeff_constantSeries_eq_zero :
    (∀ i b, 2 * b < 1 → (z i).coeff b = 0) ∧
      ∀ d : ℕ, ∃ m, ∀ i ≥ m, ∀ b : ℤ, 2 * b < 1 + d → (z i).coeff b = 0 := by
  have hkeep : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg,
      functionalOfValues (seriesOperator oN (L i) F) ∈
        boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg := fun i F hF =>
    mem_of_isFormalImage_add_smul (hT i) hF (himage i F hF)
  have hτ := isOrderFamily_seriesOperator (oN := oN) hL hkeep
  have hmem₁ := unitFunctional_mem (ι := ι) G
  have hord : HasOrderAtLeast listWeight 0 (unitFunctional (G.variables ι)) := fun l e he => by
    by_cases hl : l = []
    · subst hl
      simp only [listWeight, List.map_nil, List.sum_nil] at he
      rw [unitFunctional, if_pos rfl, HahnSeries.coeff_one, if_neg (by omega)]
    · rw [unitFunctional, if_neg hl, HahnSeries.coeff_zero]
  have hz : ∀ i b, (z i).coeff b =
      (∑ᶠ p : ℤ × ℕ, (PowerSeries.coeff p.2
        (T i (orderPart (unitFunctional (G.variables ι)) p.1) [])).coeff b) -
      (functionalOfValues (seriesOperator oN (L i) (unitFunctional (G.variables ι))) []).coeff b :=
    fun i b => by
    rw [← (himage i _ hmem₁ [] b).2]
    simp [unitFunctional]
  -- a contribution raises the order with the vertices
  have hT₀ : ∀ i (p : ℤ × ℕ) (b : ℤ), (PowerSeries.coeff p.2
      (T i (orderPart (unitFunctional (G.variables ι)) p.1) [])).coeff b ≠ 0 →
      1 ≤ p.2 ∧ (p.2 : ℤ) ≤ 2 * b := fun i p b hne => by
    have h := (hT i).raise _ hmem₁ 0 hord p.1 p.2 [] b hne
    simp only [listWeight, List.map_nil, List.sum_nil] at h
    refine ⟨Nat.one_le_iff_ne_zero.2 fun h0 => hne ?_, by omega⟩
    rw [h0, coeff_zero_apply_eq_zero hval hZ
      (isSymmetricFunctional_orderPart hmem₁.1.1 hmem₁.2 p.1)]
    rfl
  refine ⟨fun i b hb => ?_, fun d => ?_⟩
  · rw [hz, finsum_eq_zero_of_forall_eq_zero fun p => ?_,
      hτ.shift i _ hmem₁ 0 hord [] b (by simpa [listWeight] using hb), sub_zero]
    by_contra hne
    have := hT₀ i p b hne
    omega
  · choose B hB hev using fun j => hval [] j
    obtain ⟨m, hm⟩ := hτ.eventually d
    refine ⟨max m ((Finset.range (d + 1)).sup B), fun i hi b hb => ?_⟩
    rw [hz, finsum_eq_zero_of_forall_eq_zero fun p => ?_,
      hm i (le_of_max_le_left hi) _ hmem₁ 0 hord [] b (by simpa [listWeight] using hb), sub_zero]
    by_contra hne
    have h := hT₀ i p b hne
    exact hne (by
      rw [hB p.2 i ((Finset.le_sup (Finset.mem_range.2 (show p.2 < d + 1 by omega))).trans
        (le_of_max_le_right hi)) _ (isSymmetricFunctional_orderPart hmem₁.1.1 hmem₁.2 p.1)]
      rfl)

include hT hL himage in
/-- **The composites act on a series with a weight bound** as the convolutions of the flows. -/
theorem isFormalImage_seriesTerm_constantImage {ψ : List (G.variables ι).Point → StateRing}
    (hψ : IsSymmetricFunctional ψ) {c : ℤ} (hc : HasWeightBound variableWeight c ψ)
    {φ : List (G.variables ι).Point → LaurentSeries ℂ}
    (hφ : φ ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg) (h : IsValueAtOne ψ φ)
    (m : ℕ) :
    IsFormalImage (fun f => seriesTerm T m (constantImage ψ f))
      (unitFunctional (G.variables ι)) (∑ k ∈ Finset.range (m + 1), scalarTerm z k •
        flowTerm (fun i F => functionalOfValues (seriesOperator oN (L i) F)) φ (m - k)) := by
  have hkeep : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg,
      functionalOfValues (seriesOperator oN (L i) F) ∈
        boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg := fun i F hF =>
    mem_of_isFormalImage_add_smul (hT i) hF (himage i F hF)
  have hτ := isOrderFamily_seriesOperator (oN := oN) hL hkeep
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m with
  | 0 =>
    rw [seriesTerm_zero, Finset.sum_range_one, Nat.sub_zero, scalarTerm_zero, flowTerm_zero,
      one_smul]
    exact isFormalImage_constantImage h
  | p + 1 =>
    have hstep : ∀ i ∈ Finset.range (p + 1), IsFormalImage
        (fun f => T i (seriesTerm T (p - i) (constantImage ψ f))) (unitFunctional (G.variables ι))
        (functionalOfValues (seriesOperator oN (L i)
            (∑ k ∈ Finset.range (p - i + 1), scalarTerm z k •
              flowTerm (fun i F => functionalOfValues (seriesOperator oN (L i) F)) φ (p - i - k))) +
          z i • ∑ k ∈ Finset.range (p - i + 1), scalarTerm z k •
            flowTerm (fun i F => functionalOfValues (seriesOperator oN (L i) F)) φ (p - i - k)) :=
      fun i _ => (hT i).isFormalImage_comp
        ((isVertexRaising_seriesTerm hT (p - i)).comp (isVertexRaising_constantImage hψ hc))
        (unitFunctional_mem G) (convolution_mem hτ hφ _) (ih (p - i) (by omega))
        (himage i _ (convolution_mem hτ hφ _))
    have hsum := isFormalImage_operator_sum hstep ((p + 1 : ℕ) : ℝ)⁻¹
    rw [← succ_smul_convolution hτ hφ p] at hsum
    convert hsum using 1
    · funext f
      rw [seriesTerm_succ, Fin.sum_univ_eq_sum_range
        fun i => T i (seriesTerm T (p - i) (constantImage ψ f))]
    · rw [smul_smul, ← map_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Nat.cast_add,
        Nat.cast_one, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero p), map_one, one_smul]

include hmem hT hval hZ hL himage in
/-- **The value at one of the path exponential** of a series with a weight bound: the same bound,
and a constant times the sum of the flow of the simple operators. -/
theorem exists_isValueAtOne_pathExponential :
    ∃ z₀ : LaurentSeries ℂ, (∀ b < 0, z₀.coeff b = 0) ∧ z₀.coeff 0 = 1 ∧
      ((∀ i, z i = 0) → z₀ = 1) ∧
      ∀ {ψ : List (G.variables ι).Point → StateRing}, IsSymmetricFunctional ψ →
        ∀ {c : ℤ}, HasWeightBound variableWeight c ψ →
          HasWeightBound variableWeight c (pathExponential Z ψ) ∧
          ∀ {φ : List (G.variables ι).Point → LaurentSeries ℂ},
            φ ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg → IsValueAtOne ψ φ →
            ∀ {S : List (G.variables ι).Point → LaurentSeries ℂ},
              IsOrderSum (flowTerm (fun i F => functionalOfValues (seriesOperator oN (L i) F)) φ)
                S → IsValueAtOne (pathExponential Z ψ) (z₀ • S) := by
  classical
  obtain ⟨hlow, hev⟩ := coeff_constantSeries_eq_zero hT hval hZ hL himage
  obtain ⟨z₀, hneg, hone, hzero, hz₀⟩ := exists_scalarSum hlow hev
  refine ⟨z₀, hneg, hone, hzero, fun {ψ} hψ {c} hc => ?_⟩
  have hX := fun m => (isVertexRaising_seriesTerm hT m).comp (isVertexRaising_constantImage hψ hc)
  -- the composites keep the bound
  have hunit : ∀ a, constantImage ψ (orderPart (unitFunctional (G.variables ι)) a) =
      if a = 0 then ψ else 0 := fun a => by
    funext l
    simp only [constantImage, orderPart, unitFunctional, if_true, HahnSeries.coeff_one,
      Pi.smul_apply, smul_eq_mul]
    split_ifs with ha
    · subst ha
      simp [constantCoefficient, hbarMonomial]
    · simp [constantCoefficient, hbarMonomial]
  have hbound : ∀ m l (K : ℕ) (e : ℤ),
      (PowerSeries.coeff K (seriesTerm T m ψ l)).coeff e ≠ 0 →
        (K : ℤ) ≤ 2 * e + listWeight l + c := fun m l K e hne => by
    have h := (hX m).raise _ (unitFunctional_mem (ι := ι) G) 0 (fun l e he => ?_) 0 K l e
      (by rw [hunit, if_pos rfl]; exact hne)
    · omega
    · by_cases hl : l = []
      · subst hl
        simp only [listWeight, List.map_nil, List.sum_nil] at he
        rw [unitFunctional, if_pos rfl, HahnSeries.coeff_one, if_neg (by omega)]
      · rw [unitFunctional, if_neg hl, HahnSeries.coeff_zero]
  choose D hD hsum using fun l j => exists_coeff_pathExponential_eq_sum hmem hT hval hZ hψ l j
  refine ⟨fun l K e hne => ?_, fun {φ} hφ h {S} hS l e => ?_⟩
  · rw [hsum l K, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have := hbound m l K e hm
    rw [listWeight_eq_variableWeightSum] at this
    omega
  have hval₁ : ∀ m, IsValueAtOne (seriesTerm T m ψ) (∑ k ∈ Finset.range (m + 1),
      scalarTerm z k •
        flowTerm (fun i F => functionalOfValues (seriesOperator oN (L i) F)) φ (m - k)) := fun m =>
    isValueAtOne_of_isFormalImage_unit (fun a => by
      rw [hunit]
      split_ifs
      · rfl
      · exact funext fun l => PowerSeries.ext fun K => by
          have h0 : IsSymmetricFunctional (0 : List (G.variables ι).Point → StateRing) := by
            simpa using hψ.smul 0
          obtain ⟨q, hq⟩ := (isVertexRaising_seriesTerm hT m).combinations K l
          rw [hq _ h0 K le_rfl]
          simp [listKernelValue])
      (isFormalImage_seriesTerm_constantImage hT hL himage hψ hc hφ h m)
  have hkeep : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg,
      functionalOfValues (seriesOperator oN (L i) F) ∈
        boundedSymmetricFunctionals n P.N ι G.Res G.aPart G.deg := fun i F hF =>
    mem_of_isFormalImage_add_smul (hT i) hF (himage i F hF)
  have hτ := isOrderFamily_seriesOperator (oN := oN) hL hkeep
  obtain ⟨d, hd⟩ := hφ.1.2
  obtain ⟨hfin, heq⟩ := isOrderSum_convolution hlow hev hτ hφ hd hz₀ hS l e
  set J := (2 * e + listWeight l + c).toNat
  set E := (Finset.range (J + 1)).sup (D l)
  have hrow : ∀ K, (PowerSeries.coeff K (pathExponential Z ψ l)).coeff e =
      ∑ m ∈ Finset.range E, (PowerSeries.coeff K (seriesTerm T m ψ l)).coeff e := fun K => by
    rw [hsum l K, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hK : K < J + 1
    · refine Finset.sum_subset (Finset.range_mono (Finset.le_sup (Finset.mem_range.2 hK)))
        fun m _ hm => ?_
      rw [hD l K m (by simpa using hm)]
      rfl
    · have h0 : ∀ m, (PowerSeries.coeff K (seriesTerm T m ψ l)).coeff e = 0 := fun m => by
        by_contra hne
        have := hbound m l K e hne
        omega
      simp [h0]
  have hJ : (Function.support fun K => (PowerSeries.coeff K (pathExponential Z ψ l)).coeff e) ⊆
      ↑(Finset.range (J + 1)) := fun K hK => Finset.mem_coe.2 (Finset.mem_range.2 (by
    by_contra hlt
    refine hK ?_
    show (PowerSeries.coeff K (pathExponential Z ψ l)).coeff e = 0
    rw [hrow]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_contra hne
    have := hbound m l K e hne
    omega))
  have hJm : ∀ m, (Function.support fun K => (PowerSeries.coeff K (seriesTerm T m ψ l)).coeff e) ⊆
      ↑(Finset.range (J + 1)) := fun m K hK => Finset.mem_coe.2 (Finset.mem_range.2 (by
    have := hbound m l K e hK
    omega))
  refine ⟨(Finset.range (J + 1)).finite_toSet.subset hJ, ?_⟩
  rw [finsum_eq_finsetSum_of_support_subset _ hJ, Finset.sum_congr rfl fun K _ => hrow K,
    Finset.sum_comm, heq, finsum_eq_finsetSum_of_support_subset (s := Finset.range E) _ ?_]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [(hval₁ m l e).2, finsum_eq_finsetSum_of_support_subset _ (hJm m)]
  · intro m hm
    refine Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun hle => hm ?_))
    show (((∑ k ∈ Finset.range (m + 1), scalarTerm z k •
      flowTerm (fun i F => functionalOfValues (seriesOperator oN (L i) F)) φ (m - k)) l)).coeff e
        = 0
    rw [(hval₁ m l e).2, finsum_eq_finsetSum_of_support_subset _ (hJm m)]
    refine Finset.sum_eq_zero fun K hK => ?_
    rw [hD l K m ((Finset.le_sup hK).trans hle)]
    rfl

end QuantisationTheory.BVBFV
