/-
Two states have a pairing in every polynomial degree.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Kernels
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Signs
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Integrals
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductState

/-!
# Existence of the pairing

The principal kernels of two states on the two orientations are combinations of parts of forms
with logarithmic corners.  For given representations the sum over the form degrees of their
products with the signs of Wick's rule is a multiple of the product of the forms, so it is
integrable, and the pairing exists.

## Main results

* `QuantisationTheory.BVBFV.exists_orderForms`
* `QuantisationTheory.BVBFV.sum_pairingSign_wedgeValue`
* `QuantisationTheory.BVBFV.exists_isDegreePairing`
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- The indicator of the parts is continuous in a product of charts. -/
theorem continuousOn_partsIndicator_chart (hA : IsClopen aPart) (b : Fin k → Bool)
    (e : Fin k → N) :
    ContinuousOn (fun u : Fin k → EuclideanSpace ℝ (Fin n) =>
        partsIndicator aPart b fun v => (extChartAt (𝓡 n) (e v)).symm (u v))
      {u | ∀ v, u v ∈ (extChartAt (𝓡 n) (e v)).target} := by
  refine continuousOn_finsetProd Finset.univ fun a _ => ?_
  refine (ContDiffOn.continuousOn (Union.contDiffOn_indicator_chart
    (⟨bif b a then aPart else aPartᶜ, by cases b a; exacts [hA.compl, hA]⟩ :
      TopologicalSpace.Clopens N) (e a))).comp (continuous_apply a).continuousOn fun u hu => hu a

/-- An integrand times the indicator of the parts is integrable. -/
theorem isConfigurationIntegrable_partsIndicator_mul {oN : Manifold.Orientation (𝓡 n) N}
    (hA : IsClopen aPart) (b : Fin k → Bool)
    {Φ : (Fin 0 → Empty) → (Fin k → N) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ}
    (hΦ : IsConfigurationIntegrable (emptyOrientation n) oN Φ) :
    IsConfigurationIntegrable (emptyOrientation n) oN fun x y w =>
      (partsIndicator aPart b y : ℂ) * Φ x y w := by
  refine ⟨fun x y hx hy hi => ?_, fun c e => ?_⟩
  · obtain ⟨Ω, hΩ⟩ := hΦ.1 x y hx hy hi
    exact ⟨partsIndicator aPart b y • Ω, fun w => by simp [hΩ]⟩
  let g : ConfigurationVector n 0 k → ℂ := fun u =>
    (partsIndicator aPart b fun v => (extChartAt (𝓡 n) (e v)).symm (u.2 v) : ℂ)
  have hg : ContinuousOn g (configurationTarget c e) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_partsIndicator_chart hA b e).comp continuous_snd.continuousOn
        fun u hu => hu.2.1)
  have hb : ∀ u, ‖g u‖ ≤ 1 := fun u => by
    by_cases h : ∀ a, (extChartAt (𝓡 n) (e a)).symm (u.2 a) ∈ bif b a then aPart else aPartᶜ
    · simp only [g]
      rw [Complex.norm_real, partsIndicator_of_mem h, norm_one]
    · simp only [g]
      rw [Complex.norm_real, partsIndicator_of_notMem h, norm_zero]
      exact zero_le_one
  refine ((hΦ.2 c e).bdd_mul (hg.aestronglyMeasurable measurableSet_target)
    (Filter.Eventually.of_forall hb)).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [g, configurationIntegrand]
  ring

/-- **The orders of a state on fields of one letter** with disjoint supports are integrals of the
fields followed by forms with logarithmic corners, none below a common order. -/
theorem exists_orderForms [Finite ι] {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN) (k : ℕ) :
    ∃ m : ℤ, ∀ (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ),
      ∃ (J : ℕ) (D : Fin J → ℕ) (w : Fin J → ℂ)
        (γ : ∀ j, (Fin k → N) → PowerVector n k [⋀^Fin (D j)]→L[ℝ] ℝ),
        (e < m → J = 0) ∧ (∀ j, IsLogForm (γ j)) ∧ ∀ (q : Fin k → Fin (n + 1))
          (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))),
          (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
          (F (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩)).coeff e =
            ∑ j, w j * (((formTerm (γ j)).parameterExponent (letterKind b i)
                fun a => (q a : ℕ)).negOnePow : ℤˣ) *
              configurationIntegral (emptyOrientation n) oN
                (fun _ y (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
                  ((wedgeValue (fieldFactors (fun a => (β a).1) y ++ [⟨D j, γ j y⟩])
                    fun r => (v r).2 : ℝ) : ℂ)) := by
  choose e₀ he₀ using fun bi : (Fin k → Bool) × (Fin k → ι) =>
    (hF.2.2 [] k (letterKind bi.1 bi.2)).1
  obtain ⟨m, hm⟩ := (Set.finite_range e₀).bddBelow
  refine ⟨m, fun b i e => ?_⟩
  by_cases he : e < m
  · refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun _ => rfl, fun j => j.elim0,
      fun q β _ => ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact he₀ (b, i) e (he.trans_le (hm ⟨(b, i), rfl⟩)) (fun a => (q a : ℕ)) β
  obtain ⟨J, D, w, γ, hγ, hval⟩ := exists_logForms_of_isLogSum
    (isLogSum_of_isConfigurationSum ((hF.2.2 [] k (letterKind b i)).2 e))
  exact ⟨J, D, w, γ, fun h => absurd h he, hγ,
    fun q β hβ => hval (fun a => (q a : ℕ)) β hβ⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- **The signed sum over the form degrees of the products of parts** is a multiple of the product
of the forms. -/
theorem sum_pairingSign_wedgeValue {D E : ℕ} (b : Fin k → Bool) (i : Fin k → ι)
    (γ : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (δ : (Fin k → N) → PowerVector n k [⋀^Fin E]→L[ℝ] ℝ) {s : ℂ}
    (hs : ∀ q : Fin k → Fin (n + 1), ∑ a, (q a : ℕ) = E → D + E = k * n →
      pairingSign n b q *
          (((formTerm γ).parameterExponent (letterKind b i) (fun a => (q a : ℕ))).negOnePow :
            ℤˣ) *
        (((formTerm δ).parameterExponent (letterKind (fun a => !b a) i)
          (fun a => ((q a).rev : ℕ))).negOnePow : ℤˣ) = s)
    (y : Fin k → N) (v : Fin (0 * (n + 1) + k * n) → PowerVector n k) :
    ∑ q : Fin k → Fin (n + 1), pairingSign n b q *
          (((formTerm γ).parameterExponent (letterKind b i) (fun a => (q a : ℕ))).negOnePow :
            ℤˣ) *
          (((formTerm δ).parameterExponent (letterKind (fun a => !b a) i)
            (fun a => ((q a).rev : ℕ))).negOnePow : ℤˣ) *
          ((wedgeValue [(⟨D, blockPart (fun r => n - (q r : ℕ)) (γ y)⟩ :
              HomForm (PowerVector n k)), ⟨E, blockPart (fun r => (q r : ℕ)) (δ y)⟩] v : ℝ) : ℂ) =
        s * ((wedgeValue [(⟨D, γ y⟩ : HomForm (PowerVector n k)), ⟨E, δ y⟩] v : ℝ) : ℂ) := by
  by_cases hDE : D + E = k * n
  swap
  · have hdeg : ∀ (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) (a' : PowerVector n k [⋀^Fin E]→L[ℝ] ℝ),
        wedgeValue [(⟨D, a⟩ : HomForm (PowerVector n k)), ⟨E, a'⟩] v = 0 := fun a a' =>
      wedgeValue_of_degreeSum_ne (by simp only [degreeSum]; simpa using hDE) v
    simp [hdeg]
  rw [← wedgeValue_pair_blockPart (γ y) (δ y) v, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : ∑ a, (q a : ℕ) = E
  · rw [hs q hq hDE]
  · rw [blockPart_eq_zero_of_sum_ne (deg := fun r => (q r : ℕ)) (Ne.symm hq),
      wedgeValue_eq_zero_of_mem (q := E) (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))]
    simp

/-- **Two states have a pairing.** -/
theorem exists_isDegreePairing [Fintype ι] (hA : IsClopen aPart)
    {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    {G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart Empty Empty.elim oN)
    (hG : G ∈ stateSpace ι aPartᶜ Empty Empty.elim oN) :
    ∃ z, IsDegreePairing aPart oN F G z := by
  classical
  suffices h : ∀ k : ℕ, ∃ (w : LaurentSeries ℂ) (κ κ' :
      (Fin k → Bool) → (Fin k → ι) → (Fin k → Fin (n + 1)) → ℤ → ComplexKernel n N k),
      (∀ b i q e, IsPrincipalKernel aPart oN F b i q e (κ b i q e) ∧
        IsPrincipalKernel aPartᶜ oN G (fun a => !b a) i (fun a => (q a).rev) e (κ' b i q e)) ∧
      (∀ i e e', IsConfigurationIntegrable (emptyOrientation n) oN fun x y v =>
        ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (n + 1),
          pairingSign n b q * kernelsProduct (κ b i q e) (κ' b i q e') x y v) ∧
      ∀ e : ℤ, w.coeff e = (Complex.I * (-1) ^ (n + 1)) ^ k / (k.factorial : ℂ) *
        ∑ i : Fin k → ι, ∑ᶠ e₁ : ℤ, configurationIntegral (emptyOrientation n) oN fun x y v =>
          ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (n + 1),
            pairingSign n b q * kernelsProduct (κ b i q e₁) (κ' b i q (e - e₁ - k)) x y v by
    choose z hz using h
    exact ⟨z, hz⟩
  intro k
  obtain ⟨mF, hmF⟩ := exists_orderForms hF k
  obtain ⟨mG, hmG⟩ := exists_orderForms hG k
  choose J D w γ hJ hγ hvF using hmF
  choose J' D' w' γ' hJ' hγ' hvG using hmG
  let C : ∀ (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ), (Fin k → Fin (n + 1)) →
      Fin (J b i e) → ℂ := fun b i e q j => w b i e j *
    (((formTerm (γ b i e j)).parameterExponent (letterKind b i)
      fun a => (q a : ℕ)).negOnePow : ℤˣ)
  let C' : ∀ (b : Fin k → Bool) (i : Fin k → ι) (e : ℤ), (Fin k → Fin (n + 1)) →
      Fin (J' b i e) → ℂ := fun b i e q j => w' b i e j *
    (((formTerm (γ' b i e j)).parameterExponent (letterKind b i)
      fun a => (q a : ℕ)).negOnePow : ℤˣ)
  let κ : (Fin k → Bool) → (Fin k → ι) → (Fin k → Fin (n + 1)) → ℤ → ComplexKernel n N k :=
    fun b i q e => combinedKernel (D b i e) (γ b i e) aPart b (fun r => n - (q r : ℕ)) (C b i e q)
  let κ' : (Fin k → Bool) → (Fin k → ι) → (Fin k → Fin (n + 1)) → ℤ → ComplexKernel n N k :=
    fun b i q e => combinedKernel (D' (fun a => !b a) i e) (γ' (fun a => !b a) i e) aPartᶜ
      (fun a => !b a) (fun r => n - ((q r).rev : ℕ))
      (C' (fun a => !b a) i e fun a => (q a).rev)
  have hκ : ∀ b i q e, IsPrincipalKernel aPart oN F b i q e (κ b i q e) := fun b i q e =>
    isPrincipalKernel_combinedKernel hA oN (hγ b i e) (hvF b i e q)
  have hκ' : ∀ b i q e, IsPrincipalKernel aPartᶜ oN G (fun a => !b a) i (fun a => (q a).rev) e
      (κ' b i q e) := fun b i q e =>
    isPrincipalKernel_combinedKernel hA.compl oN (hγ' _ i e) (hvG _ i e fun a => (q a).rev)
  choose s hs using fun b i (e e' : ℤ) (j : Fin (J b i e)) (j' : Fin (J' (fun a => !b a) i e')) =>
    exists_pairingSign_eq b i (γ b i e j) (γ' (fun a => !b a) i e' j')
  have hsum : ∀ (b : Fin k → Bool) (i : Fin k → ι) (e e' : ℤ) (x : Fin 0 → Empty) (y : Fin k → N)
      (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k),
      ∑ q : Fin k → Fin (n + 1),
          pairingSign n b q * kernelsProduct (κ b i q e) (κ' b i q e') x y v =
        (partsIndicator aPart b y : ℂ) * ∑ j, ∑ j',
          w b i e j * w' (fun a => !b a) i e' j' * s b i e e' j j' *
            ((wedgeValue [(⟨D b i e j, γ b i e j y⟩ : HomForm (PowerVector n k)),
              ⟨D' (fun a => !b a) i e' j', γ' (fun a => !b a) i e' j' y⟩]
              fun r => (v r).2 : ℝ) : ℂ) := fun b i e e' x y v => by
    have hdeg : ∀ q : Fin k → Fin (n + 1),
        (fun r => n - ((q r).rev : ℕ)) = fun r => (q r : ℕ) := fun q => funext fun r => by
      have := (q r).isLt
      simp only [Fin.val_rev]
      omega
    simp (disch := (intro r; (try simp only [Fin.val_rev]); omega)) only
      [κ, κ', kernelsProduct_combinedKernel, hdeg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [mul_assoc (w b i e j * w' (fun a => !b a) i e' j'),
      ← sum_pairingSign_wedgeValue b i _ _ (hs b i e e' j j'), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [C, C']
    ring
  have hint : ∀ i e e', IsConfigurationIntegrable (emptyOrientation n) oN fun x y v =>
      ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (n + 1),
        pairingSign n b q * kernelsProduct (κ b i q e) (κ' b i q e') x y v := fun i e e' => by
    simp only [hsum]
    refine (configurationIntegral_finsetSum _ _ fun b _ =>
      isConfigurationIntegrable_partsIndicator_mul hA b ?_).1
    refine (configurationIntegral_finsetSum _ _ fun j _ => ?_).1
    refine (configurationIntegral_finsetSum _ _ fun j' _ => ?_).1
    have hw := isConfigurationIntegrable_wedgeValue oN
      [⟨_, γ b i e j⟩, ⟨_, γ' (fun a => !b a) i e' j'⟩] (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        exacts [hγ b i e j, hγ' _ i e' j'])
    refine ⟨fun x y hx hy hi => ?_, fun c' e'' => ?_⟩
    · obtain ⟨Ω, hΩ⟩ := hw.1 x y hx hy hi
      refine ⟨(w b i e j * w' (fun a => !b a) i e' j' * s b i e e' j j') • Ω, fun v => ?_⟩
      refine Eq.trans (congrArg (fun t : ℂ =>
        w b i e j * w' (fun a => !b a) i e' j' * s b i e e' j j' * t) (hΩ v)) ?_
      simp
    refine IntegrableOn.congr_fun ((hw.2 c' e'').const_mul
      (w b i e j * w' (fun a => !b a) i e' j' * s b i e e' j j')) (fun u _ => ?_)
      measurableSet_target
    simp only [configurationIntegrand, List.map_cons, List.map_nil]
    ring
  let f : ℤ → ℂ := fun e => (Complex.I * (-1) ^ (n + 1)) ^ k / (k.factorial : ℂ) *
    ∑ i : Fin k → ι, ∑ᶠ e₁ : ℤ, configurationIntegral (emptyOrientation n) oN fun x y v =>
      ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (n + 1),
        pairingSign n b q * kernelsProduct (κ b i q e₁) (κ' b i q (e - e₁ - k)) x y v
  have hf : BddBelow (Function.support f) := by
    refine ⟨mF + mG + k, fun e he => le_of_not_gt fun hlt => he ?_⟩
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
      finsum_eq_zero_of_forall_eq_zero fun e₁ => ?_)
    simp only [configurationIntegral]
    rw [if_pos (hint i e₁ (e - e₁ - k))]
    refine finsum_eq_zero_of_forall_eq_zero fun ce =>
      setIntegral_eq_zero_of_forall_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
    simp only [hsum]
    refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ ?_
    by_cases h1 : e₁ < mF
    · have : IsEmpty (Fin (J b i e₁)) := by rw [hJ b i e₁ h1]; infer_instance
      simp
    · have : IsEmpty (Fin (J' (fun a => !b a) i (e - e₁ - k))) := by
        rw [hJ' _ i _ (by omega)]; infer_instance
      simp
  exact ⟨HahnSeries.ofSuppBddBelow f hf, κ, κ', fun b i q e => ⟨hκ b i q e, hκ' b i q e⟩, hint,
    fun e => rfl⟩

end QuantisationTheory.BVBFV

end
