/-
The divergence with the self-dual curl between Sobolev spaces of periodic functions.
-/
import Canon.Lemmas.TopologicalTheories.Excision.DivCurlSymbol
import Canon.Lemmas.TopologicalTheories.Excision.DoubledPeriod
import Canon.Lemmas.GaugeAnalysis.ExcisionTwistedDivCurl

/-!
# The operator `divCurl` on Sobolev spaces

The divergence with the self-dual curl maps the periodic quadruples of class `L²₅` onto those of
class `L²₄` up to constants, with the constants as kernel.  On the quadruples that change by a
nontrivial sign character under the periods it is bijective between these classes.

## Main definitions

* `EllipticTorus.IsSobolevLimit`: limits of quadruples that are a Cauchy sequence in `L²_k`.

## Main results

* `EllipticTorus.exists_divCurl_eq_sobolev`, `EllipticTorus.eq_const_of_divCurl_eq_sobolev`: the
  periodic case.
* `EllipticTorus.existsUnique_divCurl_eq_sobolev`: the twisted case.
-/

noncomputable section

namespace EllipticTorus

open scoped ContDiff Topology ENNReal
open Set Filter InstantonWeb MeasureTheory
open FarTopology.Excision (normSq)
open GaugeAnalysis.Excision.TwistedTorus (IsSignCharacter IsTwisted)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The quadruple `F` is the limit at every point of quadruples in `S` that are a Cauchy sequence in
`L²_k` over every compact set. -/
def IsSobolevLimit (k : ℕ) (S : Set (Fin 4 → (Fin 4 → ℝ) → V)) (F : Fin 4 → (Fin 4 → ℝ) → V) :
    Prop :=
  ∃ φ : ℕ → Fin 4 → (Fin 4 → ℝ) → V, (∀ n, φ n ∈ S) ∧
    (∀ μ x, Tendsto (fun n => φ n μ x) atTop (𝓝 (F μ x))) ∧
    ∀ C : Set (Coord 4), IsCompact C → Tendsto (fun n : ℕ × ℕ =>
      normSq 0 k C fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop (𝓝 0)

/-! ### Quadruples with periods two -/

/-- Smooth quadruples with periods two. -/
private def IsDoubled (F : Fin 4 → (Fin 4 → ℝ) → V) : Prop :=
  ∀ k, IsPeriodic (fun y => F k ((2 : ℝ) • y)) ∧ ContDiff ℝ ∞ (F k)

private theorem IsDoubled.sub {F G : Fin 4 → (Fin 4 → ℝ) → V} (hF : IsDoubled F)
    (hG : IsDoubled G) : IsDoubled fun k x => F k x - G k x := fun k =>
  ⟨(hF k).1.comp₂ (hG k).1 fun a b => a - b, (hF k).2.sub (hG k).2⟩

variable [FiniteDimensional ℝ V]

variable (V) in
/-- A real space embeds in a complex one. -/
private theorem exists_leftInverse : ∃ (d : ℕ) (T : V →L[ℝ] EuclideanSpace ℂ (Fin d))
    (R : EuclideanSpace ℂ (Fin d) →L[ℝ] V), ∀ v, R (T v) = v := by
  let b := Module.finBasis ℝ V
  let T (i : Fin (Module.finrank ℝ V)) : V →L[ℝ] EuclideanSpace ℂ (Fin (Module.finrank ℝ V)) :=
    (b.coord i).toContinuousLinearMap.smulRight (EuclideanSpace.single i 1)
  let R (i : Fin (Module.finrank ℝ V)) : EuclideanSpace ℂ (Fin (Module.finrank ℝ V)) →L[ℝ] V :=
    (Complex.reCLM ∘L (EuclideanSpace.proj i).restrictScalars ℝ).smulRight (b i)
  have hT (v : V) (i : Fin (Module.finrank ℝ V)) : ((∑ j, T j) v).ofLp i = (b.repr v i : ℂ) := by
    simp [T, Pi.single_apply]
  have hR (w : EuclideanSpace ℂ (Fin (Module.finrank ℝ V))) :
      (∑ i, R i) w = ∑ i, (w.ofLp i).re • b i := by simp [R]
  refine ⟨_, ∑ i, T i, ∑ i, R i, fun v => ?_⟩
  simp only [hR, hT, Complex.ofReal_re, b.sum_repr]

omit [FiniteDimensional ℝ V] in
/-- The operator commutes with differences. -/
theorem divCurl_sub_of_differentiable {F G : Fin 4 → (Fin 4 → ℝ) → V}
    (hF : ∀ k, Differentiable ℝ (F k)) (hG : ∀ k, Differentiable ℝ (G k)) (k : Fin 4)
    (x : Fin 4 → ℝ) : divCurl (fun k x => F k x - G k x) k x = divCurl F k x - divCurl G k x := by
  have hp (i k : Fin 4) : partialAlong i (fun x => F k x - G k x) x =
      partialAlong i (F k) x - partialAlong i (G k) x := by
    simp [partialAlong, fderiv_fun_sub (hF k x) (hG k x)]
  fin_cases k <;> simp [divCurl, hp] <;> abel

omit [FiniteDimensional ℝ V] in
/-- The operator after halving the coordinates and mapping the values. -/
private theorem divCurl_comp_double {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : V →L[ℝ] E) {F : Fin 4 → (Fin 4 → ℝ) → V} (hF : ∀ k, Differentiable ℝ (F k)) (k : Fin 4)
    (y : Fin 4 → ℝ) : divCurl (fun k y => T (F k ((2 : ℝ) • y))) k y =
      ((2 : ℝ) • T) (divCurl F k ((2 : ℝ) • y)) := by
  have hp (i k : Fin 4) : partialAlong i (fun y => T (F k ((2 : ℝ) • y))) y =
      ((2 : ℝ) • T) (partialAlong i (F k) ((2 : ℝ) • y)) := by
    have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => (2 : ℝ) • y)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) y :=
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).hasFDerivAt
    have h2 := T.hasFDerivAt.comp y ((hF k _).hasFDerivAt.comp y h1)
    rw [partialAlong, show (fun y => T (F k ((2 : ℝ) • y))) = T ∘ F k ∘ fun y => (2 : ℝ) • y from
      rfl, h2.fderiv]
    simp [partialAlong]
  fin_cases k <;> simp [divCurl, hp, smul_add, smul_sub]

/-- The gain of one derivative over compact sets. -/
private theorem exists_normSq_le_divCurl {C : Set (Coord 4)} (hC : IsCompact C) :
    ∃ C' : Set (Coord 4), IsCompact C' ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ F g : Fin 4 → (Fin 4 → ℝ) → V, IsDoubled F → IsDoubled g →
        (∀ k, ∫ y in unitCube (Fin 4), F k ((2 : ℝ) • y) = 0) → ∀ m : Fin 4 → V,
          (∀ k x, divCurl F k x = g k x - m k) →
            normSq 0 5 C (fun z μ => F μ z.ofLp) ≤ K * normSq 0 4 C' fun z μ => g μ z.ofLp := by
  obtain ⟨d, T, R, hR⟩ := exists_leftInverse V
  obtain ⟨K, hK, h1⟩ := exists_normSq_le 5 hC T R hR
  obtain ⟨C', hC', K', hK', h2⟩ := exists_le_normSq 4 ((2 : ℝ) • T)
  refine ⟨C', hC', 4 * (4 * (K * (2 ^ 2 * (4 * (4 * K'))))), by finiteness,
    fun F g hF hg h0 m he => ?_⟩
  have hofLp (f : (Fin 4 → ℝ) → V) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun z : Coord 4 => f z.ofLp :=
    hf.comp (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).contDiff
  have hsum (f : Fin 4 → ℝ≥0∞) (B : ℝ≥0∞) (h : ∀ j, f j ≤ B) : ∑ j, f j ≤ 4 * B :=
    (Finset.sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp)
  set X := normSq 0 4 C' fun z μ => g μ z.ofLp
  have h3 (j : Fin 4) :
      sobNorm 4 (coeff fun y => ((2 : ℝ) • T) (g j ((2 : ℝ) • y))) ^ 2 ≤ K' * X := by
    refine (h2 _ (hg j).1 (hg j).2).trans ?_
    gcongr
    exact normSq_apply_le 4 C' (u := fun z μ => g μ z.ofLp)
      (contDiff_pi.2 fun μ => hofLp _ (hg μ).2) j
  have h4 (k : Fin 4) : sobNorm 5 (coeff fun y => T (F k ((2 : ℝ) • y))) ≤
      2 * ∑ j, sobNorm 4 (coeff fun y => ((2 : ℝ) • T) (g j ((2 : ℝ) • y))) := by
    refine sobNorm_coeff_le_divCurl (F := fun k y => T (F k ((2 : ℝ) • y)))
      (m := fun k => ((2 : ℝ) • T) (m k)) (fun k => (hF k).1.comp T) (fun k => ?_) (fun k => ?_)
      (fun k => ?_) (fun k x => ?_) 4 k
    · exact T.contDiff.comp (((hF k).2.of_le (by exact_mod_cast le_top)).comp
        (contDiff_id.const_smul _))
    · have := T.integral_comp_comm (integrableOn_unitCube ((hF k).2.continuous.comp
        (continuous_const_smul (2 : ℝ))))
      simpa [coeff, character_zero, h0] using this
    · exact ((2 : ℝ) • T).continuous.comp ((hg k).2.continuous.comp (continuous_const_smul (2 : ℝ)))
    · rw [divCurl_comp_double T fun k => (hF k).2.differentiable (by simp), he, map_sub]
  have h5 (k : Fin 4) : normSq 0 5 C (fun z => F k z.ofLp) ≤
      K * (2 ^ 2 * (4 * (4 * (K' * X)))) := by
    refine (h1 _ (hF k).1 (hF k).2).trans ?_
    gcongr
    refine (pow_le_pow_left' (h4 k) 2).trans ?_
    rw [mul_pow]
    gcongr
    refine (sq_sum_le_card_mul _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    gcongr
    exact hsum _ _ h3
  refine (normSq_le_sum 5 C (u := fun z μ => F μ z.ofLp)
    (contDiff_pi.2 fun μ => hofLp _ (hF μ).2)).trans ?_
  refine (mul_le_mul' le_rfl (hsum _ _ h5)).trans_eq ?_
  ring

/-- A bound of the differences that tends to zero makes a sequence uniformly Cauchy. -/
private theorem uniformCauchySeqOn_of_enorm_le {α G : Type*} [SeminormedAddCommGroup G]
    {u : ℕ → α → G} {b : ℕ × ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n x, ‖u n.1 x - u n.2 x‖ₑ ≤ b n) : UniformCauchySeqOn u atTop univ := by
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := mem_uniformity_edist.1 hU
  rw [prod_atTop_atTop_eq]
  filter_upwards [(tendsto_order.1 hb).2 ε hε] with n hn x _
  exact hεU ((edist_eq_enorm_sub _ _).trans_lt ((h n x).trans_lt hn))

/-- A Cauchy sequence in `L²₅` over the compact sets converges with the first derivatives. -/
private theorem exists_tendsto_fderiv {φ : ℕ → Fin 4 → (Fin 4 → ℝ) → V}
    (hφ : ∀ n, IsDoubled (φ n)) (hc : ∀ C : Set (Coord 4), IsCompact C → Tendsto
      (fun n : ℕ × ℕ => normSq 0 5 C fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop (𝓝 0)) :
    ∃ F : Fin 4 → (Fin 4 → ℝ) → V, ∀ k, ContDiff ℝ 1 (F k) ∧ ∀ x,
      Tendsto (fun n => φ n k x) atTop (𝓝 (F k x)) ∧
        Tendsto (fun n => fderiv ℝ (φ n k) x) atTop (𝓝 (fderiv ℝ (F k) x)) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨d, T, R, hR⟩ := exists_leftInverse V
  obtain ⟨C, hC, K, hK, h1⟩ := exists_le_normSq 5 T
  obtain ⟨K₀, hK₀, h2⟩ := exists_enorm_iteratedFDeriv_le_sobNorm 0 T R hR
  obtain ⟨K₁, hK₁, h3⟩ := exists_enorm_iteratedFDeriv_le_sobNorm 1 T R hR
  -- the differences are small everywhere, with the first derivatives
  let b (k : Fin 4) (n : ℕ × ℕ) : ℝ≥0∞ :=
    sobNorm 5 (coeff fun y => T (φ n.1 k ((2 : ℝ) • y) - φ n.2 k ((2 : ℝ) • y)))
  have hs (k : Fin 4) : Tendsto (b k) atTop (𝓝 0) := by
    have hd (n : ℕ × ℕ) := (hφ n.1).sub (hφ n.2)
    have h4 : Tendsto (fun n : ℕ × ℕ => K *
        normSq 0 5 C fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hc C hC) (.inr hK)
    have h5 := (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun n => (h1 _ (hd n k).1 (hd n k).2).trans (mul_le_mul' le_rfl (normSq_apply_le 5 C
        (u := fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) (contDiff_pi.2 fun μ => (hd n μ).2.comp
          (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).contDiff) k))).ennrpow_const (1 / 2)
    have e (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simpa only [e, ENNReal.zero_rpow_of_pos one_half_pos, Nat.cast_ofNat] using h5
  have hm (k : Fin 4) {K : ℝ≥0∞} (hK : K ≠ ⊤) : Tendsto (fun n => K * b k n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hs k) (.inr hK)
  have hu (k : Fin 4) : UniformCauchySeqOn (fun n => φ n k) atTop univ := by
    refine uniformCauchySeqOn_of_enorm_le (hm k hK₀) fun n x => ?_
    have h4 := h2 _ ((hφ n.1).sub (hφ n.2) k).1 ((hφ n.1).sub (hφ n.2) k).2 x
    rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm] at h4
    exact h4.trans (mul_le_mul' le_rfl (sobNorm_mono (by norm_num) _))
  have hu' (k : Fin 4) : UniformCauchySeqOn (fun n => fderiv ℝ (φ n k)) atTop univ := by
    refine uniformCauchySeqOn_of_enorm_le (hm k hK₁) fun n x => ?_
    have h4 := h3 _ ((hφ n.1).sub (hφ n.2) k).1 ((hφ n.1).sub (hφ n.2) k).2 x
    rw [← ofReal_norm, norm_iteratedFDeriv_one, ofReal_norm,
      fderiv_fun_sub ((hφ n.1 k).2.differentiable (by simp) x)
        ((hφ n.2 k).2.differentiable (by simp) x)] at h4
    exact h4
  have hlim (k : Fin 4) (x : Fin 4 → ℝ) : ∃ v, Tendsto (fun n => φ n k x) atTop (𝓝 v) :=
    cauchySeq_tendsto_of_complete ((hu k).cauchySeq (mem_univ x))
  have hlim' (k : Fin 4) (x : Fin 4 → ℝ) : ∃ v, Tendsto (fun n => fderiv ℝ (φ n k) x) atTop (𝓝 v) :=
    cauchySeq_tendsto_of_complete ((hu' k).cauchySeq (mem_univ x))
  choose F hF using hlim
  choose F' hF' using hlim'
  have hun (k : Fin 4) : TendstoUniformly (fun n => fderiv ℝ (φ n k)) (F' k) atTop :=
    tendstoUniformlyOn_univ.1 ((hu' k).tendstoUniformlyOn_of_tendsto fun x _ => hF' k x)
  have hd (k : Fin 4) (x : Fin 4 → ℝ) : HasFDerivAt (F k) (F' k x) x :=
    hasFDerivAt_of_tendstoUniformly (hun k) (fun n x =>
      ((hφ n k).2.differentiable (by simp) x).hasFDerivAt) (hF k) x
  have he (k : Fin 4) : fderiv ℝ (F k) = F' k := funext fun x => (hd k x).fderiv
  refine ⟨F, fun k => ⟨contDiff_one_iff_fderiv.2 ⟨fun x => (hd k x).differentiableAt, ?_⟩,
    fun x => ⟨hF k x, he k ▸ hF' k x⟩⟩⟩
  rw [he]
  exact (hun k).continuous (.of_forall fun n => (hφ n k).2.continuous_fderiv (by simp))

/-- Solutions of mean zero converge with the right-hand sides. -/
private theorem exists_tendsto_divCurl {φ a : ℕ → Fin 4 → (Fin 4 → ℝ) → V}
    (hφ : ∀ n, IsDoubled (φ n)) (ha : ∀ n, IsDoubled (a n))
    (h0 : ∀ n k, ∫ y in unitCube (Fin 4), a n k ((2 : ℝ) • y) = 0) {m : ℕ → Fin 4 → V}
    (he : ∀ n k x, divCurl (a n) k x = φ n k x - m n k) (hc : ∀ C : Set (Coord 4), IsCompact C →
      Tendsto (fun n : ℕ × ℕ => normSq 0 4 C fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop
        (𝓝 0)) {g : Fin 4 → (Fin 4 → ℝ) → V}
    (hg : ∀ μ x, Tendsto (fun n => φ n μ x) atTop (𝓝 (g μ x))) :
    ∃ (F : Fin 4 → (Fin 4 → ℝ) → V) (m' : Fin 4 → V),
      (∀ μ x, Tendsto (fun n => a n μ x) atTop (𝓝 (F μ x))) ∧
      (∀ C : Set (Coord 4), IsCompact C → Tendsto
        (fun n : ℕ × ℕ => normSq 0 5 C fun z μ => a n.1 μ z.ofLp - a n.2 μ z.ofLp) atTop (𝓝 0)) ∧
      (∀ k, Tendsto (fun n => m n k) atTop (𝓝 (m' k))) ∧ ∀ k x, divCurl F k x = g k x - m' k := by
  have h5 (C : Set (Coord 4)) (hC : IsCompact C) : Tendsto
      (fun n : ℕ × ℕ => normSq 0 5 C fun z μ => a n.1 μ z.ofLp - a n.2 μ z.ofLp) atTop (𝓝 0) := by
    obtain ⟨C', hC', K, hK, h⟩ := exists_normSq_le_divCurl (V := V) hC
    have hl : Tendsto (fun n : ℕ × ℕ => K *
        normSq 0 4 C' fun z μ => φ n.1 μ z.ofLp - φ n.2 μ z.ofLp) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hc C' hC') (.inr hK)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
      fun n => h (fun k x => a n.1 k x - a n.2 k x) (fun k x => φ n.1 k x - φ n.2 k x)
        ((ha n.1).sub (ha n.2)) ((hφ n.1).sub (hφ n.2)) (fun k => ?_) (fun k => m n.1 k - m n.2 k)
          fun k x => ?_
    · have hi (n : ℕ) : IntegrableOn (fun y => a n k ((2 : ℝ) • y)) (unitCube (Fin 4)) :=
        integrableOn_unitCube ((ha n k).2.continuous.comp (continuous_const_smul (2 : ℝ)))
      rw [integral_sub (hi n.1) (hi n.2), h0, h0, sub_zero]
    · rw [divCurl_sub_of_differentiable (fun k => (ha n.1 k).2.differentiable (by simp))
        (fun k => (ha n.2 k).2.differentiable (by simp)), he, he]
      abel
  obtain ⟨F, hF⟩ := exists_tendsto_fderiv ha h5
  have hd (k : Fin 4) (x : Fin 4 → ℝ) :
      Tendsto (fun n => divCurl (a n) k x) atTop (𝓝 (divCurl F k x)) := by
    have hp (i k : Fin 4) : Tendsto (fun n => partialAlong i (a n k) x) atTop
        (𝓝 (partialAlong i (F k) x)) :=
      ((ContinuousLinearMap.apply ℝ V (Pi.single i 1)).continuous.tendsto _).comp ((hF k).2 x).2
    have hs (i j i' j' p q p' q' : Fin 4) := (((hp i j).sub (hp i' j')).add (hp p q)).sub (hp p' q')
    fin_cases k
    · exact (((hp 0 0).add (hp 1 1)).add (hp 2 2)).add (hp 3 3)
    · exact hs 0 1 1 0 2 3 3 2
    · exact hs 0 2 2 0 3 1 1 3
    · exact hs 0 3 3 0 1 2 2 1
  have hm (k : Fin 4) (x : Fin 4 → ℝ) :
      Tendsto (fun n => m n k) atTop (𝓝 (g k x - divCurl F k x)) := by
    simpa [he] using (hg k x).sub (hd k x)
  refine ⟨F, fun k => g k 0 - divCurl F k 0, fun μ x => ((hF μ).2 x).1, h5, fun k => hm k 0,
    fun k x => ?_⟩
  show divCurl F k x = g k x - (g k 0 - divCurl F k 0)
  rw [tendsto_nhds_unique (hm k 0) (hm k x), sub_sub_cancel]

/-- A quadruple of class `C¹` with periods two and constant image is constant. -/
private theorem eq_const_of_divCurl_eq_const {F : Fin 4 → (Fin 4 → ℝ) → V}
    (hF : ∀ k, IsPeriodic fun y => F k ((2 : ℝ) • y)) (hd : ∀ k, ContDiff ℝ 1 (F k)) {m : Fin 4 → V}
    (h : ∀ k x, divCurl F k x = m k) (k : Fin 4) (x : Fin 4 → ℝ) : F k x = F k 0 := by
  obtain ⟨d, T, R, hR⟩ := exists_leftInverse V
  have hd' (k : Fin 4) : ContDiff ℝ 1 fun y => T (F k ((2 : ℝ) • y)) :=
    T.contDiff.comp ((hd k).comp (contDiff_id.const_smul _))
  have h1 (n : Fin 4 → ℤ) (hn : n ≠ 0) : coeff (fun y => T (F k ((2 : ℝ) • y))) n = 0 := by
    have h2 := weight_mul_norm_coeff_le (F := fun k y => T (F k ((2 : ℝ) • y)))
      (fun k => (hF k).comp T) hd' hn k
    have h3 (j : Fin 4) : coeff (divCurl (fun k y => T (F k ((2 : ℝ) • y))) j) n = 0 := by
      rw [show divCurl (fun k y => T (F k ((2 : ℝ) • y))) j = fun _ => ((2 : ℝ) • T) (m j) from
        funext fun y => by
          rw [divCurl_comp_double T fun k => (hd k).differentiable one_ne_zero, h], coeff_const,
        if_neg hn]
    simp only [h3, norm_zero, Finset.sum_const_zero, mul_zero] at h2
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h2 (weight_pos n))
  set c := coeff fun y => T (F k ((2 : ℝ) • y))
  have h4 : kerNorm 0 c ≠ ⊤ := by
    rw [kerNorm, tsum_eq_single 0 fun n hn => by simp [h1 n hn]]
    finiteness
  have h5 (y : Fin 4 → ℝ) : T (F k ((2 : ℝ) • y)) = c 0 := by
    rw [congrFun (eq_fourierSeries ((hF k).comp T) (hd' k).continuous h4) y, fourierSeries,
      tsum_eq_single 0 fun n hn => by
        rw [show coeff (fun y => T (F k ((2 : ℝ) • y))) n = 0 from h1 n hn, smul_zero],
      character_zero, one_smul]
  have h6 := (h5 ((2 : ℝ)⁻¹ • x)).trans (h5 0).symm
  rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, smul_zero] at h6
  rw [← hR (F k x), h6, hR]

/-! ### The three statements -/

omit [FiniteDimensional ℝ V] in
private theorem IsSmoothPeriodic.isDoubled {F : Fin 4 → (Fin 4 → ℝ) → V}
    (hF : IsSmoothPeriodic F) : IsDoubled F := fun k => ⟨fun x n => by
  refine Eq.trans (congrArg (F k) (funext fun i => ?_)) ((hF k).1 ((2 : ℝ) • x) (n + n))
  simp [mul_add, two_mul], (hF k).2⟩

/-- Up to constants every periodic quadruple of class `L²₄` is the image of one of class `L²₅`. -/
theorem exists_divCurl_eq_sobolev {g : Fin 4 → (Fin 4 → ℝ) → V}
    (hg : IsSobolevLimit 4 {F | IsSmoothPeriodic F} g) :
    ∃ (m : Fin 4 → V) (F : Fin 4 → (Fin 4 → ℝ) → V),
      IsSobolevLimit 5 {F | IsSmoothPeriodic F} F ∧ ∀ k x, divCurl F k x = g k x - m k := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨φ, hφ, hlim, hc⟩ := hg
  choose m a ha he using fun n => exists_divCurl_eq (hφ n)
  -- subtract the means
  let c (n : ℕ) (k : Fin 4) : V := ∫ y in unitCube (Fin 4), a n k ((2 : ℝ) • y)
  let A (n : ℕ) (k : Fin 4) (x : Fin 4 → ℝ) : V := a n k x - c n k
  have hA (n : ℕ) : IsSmoothPeriodic (A n) := fun k =>
    ⟨(ha n k).1.comp fun v => v - c n k, (ha n k).2.sub contDiff_const⟩
  have h0 (n : ℕ) (k : Fin 4) : ∫ y in unitCube (Fin 4), A n k ((2 : ℝ) • y) = 0 := by
    have hi : IntegrableOn (fun y => a n k ((2 : ℝ) • y)) (unitCube (Fin 4)) :=
      integrableOn_unitCube ((ha n k).2.continuous.comp (continuous_const_smul (2 : ℝ)))
    rw [integral_sub hi (integrableOn_unitCube continuous_const)]
    simp [c, Measure.real, volume_unitCube]
  have hA' (n : ℕ) (k : Fin 4) (x : Fin 4 → ℝ) : divCurl (A n) k x = φ n k x - m n k := by
    rw [divCurl_sub_of_differentiable (fun k => (ha n k).2.differentiable (by simp))
      (fun k => differentiable_const (c n k)), he]
    fin_cases k <;> simp [divCurl, partialAlong_const]
  obtain ⟨F, m', h1, h2, -, h3⟩ := exists_tendsto_divCurl (fun n => (hφ n).isDoubled)
    (fun n => (hA n).isDoubled) h0 hA' hc hlim
  exact ⟨m', F, ⟨A, hA, h1, h2⟩, h3⟩

/-- A periodic quadruple of class `L²₅` with constant image is constant, and its image is zero. -/
theorem eq_const_of_divCurl_eq_sobolev {F : Fin 4 → (Fin 4 → ℝ) → V}
    (hF : IsSobolevLimit 5 {F | IsSmoothPeriodic F} F) {m : Fin 4 → V}
    (h : ∀ k x, divCurl F k x = m k) : (∀ k x, F k x = F k 0) ∧ m = 0 := by
  obtain ⟨φ, hφ, hlim, hc⟩ := hF
  obtain ⟨F', hF'⟩ := exists_tendsto_fderiv (fun n => (hφ n).isDoubled) hc
  obtain rfl : F = F' := funext fun k => funext fun x =>
    tendsto_nhds_unique (hlim k x) ((hF' k).2 x).1
  have hp (k : Fin 4) : IsPeriodic fun y => F k ((2 : ℝ) • y) := fun x n =>
    tendsto_nhds_unique (hlim k _) ((hlim k _).congr fun l =>
      ((hφ l).isDoubled k).1 x n |>.symm)
  have h1 := eq_const_of_divCurl_eq_const hp (fun k => (hF' k).1) h
  refine ⟨h1, funext fun k => ?_⟩
  rw [← h k 0, show F = fun k _ => F k 0 from funext fun k => funext (h1 k)]
  fin_cases k <;> simp [divCurl, partialAlong_const]

/-- Every twisted quadruple of class `L²₄` is the image of exactly one of class `L²₅`. -/
theorem existsUnique_divCurl_eq_sobolev {χ : (Fin 4 → ℤ) → ℝ} (hχ : IsSignCharacter χ)
    {g : Fin 4 → (Fin 4 → ℝ) → ℝ} (hg : IsSobolevLimit 4 {F | IsTwisted χ F} g) :
    ∃! F, IsSobolevLimit 5 {F | IsTwisted χ F} F ∧ divCurl F = g := by
  have sq (n : Fin 4 → ℤ) : χ n * χ n = 1 := by
    rcases hχ.eq_one_or n with h | h <;> rw [h] <;> norm_num
  have hdbl {F : Fin 4 → (Fin 4 → ℝ) → ℝ} (hF : IsTwisted χ F) : IsDoubled F := fun k =>
    ⟨fun x n => by
      refine Eq.trans (congrArg (F k) (funext fun i => ?_)) (((hF k).2 ((2 : ℝ) • x) (n + n)).trans
        (by rw [hχ.map_add, sq, one_mul]))
      simp [mul_add, two_mul], (hF k).1⟩
  obtain ⟨s, hs⟩ := hχ.exists_neg
  refine existsUnique_of_exists_of_unique ?_ fun F F' ⟨hF, eF⟩ ⟨hF', eF'⟩ => ?_
  · obtain ⟨φ, hφ, hlim, hc⟩ := hg
    choose a ha using fun n =>
      (GaugeAnalysis.Excision.TwistedTorus.existsUnique_divCurl_eq hχ (hφ n)).exists
    have h0 (n : ℕ) (k : Fin 4) : ∫ y in unitCube (Fin 4), a n k ((2 : ℝ) • y) = 0 := by
      have h1 := integral_translate (hdbl (ha n).1 k).1 ((2 : ℝ)⁻¹ • fun i => (s i : ℝ))
      have h2 (y : Fin 4 → ℝ) : a n k ((2 : ℝ) • (y + (2 : ℝ)⁻¹ • fun i => (s i : ℝ))) =
          -a n k ((2 : ℝ) • y) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, ((ha n).1 k).2, hs,
          neg_one_mul]
      simp only [h2, integral_neg] at h1
      linarith
    obtain ⟨F, m', h1, h2, h3, h4⟩ := exists_tendsto_divCurl (fun n => hdbl (hφ n))
      (fun n => hdbl (ha n).1) h0 (m := fun _ _ => 0) (fun n k x => by rw [(ha n).2, sub_zero])
        hc hlim
    refine ⟨F, ⟨a, fun n => (ha n).1, h1, h2⟩, funext fun k => funext fun x => ?_⟩
    rw [h4, ← tendsto_nhds_unique tendsto_const_nhds (h3 k), sub_zero]
  · have key {F : Fin 4 → (Fin 4 → ℝ) → ℝ} (hF : IsSobolevLimit 5 {F | IsTwisted χ F} F) :
        (∀ k, ContDiff ℝ 1 (F k)) ∧ ∀ k (x : Fin 4 → ℝ) (n : Fin 4 → ℤ),
          F k (x + fun i => (n i : ℝ)) = χ n * F k x := by
      obtain ⟨φ, hφ, hlim, hc⟩ := hF
      obtain ⟨G, hG⟩ := exists_tendsto_fderiv (fun n => hdbl (hφ n)) hc
      obtain rfl : F = G := funext fun k => funext fun x =>
        tendsto_nhds_unique (hlim k x) ((hG k).2 x).1
      exact ⟨fun k => (hG k).1, fun k x n => tendsto_nhds_unique (hlim k _)
        (((hlim k x).const_mul (χ n)).congr fun l => ((hφ l k).2 x n).symm)⟩
    obtain ⟨hd, ht⟩ := key hF
    obtain ⟨hd', ht'⟩ := key hF'
    have hD (k : Fin 4) (x : Fin 4 → ℝ) (n : Fin 4 → ℤ) :
        F k (x + fun i => (n i : ℝ)) - F' k (x + fun i => (n i : ℝ)) = χ n * (F k x - F' k x) := by
      rw [ht, ht', mul_sub]
    have hc := eq_const_of_divCurl_eq_const (F := fun k x => F k x - F' k x) (m := 0)
      (fun k x n => by
        refine Eq.trans ?_ ((hD k ((2 : ℝ) • x) (n + n)).trans (by rw [hχ.map_add, sq, one_mul]))
        have : (2 : ℝ) • (x + fun i => (n i : ℝ)) = (2 : ℝ) • x + fun i => ((n + n) i : ℝ) :=
          funext fun i => by simp [mul_add, two_mul]
        rw [← this]) (fun k => (hd k).sub (hd' k)) fun k x => by
        rw [divCurl_sub_of_differentiable (fun k => (hd k).differentiable one_ne_zero)
          (fun k => (hd' k).differentiable one_ne_zero), eF, eF', sub_self]
        rfl
    funext k x
    have h1 := hD k x s
    have h2 := hc k (x + fun i => (s i : ℝ))
    have h3 := hc k x
    rw [hs] at h1
    linarith

end EllipticTorus

end
