/-
Regular functionals are bounded on multiples of given fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamTestForms
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductState

/-!
# Bounds for regular functionals

The fields of a configuration integral may be multiplied by functions bounded by one: the integral
stays below the integral of the absolute value.  So on all lists of such multiples of the entries
of one list the coefficients of a state are bounded.

## Main definitions

* `StatementNotions.BVBFV.IsFieldMultiple`: a field which is a multiple of another.

## Main results

* `StatementNotions.BVBFV.exists_norm_coeff_le`: **the bound.**

This file contains lemmas and auxiliary definitions only.
-/

open Module Function MeasureTheory
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- A form below an integrable one has an integral below a constant. -/
theorem exists_norm_configurationIntegral_le {n k m : ℕ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
    {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : IsConfigurationIntegrable oM oN F) :
    ∃ C : ℝ, ∀ F', (∀ x y w, ‖F' x y w‖ ≤ ‖F x y w‖) → ‖configurationIntegral oM oN F'‖ ≤ C := by
  obtain ⟨S, hS, -⟩ := exists_finset_partitionWeight n k m M N
  refine ⟨∑ ce ∈ S, ∫ u in configurationTarget ce.1 ce.2,
    ‖configurationIntegrand oM oN F ce.1 ce.2 u‖, fun F' hF' => ?_⟩
  by_cases hi : IsConfigurationIntegrable oM oN F'
  swap
  · rw [configurationIntegral, if_neg hi, norm_zero]
    exact Finset.sum_nonneg fun ce _ => integral_nonneg fun u => norm_nonneg _
  rw [configurationIntegral, if_pos hi, finsum_eq_sum_of_support_subset _ (s := S)]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ce _ => ?_)
    refine norm_integral_le_of_norm_le (hF.2 ce.1 ce.2).norm
      (Filter.Eventually.of_forall fun u => ?_)
    simp only [configurationIntegrand, norm_mul]
    exact mul_le_mul_of_nonneg_left (hF' _ _ _) (norm_nonneg _)
  · intro ce hce
    by_contra h
    refine hce (setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_)
    rw [configurationIntegrand_eq_chartCoefficient]
    simp [chartCoefficient, hS ce h]

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N}

/-- The field `x` is the field `x₀` times a function bounded by one. -/
def IsFieldMultiple (x x₀ : (boundarySpace n N ι aPart).Point) : Prop :=
  ∃ (c : FieldKind ι) (α α₀ : KindForms n N aPart c) (h : N → ℝ),
    x = ⟨Sum.inr c, α⟩ ∧ x₀ = ⟨Sum.inr c, α₀⟩ ∧ ∀ y, |h y| ≤ 1 ∧ α.1 y = h y • α₀.1 y

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- **A regular functional is bounded on multiples of given fields.** -/
theorem exists_norm_configurationSum_le {c : Fin k → WordKind ι} {Φ : FieldFunction n N aPart c}
    (hΦ : IsLogSum oN c Φ) (q : Fin k → ℕ)
    (β₀ : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    ∃ C : ℝ, ∀ β : ∀ a, KindForms n N aPart ((c a).inDegree (q a)),
      (∀ a, ∃ h : N → ℝ, ∀ y, |h y| ≤ 1 ∧ (β a).1 y = h y • (β₀ a).1 y) → ‖Φ q β‖ ≤ C := by
  obtain ⟨ts, hts, hv⟩ := hΦ
  have key : ∀ t ∈ ts, ∃ C : ℝ, ∀ β : ∀ a, KindForms n N aPart ((c a).inDegree (q a)),
      (∀ a, ∃ h : N → ℝ, ∀ y, |h y| ≤ 1 ∧ (β a).1 y = h y • (β₀ a).1 y) →
        ‖t.value oN c q β‖ ≤ C := by
    intro t ht
    obtain ⟨C, hC⟩ := exists_norm_configurationIntegral_le ((hts t ht).2.2 q β₀)
    refine ⟨‖t.weight‖ * C, fun β hβ => ?_⟩
    choose h hh using hβ
    rw [CornerTerm.value, norm_mul, norm_mul]
    have hs : ‖((((t.parameterExponent c q).negOnePow : ℤˣ) : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (t.parameterExponent c q).negOnePow with h | h <;> simp [h]
    rw [hs, mul_one]
    refine mul_le_mul_of_nonneg_left (hC _ fun x y w => ?_) (norm_nonneg _)
    have h1 : wedgeValue ((⟨t.degree, t.kernel y⟩ : HomForm (PowerVector n t.points)) ::
          List.ofFn fun a => ⟨q a, pointForm (t.place a) (β a).1 y⟩) (fun r => (w r).2) =
        ((List.finRange k).map fun a => h a (y (t.place a))).prod *
          wedgeValue ((⟨t.degree, t.kernel y⟩ : HomForm (PowerVector n t.points)) ::
            List.ofFn fun a => ⟨q a, pointForm (t.place a) (β₀ a).1 y⟩) fun r => (w r).2 := by
      simp only [List.ofFn_eq_map]
      refine wedgeValue_cons_congr _ (by simp only [degreeSum_map_mk]) (fun M v => ?_) _
      have h2 := wedgeValue_map_smul (List.finRange k) (fun a => h a (y (t.place a)))
        (fun a => (pointForm (t.place a) (β₀ a).1 y : PowerVector n t.points [⋀^Fin (q a)]→L[ℝ] ℝ))
        [] v
      simp only [List.append_nil] at h2
      refine Eq.trans (congrArg (fun l => wedgeValue l v) (List.map_congr_left fun a _ => ?_)) h2
      refine congrArg (Sigma.mk (q a)) (ContinuousAlternatingMap.ext fun u => ?_)
      exact congrArg (fun b : EuclideanSpace ℝ (Fin n) [⋀^Fin (q a)]→L[ℝ] ℝ =>
        b fun i => u i (t.place a)) (hh a (y (t.place a))).2
    refine (congrArg (fun r : ℝ => ‖(r : ℂ)‖) h1).trans_le ?_
    rw [Complex.ofReal_mul, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, ← List.ofFn_eq_map, List.prod_ofFn, Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun a _ => (hh a _).1
  choose! C hC using key
  refine ⟨(ts.map C).sum, fun β hβ => ?_⟩
  rw [hv]
  refine (norm_multiset_sum_le (↑(ts.map fun t => t.value oN c q β) : Multiset ℂ)).trans ?_
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  exact List.sum_le_sum fun t ht => hC t ht β hβ

/-- **The coefficients of a state are bounded on multiples of the entries of a list.** -/
theorem exists_norm_coeff_le {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : IsRegularOnFields oN F) (e : ℤ) (l₀ : List (boundarySpace n N ι aPart).Point) :
    ∃ C : ℝ, ∀ l, List.Forall₂ IsFieldMultiple l l₀ → ‖(F l).coeff e‖ ≤ C := by
  have hex : ∀ a : Fin l₀.length, ∃ (c : WordKind ι) (q : ℕ)
      (β : KindForms n N aPart (c.inDegree q)), l₀.get a = ⟨Sum.inr (c.inDegree q), β⟩ := by
    intro a
    rcases l₀.get a with ⟨⟨_, _, r⟩ | ⟨inA, I, q⟩, α⟩
    · exact r.elim
    · exact ⟨(inA, I), q, α, rfl⟩
  choose c q β₀ hl₀ using hex
  obtain ⟨e₀, he⟩ := hF _ c
  obtain ⟨C, hC⟩ := exists_norm_configurationSum_le (he e).2 q β₀
  refine ⟨C, fun l hl => ?_⟩
  have hlen := hl.length_eq
  have hex : ∀ a : Fin l₀.length, ∃ β : KindForms n N aPart ((c a).inDegree (q a)),
      l.get (a.cast hlen.symm) = ⟨Sum.inr ((c a).inDegree (q a)), β⟩ ∧
        ∃ h : N → ℝ, ∀ y, |h y| ≤ 1 ∧ β.1 y = h y • (β₀ a).1 y := fun a => by
    obtain ⟨c', α, α₀, h, h1, h2, h3⟩ :=
      (List.forall₂_iff_get.1 hl).2 a (by rw [hlen]; exact a.2) a.2
    obtain ⟨h4, h5⟩ := Sigma.mk.inj_iff.1 ((hl₀ a).symm.trans h2)
    obtain rfl := Sum.inr_injective h4
    obtain rfl := eq_of_heq h5
    exact ⟨α, h1, h, h3⟩
  choose β hβ hm using hex
  refine le_of_eq_of_le (congrArg (fun m => ‖(F m).coeff e‖) ?_) (hC β hm)
  refine List.ext_get (by simp [variableList, hlen]) fun i h₁ h₂ => ?_
  simp only [variableList, List.map_nil, List.nil_append, List.get_eq_getElem, List.getElem_ofFn]
  exact hβ ⟨i, hlen ▸ h₁⟩

end StatementNotions.BVBFV
