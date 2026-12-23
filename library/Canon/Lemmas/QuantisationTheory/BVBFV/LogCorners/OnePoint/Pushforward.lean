/-
The integral over the last point keeps logarithmic corners.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.Gluing
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Piece
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Integrating out one point

The compactified configurations are compact, so finitely many pairs of compatible charts cover
them.  A partition of unity splits a form with logarithmic corners into pieces supported in these
pairs, and each piece, integrated over the last point, has logarithmic corners again.

## Main results

* `QuantisationTheory.BVBFV.integrableOn_lastPointDensity`: the density is integrable.
* `QuantisationTheory.BVBFV.isLogForm_lastPointIntegral`: **the integral over the last point of a
  form with logarithmic corners has logarithmic corners.**
-/

open MeasureTheory Set Function Manifold
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m r D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] (oN : Manifold.Orientation (𝓡 n) N)
  {γ : (Fin (m + 1) → N) → (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ}

/-- The density is additive in the values of the form at distinct points. -/
theorem lastPointDensity_eq_sum {κ : Type*} (S : Finset κ)
    (γ' : κ → (Fin (m + 1) → N) →
      (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ)
    (h : ∀ z, Injective z → γ z = ∑ i ∈ S, γ' i z) {y : Fin m → N} (hy : Injective y) (x : N) :
    lastPointDensity oN γ y x = ∑ i ∈ S, lastPointDensity oN (γ' i) y x := by
  by_cases hx : x ∈ range y
  · simp [lastPointDensity, hx]
  · have hz := h _ (Fin.snoc_injective_iff.2 ⟨hy, hx⟩)
    ext v
    simp [lastPointDensity, hx, hz, lastSlot_apply, Finset.mul_sum]

variable [T2Space N] [CompactSpace N]

/-- The integral over the last point is additive for forms whose densities are integrable in
every chart. -/
theorem lastPointIntegral_eq_sum {κ : Type*} (S : Finset κ)
    (γ' : κ → (Fin (m + 1) → N) →
      (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ)
    (h : ∀ z, Injective z → γ z = ∑ i ∈ S, γ' i z) {y : Fin m → N} (hy : Injective y)
    (hint : ∀ i ∈ S, ∀ c, IntegrableOn (fun u => ((Manifold.chartPartition (𝓡 n) N).1 c
        ((extChartAt (𝓡 n) c).symm u) * chartJac (𝓡 n) c ((extChartAt (𝓡 n) c).symm u)) •
          lastPointDensity oN (γ' i) y ((extChartAt (𝓡 n) c).symm u))
      (extChartAt (𝓡 n) c).target) :
    (∀ c, IntegrableOn (fun u => ((Manifold.chartPartition (𝓡 n) N).1 c
        ((extChartAt (𝓡 n) c).symm u) * chartJac (𝓡 n) c ((extChartAt (𝓡 n) c).symm u)) •
          lastPointDensity oN γ y ((extChartAt (𝓡 n) c).symm u))
      (extChartAt (𝓡 n) c).target) ∧
    lastPointIntegral oN γ y = ∑ i ∈ S, lastPointIntegral oN (γ' i) y := by
  have hden := lastPointDensity_eq_sum oN S γ' h hy
  simp only [hden, Finset.smul_sum]
  refine ⟨fun c => integrable_finsetSum S fun i hi => hint i hi c, ?_⟩
  have hfin := (Manifold.chartPartition (𝓡 n) N).1.locallyFinite.finite_nonempty_of_compact
  have heq : ∀ δ : (Fin (m + 1) → N) →
      (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ,
      lastPointIntegral oN δ y = ∑ c ∈ hfin.toFinset, chartIntegral (𝓡 n) volume
        (lastPointDensity oN δ y) c ((Manifold.chartPartition (𝓡 n) N).1 c) := fun δ =>
    finsum_eq_sum_of_support_subset _ fun c hc => by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      refine Set.nonempty_iff_ne_empty.2 fun h0 => hc ?_
      exact chartIntegral_eq_zero (𝓡 n) volume _ c _ fun x =>
        Or.inl (notMem_support.1 (h0 ▸ notMem_empty x))
  simp only [heq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [chartIntegral, hden, Finset.smul_sum]
  exact integral_finsetSum S fun i hi => hint i hi c

/-- **Integrating out the last point, in a given embedding.** -/
theorem exists_lastPointIntegral_eq (hγ : (formTerm γ).HasLogarithmicCorners)
    {ε : N → EuclideanSpace ℝ (Fin D)}
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) :
    ∃ (J : ℕ) (p : Fin J → Finset (Fin m) → ℕ)
      (Θ : Fin J → BlowupSpace D m → BlowupSpace D m [⋀^Fin r]→L[ℝ] ℝ),
      (∀ j, ContDiff ℝ ∞ (Θ j)) ∧ ∀ y : Fin m → N, Injective y →
        (∀ c, IntegrableOn (fun u => ((Manifold.chartPartition (𝓡 n) N).1 c
            ((extChartAt (𝓡 n) c).symm u) * chartJac (𝓡 n) c ((extChartAt (𝓡 n) c).symm u)) •
              lastPointDensity oN γ y ((extChartAt (𝓡 n) c).symm u))
          (extChartAt (𝓡 n) c).target) ∧
        lastPointIntegral oN γ y = ∑ j, blowupForm ε (p j) (Θ j) y := by
  classical
  obtain ⟨J, p, Θ, hΘ, hker⟩ := hγ D ε h₁ h₂ h₃
  set K := closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin (m + 1) → N | Injective y})
  have hK : IsCompact K := isCompact_closure_blowup h₁.continuous
  have hpair : ∀ z : K, ∃ P : ForgetPair (n := n) ε m,
      z.1 ∈ P.upper.domain ∧ forgetPoints Fin.castSucc z.1 ∈ P.lower.domain := fun z => by
    obtain ⟨C', C, hT, h, h', ht, hc⟩ := exists_forgetPair h₁ h₂ h₃ z.2
    exact ⟨⟨C', C, hT, ht, hc⟩, h, h'⟩
  choose P hP hP' using hpair
  set U := fun z : K => ((P z).upper.domain ∩
    forgetPoints Fin.castSucc ⁻¹' (P z).lower.domain) ∩ Metric.ball z.1 1
  have hUo : ∀ z, IsOpen (U z) := fun z => ((P z).upper.isOpen_domain.inter
    ((P z).lower.isOpen_domain.preimage (forgetPoints Fin.castSucc).continuous)).inter
      Metric.isOpen_ball
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, ⟨hP _, hP' _⟩, Metric.mem_ball_self one_pos⟩
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, BlowupSpace D (m + 1))
    (isClosed_closure : IsClosed K) (fun l : t => U l.1) (fun _ => hUo _)
    (ht.trans (iUnion₂_subset fun l hl => subset_iUnion (fun l : t => U l.1) ⟨l, hl⟩))
  have hsupp : ∀ i : t × Fin J, tsupport (fun z => ψ i.1 z • Θ i.2 z) ⊆ U i.1.1 := fun i =>
    (tsupport_smul_subset_left _ _).trans (hψ i.1)
  have hpiece := fun i : t × Fin J => (P i.1.1).exists_lastPointIntegral_blowupForm oN h₁
    h₂.injective (p i.2) (Θ := fun z => ψ i.1 z • Θ i.2 z)
    ((contMDiff_iff_contDiff.1 (ψ i.1).contMDiff).smul (hΘ i.2))
    ((isCompact_closedBall i.1.1.1 1).of_isClosed_subset (isClosed_tsupport _)
      ((hsupp i).trans (inter_subset_right.trans Metric.ball_subset_closedBall)))
    ((hsupp i).trans inter_subset_left)
  choose J' p' Θ' hΘ' hint using hpiece
  let e := (Fintype.equivFin (Σ i : t × Fin J, Fin (J' i))).symm
  refine ⟨_, fun k => p' (e k).1 (e k).2, fun k => Θ' (e k).1 (e k).2, fun k => hΘ' _ _,
    fun y hy => ?_⟩
  have hsum : ∀ z, Injective z →
      γ z = ∑ i : t × Fin J, blowupForm ε (p i.2) (fun b => ψ i.1 b • Θ i.2 b) z := by
    intro z hz
    ext w
    rw [show γ z w = _ from hker z hz w, ContinuousAlternatingMap.sum_apply,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blowupForm_apply, blowupPullback, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
      ψ.sum_eq_one (subset_closure ⟨z, hz, rfl⟩), one_mul]
  obtain ⟨hi, hval⟩ := lastPointIntegral_eq_sum oN Finset.univ _ hsum hy
    fun i _ => (hint i y hy).1
  refine ⟨hi, hval.trans ?_⟩
  rw [e.sum_comp (fun k : Σ i : t × Fin J, Fin (J' i) =>
      blowupForm ε (p' k.1 k.2) (Θ' k.1 k.2) y), Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (hint i y hy).2

/-- **The density of a form with logarithmic corners is integrable.** -/
theorem integrableOn_lastPointDensity (hγ : IsLogForm γ) {y : Fin m → N} (hy : Injective y)
    (c : N) :
    IntegrableOn (fun u => ((Manifold.chartPartition (𝓡 n) N).1 c
        ((extChartAt (𝓡 n) c).symm u) * chartJac (𝓡 n) c ((extChartAt (𝓡 n) c).symm u)) •
          lastPointDensity oN γ y ((extChartAt (𝓡 n) c).symm u))
      (extChartAt (𝓡 n) c).target := by
  obtain ⟨D, ε, hε, hεe, hdε⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := N)
  obtain ⟨J, p, Θ, -, h⟩ := exists_lastPointIntegral_eq oN hγ.2 hε hεe.isEmbedding hdε
  exact (h y hy).1 c

/-- The integral over the last point keeps logarithmic corners. -/
theorem hasLogarithmicCorners_lastPointIntegral (hγ : (formTerm γ).HasLogarithmicCorners) :
    (formTerm (lastPointIntegral oN γ)).HasLogarithmicCorners := by
  intro D ε h₁ h₂ h₃
  obtain ⟨J, p, Θ, hΘ, h⟩ := exists_lastPointIntegral_eq oN hγ h₁ h₂ h₃
  refine ⟨J, p, Θ, hΘ, fun y hy w => ?_⟩
  show lastPointIntegral oN γ y w = _
  rw [(h y hy).2, ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => blowupForm_apply _ _ _ _

/-- **The integral over the last point of a form with logarithmic corners has logarithmic
corners.** -/
theorem isLogForm_lastPointIntegral (hγ : IsLogForm γ) :
    IsLogForm (lastPointIntegral oN γ) :=
  ⟨isSmooth_of_hasLogarithmicCorners (hasLogarithmicCorners_lastPointIntegral oN hγ.2),
    hasLogarithmicCorners_lastPointIntegral oN hγ.2⟩

end QuantisationTheory.BVBFV

end
