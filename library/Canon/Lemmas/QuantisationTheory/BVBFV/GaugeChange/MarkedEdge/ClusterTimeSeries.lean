/-
The faces inside with the mark in the models, and their series along a family of propagators.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.PathExponential
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClusterPolynomial
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorModels
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorSum

/-!
# The faces inside in the models and in the time

In BF theory and in split Chern–Simons theory the faces inside with the mark are the series of the
clusters alone times the state.  Along a polynomial family of propagators this series is one series
of polynomials in the time.

## Main results

* `QuantisationTheory.BVBFV.exists_closedClusterTimeSeries`: **the series in the time.**
* `QuantisationTheory.BVBFV.markedInteriorSum_bf`,
  `QuantisationTheory.BVBFV.markedInteriorSum_splitChernSimons`: **the faces inside.**
* `QuantisationTheory.BVBFV.closedClusterSeries_bf`: **in BF theory the series vanishes.**
-/

open scoped Manifold ContDiff Polynomial

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} {G : GaugeData n P.M P.N}
  {lam : P.PairForm q}

/-- **The series of the clusters alone along a polynomial family of propagators** is a series of
polynomials in the time without term of order zero. -/
theorem exists_closedClusterTimeSeries (hG : IsStokesGaugeData P G)
    (hlam : IsSmoothOnTwoPoints P lam) {D : ℕ} {e : Fin D → P.PairForm n}
    (he : ∀ i, IsSmoothOnTwoPoints P (e i)) (V : Interaction n P.M ι) :
    ∃ k : PowerSeries (LaurentPolynomial ℂ)[X], PowerSeries.constantCoeff k = 0 ∧
      ∀ t : ℝ, evalTime (algebraMap ℝ (LaurentPolynomial ℂ) t) k =
        closedClusterSeries V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } lam := by
  choose m c hc using fun j => exists_closedClusterSum_polynomial hG hlam he V j
  refine ⟨PowerSeries.mk fun K => if 2 ≤ K then ∑ i ∈ Finset.range (m (K - 2)),
    Polynomial.monomial i ((K.factorial : ℂ)⁻¹ • c (K - 2) i) else 0, ?_, fun t => ?_⟩
  · simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · refine PowerSeries.ext fun K => ?_
    simp only [coeff_evalTime, closedClusterSeries, PowerSeries.coeff_mk]
    split_ifs with hK
    · rw [hc, Finset.smul_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, ← map_pow, smul_mul_assoc, mul_comm,
        IsScalarTower.algebraMap_apply ℝ ℂ (LaurentPolynomial ℂ), ← Algebra.smul_def]
      simp
    · simp

variable [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

omit [DecidableEq ι] in
/-- **The faces inside with the mark in BF theory.** -/
theorem markedInteriorSum_bf (b : Module.Basis ι ℝ 𝔤) (hG : IsStokesGaugeData P G)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n) (K : ℕ)
    (l : List (G.variables ι).Point) :
    markedInteriorSum (Interaction.bf n P.M b) G lam K l =
      PowerSeries.coeff K (closedClusterSeries (Interaction.bf n P.M b) G lam *
        feynmanState (Interaction.bf n P.M b) G P.orientation P.boundaryOrientation l) :=
  markedInteriorSum_eq_coeff_mul hG hlam hq K l
    (sum_openCluster_markedFaceValue_eq_zero_bf b hG hlam hq l)

omit [DecidableEq ι] in
/-- **In BF theory the clusters alone cancel**: their series vanishes. -/
theorem closedClusterSeries_bf (b : Module.Basis ι ℝ 𝔤) (hG : IsStokesGaugeData P G)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n) :
    closedClusterSeries (Interaction.bf n P.M b) G lam = 0 := by
  classical
  have key : ∀ j, closedClusterSum (Interaction.bf n P.M b) G lam j = 0 := fun j => by
    have h := sum_markedFaceValue_eq_zero_of_clusters (V := Interaction.bf n P.M b)
      (allowClosed := True) hG hlam hq (fun p hp => ?_) (j + 2) ([] : List (G.variables ι).Point) (topStratum j)
    · refine Eq.trans ?_ h
      rw [closedClusterSum]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr (Finset.ext fun Γ => by simp)
        fun Γ _ => ?_
      refine congrArg (fun z => hbarMonomial (graphConstant Γ * z) (graphExponent Γ))
        (Finset.sum_congr (Finset.filter_true_of_mem fun i hi => ?_).symm fun _ _ => rfl)
      obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hi).2
      refine (mem_markStrata_iff hget hg _).2 ⟨?_, ?_⟩
      · rcases g with g | g
        · exact Finset.inl_mem_disjSum.2 (Finset.mem_univ _)
        · exact g.1.elim0
      · rcases g' with g' | g'
        · exact Finset.inl_mem_disjSum.2 (Finset.mem_univ _)
        · exact g'.1.elim0
    obtain ⟨μ, hμr, hμ⟩ := exists_clusterEdgeLimit hlam hp
    obtain ⟨α, hαr, hα⟩ := exists_clusterEdgeLimit hG.smooth_eta hp
    refine ⟨μ, α, hμ, hα, fun j r w d a _ => markedClusterTotal_eq_zero_of_single_target hq
      hG.incl_eq hG.smooth_eta hlam hμr hαr hμ hα hp (fun t x y hx hy => ?_) w a⟩
    have h : ∀ z : Fin 3, ((![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2] : Fin 3 → ι ⊕ ι) z
        ).isRight = true → z = 0 := by
      intro z hz
      fin_cases z <;> simp_all
    exact (h x hx).trans (h y hy).symm
  exact PowerSeries.ext fun K => by simp [closedClusterSeries, key]

/-- **The faces inside with the mark in split Chern–Simons theory**, for symmetric forms. -/
theorem markedInteriorSum_splitChernSimons {P : PolarisedManifold 2} {G : GaugeData 2 P.M P.N}
    {lam S : P.PairForm q} (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (hcme : (Interaction.splitChernSimons P.M B e).SatisfiesCME)
    (hU : (Interaction.splitChernSimons P.M B e).IsUnimodular) (hG : IsStokesGaugeData P G)
    (hsym : IsSymmetricUpToSmooth G.eta) (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = 2)
    (hS : ∀ y : P.M, (𝓡∂ (2 + 1)).IsInteriorPoint y →
      ContDiffAt ℝ ∞ (Manifold.formInChartB ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) (y, y) S)
        (extChartAt ((𝓡∂ (2 + 1)).prod (𝓡∂ (2 + 1))) (y, y) (y, y)))
    (hSeq : ∀ y : P.M × P.M, y.1 ≠ y.2 → ∀ w,
      S y w = lam y w + lam y.swap fun i => ((w i).2, (w i).1))
    (K : ℕ) (l : List (G.variables ι).Point) :
    markedInteriorSum (Interaction.splitChernSimons P.M B e) G lam K l =
      PowerSeries.coeff K (closedClusterSeries (Interaction.splitChernSimons P.M B e) G lam *
        feynmanState (Interaction.splitChernSimons P.M B e) G P.orientation
          P.boundaryOrientation l) :=
  markedInteriorSum_eq_coeff_mul hG hlam hq K l
    (sum_openCluster_markedFaceValue_eq_zero_splitChernSimons B e hcme hU hG hsym hlam hq hS
      hSeq l)

end QuantisationTheory.BVBFV
