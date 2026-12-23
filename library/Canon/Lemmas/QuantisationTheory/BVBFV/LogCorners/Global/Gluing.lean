/-
Logarithmic corners from expansions near each limit of configurations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.TopFormIntegrable
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Logarithmic corners from local expansions

The closure of the blown-up configurations of a compact manifold is compact.  So a form which is
near each of its points a sum of monomials in the logarithms of the scales times pull-backs of
smooth forms is one globally, by a partition of unity on the space of positions and normalised
clusters.  Such a form is smooth at distinct points.

## Main results

* `QuantisationTheory.BVBFV.exists_cornerExpansion_of_local`: local expansions give a global one.
* `QuantisationTheory.BVBFV.isSmooth_of_hasLogarithmicCorners`: smoothness at distinct points.
-/

open Set Filter Function
open FieldTheoryResults.BVBFV BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m q D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The closure of the blown-up configurations of a compact space is compact. -/
theorem isCompact_closure_blowup [CompactSpace N] {ε : N → EuclideanSpace ℝ (Fin D)}
    (hε : Continuous ε) :
    IsCompact (closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y})) := by
  obtain ⟨R, hR⟩ := ((isCompact_univ (X := Fin m → N)).image
    (continuous_pi fun i => hε.comp (continuous_apply i))).isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (Bornology.IsBounded.closure ((Metric.isBounded_closedBall
      (x := (0 : BlowupSpace D m)) (r := max R 1)).subset ?_))
  rintro _ ⟨y, -, rfl⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_blowupMap_le _).trans (max_le_max (hR _ ⟨y, mem_univ _, rfl⟩) le_rfl)

/-- **Local expansions give a global one.** -/
theorem exists_cornerExpansion_of_local [CompactSpace N] {ε : N → EuclideanSpace ℝ (Fin D)}
    (hε : Continuous ε) (γ : (Fin m → N) → (Fin q → PowerVector n m) → ℝ)
    (h : ∀ z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}),
      ∃ (O : Set (BlowupSpace D m)) (J : ℕ) (p : Fin J → Finset (Fin m) → ℕ)
        (Θ : Fin J → BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ),
        IsOpen O ∧ z₀ ∈ O ∧ (∀ j, ContDiffOn ℝ ∞ (Θ j) O) ∧
          ∀ y, Injective y → blowupMap (ε ∘ y) ∈ O → ∀ w,
            γ y w = ∑ j, logarithmicMonomial (ε ∘ y) (p j) * blowupPullback ε (Θ j) y w) :
    ∃ (J : ℕ) (p : Fin J → Finset (Fin m) → ℕ)
      (Θ : Fin J → BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ),
      (∀ j, ContDiff ℝ ∞ (Θ j)) ∧
      ∀ y, Injective y → ∀ w,
        γ y w = ∑ j, logarithmicMonomial (ε ∘ y) (p j) * blowupPullback ε (Θ j) y w := by
  classical
  set K := closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}) with hK
  choose O J p Θ hO hzO hΘ heq using fun z : K => h z.1 z.2
  have hball : ∀ z : K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall z.1 r ⊆ O z := fun z =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((hO z).mem_nhds (hzO z))
  choose r hr hrO using hball
  let f : ∀ z : K, ContDiffBump z.1 :=
    fun z => ⟨r z / 2, r z, half_pos (hr z), half_lt_self (hr z)⟩
  obtain ⟨t, ht⟩ := (isCompact_closure_blowup hε).elim_finite_subcover
    (fun z : K => Metric.ball z.1 (r z / 2)) (fun z => Metric.isOpen_ball) fun z hz =>
      mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr _))⟩
  -- the weights
  set g : BlowupSpace D m → ℝ := fun z => ∑ l ∈ t, f l z with hg
  have hg' : ContDiff ℝ ∞ g := ContDiff.sum fun l _ => (f l).contDiff
  set den : BlowupSpace D m → ℝ := fun z => g z + (1 - Real.smoothTransition (2 * g z - 1))
    with hden
  have hden' : ContDiff ℝ ∞ den := hg'.add (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hg').sub contDiff_const)))
  have hdenpos : ∀ z, den z ≠ 0 := fun z => by
    have h0 : 0 ≤ g z := Finset.sum_nonneg fun l _ => (f l).nonneg
    have h1 := Real.smoothTransition.le_one (2 * g z - 1)
    rcases h0.lt_or_eq with hlt | heq0
    · exact ne_of_gt (by simp only [hden]; linarith)
    · simp [hden, ← heq0, Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
  set χ : K → BlowupSpace D m → ℝ := fun l z => (den z)⁻¹ * f l z with hχ
  have hχ' : ∀ l, ContDiff ℝ ∞ (χ l) := fun l => (hden'.inv hdenpos).mul (f l).contDiff
  have hχ0 : ∀ (l : K) z, z ∉ O l → χ l z = 0 := fun l z hz => by
    have : r l ≤ dist z l.1 := (not_le.1 fun hle => hz (hrO l (Metric.mem_closedBall.2 hle))).le
    simp [hχ, (f l).zero_of_le_dist this]
  have hsum : ∀ z ∈ K, ∑ l ∈ t, χ l z = 1 := fun z hz => by
    obtain ⟨l, hlt, hzl⟩ : ∃ l ∈ t, z ∈ Metric.ball l.1 (r l / 2) := by
      simpa using ht hz
    have h1 : 1 ≤ g z := by
      rw [← (f l).one_of_mem_closedBall (Metric.ball_subset_closedBall hzl)]
      exact Finset.single_le_sum (fun a _ => (f a).nonneg) hlt
    have h2 : den z = g z := by
      simp [hden, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 * g z - 1)]
    simp only [hχ, ← Finset.mul_sum, h2]
    exact inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le one_pos h1))
  have hΘ' : ∀ (l : K) (j : Fin (J l)), ContDiff ℝ ∞ fun z => χ l z • Θ l j z := fun l j =>
    contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ O l
      · exact (hχ' l).contDiffAt.smul ((hΘ l j).contDiffAt ((hO l).mem_nhds hz))
      · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          fun hc => hz (hrO l hc)] with z' hz'
        have : r l ≤ dist z' l.1 := (not_le.1 fun hle => hz' (Metric.mem_closedBall.2 hle)).le
        simp [hχ, (f l).zero_of_le_dist this]
  let e := (Fintype.equivFin (Σ l : {l // l ∈ t}, Fin (J l.1))).symm
  refine ⟨_, fun i => p (e i).1.1 (e i).2,
    fun i z => χ (e i).1.1 z • Θ (e i).1.1 (e i).2 z, fun i => hΘ' _ _, fun y hy w => ?_⟩
  rw [e.sum_comp (fun x : Σ l : {l // l ∈ t}, Fin (J l.1) =>
      logarithmicMonomial (ε ∘ y) (p x.1.1 x.2) *
        blowupPullback ε (fun z => χ x.1.1 z • Θ x.1.1 x.2 z) y w), Fintype.sum_sigma]
  have key : ∀ l : K, ∑ j, logarithmicMonomial (ε ∘ y) (p l j) *
      blowupPullback ε (fun z => χ l z • Θ l j z) y w = χ l (blowupMap (ε ∘ y)) * γ y w := by
    intro l
    by_cases hz : blowupMap (ε ∘ y) ∈ O l
    · rw [heq l y hy hz w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [blowupPullback, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      ring
    · rw [hχ0 l _ hz, zero_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [blowupPullback, hχ0 l _ hz]
  calc γ y w = (∑ l ∈ t, χ l (blowupMap (ε ∘ y))) * γ y w := by
        rw [hsum _ (subset_closure ⟨y, hy, rfl⟩), one_mul]
    _ = ∑ l : {l // l ∈ t}, χ l.1 (blowupMap (ε ∘ y)) * γ y w := by
        rw [Finset.sum_mul]
        exact (Finset.sum_coe_sort t fun l => χ l (blowupMap (ε ∘ y)) * γ y w).symm
    _ = _ := Finset.sum_congr rfl fun l _ => (key l.1).symm

/-- **Logarithmic corners imply smoothness at distinct points.** -/
theorem isSmooth_of_hasLogarithmicCorners [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N]
    {k : ℕ} {t : CornerTerm n N k} (ht : t.HasLogarithmicCorners) : t.IsSmooth := by
  intro c
  obtain ⟨D, ε, hε, hεe, hdε⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := N)
  obtain ⟨J, p, Θ, hΘ, heq⟩ := ht D ε hε hεe.isEmbedding hdε
  intro u hu
  set ψ : ∀ v, EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D) :=
    fun v => ε ∘ (extChartAt (𝓡 n) (c v)).symm with hψ
  have hT : ∀ v, IsOpen (extChartAt (𝓡 n) (c v)).target := fun v => isOpen_extChartAt_target _
  have hψ' : ∀ v, ContDiffOn ℝ ∞ (ψ v) (extChartAt (𝓡 n) (c v)).target := fun v =>
    contMDiffOn_iff_contDiffOn.1 (hε.comp_contMDiffOn (contMDiffOn_extChartAt_symm (c v)))
  set E : PowerVector n t.points → Fin t.points → EuclideanSpace ℝ (Fin D) :=
    fun u v => ψ v (u v) with hE
  have hcomp : ∀ u' : PowerVector n t.points, (∀ v, u' v ∈ (extChartAt (𝓡 n) (c v)).target) →
      ∀ v, ContDiffAt ℝ ∞ (fun x : PowerVector n t.points => ψ v (x v)) u' := fun u' hu' v =>
    ContDiffAt.comp (g := ψ v) (f := fun x : PowerVector n t.points => x v) u'
      ((hψ' v).contDiffAt ((hT v).mem_nhds (hu' v))) (contDiff_apply ℝ _ v).contDiffAt
  have hEu : ContDiffAt ℝ ∞ E u := contDiffAt_pi.2 fun v => hcomp u hu.1 v
  have hinj : Injective (E u) := fun a b hab => hu.2 (hεe.injective hab)
  have hB : ContDiffAt ℝ ∞ (fun x => fderiv ℝ blowupMap (E x)) u :=
    ((contDiffAt_blowupMap hinj).fderiv_right (m := ∞) (by simp)).comp u hEu
  have hG : ContDiffAt ℝ ∞ (fun x => ∑ j, logarithmicMonomial (E x) (p j) •
      (Θ j (blowupMap (E x))).compContinuousLinearMap
        ((fderiv ℝ blowupMap (E x)).comp (fderiv ℝ E x))) u :=
    ContDiffAt.sum fun j _ => ((contDiffAt_logarithmicMonomial (p j) hinj).comp u hEu).smul
      (Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp u
        (((hΘ j).contDiffAt.comp u ((contDiffAt_blowupMap hinj).comp u hEu)).prodMk
          (hB.clm_comp (hEu.fderiv_right (m := ∞) (by simp)))))
  have key : ∀ u' : PowerVector n t.points, (∀ v, u' v ∈ (extChartAt (𝓡 n) (c v)).target) →
      ∀ (x : PowerVector n t.points) v, fderiv ℝ E u' x v = fderiv ℝ (ψ v) (u' v) (x v) := by
    intro u' hu' x v
    have hd : DifferentiableAt ℝ E u' :=
      differentiableAt_pi.2 fun v => (hcomp u' hu' v).differentiableAt (by simp)
    have h := ((hψ' v).contDiffAt ((hT v).mem_nhds (hu' v))).differentiableAt (by simp)
    rw [← ContinuousLinearMap.proj_apply (R := ℝ) (φ := fun _ => EuclideanSpace ℝ (Fin D)) v
      (fderiv ℝ E u' x), ← ContinuousLinearMap.comp_apply, ← fderiv_apply hd v]
    exact congrArg (fun T => T x)
      (h.hasFDerivAt.comp u' (hasFDerivAt_apply (𝕜 := ℝ) v u')).fderiv
  refine hG.contDiffWithinAt.congr_of_mem (fun u' hu' => ?_) hu
  ext w
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sum_apply]
  rw [heq _ hu'.2 _]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blowupPullback, Function.comp_apply]
  refine congrArg₂ (· * ·) rfl (congrArg (Θ j _) (funext fun a => congrArg (fderiv ℝ blowupMap _)
    (funext fun v => ?_)))
  exact ((key u' hu'.1 (w a) v).trans
    (fderiv_comp_extChartAt_symm hε (c v) (hu'.1 v) _)).symm

end QuantisationTheory.BVBFV

end
