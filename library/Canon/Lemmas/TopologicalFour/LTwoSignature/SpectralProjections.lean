/-
The L²-signature of a matrix over a group algebra as a difference of von Neumann dimensions.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.MatrixSignature

/-!
# The `L²`-signature by spectral projections

The spectral projection `p₊(T)` of a bounded self-adjoint operator `T` for the positive reals is
the projection onto the closure of the image of the positive part of `T`.  It is the limit at every
vector of `p i (T)` for all bounded sequences of continuous functions `p i`, for instance of
polynomials, that converge on the spectrum to the characteristic function of the positive reals.

The `L²`-signature of a hermitian matrix `A` over the group algebra `ℂ[Γ]`, defined by a measure
with the traces of the powers of `A` as moments, is `tr_Γ (p₊(A)) - tr_Γ (p₋(A))`, for the operator
of `A` on `ℓ²(Γ)ⁿ` and the standard trace of the von Neumann algebra of `Γ`.

## Main results

* `TopologicalFour.LTwo.tendsto_cfc_starProjection_positiveSubspace`
* `TopologicalFour.LTwo.isL2Signature_iff_vonNeumannDimension`
-/

open GroupVonNeumann MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace TopologicalFour.LTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-- The positive spectral subspace of a self-adjoint operator `T`, the image of the spectral
projection `p₊(T)`: the closure of the image of the positive part of `T`. -/
def positiveSubspace (T : H →L[ℂ] H) : Submodule ℂ H :=
  (LinearMap.ker (cfc (fun x : ℝ => max x 0) T).toLinearMap)ᗮ

instance (T : H →L[ℂ] H) : (positiveSubspace T).HasOrthogonalProjection := by
  have : CompleteSpace (LinearMap.ker (cfc (fun x : ℝ => max x 0) T).toLinearMap) :=
    (ContinuousLinearMap.isClosed_ker (cfc (fun x : ℝ => max x 0) T)).completeSpace_coe
  unfold positiveSubspace
  infer_instance

/-- The positive spectral subspace of `-T` is the negative one of `T`. -/
theorem positiveSubspace_neg (hT : IsSelfAdjoint T) :
    positiveSubspace (-T) = (LinearMap.ker (cfc (fun x : ℝ => max (-x) 0) T).toLinearMap)ᗮ := by
  rw [positiveSubspace, cfc_comp_neg (fun x : ℝ => max x 0) T (by fun_prop) hT]

/-- The scalar spectral measure lives on the spectrum. -/
theorem ae_mem_spectrum [Nontrivial H] (hT : IsSelfAdjoint T) {v : H} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (h : ∀ g : ℝ → ℝ, Continuous g →
      ((∫ x, g x ∂μ : ℝ) : ℂ) = inner ℂ v (cfc g T v)) : ∀ᵐ x ∂μ, x ∈ spectrum ℝ T := by
  set S := spectrum ℝ T
  have hS : IsClosed S := (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) T).isClosed
  have hne : S.Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty T hT
  have hg : Continuous fun x : ℝ => min 1 (Metric.infDist x S) := by fun_prop
  have h0 := h _ hg
  rw [cfc_congr (g := fun _ : ℝ => 0) fun x (hx : x ∈ S) => by
    simp only [Metric.infDist_zero_of_mem hx, zero_le_one, inf_of_le_right], cfc_const_zero] at h0
  have h1 : ∫ x, min 1 (Metric.infDist x S) ∂μ = 0 := by simpa using h0
  have hint : Integrable (fun x : ℝ => min 1 (Metric.infDist x S)) μ :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one Metric.infDist_nonneg)]
      exact min_le_left _ _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun x => le_min zero_le_one Metric.infDist_nonneg) hint).1 h1] with x hx
  have hx' : Metric.infDist x S = 0 := by
    rcases min_choice 1 (Metric.infDist x S) with h | h
    · exact absurd (h.symm.trans hx) one_ne_zero
    · exact h.symm.trans hx
  rw [← hS.closure_eq]
  exact (Metric.mem_closure_iff_infDist_zero hne).2 hx'

/-- **The spectral projection is a limit**: continuous functions of a self-adjoint operator `T` that
are bounded on the spectrum and converge there to the characteristic function of the positive reals
converge at every vector to the projection onto the positive spectral subspace. -/
theorem tendsto_cfc_starProjection_positiveSubspace (hT : IsSelfAdjoint T) {p : ℕ → ℝ → ℝ}
    (hp : ∀ i, Continuous (p i)) {C : ℝ} (hC : ∀ i, ∀ x ∈ spectrum ℝ T, |p i x| ≤ C)
    (hlim : ∀ x ∈ spectrum ℝ T,
      Tendsto (fun i => p i x) atTop (𝓝 ((Ioi (0 : ℝ)).indicator (fun _ => 1) x))) (v : H) :
    Tendsto (fun i => cfc (p i) T v) atTop (𝓝 ((positiveSubspace T).starProjection v)) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _
  obtain ⟨μ, hμ, -, hint⟩ := exists_spectralMeasure hT fun _ : Unit => v
  simp only [Finset.univ_unique, Finset.sum_singleton] at hint
  have hae := ae_mem_spectrum hT hint
  set q : ℕ → ℝ → ℝ := fun n x => min 1 ((n : ℝ) * max x 0)
  have hq : ∀ n, Continuous (q n) := fun n => by fun_prop
  have hq01 : ∀ n x, |q n x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg n.cast_nonneg (le_max_right _ _)))]
    exact min_le_left _ _
  have hqlim : ∀ x, Tendsto (fun n => q n x) atTop
      (𝓝 ((Ioi (0 : ℝ)).indicator (fun _ => 1) x)) := fun x => by
    rcases le_or_gt x 0 with hx | hx
    · simp [q, hx, not_lt.2 hx]
    · rw [indicator_of_mem (mem_Ioi.2 hx)]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [q]
      rw [max_eq_left hx.le, min_eq_left]
      exact ((div_lt_iff₀ hx).1 (hN.trans_le (by exact_mod_cast hn))).le
  have hnorm : ∀ n, ‖cfc (fun x => p n x - q n x) T v‖ ^ 2 = ∫ x, (p n x - q n x) ^ 2 ∂μ := by
    intro n
    have hc : Continuous fun x => p n x - q n x := (hp n).sub (hq n)
    have h := hint (fun x => (p n x - q n x) ^ 2) (hc.pow 2)
    rw [cfc_pow (fun x => p n x - q n x) 2 T hc.continuousOn, pow_two,
      mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      show ContinuousLinearMap.adjoint (cfc (fun x => p n x - q n x) T) =
        cfc (fun x => p n x - q n x) T from (cfc_predicate (fun x => p n x - q n x) T :),
      inner_self_eq_norm_sq_to_K] at h
    exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h.symm)
  have hzero : Tendsto (fun n => ‖cfc (fun x => p n x - q n x) T v‖ ^ 2) atTop (𝓝 0) := by
    simp only [hnorm]
    rw [← integral_zero ℝ ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (C + 1) ^ 2)
      (fun n => (((hp n).sub (hq n)).pow 2).aestronglyMeasurable) (integrable_const _)
      (fun n => ?_) ?_
    · filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hC n x hx) (hq01 n x))) 2
    · filter_upwards [hae] with x hx
      simpa using ((hlim x hx).sub (hqlim x)).pow 2
  have hzero' : Tendsto (fun n => cfc (fun x => p n x - q n x) T v) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have := hzero.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have hsum := (tendsto_cfc_min_one hT (g := fun x => max x 0) (by fun_prop)
    (fun x => le_max_right _ _) v).add hzero'
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  have h := cfc_add T (q n) (fun x => p n x - q n x) (hq n).continuousOn
    ((hp n).sub (hq n)).continuousOn
  simp only [add_sub_cancel] at h
  rw [show cfc (p n) T = _ from h, add_apply]

/-- The mass of the positive reals minus that of the negative reals, for a measure with the moments
of a self-adjoint operator at finitely many vectors, by the two spectral projections. -/
theorem real_Ioi_sub_real_Iio {ι : Type*} [Fintype ι] (hT : IsSelfAdjoint T) (e : ι → H)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0)
    (h : ∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (e i) ((T ^ n) (e i))) :
    μ.real (Ioi 0) - μ.real (Iio 0) = ∑ i, ‖(positiveSubspace T).starProjection (e i)‖ ^ 2 -
      ∑ i, ‖(positiveSubspace (-T)).starProjection (e i)‖ ^ 2 := by
  have h1 := real_pos_eq_sum_norm_sq hT _ hR h (g := fun x => max x 0) (by fun_prop)
    fun x => le_max_right _ _
  have h2 := real_pos_eq_sum_norm_sq hT _ hR h (g := fun x => max (-x) 0) (by fun_prop)
    fun x => le_max_right _ _
  rw [show {x : ℝ | 0 < max x 0} = Ioi 0 by ext x; simp] at h1
  rw [show {x : ℝ | 0 < max (-x) 0} = Iio 0 by ext x; simp] at h2
  rw [h1, h2]
  simp only [positiveSubspace_neg hT]
  rfl

/-- **The `L²`-signature is a difference of traces of spectral projections**: the signature of a
matrix `A` over `ℂ[Γ]` is `tr_Γ (p₊(A)) - tr_Γ (p₋(A))`, the von Neumann dimension of the positive
spectral subspace of the operator of `A` on `ℓ²(Γ)ⁿ` minus that of the negative one. -/
theorem isL2Signature_iff_vonNeumannDimension {Γ : Type} [Group Γ] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (s : ℝ) :
    GroupRing.IsL2Signature A s ↔ (∀ i j, A i j = GroupRing.adjointElement (A j i)) ∧
      s = vonNeumannDimension (positiveSubspace (regularOperator A)) -
        vonNeumannDimension (positiveSubspace (-regularOperator A)) := by
  have key : ∀ s, GroupRing.IsL2Signature A s →
      s = vonNeumannDimension (positiveSubspace (regularOperator A)) -
        vonNeumannDimension (positiveSubspace (-regularOperator A)) := by
    rintro _ ⟨hA, μ, hμ, ⟨R, hR⟩, hm, rfl⟩
    exact real_Ioi_sub_real_Iio (isSelfAdjoint_regularOperator hA) _ hR
      fun m => (hm m).trans (sum_inner_pow_eq_powerTrace A m).symm
  refine ⟨fun h => ⟨h.1, key s h⟩, fun ⟨hA, hs⟩ => ?_⟩
  obtain ⟨t, ht⟩ := exists_isL2Signature hA
  exact (hs.trans (key t ht).symm) ▸ ht

end TopologicalFour.LTwo

end
