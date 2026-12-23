import Canon.Lemmas.SharedLemmasB.FaddeevLine
import Canon.Lemmas.SharedLemmasB.FourierMultiplier
import Canon.Lemmas.SharedLemmasB.L2Scaling
import Canon.Lemmas.Cluster.QuantumIntertwiner.Inverse

/-!
# The operator of a mutation in the two realisations of Fock and Goncharov

Fock and Goncharov realise the Heisenberg algebra of a feed on `L²` of the logarithms `a_p` in two
ways, by `x_p = 2πi ħ_p ∂/∂a_p - ∑ [ε_pq]₊ a_q` with `b_p = a_p`, and by
`x_p = πi ħ_p ∂/∂a_p - ∑ ε_pq a_q` with `b_p = 2 a_p`. The operators of `ClusterAlgebra.Feed` are
those of the first realisation, the operators of `Cluster.RationalFeed` those of the second. A
unitary operator, the scaling of the argument by two followed by a quadratic phase, carries the one
to the other.

## Main results

* `SharedLemmasB.realisation`: the unitary operator between the two realisations.
* `SharedLemmasB.logMutatePrime_eq`: the monomial parts of a mutation are the same map.
* `SharedLemmasB.dilogOperator_realisation`: the quantum dilogarithms of `x_k` agree.
* `SharedLemmasB.mutationIntertwiner_realisation`: the operators of a mutation agree.
* `SharedLemmasB.mutationIntertwiner_realisation_x`: the operator of a mutation for the `X`-space
  lacks the factor of `x̃_k`.
-/

namespace SharedLemmasB

open MeasureTheory Schrodinger ClusterAlgebra
open scoped BoundedContinuousFunction

variable {I : Type} [Fintype I]

/-- A feed with integral multipliers as one with rational multipliers. -/
def rationalFeed (i : Feed I) : Cluster.RationalFeed I where
  ε := i.ε
  d a := i.d a
  d_pos a := by exact_mod_cast i.d_pos a
  skew a b := by
    have h : (i.ε a b * i.d a : ℚ) = -(i.ε b a * i.d b) := by exact_mod_cast i.skew a b
    have ha : (i.d a : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos a).ne'
    have hb : (i.d b : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos b).ne'
    rw [← neg_div, div_eq_div_iff hb ha, h, neg_mul]

/-- The quadratic form `∑ d_p |ε_pr| a_p a_r` of a feed. -/
def gaugeForm (i : Feed I) : C(I → ℝ, ℝ) :=
  ⟨fun a => ∑ p, ∑ r, (i.d p : ℝ) * |(i.ε p r : ℝ)| * a p * a r, by fun_prop⟩

/-- The quadratic form scales by the square. -/
theorem gaugeForm_smul (i : Feed I) (c : ℝ) (a : I → ℝ) :
    gaugeForm i (c • a) = c ^ 2 * gaugeForm i a := by
  simp only [gaugeForm, ContinuousMap.coe_mk, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring

/-- The unitary operator `h ↦ 2 ^ (|I| / 2) exp (i q(a) / 2πħ) h (2 a)` between the two
realisations. -/
noncomputable def realisation (i : Feed I) (ħ : ℝ) : L2 I ≃ₗᵢ[ℂ] L2 I :=
  (scaling two_ne_zero).trans
    (Lp.circleMul (Circle.exp.comp ((2 * Real.pi * ħ)⁻¹ • gaugeForm i)))

/-- The operator between the two realisations, almost everywhere. -/
theorem coeFn_realisation (i : Feed I) (ħ : ℝ) {h : L2 I} {f : (I → ℝ) → ℂ}
    (hf : h =ᵐ[volume] f) :
    (realisation i ħ h : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      (Circle.exp ((2 * Real.pi * ħ)⁻¹ * gaugeForm i a) : ℂ) *
        ((√|2 ^ Fintype.card I| : ℂ) * f ((2 : ℝ) • a)) := by
  filter_upwards [Lp.coeFn_circleMul_apply (Circle.exp.comp ((2 * Real.pi * ħ)⁻¹ • gaugeForm i))
    (scaling two_ne_zero h), coeFn_scaling two_ne_zero hf] with a h1 h2
  exact h1.trans (congrArg _ h2)

variable [DecidableEq I]

/-- A shift of one variable adds a linear form to the quadratic form. -/
theorem gaugeForm_add_single (i : Feed I) (k : I) (r : ℝ) (a : I → ℝ) :
    gaugeForm i (a + Pi.single k r) =
      gaugeForm i a + 2 * r * (i.d k * ∑ j, |(i.ε k j : ℝ)| * a j) := by
  let M : Matrix I I ℝ := .of fun p r => i.d p * |(i.ε p r : ℝ)|
  have hM (b : I → ℝ) : gaugeForm i b = b ⬝ᵥ M.mulVec b := by
    simp only [gaugeForm, ContinuousMap.coe_mk, dotProduct, Matrix.mulVec, Finset.mul_sum, M,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  have hsymm : M.transpose = M := by
    ext p r
    have h := congrArg (fun x : ℤ => |(x : ℝ)|) (i.skew r p)
    simp only [Int.cast_mul, Int.cast_neg, abs_mul, abs_neg] at h
    rw [abs_of_pos (by exact_mod_cast i.d_pos p : (0 : ℝ) < i.d p),
      abs_of_pos (by exact_mod_cast i.d_pos r : (0 : ℝ) < i.d r)] at h
    simp only [M, Matrix.transpose_apply, Matrix.of_apply]
    linarith
  have hk : M k k = 0 := by
    have h : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
    simp [M, h]
  have hMa : M.mulVec a k = i.d k * ∑ j, |(i.ε k j : ℝ)| * a j := by
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have h1 : a ⬝ᵥ M.mulVec (Pi.single k r) = r * M.mulVec a k := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_single, mul_comm]
  have h2 : M.mulVec (Pi.single k r) k = 0 := by simp [hk]
  rw [hM, hM, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1,
    single_dotProduct, single_dotProduct, h2, hMa]
  ring

/-- The functions of the operator `2πiħ_k ∂/∂a_k - ∑ w_j a_j` in one realisation are those of the
operator `πiħ_k ∂/∂a_k - φ` in the other, where `2 ∑ w_j a_j = ∑ |ε_kj| a_j + φ`. -/
theorem functionalCalculus_realisation (i : Feed I) {ħ : ℝ} (hħ : ħ ≠ 0) (k : I) {w : I → ℤ}
    (hw : w k = 0) {φ : (I → ℝ) →L[ℝ] ℝ}
    (hφ : ∀ a, 2 * ∑ j, (w j : ℝ) * a j = ∑ j, |(i.ε k j : ℝ)| * a j + φ a)
    {U : ℝ → L2 I →L[ℂ] L2 I} (hU : UnitaryGroup U)
    (hUφ : ∀ t, U t = phase ⟨fun a => -t * φ a, by fun_prop⟩ *
      translation (Pi.single k (-t * (Real.pi * (ħ / i.d k)))))
    {Φ : ℝ → C(ℝ, Circle)} {F : ℝ →ᵇ ℂ} (hF : ∀ x, (Φ (ħ / i.d k) x : ℂ) = F x) (h : L2 I) :
    hU.functionalCalculus F (realisation i ħ h) = realisation i ħ (i.dilogOperator ħ Φ k w h) := by
  set v : I → ℝ := Pi.single k (-(2 * Real.pi * (ħ / i.d k))) with hv
  let g : C(I → ℝ, ℝ) :=
    ⟨fun a => -(a k * ∑ j, (w j : ℝ) * a j) / (2 * Real.pi * (ħ / i.d k)), by fun_prop⟩
  let G : L2 I ≃ₗᵢ[ℂ] L2 I := Lp.circleMul (Circle.exp.comp g)
  have hA (t : ℝ) (x : L2 I) :
      realisation i ħ (G (translation (t • v) x)) = U t (realisation i ħ (G x)) := by
    set u : I → ℝ := Pi.single k (-t * (Real.pi * (ħ / i.d k))) with hu
    have huv (a : I → ℝ) : (2 : ℝ) • (a + u) = (2 : ℝ) • a + t • v := by
      rw [smul_add, hu, hv, ← Pi.single_smul, ← Pi.single_smul]
      congr 2
      simp only [smul_eq_mul]
      ring
    refine Lp.ext ?_
    rw [hUφ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    filter_upwards [coeFn_realisation i ħ (h := G (translation (t • v) x))
        ((Lp.coeFn_circleMul_apply _ _).trans ((coeFn_translation (t • v) x).mono fun a ha =>
          congrArg ((Circle.exp (g a) : ℂ) * ·) ha)),
      coeFn_phase ⟨fun a => -t * φ a, by fun_prop⟩ (translation u (realisation i ħ (G x))),
      coeFn_translation u (realisation i ħ (G x)),
      (measurePreserving_add_right volume u).quasiMeasurePreserving.ae_eq_comp
        (coeFn_realisation i ħ (Lp.coeFn_circleMul_apply (Circle.exp.comp g) x))]
      with a h1 h2 h3 h4
    rw [h1, h2, h3]
    refine Eq.trans ?_ (congrArg _ h4).symm
    simp only [Function.comp_apply, huv]
    have hwa (s : ℝ) : ∑ j, (w j : ℝ) * ((2 : ℝ) • a + s • v) j = 2 * ∑ j, (w j : ℝ) * a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_ne j k with rfl | hj
      · simp [hw]
      · simp [hv, hj]
        ring
    have hd : (i.d k : ℝ) ≠ 0 := by exact_mod_cast (i.d_pos k).ne'
    have hg0 (b : I → ℝ) :
        g b = -(b k * ∑ j, (w j : ℝ) * b j) / (2 * Real.pi * (ħ / i.d k)) := rfl
    have hg (s : ℝ) : g ((2 : ℝ) • a + s • v) = g ((2 : ℝ) • a) +
        s * (∑ j, |(i.ε k j : ℝ)| * a j + φ a) := by
      have h0 := hwa 0
      rw [zero_smul, add_zero] at h0
      rw [hg0, hg0, hwa, h0, ← hφ, hv]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      field_simp
      ring
    have hE : (2 * Real.pi * ħ)⁻¹ * gaugeForm i a + g ((2 : ℝ) • a) =
        -t * φ a + (2 * Real.pi * ħ)⁻¹ * gaugeForm i (a + u) + g ((2 : ℝ) • a + t • v) := by
      rw [hu, gaugeForm_add_single, hg]
      field_simp
      ring
    have hC := congrArg (fun r : ℝ => (Circle.exp r : ℂ)) hE
    simp only [Circle.exp_add, Circle.coe_mul] at hC
    change _ = (Circle.exp (-t * φ a) : ℂ) *
      (_ * (_ * ((Circle.exp (g ((2 : ℝ) • a + t • v)) : ℂ) * _)))
    linear_combination (√|2 ^ Fintype.card I| : ℂ) * x ((2 : ℝ) • a + t • v) * hC
  have h1 := functionalCalculus_translation v (F := F) (m := (Φ (ħ / i.d k)).comp
    ⟨fun ξ => -4 * Real.pi ^ 2 * (ħ / i.d k) * WithLp.ofLp ξ k, by fun_prop⟩) (fun ξ => by
      rw [ContinuousMap.comp_apply, hF, hv]
      congr 1
      simp [Pi.single_apply]
      ring) (G.symm h)
  have h2 := (unitaryGroup_translation v).intertwine_calculus hU
    (G.trans (realisation i ħ) : L2 I →L[ℂ] L2 I) hA F (G.symm h)
  rw [← UnitaryGroup.functionalCalculus_eq_calculus, h1,
    ← UnitaryGroup.functionalCalculus_eq_calculus] at h2
  refine Eq.trans (congrArg _ (congrArg _ (G.apply_symm_apply h).symm)) h2.symm

/-- The monomial part of a mutation in logarithms is the same map. -/
theorem logMutatePrime_eq (i : Feed I) (k : I) :
    i.logMutatePrime k = (rationalFeed i).logMutationPrime k := by
  refine LinearMap.ext fun a => congrArg (Function.update a k) (congrArg (· - a k) ?_)
  simp [Feed.alphaMinus, Cluster.RationalFeed.logMonomialMinus, rationalFeed]

/-- The monomial part of the operator of a mutation is a plain pull-back in the other
realisation. -/
theorem mutationPullback_realisation (i : Feed I) (ħ : ℝ) (k : I) (h : L2 I) :
    (rationalFeed i).mutationPullback k (Equiv.refl I) (realisation (i.mutate k) ħ h) =
      realisation i ħ (i.mutationIntertwinerPrime ħ k h) := by
  have hμ := LinearMap.measurePreserving_volume_of_involutive
    ((rationalFeed i).logMutationPrime_involutive k)
  have hK : (i.mutationIntertwinerPrime ħ k h : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      (Circle.exp ((gaugeForm (i.mutate k) ((rationalFeed i).logMutationPrime k a) -
        gaugeForm i a) / 4 / (2 * Real.pi * ħ)) : ℂ) *
        h ((rationalFeed i).logMutationPrime k a) := by
    simp only [← logMutatePrime_eq]
    change (Lp.circleMul _ (Lp.compMeasurableEquiv _ _ h) : (I → ℝ) → ℂ) =ᵐ[volume] _
    refine (Lp.coeFn_circleMul_apply _ _).trans
      ((Lp.coeFn_compMeasurePreserving h _).mono fun a ha => congrArg _ ha)
  refine Lp.ext ?_
  filter_upwards [Cluster.RationalFeed.coeFn_mutationPullback (rationalFeed i) k
      (realisation (i.mutate k) ħ h),
    hμ.quasiMeasurePreserving.ae_eq_comp (coeFn_realisation (i.mutate k) ħ (h := h) .rfl),
    coeFn_realisation i ħ hK] with a h1 h2 h3
  rw [h1, h3]
  refine h2.trans ?_
  rw [Function.comp_apply, map_smul, gaugeForm_smul, gaugeForm_smul]
  set b := (rationalFeed i).logMutationPrime k a
  have hE : (2 * Real.pi * ħ)⁻¹ * gaugeForm (i.mutate k) b = (2 * Real.pi * ħ)⁻¹ * gaugeForm i a +
      (2 ^ 2 * gaugeForm (i.mutate k) b - 2 ^ 2 * gaugeForm i a) / 4 / (2 * Real.pi * ħ) := by ring
  rw [hE, Circle.exp_add, Circle.coe_mul]
  ring

omit [DecidableEq I] in
/-- Twice the positive part is the absolute value plus the number. -/
theorem two_mul_sum_max (e : I → ℤ) (a : I → ℝ) :
    2 * ∑ j, ((max (e j) 0 : ℤ) : ℝ) * a j = ∑ j, |(e j : ℝ)| * a j + ∑ j, (e j : ℝ) * a j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_max, Int.cast_zero, ← max_zero_add_max_neg_zero_eq_abs_self]
  rcases le_total 0 (e j : ℝ) with h | h
  · simp [h]
    ring
  · simp [h]

/-- The quantum dilogarithm of the operator `x_k` in the two realisations. -/
theorem dilogOperator_realisation (i : Feed I) {ħ : ℝ} (hħ : ħ ≠ 0) (k : I) (h : L2 I) :
    ((rationalFeed i).unitaryGroup_xGroup ħ k).functionalCalculus
        (Complex.fockGoncharovPhiLine (ħ / (rationalFeed i).d k)) (realisation i ħ h) =
      realisation i ħ
        (i.dilogOperator ħ Complex.fockGoncharovDilog k (fun j => max (i.ε k j) 0) h) := by
  have h0 : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hd : ((rationalFeed i).d k : ℝ) = i.d k := by simp [rationalFeed]
  refine functionalCalculus_realisation i hħ k (by simp [h0]) (φ := (rationalFeed i).logMonomial k)
    (fun a => ?_) _ (fun t => ?_) (fun x => ?_) h
  · simpa [Cluster.RationalFeed.logMonomial, rationalFeed] using two_mul_sum_max (i.ε k) a
  · rw [Cluster.RationalFeed.xGroup, hd]
  · rw [hd, fockGoncharovDilog_eq_fockGoncharovPhiLine]

/-- The quantum dilogarithm of the operator `x̃_k` in the two realisations. -/
theorem dilogOperator_realisation_opposite (i : Feed I) {ħ : ℝ} (hħ : ħ ≠ 0) (k : I) (h : L2 I) :
    ((rationalFeed i).unitaryGroup_oppositeXGroup ħ k).functionalCalculus
        (Complex.fockGoncharovPhiLine (ħ / (rationalFeed i).d k)) (realisation i ħ h) =
      realisation i ħ
        (i.dilogOperator ħ Complex.fockGoncharovDilog k (fun j => max (-i.ε k j) 0) h) := by
  have h0 : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hd : ((rationalFeed i).d k : ℝ) = i.d k := by simp [rationalFeed]
  refine functionalCalculus_realisation i hħ k (by simp [h0]) (φ := -(rationalFeed i).logMonomial k)
    (fun a => ?_) _ (fun t => ?_) (fun x => ?_) h
  · simpa [Cluster.RationalFeed.logMonomial, rationalFeed] using
      two_mul_sum_max (fun j => -i.ε k j) a
  · rw [Cluster.RationalFeed.oppositeXGroup, hd]
    congr 2
    ext a
    simp
  · rw [hd, fockGoncharovDilog_eq_fockGoncharovPhiLine]

/-- The operator of a mutation in the two realisations. -/
theorem mutationIntertwiner_realisation (i : Feed I) {ħ : ℝ} (hħ : ħ ≠ 0) (k : I) (h : L2 I) :
    (rationalFeed i).mutationIntertwiner ħ k (Equiv.refl I) (realisation (i.mutate k) ħ h) =
      realisation i ħ (i.faddeevMutationIntertwiner ħ k h) := by
  set D := i.dilogOperator ħ Complex.fockGoncharovDilog k fun j => max (-i.ε k j) 0
  set F := Complex.fockGoncharovPhiLine (ħ / (rationalFeed i).d k) with hF
  have h1 : star F * F = 1 := by
    ext x
    rw [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.star_apply, hF,
      ← fockGoncharovDilog_eq_fockGoncharovPhiLine, Complex.star_def, Complex.conj_mul',
      Circle.norm_coe]
    simp
  have h2 (x : L2 I) :
      ((rationalFeed i).unitaryGroup_oppositeXGroup ħ k).functionalCalculus (star F)
        (((rationalFeed i).unitaryGroup_oppositeXGroup ħ k).functionalCalculus F x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, h1, map_one, one_apply_eq_self]
  change UnitaryGroup.functionalCalculus _ F (UnitaryGroup.functionalCalculus _ (star F)
    ((rationalFeed i).mutationPullback k (Equiv.refl I) (realisation (i.mutate k) ħ h))) = _
  rw [mutationPullback_realisation, ← D.apply_symm_apply (i.mutationIntertwinerPrime ħ k h),
    ← dilogOperator_realisation_opposite i hħ, h2]
  exact dilogOperator_realisation i hħ k _

/-- The operator of a mutation for the `X`-space is the operator of the mutation without the quantum
dilogarithm of `x̃_k`. -/
theorem mutationIntertwiner_realisation_x (i : Feed I) {ħ : ℝ} (hħ : ħ ≠ 0) (k : I) (h : L2 I) :
    (rationalFeed i).mutationIntertwiner ħ k (Equiv.refl I) (realisation (i.mutate k) ħ h) =
      ((rationalFeed i).unitaryGroup_oppositeXGroup ħ k).functionalCalculus
        (star (Complex.fockGoncharovPhiLine (ħ / (rationalFeed i).d k)))
        (realisation i ħ (i.faddeevXMutationIntertwiner ħ k h)) := by
  have hc := (rationalFeed i).commute_functionalCalculus ħ k k
    (Complex.fockGoncharovPhiLine (ħ / (rationalFeed i).d k))
    (star (Complex.fockGoncharovPhiLine (ħ / (rationalFeed i).d k)))
  refine (DFunLike.congr_fun hc.eq.symm _).trans ?_
  rw [mul_apply_eq_comp]
  refine congrArg _ (Eq.trans (congrArg _ ?_) (dilogOperator_realisation i hħ k _))
  exact mutationPullback_realisation i ħ k h

end SharedLemmasB
