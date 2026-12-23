/-
The intertwiners of quantum cluster varieties in two realisations.
-/
import Canon.Lemmas.SharedLemmas.Bridges.ClusterIntertwiner.SquareIntegrable
import Canon.Lemmas.Cluster.QuantumIntertwiner.Polygon
import Canon.Skein.Cluster.Ensemble.Seed.Widening.ClusterFeed
import Canon.Skein.Cluster.QuantumEnsemble.Intertwiner

/-!
# The intertwiners of quantum cluster varieties in two realisations

Fock and Goncharov attach a unitary operator to every mutation of a feed and to every feed cluster
transformation. `ClusterAlgebra.Feed.mutationIntertwiner` and
`ClusterAlgebra.Feed.ClusterTransformation.intertwiner` are these operators in the realisation (68)
of the quantum double, the official `Cluster.RationalFeed.mutationIntertwiner` and
`Cluster.quantumIntertwiner` those in the realisation (78). The source calls the realisations
unitarily equivalent. This file gives the equivalence, `changeRealisation i ħ` for a feed `i`, and
shows that it carries the first operators to the second.

The first operators take the quantum dilogarithm as an argument `Φ`; the equality is that at the
dilogarithm `Φ^ħ` of Fock and Goncharov, for every real `ħ`. The second are defined for more feeds,
with rational multipliers and with index sets that change along a transformation. Between feeds with
integral multipliers on one index set they give no further operators.

## Main results

* `SharedLemmas.ClusterIntertwiner.fockGoncharovDilog_eq`: the two dilogarithms are one function.
* `SharedLemmas.ClusterIntertwiner.changeRealisation_mutationIntertwiner`: mutations.
* `SharedLemmas.ClusterIntertwiner.changeRealisation_intertwiner`: feed cluster transformations.
* `SharedLemmas.ClusterIntertwiner.exists_quantumIntertwiner_toFeedPath`: all operators arise.
-/

noncomputable section

open MeasureTheory ClusterAlgebra ClusterAlgebra.Feed
open ClusterAlgebra.Feed.ClusterFeedAgreement
open scoped BoundedContinuousFunction InnerProductSpace

namespace SharedLemmas.ClusterIntertwiner

section QuantumDilogarithm

/-- Faddeev's quantum dilogarithm with the parameter `√ħ`, in the variables of Kashaev. -/
theorem faddeevPhi_sqrt_eq {ħ : ℝ} (hħ : 0 < ħ) (x : ℝ) :
    Complex.faddeevPhi (Real.sqrt ħ) ((x / (2 * Real.pi * Real.sqrt ħ) : ℝ) : ℂ) =
      Complex.faddeevDilog (Real.pi * ħ) (-Complex.I * x) := by
  set b := Real.sqrt ħ
  have hb : 0 < b := Real.sqrt_pos.2 hħ
  have hbb : ħ = b * b := (Real.mul_self_sqrt hħ.le).symm
  have hpb : 0 < Real.pi * b := mul_pos Real.pi_pos hb
  have hz : |((x / (2 * Real.pi * b) : ℝ) : ℂ).im| < (b + b⁻¹) / 2 := by
    rw [Complex.ofReal_im, abs_zero]
    positivity
  have hc : Real.pi * min b b⁻¹ / 2 = Real.pi * b * (min 1 (Real.pi / (Real.pi * ħ)) / 2) := by
    have e : Real.pi / (Real.pi * ħ) = b⁻¹ * b⁻¹ := by
      rw [hbb]
      field_simp
    have e' : b * min 1 (b⁻¹ * b⁻¹) = min b b⁻¹ := by
      rw [mul_min_of_nonneg _ _ hb.le, mul_one, mul_inv_cancel_left₀ hb.ne']
    rw [e, ← e']
    ring
  rw [StateIntegral.faddeevPhi_eq hb hz, Complex.faddeevDilog]
  set c : ℝ := min 1 (Real.pi / (Real.pi * ħ)) / 2
  have h := Measure.integral_comp_mul_left (fun t : ℝ =>
    StateIntegral.phiKernel b ((x / (2 * Real.pi * b) : ℝ) : ℂ)
      (t + (Real.pi * min b b⁻¹ / 2 : ℝ) * Complex.I)) (Real.pi * b)
  rw [abs_of_pos (inv_pos.2 hpb), eq_comm, inv_smul_eq_iff₀ hpb.ne'] at h
  rw [h, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  congr 2 with t
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  set u : ℂ := (t : ℂ) + c * Complex.I with hu
  have hw : ((Real.pi * b * t : ℝ) : ℂ) + (Real.pi * min b b⁻¹ / 2 : ℝ) * Complex.I =
      Real.pi * b * u := by
    rw [hc, hu]
    push_cast
    ring
  rw [hw, StateIntegral.phiKernel,
    show -2 * Complex.I * ((x / (2 * Real.pi * b) : ℝ) : ℂ) * (Real.pi * b * u) =
      -Complex.I * x * u by push_cast; field_simp,
    show (b : ℂ) * (Real.pi * b * u) = ((Real.pi * ħ : ℝ) : ℂ) * u by rw [hbb]; push_cast; ring,
    show (Real.pi : ℂ) * b * u / b = Real.pi * u by field_simp]
  push_cast
  field_simp

/-- The two forms of the quantum dilogarithm of Fock and Goncharov on the line are one function. -/
theorem fockGoncharovDilog_eq (ħ x : ℝ) :
    (Complex.fockGoncharovDilog ħ x : ℂ) = Complex.fockGoncharovPhiLine ħ x := by
  rcases le_or_gt ħ 0 with hħ | hħ
  · simp [Complex.fockGoncharovDilog, not_lt.2 hħ, Complex.fockGoncharovPhiLine,
      Real.sqrt_eq_zero_of_nonpos hħ, Complex.faddeevPhiLine]
  have hb : 0 < Real.sqrt ħ := Real.sqrt_pos.2 hħ
  have h1 : Complex.fockGoncharovPhiLine ħ x =
      star (Complex.faddeevPhi (Real.sqrt ħ) ((x / (2 * Real.pi * Real.sqrt ħ) : ℝ) : ℂ)) := by
    simp [Complex.fockGoncharovPhiLine, Complex.faddeevPhiLine, hb.ne']
  have h2 : (Complex.fockGoncharovDilog ħ x : ℂ) =
      (Complex.faddeevDilog (Real.pi * ħ) (-Complex.I * x))⁻¹ := by
    rw [Complex.fockGoncharovDilog, dif_pos hħ]
    rfl
  rw [h1, h2, ← faddeevPhi_sqrt_eq hħ,
    Complex.inv_eq_conj (StateIntegral.norm_faddeevPhi_real hb _)]
  rfl

end QuantumDilogarithm

section Realisation

variable {I : Type} [Fintype I]

/-- The exponent `∑ d_p |ε_pr| y_p y_r / 8πħ` of the phase by which the realisations (68) and (78)
of a feed differ. -/
def gaugeExponent (i : Feed I) (ħ : ℝ) : C(I → ℝ, ℝ) :=
  ⟨fun y => (∑ p, ∑ r, (i.d p : ℝ) * |(i.ε p r : ℝ)| * y p * y r) / 4 / (2 * Real.pi * ħ),
    by fun_prop⟩

/-- The unitary operator from the realisation (68) of the quantum double of a feed, in the
coordinates `y = 2 a`, to the realisation (78): the multiplication by the exponential of a quadratic
form, followed by the change of scale. -/
def changeRealisation (i : Feed I) (ħ : ℝ) : logFeedL2 I ≃ₗᵢ[ℂ] Schrodinger.L2 I :=
  (Lp.circleMul (Circle.exp.comp (gaugeExponent i ħ))).trans (dilation (Units.mk0 2 two_ne_zero))

/-- The change of realisation, almost everywhere. -/
theorem coeFn_changeRealisation (i : Feed I) (ħ : ℝ) (h : logFeedL2 I) :
    (changeRealisation i ħ h : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      Real.sqrt (2 ^ Fintype.card I) *
        (Circle.exp (gaugeExponent i ħ ((2 : ℝ) • a)) * h ((2 : ℝ) • a)) := by
  filter_upwards [coeFn_dilationIsometry (Units.mk0 2 two_ne_zero)
      (Lp.circleMul (Circle.exp.comp (gaugeExponent i ħ)) h),
    (quasiMeasurePreserving_smul (I := I) (Units.mk0 2 two_ne_zero)).ae
      (Lp.coeFn_circleMul_apply (Circle.exp.comp (gaugeExponent i ħ)) h)] with a h1 h2
  refine Eq.trans h1 ?_
  rw [h2]
  simp

/-- The exponents are natural for relabellings. -/
theorem gaugeExponent_relabel (i : Feed I) (ħ : ℝ) (σ : Equiv.Perm I) (y : I → ℝ) :
    gaugeExponent (i.relabel σ) ħ (y ∘ σ.symm) = gaugeExponent i ħ y := by
  refine congrArg (fun z : ℝ => z / 4 / (2 * Real.pi * ħ)) ((Equiv.sum_comp σ _).symm.trans
    (Finset.sum_congr rfl fun p _ => (Equiv.sum_comp σ _).symm.trans
      (Finset.sum_congr rfl fun r _ => ?_)))
  simp [relabel]

variable [DecidableEq I]

/-- The operator of the monomial part of a mutation in the realisation (68), almost everywhere. -/
theorem coeFn_mutationIntertwinerPrime (i : Feed I) (ħ : ℝ) (k : I) (h : logFeedL2 I) :
    (i.mutationIntertwinerPrime ħ k h : (I → ℝ) → ℂ) =ᵐ[volume] fun y =>
      Circle.exp (gaugeExponent (i.mutate k) ħ (i.logMutatePrime k y) - gaugeExponent i ħ y) *
        h (i.logMutatePrime k y) := by
  set G : C(I → ℝ, Circle) := Circle.exp.comp ((gaugeExponent (i.mutate k) ħ).comp
    ⟨_, (i.logMutatePrime k).continuous_of_finiteDimensional⟩ - gaugeExponent i ħ) with hG
  obtain ⟨e, he, hek, hprime⟩ : ∃ (e : (I → ℝ) ≃ᵐ (I → ℝ))
      (he : MeasurePreserving e volume volume), ⇑e = i.logMutatePrime k ∧
        i.mutationIntertwinerPrime ħ k =
          (Lp.compMeasurableEquiv e he).trans (Lp.circleMul G) := by
    refine ⟨_, _, rfl, congrArg (LinearIsometryEquiv.trans _) (congrArg Lp.circleMul ?_)⟩
    ext y
    simp [hG, gaugeExponent, sub_div]
  filter_upwards [Lp.coeFn_circleMul_apply G (Lp.compMeasurableEquiv e he h),
    Lp.coeFn_compMeasurePreserving h he] with y h1 h2
  rw [hprime]
  refine Eq.trans h1 ?_
  rw [show (Lp.compMeasurableEquiv e he h : (I → ℝ) → ℂ) y = _ from h2, Function.comp_apply, hek]
  rfl

/-- The monomial part of a mutation is the same map of coordinates for both notions of feed. -/
theorem logMutationPrime_toRational (i : Feed I) (k : I) (a : I → ℝ) :
    (toRational i).logMutationPrime k a = i.logMutatePrime k a := by
  funext j
  simp [Cluster.RationalFeed.logMutationPrime, Cluster.RationalFeed.logMonomialMinus, toRational,
    logMutatePrime, alphaMinus]

/-- The change of realisation carries the operator of the monomial part of a mutation to the plain
pull-back. -/
theorem changeRealisation_mutationIntertwinerPrime (i : Feed I) (ħ : ℝ) (k : I)
    (h : logFeedL2 I) :
    changeRealisation i ħ (i.mutationIntertwinerPrime ħ k h) =
      (toRational i).mutationPullback k (Equiv.refl I) (changeRealisation (i.mutate k) ħ h) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_changeRealisation i ħ (i.mutationIntertwinerPrime ħ k h),
    (quasiMeasurePreserving_smul (I := I) (Units.mk0 2 two_ne_zero)).ae
      (coeFn_mutationIntertwinerPrime i ħ k h),
    (toRational i).coeFn_mutationPullback k (changeRealisation (i.mutate k) ħ h),
    (LinearMap.measurePreserving_volume_of_involutive
      ((toRational i).logMutationPrime_involutive k)).quasiMeasurePreserving.ae
        (coeFn_changeRealisation (i.mutate k) ħ h)] with a h1 h2 h3 h4
  rw [Units.val_mk0] at h2
  rw [h1, h2, h3, h4, logMutationPrime_toRational, ← map_smul, ← mul_assoc (Circle.exp _ : ℂ),
    ← Circle.coe_mul, ← Circle.exp_add, add_sub_cancel]

/-- The operator of a relabelling is the same in both realisations. -/
theorem changeRealisation_relabel (i : Feed I) (ħ : ℝ) (σ : Equiv.Perm I) (h : logFeedL2 I) :
    changeRealisation i ħ (ClusterStep.intertwiner ħ Complex.fockGoncharovDilog (.relabel i σ) h) =
      Cluster.relabelling σ (changeRealisation (i.relabel σ) ħ h) := by
  refine Lp.ext ?_
  have hσ := volume_preserving_arrowCongr' σ (.refl ℝ) (.id volume)
  filter_upwards [coeFn_changeRealisation i ħ
      (ClusterStep.intertwiner ħ Complex.fockGoncharovDilog (.relabel i σ) h),
    (quasiMeasurePreserving_smul (I := I) (Units.mk0 2 two_ne_zero)).ae
      (Lp.coeFn_compMeasurePreserving h hσ),
    Cluster.coeFn_relabelling σ (changeRealisation (i.relabel σ) ħ h),
    hσ.quasiMeasurePreserving.ae (coeFn_changeRealisation (i.relabel σ) ħ h)] with a h1 h2 h3 h4
  rw [Units.val_mk0] at h2
  rw [h1, h3]
  refine Eq.trans ?_ h4.symm
  refine Eq.trans (congrArg (fun z : ℂ => ((Real.sqrt (2 ^ Fintype.card I) : ℝ) : ℂ) *
    (Circle.exp (gaugeExponent i ħ ((2 : ℝ) • a)) * z)) h2) ?_
  rw [← gaugeExponent_relabel i ħ σ]
  rfl

end Realisation

section DilogarithmOperator

variable {I : Type} [Fintype I]

/-- The exponent `-y_k ∑ w_j y_j / 2πħ_k` of the phase in a dilogarithm operator of the
realisation (68). -/
def dilogExponent (i : Feed I) (ħ : ℝ) (k : I) (w : I → ℤ) : C(I → ℝ, ℝ) :=
  ⟨fun a => -(a k * ∑ j, (w j : ℝ) * a j) / (2 * Real.pi * (ħ / i.d k)), by fun_prop⟩

variable [DecidableEq I]

/-- A symmetric quadratic form without a term in `y_k ^ 2`, after a change of `y_k`. -/
theorem sum_sum_add_single (D : I → I → ℝ) (hD : ∀ p r, D p r = D r p) {k : I} (hk : D k k = 0)
    (y : I → ℝ) (s : ℝ) :
    ∑ p, ∑ r, D p r * (y + Pi.single k s : I → ℝ) p * (y + Pi.single k s : I → ℝ) r =
      ∑ p, ∑ r, D p r * y p * y r + 2 * s * ∑ r, D k r * y r := by
  have h : ∀ p r, D p r * (y + Pi.single k s : I → ℝ) p * (y + Pi.single k s : I → ℝ) r =
      D p r * y p * y r + (if r = k then D k p * y p * s else 0) +
        (if p = k then s * (D k r * y r) else 0) := fun p r => by
    by_cases hp : p = k <;> by_cases hr : r = k <;> simp [hp, hr, hk, hD _ k] <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [Finset.sum_comm, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The exponents of the phases change by a linear form under the translations in the direction
`k`. -/
theorem exponent_add_single (i : Feed I) {ħ : ℝ} (hħ : ħ ≠ 0) (k : I) {w : I → ℤ}
    (hw : w k = 0) (t : ℝ) (a : I → ℝ) :
    t * ∑ r, (|(i.ε k r : ℝ)| - 2 * w r) * a r +
        (gaugeExponent i ħ + dilogExponent i ħ k w)
          ((2 : ℝ) • (a + Pi.single k (-t * (Real.pi * (ħ / i.d k))))) =
      (gaugeExponent i ħ + dilogExponent i ħ k w) ((2 : ℝ) • a) := by
  have hd : (i.d k : ℝ) ≠ 0 := by exact_mod_cast (i.d_pos k).ne'
  have hε : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hsymm : ∀ p r, (i.d p : ℝ) * |(i.ε p r : ℝ)| = i.d r * |(i.ε r p : ℝ)| := fun p r => by
    have h := congrArg (fun z : ℤ => |(z : ℝ)|) (i.skew p r)
    have h1 : (0 : ℝ) < i.d p := by exact_mod_cast i.d_pos p
    have h2 : (0 : ℝ) < i.d r := by exact_mod_cast i.d_pos r
    simpa [abs_mul, abs_of_pos h1, abs_of_pos h2, mul_comm] using h
  have hQ := sum_sum_add_single (fun p r => (i.d p : ℝ) * |(i.ε p r : ℝ)|) hsymm
    (k := k) (by simp [hε])
  set s := -t * (Real.pi * (ħ / i.d k)) with hs
  have hy : (2 : ℝ) • (a + Pi.single k s) = (2 : ℝ) • a + Pi.single k (2 * s) := by
    rw [smul_add, ← Pi.single_smul, smul_eq_mul]
  have hw' : ∑ j, (w j : ℝ) * ((2 : ℝ) • a + Pi.single k (2 * s) : I → ℝ) j =
      2 * ∑ j, (w j : ℝ) * a j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j k with rfl | hj
    · simp [hw]
    · simp [hj]
      ring
  simp only [ContinuousMap.add_apply, gaugeExponent, dilogExponent, ContinuousMap.coe_mk, hy, hQ,
    hw']
  have h1 : ∑ r, (|(i.ε k r : ℝ)| - 2 * w r) * a r =
      ∑ r, |(i.ε k r : ℝ)| * a r - 2 * ∑ r, (w r : ℝ) * a r := by
    simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have h2 : ∑ r, (i.d k : ℝ) * |(i.ε k r : ℝ)| * ((2 : ℝ) • a) r =
      2 * i.d k * ∑ r, |(i.ε k r : ℝ)| * a r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by simp; ring
  have h3 : ∑ r, (w r : ℝ) * ((2 : ℝ) • a) r = 2 * ∑ r, (w r : ℝ) * a r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by simp; ring
  rw [h1, h2, h3]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, hs]
  field_simp
  ring

/-- The change of realisation carries a dilogarithm operator of the realisation (68) to the
dilogarithm of the generator of a group of phases and translations. -/
theorem changeRealisation_dilogOperator (i : Feed I) (ħ : ℝ) (k : I) {w : I → ℤ}
    (hw : w k = 0) {U : ℝ → Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I} (hU : UnitaryGroup U)
    (hUt : ∀ t, U t = Schrodinger.phase
      ⟨fun a => t * ∑ r, (|(i.ε k r : ℝ)| - 2 * w r) * a r, by fun_prop⟩ *
        Schrodinger.translation (Pi.single k (-t * (Real.pi * (ħ / i.d k)))))
    (h : logFeedL2 I) :
    changeRealisation i ħ (i.dilogOperator ħ Complex.fockGoncharovDilog k w h) =
      hU.functionalCalculus (Complex.fockGoncharovPhiLine (ħ / i.d k))
        (changeRealisation i ħ h) := by
  set g : C(I → ℝ, Circle) := Circle.exp.comp (dilogExponent i ħ k w)
  set S : Schrodinger.L2 I ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ I)) :=
    (changeRealisation i ħ).symm.trans ((Lp.circleMul g).symm.trans (fourierPi I)) with hS
  set ℓ : C(EuclideanSpace ℝ I, ℝ) :=
    ⟨fun ξ => -4 * Real.pi ^ 2 * (ħ / i.d k) * WithLp.ofLp ξ k, by fun_prop⟩ with hℓ
  have e : i.dilogOperator ħ Complex.fockGoncharovDilog k w h =
      Lp.circleMul g ((fourierPi I).symm
        (Lp.circleMul ((Complex.fockGoncharovDilog (ħ / i.d k)).comp ℓ)
          (fourierPi I ((Lp.circleMul g).symm h)))) := rfl
  rcases eq_or_ne ħ 0 with rfl | hħ
  · have h1 : Complex.fockGoncharovDilog (0 / i.d k) = 1 := by
      rw [zero_div, Complex.fockGoncharovDilog, dif_neg (lt_irrefl 0)]
    have h2 : Complex.fockGoncharovPhiLine (0 / i.d k) = 1 := by
      ext x
      rw [← fockGoncharovDilog_eq, h1]
      rfl
    have h3 : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ I)),
        Lp.circleMul ((1 : C(ℝ, Circle)).comp ℓ) f = f := fun f => by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_circleMul_apply ((1 : C(ℝ, Circle)).comp ℓ) f] with x hx
      rw [hx]
      simp
    rw [e, h1, h2, map_one, one_apply_eq_self, h3, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hgroup : ∀ t v, S (U t v) = Lp.circleMul (Circle.exp.comp (t • ℓ)) (S v) := by
    intro t v
    set s : I → ℝ := Pi.single k (-t * (Real.pi * (ħ / i.d k))) with hs
    obtain ⟨h₂, rfl⟩ : ∃ h₂, changeRealisation i ħ (Lp.circleMul g h₂) = v :=
      ⟨(Lp.circleMul g).symm ((changeRealisation i ħ).symm v), by simp⟩
    have key : U t (changeRealisation i ħ (Lp.circleMul g h₂)) =
        changeRealisation i ħ
          (Lp.circleMul g (Schrodinger.translation ((2 : ℝ) • s) h₂)) := by
      rw [hUt, mul_apply_eq_comp]
      refine Lp.ext ?_
      have hq := quasiMeasurePreserving_smul (I := I) (Units.mk0 2 two_ne_zero)
      have ht := (measurePreserving_add_right (volume : Measure (I → ℝ)) s).quasiMeasurePreserving
      filter_upwards [Schrodinger.coeFn_phase
          ⟨fun a => t * ∑ r, (|(i.ε k r : ℝ)| - 2 * w r) * a r, by fun_prop⟩
          (Schrodinger.translation s (changeRealisation i ħ (Lp.circleMul g h₂))),
        Schrodinger.coeFn_translation s (changeRealisation i ħ (Lp.circleMul g h₂)),
        ht.ae (coeFn_changeRealisation i ħ (Lp.circleMul g h₂)),
        ht.ae (hq.ae (Lp.coeFn_circleMul_apply g h₂)),
        coeFn_changeRealisation i ħ (Lp.circleMul g (Schrodinger.translation ((2 : ℝ) • s) h₂)),
        hq.ae (Lp.coeFn_circleMul_apply g (Schrodinger.translation ((2 : ℝ) • s) h₂)),
        hq.ae (Schrodinger.coeFn_translation ((2 : ℝ) • s) h₂)] with a h1 h2 h3 h4 h5 h6 h7
      simp only [Units.val_mk0] at h4 h6 h7
      have e' := congrArg (fun x => (Circle.exp x : ℂ)) (exponent_add_single i hħ k hw t a)
      rw [← hs] at e'
      simp only [ContinuousMap.add_apply, Circle.exp_add, Circle.coe_mul] at e'
      rw [h1, h2, h3, h4, h5, h6, h7, ← smul_add]
      change (Circle.exp (t * ∑ r, (|(i.ε k r : ℝ)| - 2 * w r) * a r) : ℂ) *
        (_ * (_ * ((Circle.exp (dilogExponent i ħ k w ((2 : ℝ) • (a + s))) : ℂ) * _))) =
          _ * (_ * ((Circle.exp (dilogExponent i ħ k w ((2 : ℝ) • a)) : ℂ) * _))
      linear_combination ((Real.sqrt (2 ^ Fintype.card I) : ℝ) : ℂ) * h₂ ((2 : ℝ) • (a + s)) * e'
    rw [key]
    simp only [hS, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [fourierPi_translation]
    refine congrArg (fun m => Lp.circleMul m (fourierPi I h₂)) (congrArg Circle.exp.comp
      (ContinuousMap.ext fun ξ => ?_))
    simp [hs, hℓ, PiLp.inner_apply]
    ring
  refine S.injective ?_
  rw [functionalCalculus_eq_circleMul hU S ℓ hgroup (Complex.fockGoncharovDilog (ħ / i.d k)) _
    fun x => (fockGoncharovDilog_eq _ x).symm]
  simp only [hS, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [e, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **The two intertwiners of a mutation agree.** The operator of the realisation (68) is that of
the realisation (78), between the changes of realisation of the two feeds. -/
theorem changeRealisation_mutationIntertwiner (i : Feed I) (ħ : ℝ) (k : I) (h : logFeedL2 I) :
    changeRealisation i ħ (i.mutationIntertwiner ħ Complex.fockGoncharovDilog k h) =
      (toRational i).mutationIntertwiner ħ k (Equiv.refl I)
        (changeRealisation (i.mutate k) ħ h) := by
  have hε : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hd : ((toRational i).d k : ℝ) = i.d k := by simp [toRational]
  have habs : ∀ x : ℤ, |(x : ℝ)| - 2 * ((max x 0 : ℤ) : ℝ) = -x ∧
      |(x : ℝ)| - 2 * ((max (-x) 0 : ℤ) : ℝ) = x := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), abs_of_nonneg (by exact_mod_cast hx)]
      constructor <;> push_cast <;> ring
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx), abs_of_nonpos (by exact_mod_cast hx)]
      constructor <;> push_cast <;> ring
  have hx := changeRealisation_dilogOperator i ħ k (w := fun j => max (i.ε k j) 0)
    (by simp [hε]) ((toRational i).unitaryGroup_xGroup ħ k) fun t => by
      rw [Cluster.RationalFeed.xGroup, hd]
      congr 2
      ext a
      simp only [ContinuousMap.coe_mk, (habs _).1, Cluster.RationalFeed.logMonomial, toRational]
      simp
  have hy := changeRealisation_dilogOperator i ħ k (w := fun j => max (-i.ε k j) 0)
    (by simp [hε]) ((toRational i).unitaryGroup_oppositeXGroup ħ k) fun t => by
      rw [Cluster.RationalFeed.oppositeXGroup, hd]
      congr 2
      ext a
      simp only [ContinuousMap.coe_mk, (habs _).2, Cluster.RationalFeed.logMonomial, toRational]
      simp
  rw [Cluster.RationalFeed.mutationIntertwiner, ContinuousLinearMap.comp_apply,
    Cluster.RationalFeed.dilogFactor, mul_apply_eq_comp,
    ← changeRealisation_mutationIntertwinerPrime, hd]
  set Φ := Complex.fockGoncharovPhiLine (ħ / i.d k)
  have hΦ : star Φ * Φ = 1 := by
    ext x
    rw [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.star_apply,
      ← fockGoncharovDilog_eq]
    exact (Complex.conj_mul' _).trans (by rw [Circle.norm_coe, Complex.ofReal_one, one_pow]; rfl)
  obtain ⟨h', hh'⟩ := (i.dilogOperator ħ Complex.fockGoncharovDilog k
    fun j => max (-i.ε k j) 0).surjective (i.mutationIntertwinerPrime ħ k h)
  rw [← hh', hy, ← mul_apply_eq_comp (UnitaryGroup.functionalCalculus _ (star Φ)), ← map_mul, hΦ,
    map_one, one_apply_eq_self, ← hx]
  congr 1
  simp only [mutationIntertwiner, LinearIsometryEquiv.trans_apply, ← hh',
    LinearIsometryEquiv.symm_apply_apply]

end DilogarithmOperator

section Transformations

attribute [local instance] FintypeCat.fintype

variable {I : FintypeCat.{0}} [inst : DecidableEq I]

/-- An elementary feed cluster transformation as a letter between feeds with rational
multipliers: a mutation has the identity bijection. -/
def toFeedStep : {i j : Feed I} → i.ClusterStep j →
    Cluster.FeedStep ⟨I, toRational i⟩ ⟨I, toRational j⟩
  | _, _, .mutate i k => .inr ⟨(k, Equiv.refl I), by
      rw [toRational_mutate]
      exact (toRational i).isMutation_mutation k⟩
  | _, _, .relabel i σ => .inl ⟨σ, isRelabelling_relabel i σ⟩

/-- A feed cluster transformation as one between feeds with rational multipliers. -/
def toFeedPath {i : Feed I} : {j : Feed I} → i.ClusterTransformation j →
    Quiver.Path (V := Cluster.IndexedFeed.{0}) ⟨I, toRational i⟩ ⟨I, toRational j⟩
  | _, .nil => .nil
  | _, .cons c e => .cons (toFeedPath c) (toFeedStep (I := I) e)

/-- The operator of a mutation as a letter. -/
theorem intertwiner_toFeedStep_mutate (ħ : ℝ) (i : Feed I) (k : I) :
    Cluster.FeedStep.intertwiner ħ (toFeedStep (.mutate i k)) =
      (toRational i).mutationIntertwiner ħ k (Equiv.refl I) := by
  rw [toFeedStep, Cluster.intertwiner_inr,
    Subsingleton.elim (fun a b : I => Classical.propDecidable (a = b)) inst]

/-- The two operators of an elementary feed cluster transformation agree. -/
theorem changeRealisation_step (ħ : ℝ) {i j : Feed I} (e : i.ClusterStep j) (h : logFeedL2 I) :
    changeRealisation i ħ (ClusterStep.intertwiner ħ Complex.fockGoncharovDilog e h) =
      Cluster.FeedStep.intertwiner ħ (toFeedStep e) (changeRealisation j ħ h) := by
  cases e with
  | mutate k =>
    rw [intertwiner_toFeedStep_mutate]
    exact changeRealisation_mutationIntertwiner i ħ k h
  | relabel σ => exact changeRealisation_relabel i ħ σ h

/-- **The two intertwiners of a feed cluster transformation agree.** The operator of the
realisation (68) is that of the realisation (78), between the changes of realisation of the first
and the last feed. -/
theorem changeRealisation_intertwiner (ħ : ℝ) {i j : Feed I} (c : i.ClusterTransformation j)
    (h : logFeedL2 I) :
    changeRealisation i ħ (c.intertwiner ħ Complex.fockGoncharovDilog h) =
      Cluster.quantumIntertwiner ħ (toFeedPath c) (changeRealisation j ħ h) := by
  revert h
  induction c with
  | nil => exact fun _ => rfl
  | cons c e ih =>
    exact fun h => (ih _).trans (congrArg (Cluster.quantumIntertwiner ħ (toFeedPath c))
      (changeRealisation_step ħ e h))

/-- Every feed cluster transformation from a feed with integral multipliers has, up to a
relabelling, the operator of one whose feeds all have the same index set. -/
theorem exists_toFeedPath_relabelling (ħ : ℝ) {i : Feed I} {g : Cluster.IndexedFeed.{0}}
    (p : Quiver.Path (V := Cluster.IndexedFeed.{0}) ⟨I, toRational i⟩ g) :
    ∃ (i' : Feed I) (c : i.ClusterTransformation i') (e : I ≃ g.1),
      (toRational i').IsIsomorphism g.2 e ∧
        Cluster.quantumIntertwiner ħ p =
          Cluster.quantumIntertwiner ħ (toFeedPath c) ∘L Cluster.relabelling e := by
  classical
  induction p with
  | nil =>
    refine ⟨i, .nil, Equiv.refl I, ⟨fun _ _ => rfl, fun _ => rfl⟩, ?_⟩
    rw [Cluster.relabelling_refl]
    rfl
  | @cons g g' p l ih =>
    obtain ⟨i', c, e, he, hp⟩ := ih
    rcases l with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
    · refine ⟨i', c, e.trans σ, ⟨fun a b => (hσ.1 _ _).trans (he.1 a b),
        fun a => (hσ.2 _).trans (he.2 a)⟩, ?_⟩
      rw [Cluster.relabelling_trans]
      exact congrArg (· ∘L Cluster.relabelling σ) hp
    · refine ⟨i'.mutate (e.symm k), .cons c (.mutate i' (e.symm k)), e.trans μ, ?_, ?_⟩
      · rw [toRational_mutate]
        have h := isRelabelling_mutation he (e.symm k)
        rw [e.apply_symm_apply] at h
        exact ⟨fun a b => (hμ.exchange_eq _ _).trans (h.1 a b), fun a => (hμ.1 _).trans (he.2 a)⟩
      · have hn := Cluster.RationalFeed.relabelling_comp_mutationIntertwiner e he.1 he.2 ħ
          (e.symm k)
        rw [e.apply_symm_apply] at hn
        have h1 : Cluster.quantumIntertwiner ħ (toFeedPath (.cons c (.mutate i' (e.symm k)))) =
            Cluster.quantumIntertwiner ħ (toFeedPath c) ∘L
              (toRational i').mutationIntertwiner ħ (e.symm k) (Equiv.refl I) :=
          congrArg (Cluster.quantumIntertwiner ħ (toFeedPath c) ∘L ·)
            (intertwiner_toFeedStep_mutate ħ i' (e.symm k))
        have h2 : Cluster.quantumIntertwiner ħ (p.cons (Sum.inr ⟨(k, μ), hμ⟩)) =
            Cluster.quantumIntertwiner ħ p ∘L g.2.mutationIntertwiner ħ k μ := rfl
        rw [h1, h2, hp, Cluster.relabelling_trans,
          Cluster.RationalFeed.mutationIntertwiner_eq_comp _ _ _ μ]
        exact ContinuousLinearMap.ext fun h => congrArg
          (Cluster.quantumIntertwiner ħ (toFeedPath c))
            (DFunLike.congr_fun hn (Cluster.relabelling μ h))

/-- **Between feeds with integral multipliers on one index set all intertwiners are of both
kinds.** -/
theorem exists_quantumIntertwiner_toFeedPath (ħ : ℝ) {i j : Feed I}
    (p : Quiver.Path (V := Cluster.IndexedFeed.{0}) ⟨I, toRational i⟩ ⟨I, toRational j⟩) :
    ∃ c : i.ClusterTransformation j,
      Cluster.quantumIntertwiner ħ p = Cluster.quantumIntertwiner ħ (toFeedPath c) := by
  obtain ⟨i', c, (e : I ≃ I), he, hp⟩ := exists_toFeedPath_relabelling ħ p
  obtain rfl : i'.relabel e = j := toRational_injective (Cluster.RationalFeed.ext
    (Matrix.ext fun a b => by
      simpa [toRational, relabel] using (he.1 (e.symm a) (e.symm b)).symm)
    (funext fun a => by simpa [toRational, relabel] using (he.2 (e.symm a)).symm))
  exact ⟨.cons c (.relabel i' e), hp⟩

end Transformations

end SharedLemmas.ClusterIntertwiner
