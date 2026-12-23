/-
The equivariant signature of the complex projective plane over the infinite cyclic group.
-/
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.TopManifold.ProjectivePlaneEquivariantSignature
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The equivariant signature of the projective plane over the integers

With the constant edge cochain the intersection form of the projective plane over a group is that
over the trivial group with coefficients in the group algebra: a matrix `κ adj(vᵢ) vⱼ` of rank
one.  Over the infinite cyclic group its spectral measure is computed on the circle, and its
signature is the ordinary one.

## Main results

* `GroupRing.isL2Signature_smul_adjointElement_mul`: the signature of a positive matrix of rank
  one over the Laurent polynomials.
* `Kirby.ProjectivePlane.exists_isEquivariantL2Signature_cyclic`: on a fundamental cycle the
  signatures over the integers and over the trivial group are both `1`.
-/

open scoped Manifold ContDiff ComplexConjugate
open CategoryTheory Simplicial Opposite Set Module AlgebraicTopology MeasureTheory

noncomputable section

namespace GroupRing

/-- The value of a Laurent polynomial at `exp (i θ)`. -/
private def circleEval (θ : ℝ) : MonoidAlgebra ℂ (Multiplicative ℤ) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ)
    { toFun := fun k => Complex.exp ((Multiplicative.toAdd k : ℤ) * θ * Complex.I)
      map_one' := by simp
      map_mul' := fun a b => by rw [← Complex.exp_add]; push_cast [toAdd_mul]; ring_nf }

private theorem circleEval_single (θ : ℝ) (k : Multiplicative ℤ) (c : ℂ) :
    circleEval θ (MonoidAlgebra.single k c) =
      c * Complex.exp ((Multiplicative.toAdd k : ℤ) * θ * Complex.I) := by
  simp [circleEval]

private theorem continuous_circleEval (r : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    Continuous fun θ => circleEval θ r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simpa using continuous_const
  | add f g hf hg => simpa using hf.fun_add hg
  | single k c => simp only [circleEval_single]; fun_prop

/-- The mean value on the circle is the constant coefficient. -/
private theorem integral_circleEval (r : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    ∫ θ in -Real.pi..Real.pi, circleEval θ r = 2 * Real.pi * r.coeff 1 := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add]
    rw [intervalIntegral.integral_add ((continuous_circleEval f).intervalIntegrable _ _)
      ((continuous_circleEval g).intervalIntegrable _ _), hf, hg]
    simp [mul_add]
  | single k c =>
    simp only [circleEval_single]
    rw [intervalIntegral.integral_const_mul]
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective k
    simp only [toAdd_ofAdd]
    rcases eq_or_ne m 0 with rfl | hm
    · simp; ring
    · have hne : Multiplicative.ofAdd m ≠ 1 := by simpa using hm
      have h : ((m : ℂ) * Complex.I) ≠ 0 := by simp [hm]
      simp only [mul_right_comm (m : ℂ) _ Complex.I]
      rw [integral_exp_mul_complex h]
      have he : Complex.exp ((m : ℂ) * Complex.I * (Real.pi : ℝ)) =
          Complex.exp ((m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) :=
        Complex.exp_eq_exp_iff_exists_int.2 ⟨m, by push_cast; ring⟩
      simp [he, hne.symm]

private theorem circleEval_adjointElement (θ : ℝ) (r : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    circleEval θ (adjointElement r) = conj (circleEval θ r) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp [adjointElement]
  | add f g hf hg =>
    rw [show adjointElement (f + g) = adjointElement f + adjointElement g from
      Finsupp.sum_add_index' (by simp) (by simp), map_add, map_add, hf, hg, map_add]
  | single k c =>
    rw [show adjointElement (MonoidAlgebra.single k c) = MonoidAlgebra.single k⁻¹ (conj c) by
      simp [adjointElement]]
    simp [circleEval_single, ← Complex.exp_conj, mul_comm, mul_left_comm]

/-- The matrix `κ adj(vᵢ) vⱼ` over the Laurent polynomials, for `κ > 0` and one of the `vᵢ` equal
to `1`, has `L²`-signature `1`. -/
theorem isL2Signature_smul_adjointElement_mul {k : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (v : Fin k → MonoidAlgebra ℂ (Multiplicative ℤ)) {i₀ : Fin k} (h₀ : v i₀ = 1) :
    IsL2Signature (fun i j => κ • (adjointElement (v i) * v j) :
      Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ (Multiplicative ℤ))) 1 := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos i₀)
  set A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ (Multiplicative ℤ)) :=
    fun i j => κ • (adjointElement (v i) * v j)
  set w : MonoidAlgebra ℂ (Multiplicative ℤ) := ∑ i, A i i with hw
  have hpow : ∀ n : ℕ, ∀ i j, (A ^ (n + 1)) i j = w ^ n * A i j := by
    intro n
    induction n with
    | zero => intro i j; simp
    | succ n ih =>
      intro i j
      rw [pow_succ A (n + 1), Matrix.mul_apply, pow_succ w n, mul_assoc, hw, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ih, mul_assoc]
      simp only [A, smul_mul_assoc, mul_smul_comm]
      congr 3
      ring
  let W : ℝ → ℝ := fun θ => κ * ∑ i, Complex.normSq (circleEval θ (v i))
  have hW : ∀ θ, circleEval θ w = (W θ : ℂ) := by
    intro θ
    simp only [hw, A, map_sum, W, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AlgHom.map_smul_of_tower, map_mul, circleEval_adjointElement,
      Complex.normSq_eq_conj_mul_self,
      Complex.real_smul]
  have hWc : Continuous W := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    Complex.continuous_normSq.comp (continuous_circleEval (v i)))
  have hW0 : ∀ θ, 0 < W θ := fun θ => mul_pos hκ (Finset.sum_pos'
    (fun i _ => Complex.normSq_nonneg _) ⟨i₀, Finset.mem_univ _, by simp [h₀]⟩)
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).bddAbove_image hWc.continuousOn
  let ν : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  let ρ : Measure ℝ := ENNReal.ofReal (1 / (2 * Real.pi)) • ν.map W
  have hpi := Real.pi_pos
  have hq : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have hρS : ∀ S : Set ℝ, MeasurableSet S → ρ S = ENNReal.ofReal (1 / (2 * Real.pi)) *
      volume (W ⁻¹' S ∩ Ioc (-Real.pi) Real.pi) := fun S hS => by
    rw [Measure.smul_apply, Measure.map_apply hWc.measurable hS,
      Measure.restrict_apply (hWc.measurable hS), smul_eq_mul]
  have hin : ∀ S : Set ℝ, MeasurableSet S → (∀ θ ∈ Icc (-Real.pi) Real.pi, W θ ∉ S) →
      ρ S = 0 := fun S hS h => by
    rw [hρS S hS, show W ⁻¹' S ∩ Ioc (-Real.pi) Real.pi = ∅ from
      eq_empty_of_forall_notMem fun θ hθ => h θ (Ioc_subset_Icc_self hθ.2) hθ.1]
    simp
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have : IsFiniteMeasure ρ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal ((k : ℝ) - 1) • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ⟨fun i j => ?_, ρ + ENNReal.ofReal ((k : ℝ) - 1) • Measure.dirac 0, inferInstance,
    ⟨max R 0, ?_⟩, fun n => ?_, ?_⟩
  · have hsum : ∀ r s : MonoidAlgebra ℂ (Multiplicative ℤ), (∀ θ, circleEval θ r = circleEval θ s) →
        r.coeff 1 = s.coeff 1 := fun r s h => by
      have := (integral_circleEval r).symm.trans
        ((intervalIntegral.integral_congr fun θ _ => h θ).trans (integral_circleEval s))
      exact mul_left_cancel₀ (by simp [Real.pi_ne_zero]) this
    ext g
    have e : ∀ r : MonoidAlgebra ℂ (Multiplicative ℤ),
        r.coeff g = (MonoidAlgebra.single g⁻¹ 1 * r).coeff 1 := fun r => by simp
    rw [e (A i j), e (adjointElement (A j i))]
    refine hsum _ _ fun θ => ?_
    simp only [map_mul, circleEval_adjointElement, A, AlgHom.map_smul_of_tower, Complex.real_smul,
      Complex.conj_ofReal, Complex.conj_conj]
    ring
  · refine le_antisymm ?_ zero_le
    rw [Measure.add_apply, hin _ measurableSet_Icc.compl fun θ hθ h => h
      ⟨le_trans (by simp) (hW0 θ).le, le_trans (hR ⟨θ, hθ, rfl⟩) (le_max_left _ _)⟩]
    simp
  · have hint : Integrable (fun x : ℝ => x ^ n) ρ := by
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      rw [integrable_map_measure (by fun_prop) hWc.aemeasurable]
      exact ((hWc.pow n).intervalIntegrable (-Real.pi) Real.pi).1
    have hmom : ((∫ x, x ^ n ∂ρ : ℝ) : ℂ) = (w ^ n).coeff 1 := by
      have h := integral_circleEval (w ^ n)
      simp only [map_pow, hW, ← Complex.ofReal_pow] at h
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by linarith)] at h
      rw [integral_smul_measure, integral_map hWc.aemeasurable (by fun_prop),
        ENNReal.toReal_ofReal hq, smul_eq_mul, Complex.ofReal_mul, h]
      push_cast
      field_simp
    rw [integral_add_measure hint ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      Complex.ofReal_add, hmom, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (sub_nonneg.2 (by exact_mod_cast hk))]
    cases n with
    | zero => simp [powerTrace, MonoidAlgebra.one_def]
    | succ m =>
      simp only [powerTrace, hpow, zero_pow (Nat.succ_ne_zero m), smul_zero, Complex.ofReal_zero,
        add_zero]
      rw [pow_succ, ← Finset.mul_sum]
  · have h1 : ρ (Ioi 0) = 1 := by
      rw [hρS _ measurableSet_Ioi, show W ⁻¹' Ioi 0 ∩ Ioc (-Real.pi) Real.pi =
        Ioc (-Real.pi) Real.pi from inter_eq_right.2 fun θ _ => hW0 θ, Real.volume_Ioc,
        ← ENNReal.ofReal_mul hq]
      rw [show (1 / (2 * Real.pi)) * (Real.pi - -Real.pi) = 1 by field_simp; ring,
        ENNReal.ofReal_one]
    have h2 : ρ (Iio 0) = 0 := hin _ measurableSet_Iio fun θ _ => not_lt.2 (hW0 θ).le
    simp [h1, h2, Measure.dirac_apply' _ measurableSet_Ioi,
      Measure.dirac_apply' _ measurableSet_Iio]

end GroupRing

namespace Kirby.ProjectivePlane

open TopManifold TopManifold.IsEquivariantL2Signature

/-- The infinite cyclic group is poly-torsion-free abelian. -/
theorem isPolyTorsionFreeAbelian_cyclic : Group.IsPolyTorsionFreeAbelian (Multiplicative ℤ) := by
  refine ⟨1, fun i => if i = 0 then ⊤ else ⊥, rfl, by simp, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  refine ⟨by simp, fun x _ y _ => ?_, fun x _ n hn hx => ?_⟩
  · simp only [zero_add, one_ne_zero, if_false, Subgroup.mem_bot]
    rw [mul_comm x y, mul_assoc, mul_assoc]
    simp
  · simp only [zero_add, one_ne_zero, if_false, Subgroup.mem_bot] at hx ⊢
    have h : (n : ℤ) * x.toAdd = 0 := by simpa using congrArg Multiplicative.toAdd hx
    exact Multiplicative.toAdd.injective
      (by simpa using (mul_eq_zero.1 h).resolve_left (by omega))

/-- **The signatures of the projective plane over the integers and over the trivial group
agree.**  With the constant edge cochain both are `1`. -/
theorem exists_isEquivariantL2Signature_cyclic :
    ∃ z : singularChain ProjectivePlane 4, Manifold.IsFundamentalCycle orientation (n := 4) z ∧
      IsEquivariantL2Signature (fun _ => (1 : Multiplicative ℤ)) z 1 ∧
      IsEquivariantL2Signature (fun _ => (1 : Unit)) z 1 := by
  obtain ⟨o, μ, z, a, hμ, hz4, ha, haμ, hκ⟩ := exists_isFundamentalCycle_square_pos
  have hzc : singularChainBoundary ProjectivePlane 4 z = 0 := hz4.boundary_eq_zero
  set g := singularChainPush 2 (line isLinePair_infinity) μ
  let φ₀ : Fin 1 → singularCochain ProjectivePlane (MonoidAlgebra ℂ (Multiplicative ℤ)) 2 :=
    fun _ σ => MonoidAlgebra.single 1 (a σ : ℂ)
  let S : ℝ →+ MonoidAlgebra ℂ (Multiplicative ℤ) :=
    { toFun := fun r => MonoidAlgebra.single 1 (r : ℂ)
      map_zero' := by simp
      map_add' := fun r s => by simp }
  have hφ₀ : ∀ i, φ₀ i ∈ equivariantCocycles (fun _ => (1 : Multiplicative ℤ))
      (boundary 4 ProjectivePlane) := by
    refine fun i => ⟨?_, funext fun σ => ?_⟩
    · show φ₀ i ∈ relativeCochains ℤ _ _ _ 2
      rw [boundary_eq_empty_of_chartedSpace]
      exact mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
    · have h := congrArg S (congrFun ha σ)
      simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_sum,
        map_zsmul, map_zero] at h
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul] at h
      simp only [equivariantCoboundary, edgeValue, ← MonoidAlgebra.one_def, one_mul, Pi.zero_apply]
      exact h
  refine ⟨z, hz4, ⟨isPolyTorsionFreeAbelian_cyclic, 1, φ₀, hφ₀, fun l ψ hψ => ?_⟩,
    isEquivariantL2Signature_unit_one hμ hzc ha haμ hκ⟩
  have hco : ∀ i, equivariantCoboundary (fun _ => (1 : Multiplicative ℤ))
      (Fin.append φ₀ ψ i) = 0 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa using (hφ₀ i).2
    | right i => simpa using (hψ i).2
  rw [show (fun i j => equivariantPairing (fun _ => (1 : Multiplicative ℤ)) z
      (Fin.append φ₀ ψ i) (Fin.append φ₀ ψ j)) = _ from
    funext fun i => funext fun j => equivariantPairing_one hμ hzc ha haμ (hco i) (hco j)]
  refine GroupRing.isL2Signature_smul_adjointElement_mul hκ
    (fun i => Finsupp.linearCombination ℤ (Fin.append φ₀ ψ i) g) (i₀ := Fin.castAdd l 0) ?_
  rw [Fin.append_left, show φ₀ 0 = ⇑S ∘ a from rfl,
    linearCombination_comp_addMonoidHom, haμ]
  simp [S, MonoidAlgebra.one_def]

end Kirby.ProjectivePlane
