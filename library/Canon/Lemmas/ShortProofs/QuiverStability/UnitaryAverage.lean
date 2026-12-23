/-
Averaging a polynomial over the unitary changes of basis.
-/
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.ShortProofs.QuiverStability.UnitCombination
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Averaging over unitary bases

Weighting a polynomial by a power of `∏ det ^ (-θ)` and integrating it over the unitary changes
of basis gives a polynomial that these changes multiply by the inverse power.  Applied to the
polynomial that is one along the orbit of a representation that is not destabilised, some
average is nonzero there and vanishes at all destabilised representations.

## Main results

* `ShortProofs.QuiverStability.exists_unitary_semiInvariant`.
-/

noncomputable section

universe u v

namespace ShortProofs.QuiverStability

open QuantumGroup SourceTargetQuiver Matrix MvPolynomial MeasureTheory

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- Unitary matrices at the vertices. -/
abbrev UnitaryBases (Q : SourceTargetQuiver.{u, v}) (d : Q.I₀ → ℕ) : Type _ :=
  ∀ v, Matrix.unitaryGroup (Fin (d v)) ℂ

/-- Unitary matrices as invertible matrices. -/
def unitaryUnits (k : UnitaryBases Q d) : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ :=
  fun v => Unitary.toUnits (k v)

theorem unitaryUnits_mul (k k' : UnitaryBases Q d) :
    unitaryUnits (k * k') = fun v => unitaryUnits k v * unitaryUnits k' v :=
  funext fun _ => map_mul _ _ _

theorem continuous_unitaryUnits (v : Q.I₀) :
    Continuous fun k : UnitaryBases Q d => (unitaryUnits k v : Matrix (Fin (d v)) (Fin (d v)) ℂ) :=
  continuous_subtype_val.comp (continuous_apply v)

theorem continuous_unitaryUnits_inv (v : Q.I₀) :
    Continuous fun k : UnitaryBases Q d =>
      (((unitaryUnits k v)⁻¹ : (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) :
        Matrix (Fin (d v)) (Fin (d v)) ℂ) :=
  (continuous_subtype_val.comp (continuous_apply v)).star

theorem continuous_changeBasis_unitary (y : Q.Entry d → ℂ) :
    Continuous fun k : UnitaryBases Q d => changeBasis (unitaryUnits k) y :=
  continuous_pi fun e => (((continuous_unitaryUnits _).matrix_mul continuous_const).matrix_mul
    (continuous_unitaryUnits_inv _)).matrix_elem e.2.1 e.2.2

variable [Fintype Q.I₀]

theorem continuous_weightUnit (θ : Q.I₀ → ℤ) :
    Continuous fun k : UnitaryBases Q d => (weightUnit θ (unitaryUnits k) : ℂ) := by
  simp only [weightUnit, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  exact continuous_finsetProd _ fun v _ => (continuous_unitaryUnits v).matrix_det.zpow₀ _
    fun k => Or.inl ((Matrix.isUnit_iff_isUnit_det _).1 (unitaryUnits k v).isUnit).ne_zero

theorem weightUnit_mul {R : Type*} [CommRing R] (θ : Q.I₀ → ℤ)
    (g h : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ) :
    weightUnit θ (fun v => g v * h v) = weightUnit θ g * weightUnit θ h := by
  simp only [weightUnit, map_mul, mul_zpow, Finset.prod_mul_distrib]

variable [Fintype Q.I₁]

omit [Fintype Q.I₀] in
/-- Integrating a weighted change of basis of a polynomial over unitary matrices gives a
polynomial. -/
theorem exists_eval_eq_integral [MeasurableSpace (UnitaryBases Q d)]
    [BorelSpace (UnitaryBases Q d)] [CompactSpace (UnitaryBases Q d)]
    (μ : Measure (UnitaryBases Q d)) [IsFiniteMeasure μ] (w : C(UnitaryBases Q d, ℂ))
    (P : MvPolynomial (Q.Entry d) ℂ) :
    ∃ f : MvPolynomial (Q.Entry d) ℂ, ∀ y,
      eval y f = ∫ k, w k * eval (changeBasis (unitaryUnits k) y) P ∂μ := by
  classical
  let U : VertexMatrices Q d (MvPolynomial (Q.Entry d) C(UnitaryBases Q d, ℂ)) := fun v =>
    Matrix.of fun i j => C ⟨fun k => (unitaryUnits k v).val i j,
      (continuous_unitaryUnits v).matrix_elem i j⟩
  let U' : VertexMatrices Q d (MvPolynomial (Q.Entry d) C(UnitaryBases Q d, ℂ)) := fun v =>
    Matrix.of fun i j => C ⟨fun k => ((unitaryUnits k v)⁻¹).val i j,
      (continuous_unitaryUnits_inv v).matrix_elem i j⟩
  let G := C w * aeval (conjugate U U' X) P
  refine ⟨∑ m ∈ G.support, monomial m (∫ k, G.coeff m k ∂μ), fun y => ?_⟩
  have hG : ∀ k, ∑ m ∈ G.support, G.coeff m k * m.prod (fun e n => y e ^ n) =
      w k * eval (changeBasis (unitaryUnits k) y) P := by
    intro k
    let ε : MvPolynomial (Q.Entry d) C(UnitaryBases Q d, ℂ) →ₐ[ℂ] ℂ :=
      (aeval y).comp (mapAlgHom (ContinuousMap.evalAlgHom ℂ ℂ k))
    have hεC : ∀ h : C(UnitaryBases Q d, ℂ), ε (C h) = h k := fun h => by simp [ε]
    have hεX : ε ∘ X = y := funext fun e => by simp [ε]
    have hsum : ε G = ∑ m ∈ G.support, G.coeff m k * m.prod (fun e n => y e ^ n) := by
      conv_lhs => rw [G.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [ε, eval_monomial]
    rw [← hsum, map_mul, hεC, comp_aeval_apply, ← coe_aeval_eq_eval]
    refine congrArg (fun z => w k * aeval z P) (funext fun e => ?_)
    refine (map_conjugate ε.toRingHom U U' X e).trans ?_
    have hU : (fun v => (U v).map ε.toRingHom) = fun v => (unitaryUnits k v).val :=
      funext fun v => Matrix.ext fun i j => hεC _
    have hU' : (fun v => (U' v).map ε.toRingHom) = fun v => ((unitaryUnits k v)⁻¹).val :=
      funext fun v => Matrix.ext fun i j => hεC _
    rw [hU, hU']
    exact congrArg (fun z => changeBasis (unitaryUnits k) z e) hεX
  simp only [map_sum, eval_monomial, ← hG, ← integral_mul_const]
  exact (integral_finsetSum _ fun m _ => Continuous.integrable_of_hasCompactSupport
    ((G.coeff m).continuous.mul continuous_const) (HasCompactSupport.of_compactSpace _)).symm

/-- **A unitary semi-invariant avoiding the destabilised representations.** -/
theorem exists_unitary_semiInvariant {θ : Q.I₀ → ℤ} (hθ : ∑ v, θ v * (d v : ℤ) = 0)
    {x : Q.Entry d → ℂ} (hx : ¬ IsDestabilised θ x) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : MvPolynomial (Q.Entry d) ℂ, eval x f ≠ 0 ∧
      (∀ y, IsDestabilised θ y → eval y f = 0) ∧
      ∀ (k : UnitaryBases Q d) (y : Q.Entry d → ℂ),
        eval (changeBasis (unitaryUnits k) y) f =
          ((weightUnit θ (unitaryUnits k) : ℂ)⁻¹) ^ n * eval y f := by
  classical
  obtain ⟨q, hq₀, hqW, hq1⟩ := exists_unit_combination hθ hx
  have : ∀ v, CompactSpace (Matrix.unitaryGroup (Fin (d v)) ℂ) := fun v =>
    isCompact_iff_compactSpace.1 Gauge.isCompact_unitaryGroup
  let : MeasurableSpace (UnitaryBases Q d) := borel _
  have : BorelSpace (UnitaryBases Q d) := ⟨rfl⟩
  let μ : Measure (UnitaryBases Q d) :=
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (UnitaryBases Q d))
  have hμ : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using
      Measure.haarMeasure_self (G := UnitaryBases Q d) (K₀ := ⊤)⟩
  have hright : μ.IsMulRightInvariant := by
    refine ⟨fun g => ?_⟩
    have : IsProbabilityMeasure (μ.map (· * g)) :=
      Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  let P : ℕ → MvPolynomial (Q.Entry d) ℂ := (optionEquivLeft ℂ _ q).coeff
  let N := (optionEquivLeft ℂ _ q).natDegree + 1
  have hqP : ∀ c y, eval (fun o => o.elim c y) q =
      ∑ n ∈ Finset.range N, c ^ n * eval y (P n) := by
    intro c y
    rw [optionEquivLeft_elim_eval, Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    exact Finset.sum_congr rfl fun n _ => by rw [Polynomial.coeff_map, mul_comm]
  have hP₀ : ∀ y, eval y (P 0) = 0 := fun y => by
    rw [← hq₀ y, optionEquivLeft_elim_eval, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_map]
  have hPW : ∀ n y, IsDestabilised θ y → eval y (P n) = 0 := by
    intro n y hy
    have h : (optionEquivLeft ℂ _ q).map (eval y) = 0 := Polynomial.funext fun c => by
      rw [← optionEquivLeft_elim_eval, hqW y c hy, Polynomial.eval_zero]
    simpa [Polynomial.coeff_map] using congrArg (fun p => Polynomial.coeff p n) h
  let w : ℕ → C(UnitaryBases Q d, ℂ) := fun n =>
    ⟨fun k => (weightUnit θ (unitaryUnits k) : ℂ) ^ n, (continuous_weightUnit θ).pow n⟩
  choose f hf using fun n => exists_eval_eq_integral μ (w n) (P n)
  have hint : ∀ n, Integrable (fun k => w n k * eval (changeBasis (unitaryUnits k) x) (P n)) μ :=
    fun n => Continuous.integrable_of_hasCompactSupport ((w n).continuous.mul
      ((MvPolynomial.continuous_eval (P n)).comp (continuous_changeBasis_unitary x)))
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨n, hn⟩ : ∃ n, eval x (f n) ≠ 0 := by
    by_contra! h
    have h1 : ∑ n ∈ Finset.range N, eval x (f n) = 1 := by
      simp only [hf]
      rw [← integral_finsetSum _ fun n _ => hint n]
      calc ∫ k, ∑ n ∈ Finset.range N, w n k * eval (changeBasis (unitaryUnits k) x) (P n) ∂μ
          = ∫ _, (1 : ℂ) ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall fun k => (hqP _ _).symm.trans
              (hq1 (unitaryUnits k)))
        _ = 1 := by simp
    simp [h] at h1
  refine ⟨n, Nat.pos_of_ne_zero fun h => hn ?_, f n, hn, fun y hy => ?_, fun k₀ y => ?_⟩
  · subst h; simp [hf, hP₀]
  · rw [hf]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun k =>
      mul_eq_zero_of_right _ (hPW n _ (hy.conjugate _)))
  · rw [hf, hf, ← integral_const_mul, ← integral_mul_right_eq_self (fun k =>
      ((weightUnit θ (unitaryUnits k₀) : ℂ)⁻¹) ^ n *
        (w n k * eval (changeBasis (unitaryUnits k) y) (P n))) k₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [w, ContinuousMap.coe_mk, unitaryUnits_mul, changeBasis_mul, weightUnit_mul,
      Units.val_mul, mul_pow]
    have h : (weightUnit θ (unitaryUnits k₀) : ℂ)⁻¹ ^ n *
        (weightUnit θ (unitaryUnits k₀) : ℂ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (Units.ne_zero _), one_pow]
    linear_combination -((weightUnit θ (unitaryUnits k) : ℂ) ^ n *
      eval (changeBasis (unitaryUnits k) (changeBasis (unitaryUnits k₀) y)) (P n)) * h

end ShortProofs.QuiverStability
