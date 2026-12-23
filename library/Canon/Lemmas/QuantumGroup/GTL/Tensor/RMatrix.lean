/-
The commutative R-matrices of the Yangian on two modules.
-/
import Canon.Lemmas.QuantumGroup.GTL.Loop
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Descend
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Step

/-!
# The operators on a tensor product of two modules

`twistOp` and `rMatrixOp` are the twist and the R-matrix of `RepPair.ofModules` as operators on
`V ⊗ W`; the latter is the commutative R-matrix of the Yangian.

## Main results

* `QuantumGroup.GTL.isCommutativeRMatrix_rMatrixOp`
* `QuantumGroup.GTL.meromorphicOn_twistOp`
-/

noncomputable section

open Filter Topology Finset LinearRecurrence
open scoped Matrix.Norms.Operator TensorProduct

namespace QuantumGroup.GTL

open Yangian

/-- **Injective linear maps commute with the values of rational series.** -/
theorem value_map_of_injective {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (L : M →ₗ[ℂ] N) (hL : Function.Injective L) (d : ℕ → M) (u : ℂ) :
    RationalSeries.value (fun n => L (d n)) u = L (RationalSeries.value d u) := by
  classical
  have hgen : ∀ g : Polynomial ℂ, IsGeneratingPoly g (fun n => L (d n)) ↔ IsGeneratingPoly g d := by
    intro g
    simp only [isGeneratingPoly_iff, ← map_evalSeq, map_eq_zero_iff L hL]
  have key : ∀ {p p' : Polynomial ℂ → Prop}, (∀ g, p g ↔ p' g) → ∀ (h : ∃ g, p g) (h' : ∃ g, p' g),
      h.choose = h'.choose := by
    intro p p' hpp h h'
    obtain rfl : p = p' := funext fun g => propext (hpp g)
    rfl
  unfold RationalSeries.value
  by_cases h : ∃ g : Polynomial ℂ, IsGeneratingPoly g d ∧ g.eval u ≠ 0
  · have h' : ∃ g : Polynomial ℂ, IsGeneratingPoly g (fun n => L (d n)) ∧ g.eval u ≠ 0 := by
      simpa only [hgen] using h
    rw [dif_pos h', dif_pos h, map_smul, key (fun g => and_congr_left' (hgen g)) h' h]
    simp [RationalSeries.numerator, Polynomial.sum, map_sum]
  · rw [dif_neg fun h' => h (by simpa only [hgen] using h'), dif_neg h, map_zero]

universe u v w

/-- Linear functionals of the values of meromorphic functions are meromorphic. -/
theorem RepPair.meromorphicOn_linearMap {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*}
    [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R] {π : RepPair C ħ R}
    (L : R →ₗ[ℂ] ℂ) {f : ℂ → π.cartan} (hf : ∀ s, MeromorphicAt f s) :
    MeromorphicOn (fun s => L (f s)) Set.univ := fun s _ => by
  obtain ⟨n, hn⟩ := hf s
  refine ⟨n, (((LinearMap.toContinuousLinearMap (L ∘ₗ π.cartan.val.toLinearMap)).analyticAt _).comp
    hn).congr (Eventually.of_forall fun z => ?_)⟩
  simp [map_smul]

/-- Linear functionals respect the limits in the Cartan subalgebra. -/
theorem RepPair.tendsto_linearMap {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*}
    [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R] {π : RepPair C ħ R}
    (L : R →ₗ[ℂ] ℂ) {f : ℕ → π.cartan} {a : π.cartan} (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun N => L (f N)) atTop (𝓝 (L a)) :=
  ((L ∘ₗ π.cartan.val.toLinearMap).continuous_of_finiteDimensional.tendsto a).comp hf

variable {I : Type u} [Fintype I] (C : CartanDatum I) (ħ : ℂ)
  (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  (W : Type w) [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]
  (l : ℕ) (c : I → I → LaurentPolynomial ℤ)

/-- The twist of sign `σ` on `V ⊗ W`. -/
def twistOp (σ : Bool) (s : ℂ) : Module.End ℂ (V ⊗[ℂ] W) :=
  (tensorMatrix V W).symm ((RepPair.ofModules C ħ V W).twistElt l c σ s : Matrix _ _ ℂ)

/-- The R-matrix of sign `σ` on `V ⊗ W`. -/
def rMatrixOp (σ : Bool) (s : ℂ) : Module.End ℂ (V ⊗[ℂ] W) :=
  (tensorMatrix V W).symm ((RepPair.ofModules C ħ V W).rMatrix l c σ s : Matrix _ _ ℂ)

/-- The pair of two modules has a bound for the poles. -/
theorem RepPair.exists_isPoleBound_ofModules :
    ∃ (P : Bool → I → Finset ℂ) (K : ℕ),
      ∀ b, IsPoleBound ((RepPair.ofModules C ħ V W).rep b) (P b) K := by
  choose P K hP _ using fun b => exists_isPoleBound ((RepPair.ofModules C ħ V W).rep b)
  exact ⟨P, max (K true) (K false), fun b s i => (hP b s i).mono subset_rfl (by cases b <;> simp)⟩

/-- The coefficient of the step operator is the value of the exponential. -/
theorem tensorMatrix_stepOperator (z : ℂ) :
    tensorMatrix V W (stepOperator C ħ V W l c z) =
      ((ratExpVal ((RepPair.ofModules C ħ V W).stepLog l c) z :
        (RepPair.ofModules C ħ V W).cartan) : Matrix _ _ ℂ) := by
  set π := RepPair.ofModules C ħ V W
  rw [stepOperator, ratExpVal, map_add, map_one, Subalgebra.coe_add, Subalgebra.coe_one]
  congr 1
  refine ((value_map_of_injective (tensorMatrix V W).toLinearMap (tensorMatrix V W).injective _
    z).symm).trans (Eq.trans ?_ (value_map_of_injective π.cartan.val.toLinearMap
      Subtype.val_injective _ z))
  congr 1
  funext n
  refine (map_expCoeff (tensorMatrix V W).toAlgHom _ _).trans (Eq.trans ?_
    (map_expCoeff π.cartan.val _ _).symm)
  exact congrArg (fun e => QuantumAffine.expCoeff e (n + 1))
    (funext fun m => RepPair.logStepCoeff_eq C ħ V W l c m)

variable {C ħ V W l c}

/-- **The twist is meromorphic.** -/
theorem meromorphicOn_twistOp {σ : Bool} (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (x : V ⊗[ℂ] W) :
    MeromorphicOn (fun s => φ (twistOp C ħ V W l c σ s x)) Set.univ := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  have hmero : ∀ s, MeromorphicAt ((RepPair.ofModules C ħ V W).twistElt l c σ) s := fun s => by
    have := hF.meromorphicAt_regStepSolution hω s
    rw [RepPair.neg_inv_smul_stepLog] at this
    exact this
  have := RepPair.meromorphicOn_linearMap (π := RepPair.ofModules C ħ V W)
    ((φ ∘ₗ LinearMap.applyₗ x) ∘ₗ (tensorMatrix V W).symm.toLinearMap) hmero
  simpa [twistOp] using this

/-- **The twist is invertible off a discrete set.** -/
theorem eventually_isUnit_twistOp {σ : Bool} (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, IsUnit (twistOp C ħ V W l c σ s) := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  filter_upwards [regStepSet_mem_codiscrete hω F] with s hs
  have := hF.isUnit_regStepSolution hω hs
  rw [RepPair.neg_inv_smul_stepLog] at this
  exact ((this.map (RepPair.ofModules C ħ V W).cartan.val).map (tensorMatrix V W).symm)

/-- The finite products of the definition are those of the step. -/
theorem eventually_tensorMatrix_solutionProduct {σ : Bool}
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, ∀ N, tensorMatrix V W (solutionProduct C ħ V W l c σ s N) =
      ((∏ n ∈ range N, (RepPair.ofModules C ħ V W).step l c σ (s + n * stepShift ħ l σ) :
        (RepPair.ofModules C ħ V W).cartan) : Matrix _ _ ℂ) := by
  set π := RepPair.ofModules C ħ V W
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  have hlist : ∀ (f : ℕ → Module.End ℂ (V ⊗[ℂ] W)) (g : ℕ → π.cartan) (N : ℕ),
      (∀ n, tensorMatrix V W (f n) = g n) →
      tensorMatrix V W ((List.range N).map f).prod = ((∏ n ∈ range N, g n : π.cartan) :
        Matrix _ _ ℂ) := by
    intro f g N hfg
    induction N with
    | zero => simp
    | succ N ih => simp [List.range_succ, prod_range_succ, ih, hfg]
  cases σ with
  | false =>
    refine Eventually.of_forall fun s N => ?_
    simp only [solutionProduct, Bool.false_eq_true, if_false]
    refine hlist _ _ N fun n => (tensorMatrix_stepOperator C ħ V W l c _).trans ?_
    simp only [RepPair.step, stepShift, sgn, Bool.false_eq_true, if_false]
    congr 2
    ring
  | true =>
    obtain ⟨G, hG⟩ := (RepPair.isRationalExp_stepLog h l c).exists_finset_ratExpVal_mul_neg
    filter_upwards [stepSet_mem_codiscrete hω G] with s hs N
    simp only [solutionProduct, if_true]
    refine hlist _ _ N fun n => ?_
    have hu := (hG _ (hs n)).2
    have e : s + n * (l * ħ) = s + n * stepShift ħ l true := by simp [stepShift, sgn]
    rw [e]
    set z := s + n * stepShift ħ l true
    simp only [RepPair.step, if_true]
    set A := stepOperator C ħ V W l c z
    set B := (tensorMatrix V W).symm ((ratExpVal (-π.stepLog l c) z : π.cartan) : Matrix _ _ ℂ)
    have h1 : A * B = 1 := (tensorMatrix V W).injective (by
      rw [map_mul, AlgEquiv.apply_symm_apply, tensorMatrix_stepOperator, ← Subalgebra.coe_mul, hu,
        Subalgebra.coe_one, map_one])
    have h2 : B * A = 1 := (tensorMatrix V W).injective (by
      rw [map_mul, AlgEquiv.apply_symm_apply, tensorMatrix_stepOperator, ← Subalgebra.coe_mul,
        mul_comm, hu, Subalgebra.coe_one, map_one])
    rw [show Ring.inverse A = B from Ring.inverse_unit ⟨A, B, h1, h2⟩, AlgEquiv.apply_symm_apply]

/-- **The operator is the commutative R-matrix of the Yangian.** -/
theorem isCommutativeRMatrix_rMatrixOp [DecidableEq I] {σ : Bool} (hcT : C.IsTCartanInverse l c)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    IsCommutativeRMatrix (V := V) (W := W) C ħ l c σ (rMatrixOp C ħ V W l c σ) := by
  set π := RepPair.ofModules C ħ V W
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  have hmero : ∀ s, MeromorphicAt (π.rMatrix l c σ) s := fun s =>
    hF.meromorphicAt_stepSolution hω s
  have hħ : ħ ≠ 0 := fun h => hω 0 le_rfl (by simp [stepShift, h])
  refine ⟨hcT, ⟨inferInstance, inferInstance⟩, hħ, fun φ x => by
    have := RepPair.meromorphicOn_linearMap (π := π)
      ((φ ∘ₗ LinearMap.applyₗ x) ∘ₗ (tensorMatrix V W).symm.toLinearMap) hmero
    simpa [rMatrixOp, π] using this, ?_⟩
  filter_upwards [eventually_tensorMatrix_solutionProduct (C := C) (V := V) (W := W) (c := c) hω,
    stepSet_mem_codiscrete hω F] with s hprod hs φ x
  refine (RepPair.tendsto_linearMap ((φ ∘ₗ LinearMap.applyₗ x) ∘ₗ
    (tensorMatrix V W).symm.toLinearMap) (hF.tendsto_stepSolution hω hs)).congr fun N => ?_
  change φ ((tensorMatrix V W).symm _ x) = _
  rw [← hprod, AlgEquiv.symm_apply_apply]

end QuantumGroup.GTL
