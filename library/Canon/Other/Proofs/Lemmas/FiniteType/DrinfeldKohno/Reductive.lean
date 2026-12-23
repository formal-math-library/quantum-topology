import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.CasimirTensor
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.SeriesOperators

/-!
# The Drinfeld category of a reductive datum in terms of its semisimple part

When the Casimir tensor acts as a tensor of Serre's Lie algebra plus a function of two weights
that is periodic in the roots, the associativity constraint of a Drinfeld category is the
associator at the semisimple tensor alone, and its braiding is the semisimple exponential times
the exponential of the function.

## Main results

* `Canon.WeightRepresentation.exists_associator_semisimple`
* `Canon.WeightRepresentation.exists_braiding_semisimple`
-/

noncomputable section

open scoped TensorProduct
open PowerSeries CategoryTheory

namespace Canon.WeightRepresentation

open SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] endAlgebra

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {k : Type u} [Field k] [DecidableEq I]
  (U V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))

/-- What commutes with the action of every `e i` and `f i` commutes with the action. -/
theorem commute_lieAction_of_gen {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M]
    (φ : Module.End (PowerSeries k) V.space →ₐ[k] Module.End (PowerSeries k) M)
    {Z : Module.End (PowerSeries k) M} (hE : ∀ i, Commute (φ (V.E i)) Z)
    (hF : ∀ i, Commute (φ (V.F i)) Z) (x : D.lieAlgebra k) : Commute (φ (lieAction V x)) Z := by
  let S : LieSubalgebra k (D.lieAlgebra k) :=
    { carrier := {y | Commute (φ (lieAction V y)) Z}
      add_mem' := fun {a c} ha hc => by simpa using Commute.add_left (c := Z) ha hc
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, map_smul] at ha ⊢
        exact Commute.smul_left ha c
      lie_mem' := fun {a c} ha hc => by
        simp only [Set.mem_ofPred_eq, LieHom.map_lie, LieRing.of_associative_ring_bracket,
          map_sub, map_mul] at ha hc ⊢
        exact (Commute.mul_left ha hc).sub_left (Commute.mul_left hc ha) }
  refine eq_top_of_genE_genF_mem (Matrix.of D.a) S (fun i => ?_) (fun i => ?_) x
  · change Commute (φ (lieAction V _)) Z
    rw [(lieAction_gen V i).2.1]
    exact hE i
  · change Commute (φ (lieAction V _)) Z
    rw [(lieAction_gen V i).2.2]
    exact hF i

/-- The action on the left factor commutes with a function that is periodic in the roots. -/
theorem commute_rightFactor_lieAction {f : X → X → PowerSeries k}
    (hl : ∀ i μ ν, f (μ + R.root i) ν = f μ ν) (x : D.lieAlgebra k) :
    Commute (rightFactor (N := W.space) (lieAction V x)) (pairWeightScalar V W f) :=
  commute_lieAction_of_gen V rightFactor
    (fun i => commute_rTensor_pairWeightScalar V W f (hl i) (V.E_mem i))
    (fun i => commute_rTensor_pairWeightScalar V W f (γ := -R.root i)
      (fun μ ν => by rw [← hl i, neg_add_cancel_right])
      (fun μ v hv => by rw [← sub_eq_add_neg]; exact V.F_mem i μ v hv)) x

/-- The action on the right factor commutes with a function that is periodic in the roots. -/
theorem commute_leftFactor_lieAction {f : X → X → PowerSeries k}
    (hr : ∀ i μ ν, f μ (ν + R.root i) = f μ ν) (x : D.lieAlgebra k) :
    Commute (leftFactor (M := V.space) (lieAction W x)) (pairWeightScalar V W f) :=
  commute_lieAction_of_gen W leftFactor
    (fun i => commute_lTensor_pairWeightScalar V W f (hr i) (W.E_mem i))
    (fun i => commute_lTensor_pairWeightScalar V W f (γ := -R.root i)
      (fun μ ν => by rw [← hr i, neg_add_cancel_right])
      (fun ν w hw => by rw [← sub_eq_add_neg]; exact W.F_mem i ν w hw)) x

/-- A tensor acting on a pair commutes with a function that is periodic in the roots. -/
theorem commute_pairAction_pairWeightScalar {f : X → X → PowerSeries k}
    (hl : ∀ i μ ν, f (μ + R.root i) ν = f μ ν) (hr : ∀ i μ ν, f μ (ν + R.root i) = f μ ν)
    (t : D.lieAlgebra k ⊗[k] D.lieAlgebra k) :
    Commute (pairAction V W t) (pairWeightScalar V W f) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simpa using ha.add_left hb
  | tmul a b =>
    rw [pairAction_tmul]
    exact (commute_rightFactor_lieAction V W hl a).mul_left
      (commute_leftFactor_lieAction V W hr b)

/-- An operator on the last two of three factors, bracketed to the left. -/
def lastPair : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space) →ₐ[PowerSeries k]
    Module.End (PowerSeries k) ((U.space ⊗[PowerSeries k] V.space) ⊗[PowerSeries k] W.space) :=
  ((TensorProduct.assoc (PowerSeries k) U.space V.space W.space).symm.conjAlgEquiv
      (PowerSeries k)).toAlgHom.comp
    (Module.End.lTensorAlgHom (PowerSeries k) (V.space ⊗[PowerSeries k] W.space) U.space)

omit [DecidableEq I] in
/-- The value of `lastPair`. -/
theorem lastPair_apply (Z : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)) :
    lastPair U V W Z =
      (TensorProduct.assoc _ U.space V.space W.space).symm.conj (Z.lTensor U.space) :=
  rfl

omit [DecidableEq I] in
/-- An operator on the middle factor, seen from either pair. -/
theorem lastPair_rTensor (g : Module.End (PowerSeries k) V.space) :
    lastPair U V W (g.rTensor W.space) = (g.lTensor U.space).rTensor W.space :=
  TensorProduct.ext_threefold fun u v w => by simp [lastPair_apply, LinearEquiv.conj_apply]

omit [DecidableEq I] in
/-- An operator on the last factor. -/
theorem lastPair_lTensor (g : Module.End (PowerSeries k) W.space) :
    lastPair U V W (g.lTensor V.space) = g.lTensor (U.space ⊗[PowerSeries k] V.space) :=
  TensorProduct.ext_threefold fun u v w => by simp [lastPair_apply, LinearEquiv.conj_apply]

omit [DecidableEq I] in
/-- An operator on the first factor commutes with every operator on the last two. -/
theorem commute_first_lastPair (g : Module.End (PowerSeries k) U.space)
    (Z : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)) :
    Commute ((g.rTensor V.space).rTensor W.space) (lastPair U V W Z) := by
  have e : (g.rTensor V.space).rTensor W.space =
      (TensorProduct.assoc _ U.space V.space W.space).symm.conjAlgEquiv (PowerSeries k)
        (g.rTensor (V.space ⊗[PowerSeries k] W.space)) :=
    TensorProduct.ext_threefold fun u v w => by simp
  rw [e]
  exact Commute.map (f := (TensorProduct.assoc _ U.space V.space W.space).symm.conjAlgEquiv
    (PowerSeries k)) (commute_factors g Z)

/-- The first pair's tensor commutes with the last pair's periodic function. -/
theorem commute_pairAction_lastPair {f : X → X → PowerSeries k}
    (hl : ∀ i μ ν, f (μ + R.root i) ν = f μ ν) (t : D.lieAlgebra k ⊗[k] D.lieAlgebra k) :
    Commute ((pairAction U V t).rTensor W.space) (lastPair U V W (pairWeightScalar V W f)) := by
  rw [← rightFactor_apply]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add]
    exact ha.add_left hb
  | tmul a b =>
    rw [pairAction_tmul, map_mul]
    refine (commute_first_lastPair U V W _ _).mul_left ?_
    rw [rightFactor_apply, ← lastPair_rTensor]
    exact (commute_rightFactor_lieAction V W hl b).map (lastPair U V W)

/-- The first pair's periodic function commutes with the last pair's tensor. -/
theorem commute_pairWeightScalar_lastPair {f : X → X → PowerSeries k}
    (hr : ∀ i μ ν, f μ (ν + R.root i) = f μ ν) (t : D.lieAlgebra k ⊗[k] D.lieAlgebra k) :
    Commute (lastPair U V W (pairAction V W t)) ((pairWeightScalar U V f).rTensor W.space) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simpa using ha.add_left hb
  | tmul a b =>
    rw [pairAction_tmul, map_mul, lastPair_rTensor, lastPair_lTensor]
    exact ((commute_leftFactor_lieAction U V hr a).map
      (Module.End.rTensorAlgHom (PowerSeries k) _ W.space)).mul_left
        (commute_factors (pairWeightScalar U V f) (lieAction W b)).symm

omit [DecidableEq I] in
/-- Functions of the two pairs of weights commute. -/
theorem commute_pairWeightScalar_scalars (f g : X → X → PowerSeries k) :
    Commute ((pairWeightScalar U V f).rTensor W.space)
      (lastPair U V W (pairWeightScalar V W g)) :=
  TensorProduct.ext (U.ext_tensor V fun l μ u hu v hv => W.ext_weight fun ν w hw => by
    simp [lastPair_apply, LinearEquiv.conj_apply, pairWeightScalar_tmul _ _ _ hu hv,
      pairWeightScalar_tmul _ _ _ hv hw, TensorProduct.tmul_smul]
    simp [← TensorProduct.smul_tmul', pairWeightScalar_tmul _ _ _ hv hw, TensorProduct.tmul_smul,
      smul_comm (f l μ)])

variable [CharZero k] {B : X →ₗ[ℤ] X →ₗ[ℤ] k} {c : X → X → k}
  {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k} (hl : ∀ i μ ν, c (μ + R.root i) ν = c μ ν)
  (hr : ∀ i μ ν, c μ (ν + R.root i) = c μ ν)
  (hΩ : ∀ (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
    (Ω : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)),
      IsCasimirTensorAction B V W Ω →
        Ω = pairAction V W t + pairWeightScalar V W fun μ ν => C (c μ ν))

include hl hr hΩ

/-- The associativity constraint is the associator at the semisimple tensor. -/
theorem exists_associator_semisimple {Φ : FreeSeries k (Fin 2)}
    (hΦ : FiniteType.IsDrinfeldSeries Φ) {α : tensor (tensor U V) W ⟶ tensor U (tensor V W)}
    (hα : IsSeriesAssociator B Φ U V W α) :
    ∃ P : Module.End (PowerSeries k)
        ((U.space ⊗[PowerSeries k] V.space) ⊗[PowerSeries k] W.space),
      IsAdicSum (seriesTerm Φ ((pairAction U V t).rTensor W.space)
        (lastPair U V W (pairAction V W t))) P ∧
      α.toLinearMap = (TensorProduct.assoc _ U.space V.space W.space).toLinearMap ∘ₗ P := by
  obtain ⟨Ω₁, Ω₂, P, h1, h2, hP, hα⟩ := hα
  have hl' : ∀ i μ ν, C (c (μ + R.root i) ν) = C (c μ ν) := fun i μ ν => by rw [hl]
  have hr' : ∀ i μ ν, C (c μ (ν + R.root i)) = C (c μ ν) := fun i μ ν => by rw [hr]
  refine ⟨P, ?_, hα⟩
  convert hP using 1
  rw [hΩ _ _ _ h1, hΩ _ _ _ h2, ← lastPair_apply, map_add (lastPair U V W), LinearMap.rTensor_add]
  exact funext fun n => (seriesTerm_add_of_commute hΦ
    ((commute_pairAction_pairWeightScalar U V hl' hr' t).map
      (Module.End.rTensorAlgHom (PowerSeries k) _ W.space))
    (commute_pairAction_lastPair U V W hl' t) (commute_pairWeightScalar_lastPair U V W hr' t)
    ((commute_pairAction_pairWeightScalar V W hl' hr' t).map (lastPair U V W))
    (commute_pairWeightScalar_scalars U V W _ _) n).symm

/-- The braiding is the semisimple exponential times the exponential of the periodic function. -/
theorem exists_braiding_semisimple {γ : tensor V W ⟶ tensor W V}
    (hγ : IsExpBraiding B V W γ) :
    ∃ P : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space),
      IsAdicSum (expTerm (C (algebraMap ℚ k (1 / 2)) • pairAction V W t)) P ∧
      γ.toLinearMap = (TensorProduct.comm _ V.space W.space).toLinearMap ∘ₗ
        (P * pairWeightScalar V W fun μ ν =>
          (QuantumGroup.formalExp (algebraMap ℚ k (1 / 2) * c μ ν) : PowerSeries k)) := by
  obtain ⟨Ω, P, h1, hP, hγ⟩ := hγ
  set s : k := algebraMap ℚ k (1 / 2) with hs
  set a := C s • pairAction V W t with ha
  have hΩ' : C s • Ω = a + pairWeightScalar V W fun μ ν => C (s * c μ ν) := by
    rw [hΩ _ _ _ h1, smul_add, ← pairWeightScalar_smul]
    simp only [← map_mul, ha]
  have hcomm : Commute (C s • Ω) (pairWeightScalar V W fun μ ν => C (-(s * c μ ν))) := by
    rw [hΩ']
    refine (Commute.smul_left ?_ _).add_left (commute_pairWeightScalar _ _ _ _)
    exact commute_pairAction_pairWeightScalar V W (fun i μ ν => by rw [hl])
      (fun i μ ν => by rw [hr]) t
  have hsum := isAdicSum_expTerm_add hcomm hP
    (isAdicSum_expTerm_pairWeightScalar V W fun μ ν => -(s * c μ ν))
  rw [hΩ', add_assoc, ← pairWeightScalar_add] at hsum
  simp only [← map_add, add_neg_cancel, map_zero] at hsum
  refine ⟨_, by simpa [show pairWeightScalar V W (fun _ _ => (0 : PowerSeries k)) = 0 from
    V.ext_tensor W fun μ ν v hv w hw => by simp [pairWeightScalar_tmul _ _ _ hv hw]] using hsum, ?_⟩
  rw [hγ, mul_assoc, ← pairWeightScalar_mul]
  simp [QuantumGroup.formalExp, exp_mul_exp_eq_exp_add]

end Canon.WeightRepresentation

end
