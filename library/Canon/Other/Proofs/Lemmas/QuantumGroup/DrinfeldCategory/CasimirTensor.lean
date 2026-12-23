import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Casimir
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.LieAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightPairScalar
import Canon.Other.Proofs.QuantumGroup.DrinfeldCategory
import Mathlib.Algebra.BigOperators.Field

/-!
# The Casimir tensor of an invariant form on a character lattice

An invariant form on the character lattice of a root datum of finite type splits into the form of
Serre's Lie algebra that it fixes and a form that vanishes on the roots. So the Casimir tensor
acts on two weight representations as the Casimir tensor of Serre's Lie algebra plus the scalar
of that second form on pairs of weights.

## Main definitions

* `Canon.WeightRepresentation.formWeight`: the value at `(e i, f i)` of the form on the Lie algebra.
* `Canon.WeightRepresentation.centralForm`: the part of the form that vanishes on the roots.
* `Canon.WeightRepresentation.pairAction`: a tensor of the Lie algebra acting on a pair.

## Main results

* `Canon.WeightRepresentation.exists_casimirTensor_pairAction`
-/

noncomputable section

open scoped TensorProduct
open PowerSeries

namespace Canon.WeightRepresentation

open SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] endAlgebra

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {k : Type u} [Field k] [CharZero k]

section Form

variable (B : X →ₗ[ℤ] X →ₗ[ℤ] k)

variable (R) in
/-- For an invariant form on the lattice, the value at `(e i, f i)` of the invariant form on the
Lie algebra that it fixes. -/
def formWeight (i : I) : k :=
  2 / B (R.root i) (R.root i)

omit [CharZero k] in
/-- An invariant form at a simple root is half the square of the root times the coroot. -/
theorem form_root_mul (hi : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν) (i : I)
    (μ : X) : 2 * B (R.root i) μ = (R.coroot i μ : k) * B (R.root i) (R.root i) := by
  have h := hi i (R.root i) μ
  simp only [RootDatum.reflection_apply, R.coroot_root, D.a_self, map_sub, map_zsmul,
    LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_ofNat] at h
  linear_combination -h

/-- A non-degenerate invariant form does not vanish at a simple root. -/
theorem form_root_ne_zero (hinj : Function.Injective (B.liftBaseChange k))
    (hi : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν) (i : I) :
    B (R.root i) (R.root i) ≠ 0 := by
  intro h
  have h0 : B (R.root i) = 0 := LinearMap.ext fun μ => by
    have := form_root_mul B hi i μ
    rw [h, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have h1 : (1 : k) ⊗ₜ[ℤ] R.root i = 0 := hinj (by simp [h0])
  have h2 := congrArg
    (((Algebra.linearMap ℤ k) ∘ₗ R.coroot i).liftBaseChange k) h1
  simp [R.coroot_root, D.a_self] at h2

variable {B}
  (hinj : Function.Injective (B.liftBaseChange k))
  (hi : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν)

include hi

include hinj in
/-- The weights of the form are non-zero. -/
theorem formWeight_ne_zero (i : I) : formWeight R B i ≠ 0 :=
  div_ne_zero two_ne_zero (form_root_ne_zero B hinj hi i)

/-- The form at a simple root. -/
theorem form_root (i : I) (μ : X) : B (R.root i) μ = (R.coroot i μ : k) / formWeight R B i := by
  rw [formWeight, div_div_eq_mul_div, eq_div_iff two_ne_zero, mul_comm]
  exact form_root_mul B hi i μ

include hinj in
/-- The weights of the form symmetrise the Cartan matrix. -/
theorem formWeight_symm (hs : ∀ μ ν, B μ ν = B ν μ) (i j : I) :
    (D.a j i : k) * formWeight R B i = (D.a i j : k) * formWeight R B j := by
  have h := hs (R.root i) (R.root j)
  rw [form_root hi, form_root hi, R.coroot_root, R.coroot_root,
    div_eq_div_iff (formWeight_ne_zero hinj hi i) (formWeight_ne_zero hinj hi j)] at h
  exact h.symm

end Form

section Central

variable [Fintype I] [DecidableEq I] (hD : D.IsFiniteType) (B : X →ₗ[ℤ] X →ₗ[ℤ] k)

include hD in
omit [DecidableEq I] in
/-- In finite type every vector is a combination of the columns of the Cartan matrix. -/
theorem exists_cartan_mulVec (r : I → k) : ∃ c : I → k, ∀ i, ∑ j, (D.a i j : k) * c j = r i := by
  let T : (I → k) →ₗ[k] (I → k) :=
    LinearMap.pi fun i => ∑ j, (D.a i j : k) • LinearMap.proj j
  have hT : ∀ u i, T u i = ∑ j, (D.a i j : k) * u j := fun u i => by simp [T]
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun u hu =>
    eq_zero_of_cartan_mulVec hD fun i => (hT u i).symm.trans (congrFun hu i)
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj r
  exact ⟨u, fun i => by rw [← hT, hu]⟩

variable (R) in
/-- The coefficients of a weight in the simple roots, modulo what the coroots kill. -/
def rootCoefficient (μ : X) : I → k :=
  (exists_cartan_mulVec hD fun i => (R.coroot i μ : k)).choose

omit [DecidableEq I] in
/-- The defining property of `rootCoefficient`. -/
theorem rootCoefficient_spec (μ : X) (i : I) :
    ∑ j, (D.a i j : k) * rootCoefficient R (k := k) hD μ j = (R.coroot i μ : k) :=
  (exists_cartan_mulVec hD fun i => (R.coroot i μ : k)).choose_spec i

omit [DecidableEq I] in
/-- The defining property determines the coefficients. -/
theorem rootCoefficient_unique {μ : X} {c : I → k}
    (hc : ∀ i, ∑ j, (D.a i j : k) * c j = (R.coroot i μ : k)) :
    rootCoefficient R hD μ = c := by
  refine sub_eq_zero.1 (funext fun j => congrFun (eq_zero_of_cartan_mulVec hD
    (c := rootCoefficient R hD μ - c) fun i => ?_) j)
  simp [mul_sub, Finset.sum_sub_distrib, rootCoefficient_spec, hc]

variable (R) in
/-- The part of the form that vanishes on the roots. -/
def centralForm (μ ν : X) : k :=
  B μ ν - ∑ j, rootCoefficient R hD μ j * (R.coroot j ν : k) / formWeight R B j

omit [DecidableEq I] in
/-- The central form is additive. -/
theorem centralForm_add (μ μ' ν : X) :
    centralForm R hD B (μ + μ') ν = centralForm R hD B μ ν + centralForm R hD B μ' ν := by
  have h : rootCoefficient R (k := k) hD (μ + μ') =
      rootCoefficient R hD μ + rootCoefficient R hD μ' :=
    rootCoefficient_unique hD fun i => by
      simp [mul_add, Finset.sum_add_distrib, rootCoefficient_spec]
  simp only [centralForm, h, map_add, LinearMap.add_apply, Pi.add_apply, add_mul, add_div,
    Finset.sum_add_distrib]
  ring

variable {B} (hs : ∀ μ ν, B μ ν = B ν μ) (hinj : Function.Injective (B.liftBaseChange k))
  (hi : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν)

include hi

/-- The central form vanishes at the simple roots. -/
theorem centralForm_root (i : I) (ν : X) : centralForm R hD B (R.root i) ν = 0 := by
  have h : rootCoefficient R (k := k) hD (R.root i) = Pi.single i 1 :=
    rootCoefficient_unique hD fun l => by simp [R.coroot_root, Pi.single_apply]
  simp [centralForm, h, form_root hi, Pi.single_apply, ite_mul, ite_div]

include hs hinj in
omit [DecidableEq I] in
/-- The central form is symmetric. -/
theorem centralForm_symm (μ ν : X) : centralForm R hD B μ ν = centralForm R hD B ν μ := by
  have h : ∀ μ ν, ∑ j, rootCoefficient R hD μ j * (R.coroot j ν : k) / formWeight R B j =
      ∑ j, ∑ l, (D.a j l : k) / formWeight R B j *
        (rootCoefficient R hD μ j * rootCoefficient R hD ν l) := fun μ ν => by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← rootCoefficient_spec hD ν j, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [centralForm, centralForm, hs μ ν, h, h, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  have e : (D.a l j : k) / formWeight R B l = (D.a j l : k) / formWeight R B j :=
    (div_eq_div_iff (formWeight_ne_zero hinj hi l) (formWeight_ne_zero hinj hi j)).2
      (formWeight_symm hinj hi hs l j).symm
  rw [e]
  ring

/-- A simple root is a period of the central form. -/
theorem centralForm_add_root (i : I) (μ ν : X) :
    centralForm R hD B (μ + R.root i) ν = centralForm R hD B μ ν := by
  rw [centralForm_add, centralForm_root hD hi, add_zero]

end Central

section Action

variable [DecidableEq I] (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))

/-- The product of the factors of a tensor of the Lie algebra in a weight representation. -/
def lieProduct : D.lieAlgebra k ⊗[k] D.lieAlgebra k →ₗ[k] Module.End (PowerSeries k) V.space :=
  LinearMap.mul' k _ ∘ₗ TensorProduct.map (lieAction V).toLinearMap (lieAction V).toLinearMap

omit [CharZero k] in
/-- The product of the factors of a simple tensor. -/
theorem lieProduct_tmul (a b : D.lieAlgebra k) :
    lieProduct V (a ⊗ₜ b) = lieAction V a * lieAction V b := by
  simp [lieProduct]

/-- A tensor of the Lie algebra acting on a pair of weight representations. -/
def pairAction : D.lieAlgebra k ⊗[k] D.lieAlgebra k →ₗ[k]
    Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space) :=
  LinearMap.mul' k _ ∘ₗ
    TensorProduct.map (rightFactor.toLinearMap ∘ₗ (lieAction V).toLinearMap)
      (leftFactor.toLinearMap ∘ₗ (lieAction W).toLinearMap)

omit [CharZero k] in
/-- A simple tensor acting on a pair. -/
theorem pairAction_tmul (a b : D.lieAlgebra k) :
    pairAction V W (a ⊗ₜ b) =
      (lieAction V a).rTensor W.space * (lieAction W b).lTensor V.space := by
  simp [pairAction]

omit [CharZero k] in
/-- The product of the factors on a tensor product. -/
theorem lieProduct_tensor (t : D.lieAlgebra k ⊗[k] D.lieAlgebra k) :
    lieProduct (tensor V W) t =
      rightFactor (lieProduct V t) + leftFactor (lieProduct W t) +
        (pairAction V W t + pairAction V W (TensorProduct.comm k _ _ t)) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, add_zero]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | tmul a b =>
    rw [lieProduct_tmul, lieProduct_tmul, lieProduct_tmul, TensorProduct.comm_tmul,
      pairAction_tmul, pairAction_tmul, lieAction_tensor, lieAction_tensor, map_mul, map_mul,
      ← rightFactor_apply, ← rightFactor_apply, ← leftFactor_apply, ← leftFactor_apply]
    have e := (commute_factors (lieAction V b) (lieAction W a)).eq
    show (_ + _) * (_ + _) = _
    rw [add_mul, mul_add, mul_add, ← e]
    abel

variable {ι : Type*} (b : Module.Basis ι ℤ X) [Fintype I] (hD : D.IsFiniteType)

omit [CharZero k] [Fintype I] in
/-- An invariant tensor gives an operator that commutes with the action. -/
theorem commute_lieProduct {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k}
    (ht : ∀ x, TensorProduct.map (LieAlgebra.ad k (D.lieAlgebra k) x) LinearMap.id t +
      TensorProduct.map LinearMap.id (LieAlgebra.ad k (D.lieAlgebra k) x) t = 0)
    (x : D.lieAlgebra k) : Commute (lieAction V x) (lieProduct V t) := by
  have key : ∀ s, lieAction V x * lieProduct V s - lieProduct V s * lieAction V x =
      lieProduct V (TensorProduct.map (LieAlgebra.ad k (D.lieAlgebra k) x) LinearMap.id s +
        TensorProduct.map LinearMap.id (LieAlgebra.ad k (D.lieAlgebra k) x) s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc =>
      simp only [map_add, mul_add, add_mul] at ha hc ⊢
      rw [add_sub_add_comm, ha, hc]
      abel
    | tmul a c =>
      simp [lieProduct_tmul, LieRing.of_associative_ring_bracket, mul_assoc, sub_mul, mul_sub]
  exact sub_eq_zero.1 ((key t).trans (by rw [ht, map_zero]))

include b hD in
/-- An invariant tensor gives an operator that keeps weights. -/
theorem lieProduct_mem {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k}
    (ht : ∀ x, TensorProduct.map (LieAlgebra.ad k (D.lieAlgebra k) x) LinearMap.id t +
      TensorProduct.map LinearMap.id (LieAlgebra.ad k (D.lieAlgebra k) x) t = 0) (μ : X) :
    ∀ v ∈ V.weightSpace μ, lieProduct V t v ∈ V.weightSpace μ := by
  refine map_mem_of_comm_coord b _ (fun l => ?_) μ
  have h1 : Commute (centralScalar V b hD l) (lieProduct V t) := by
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simpa using ha.add_right hc
    | tmul a c =>
      rw [lieProduct_tmul]
      exact (commute_centralScalar V b hD l a).mul_right (commute_centralScalar V b hD l c)
  rw [coordScalar_eq V b hD l]
  exact (h1.add_left (commute_lieProduct V ht _)).eq.symm

end Action

section Main

variable [Fintype I] [DecidableEq I] {B : X →ₗ[ℤ] X →ₗ[ℤ] k} [Module.Free ℤ X]

open Classical in
/-- The Casimir tensor of Serre's Lie algebra for the form fixed by an invariant form on the
lattice: the Casimir tensor of that form acts on two weight representations as this tensor plus
the central form. -/
theorem exists_casimirTensor_pairAction (hD : D.IsFiniteType) (hs : ∀ μ ν, B μ ν = B ν μ)
    (hinj : Function.Injective (B.liftBaseChange k))
    (hi : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν) :
    ∃ (B' : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k) (t : D.lieAlgebra k ⊗[k] D.lieAlgebra k),
      (∀ x y, B' x y = B' y x) ∧ (∀ x y z, B' ⁅x, y⁆ z = B' x ⁅y, z⁆) ∧
      (∀ i, B' (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) = formWeight R B i) ∧
      FiniteType.IsCasimirTensor B' t ∧ TensorProduct.comm k _ _ t = t ∧
      (∀ x, TensorProduct.map (LieAlgebra.ad k (D.lieAlgebra k) x) LinearMap.id t +
        TensorProduct.map LinearMap.id (LieAlgebra.ad k (D.lieAlgebra k) x) t = 0) ∧
      ∀ (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
        (Ω : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)),
        IsCasimirTensorAction B V W Ω →
          Ω = pairAction V W t +
            pairWeightScalar V W fun μ ν => C (centralForm R hD B μ ν) := by
  obtain ⟨B', hsymm, hinv, hw⟩ := exists_invariantForm (k := k) hD (formWeight R B)
    (formWeight_symm hinj hi hs)
  obtain ⟨t, htc, hts, hti, hval⟩ :=
    exists_casimirTensor.{u} hD hsymm hinv hw (formWeight_ne_zero hinj hi)
  refine ⟨B', t, hsymm, hinv, hw, htc, hts, hti, fun V W Ω hΩ => ?_⟩
  have hper : ∀ i μ, centralForm R hD B (μ + R.root i) (μ + R.root i) = centralForm R hD B μ μ :=
    fun i μ => by
      rw [centralForm_add_root hD hi, centralForm_symm hD hs hinj hi μ,
        centralForm_add_root hD hi]
  have huniq : ∀ (U : WeightRepresentation R (1 : (PowerSeries k)ˣ))
      (T : Module.End (PowerSeries k) U.space), IsCasimirOperator B U T →
        T = lieProduct U t + U.weightScalar fun μ => C (centralForm R hD B μ μ) := by
    intro U T hT
    have hE : ∀ i, Commute (U.weightScalar fun μ => C (centralForm R hD B μ μ)) (U.E i) :=
      fun i => U.ext_weight fun μ v hv => by
        simp [U.weightScalar_apply _ hv, U.weightScalar_apply _ (U.E_mem i μ v hv), hper]
    have hF : ∀ i, Commute (U.weightScalar fun μ => C (centralForm R hD B μ μ)) (U.F i) :=
      fun i => U.ext_weight fun μ v hv => by
        have := hper i (μ - R.root i)
        rw [sub_add_cancel] at this
        simp [U.weightScalar_apply _ hv, U.weightScalar_apply _ (U.F_mem i μ v hv), this]
    refine (hT.2.2.2.2.2.2.2.2 _ (fun i => ?_) (fun i => ?_) (fun μ v hv => ?_)
      fun μ v hv hv0 => ?_).symm
    · have := commute_lieProduct U hti (genE k (Matrix.of D.a) i)
      rw [(lieAction_gen U i).2.1] at this
      exact (this.symm.add_left (hE i)).eq
    · have := commute_lieProduct U hti (genF k (Matrix.of D.a) i)
      rw [(lieAction_gen U i).2.2] at this
      exact (this.symm.add_left (hF i)).eq
    · rw [LinearMap.add_apply, U.weightScalar_apply _ hv]
      exact add_mem (lieProduct_mem U (Module.Free.chooseBasis ℤ X) hD hti μ v hv)
        (Submodule.smul_mem _ _ hv)
    · let _ : Module k U.space := Module.compHom U.space (C (R := k))
      let π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k U.space :=
        { toFun := fun x =>
            { toFun := lieAction U x
              map_add' := map_add _
              map_smul' := fun r u => map_smul (lieAction U x) (C r) u }
          map_add' := fun x y => LinearMap.ext fun u => by simp
          map_smul' := fun r x => LinearMap.ext fun u => by
            simp [endAlgebra_smul]
            rfl
          map_lie' := fun {x y} => LinearMap.ext fun u => by
            simp [LieHom.map_lie, LieRing.of_associative_ring_bracket] }
      have hprod : ∀ s, lieProduct U s v = actProduct π s v := fun s => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add a c ha hc => simp [ha, hc]
        | tmul a c => simp [lieProduct_tmul, actProduct_tmul, π]
      have hsum := hval U.space π v (fun i => (R.coroot i μ : k)) (rootCoefficient R hD μ)
        (fun i => by
          show lieAction U _ v = C ((R.coroot i μ : ℤ) : k) • v
          rw [(lieAction_gen U i).1, U.weightScalar_apply _ hv, map_intCast])
        (fun i => by
          show lieAction U _ v = 0
          rw [(lieAction_gen U i).2.1, hv0 i])
        (rootCoefficient_spec hD μ)
      rw [LinearMap.add_apply, hprod, hsum, U.weightScalar_apply _ hv]
      show C (R := k) _ • v + _ = _
      rw [← add_smul, ← map_add]
      congr 2
      rw [casimirValue, centralForm, finsum_mem_eq_finite_toFinset_sum _ hD.finite_positiveRoots]
      have hroot : ∀ β, B μ (R.rootHom β) =
          ∑ i, (β i : k) * (R.coroot i μ : k) / formWeight R B i := fun β => by
        rw [RootDatum.rootHom, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
          map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_zsmul, zsmul_eq_mul, hs μ, form_root hi, mul_div_assoc]
      simp only [hroot]
      ring
  obtain ⟨S, T, U, hS, hT, hU, hΩ⟩ := hΩ
  have h2 : IsUnit (2 : PowerSeries k) := by
    simpa [map_ofNat] using (isUnit_iff_ne_zero.2 (two_ne_zero (α := k))).map (C (R := k))
  refine h2.smul_left_cancel.1 (add_left_cancel (hΩ.symm.trans ?_))
  rw [huniq _ U hU, huniq _ S hS, huniq _ T hT, lieProduct_tensor, hts]
  have hsc : ((tensor V W).weightScalar fun μ => C (centralForm R hD B μ μ) :
        Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)) =
      rightFactor (V.weightScalar fun μ => C (centralForm R hD B μ μ)) +
        leftFactor (W.weightScalar fun μ => C (centralForm R hD B μ μ)) +
        (2 : PowerSeries k) • pairWeightScalar V W fun μ ν => C (centralForm R hD B μ ν) :=
    V.ext_tensor W fun μ ν v hv w hw => by
      refine ((tensor V W).weightScalar_apply _ (V.tmul_mem_tensorWeightSpace W hv hw)).trans ?_
      have e : centralForm R hD B (μ + ν) (μ + ν) =
          centralForm R hD B μ μ + centralForm R hD B ν ν + 2 * centralForm R hD B μ ν := by
        rw [centralForm_add, centralForm_symm hD hs hinj hi μ (μ + ν),
          centralForm_symm hD hs hinj hi ν (μ + ν), centralForm_add, centralForm_add,
          centralForm_symm hD hs hinj hi ν μ]
        ring
      simp [pairWeightScalar_tmul _ _ _ hv hw, V.weightScalar_apply _ hv,
        W.weightScalar_apply _ hw, TensorProduct.smul_tmul', TensorProduct.tmul_smul, e,
        add_smul, smul_smul, map_ofNat]
  show _ + (_ : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)) = _
  rw [hsc, ← rightFactor_apply, ← leftFactor_apply, map_add, map_add, smul_add]
  simp only [two_smul]
  abel

end Main

end Canon.WeightRepresentation

end
