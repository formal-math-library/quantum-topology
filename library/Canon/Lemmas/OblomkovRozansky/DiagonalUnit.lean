/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ContractedCone
import Canon.Lemmas.OblomkovRozansky.DiagonalFixedPart
import Canon.Lemmas.OblomkovRozansky.GeneratorRegularity
import Canon.Lemmas.OblomkovRozansky.RootOperators

/-!
# The unit law on a diagonal

Let `Y` be a factorisation of the potential of `𝒳_2` with trivial `G`. Pulled back to a diagonal of
the middle copy of `𝒳_3` along the map forgetting the glued copy and restricted to the invariants
of the torus of the middle copy, it maps to `Y` by restriction to `b = 1`. This map is natural in
`Y` and has acyclic cone from every free factorisation: the contraction along the field of
conjugation by a regular element contracts its kernel, as the action of the unipotent radical on
`Y` is locally nilpotent and the corrections raise a finite filtration.

## Main definitions

* `OblomkovRozansky.unitRestriction`: restriction to `b = 1` on the free module of `Y`.

## Main results

* `OblomkovRozansky.unitRestriction_natural`.
* `OblomkovRozansky.isModuleHom_unitRestriction`.
* `OblomkovRozansky.isTotallyAcyclicFrom_unitRestriction`.
-/

noncomputable section

open Matrix MatrixFactorization TensorProduct
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

variable {n : ℕ} {o : Fin 2}

/-- A form with values in a submodule is a tensor with coefficients there. -/
theorem mem_tensorFiltration_of_forall {Z I : Type*} [LinearOrder I] [Fintype I]
    {R : Subalgebra ℂ (Z → ℂ)} {W : Type*} [AddCommGroup W] [Module ℂ W] {U : Submodule ℂ W}
    {x : ScalarForms I R ⊗[ℂ] W} (h : ∀ T z, tensorToForms I R W x T z ∈ U) :
    x ∈ TensorContraction.tensorFiltration (ScalarForms I R) U := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective U.subtype (Submodule.ker_subtype U)
  have hx : x = (U.subtype ∘ₗ p).lTensor (ScalarForms I R) x := by
    refine tensorToForms_injective (funext fun T => funext fun z => ?_)
    have hf : ∀ y : ScalarForms I R ⊗[ℂ] W,
        tensorToForms I R W ((U.subtype ∘ₗ p).lTensor (ScalarForms I R) y) T z =
          U.subtype (p (tensorToForms I R W y T z)) := fun y => by
      induction y with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | tmul r w => simp
    rw [hf]
    exact (congrArg Subtype.val (LinearMap.congr_fun hp ⟨_, h T z⟩)).symm
  rw [hx, LinearMap.lTensor_comp, LinearMap.comp_apply]
  exact LinearMap.mem_range_self _ _

/-- A form of degree zero is a combination of functions times vectors. -/
theorem exists_rTensor_ofFunction {Z I : Type*} [LinearOrder I] [Fintype I]
    {R : Subalgebra ℂ (Z → ℂ)} {W : Type*} [AddCommGroup W] [Module ℂ W] {f : Z → W}
    (hf : f ∈ regularMaps R W) :
    ∃ y, tensorToForms I R W ((ScalarForms.ofFunction I R).toLinearMap.rTensor W y) =
      Forms.single ∅ f := by
  refine regularMaps_induction (P := fun f => ∃ y, tensorToForms I R W
    ((ScalarForms.ofFunction I R).toLinearMap.rTensor W y) = Forms.single ∅ f) hf
    (fun a ha v => ⟨⟨a, ha⟩ ⊗ₜ v, ?_⟩) fun u v ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', ?_⟩
  · funext T z
    by_cases h : T = ∅
    · subst h; simp [ScalarForms.coeff_ofFunction, Forms.single_apply_self]
    · simp [ScalarForms.coeff_ofFunction, Forms.single_apply_ne h]
  · rw [map_add, map_add, hy, hy']
    funext T z
    by_cases h : T = ∅
    · subst h; simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne h]

/-! ### The pull back to the diagonal -/

/-- The potential pulled back along the two maps of the diagonal agree. -/
theorem potential_diagonalInner (z : (diagonalSpace n o).Point) :
    potential n ((diagonalInner n o).toFun z) = potential n ((diagonalOuter n o).toFun z) := by
  obtain ⟨p, hb, hY⟩ := z
  fin_cases o
  · show Matrix.trace (p.X * ((p.g 1).val * p.Y 1 * ((p.g 1)⁻¹).val -
        (p.g 2).val * p.Y 2 * ((p.g 2)⁻¹).val)) =
      Matrix.trace (p.X * ((p.g 0).val * p.Y 0 * ((p.g 0)⁻¹).val -
        (p.g 2).val * p.Y 2 * ((p.g 2)⁻¹).val))
    rw [← hY]
    rfl
  · show Matrix.trace (p.X * ((p.g 0).val * p.Y 0 * ((p.g 0)⁻¹).val -
        (p.g 1).val * p.Y 1 * ((p.g 1)⁻¹).val)) =
      Matrix.trace (p.X * ((p.g 0).val * p.Y 0 * ((p.g 0)⁻¹).val -
        (p.g 2).val * p.Y 2 * ((p.g 2)⁻¹).val))
    rw [← hY]
    rfl

theorem restrictTorus_inner_duplicateTorus (s : ScaledTorus n 2) :
    restrictTorus n (diagonalInner n o).copies (duplicateTorus n o s) = s :=
  Prod.ext (funext fun i => congrArg s.1 (predAbove_succAbove_gluedCopy o i)) rfl

theorem restrictTorus_outer_extendTorus (s : ScaledTorus n 2) :
    restrictTorus n (diagonalOuter n o).copies (extendTorus n (1 : Fin 3) s) = s :=
  Prod.ext (funext fun i => Fin.insertNth_apply_succAbove (α := fun _ => Fin n → ℂˣ) (1 :
      Fin 3) 1 s.1 i) rfl

theorem duplicateTorus_eq (s : ScaledTorus n 2) :
    duplicateTorus n o s = extendTorus n (1 : Fin 3) s * copyTorusHom n (1 : Fin 3) (s.1 o) := by
  refine Prod.ext (funext fun k => ?_) (by simp [duplicateTorus, extendTorus, copyTorusHom])
  cases k using Fin.succAboveCases (1 : Fin 3) with
  | x => simp [duplicateTorus, extendTorus, copyTorusHom, predAbove_one]
  | p k => simp [duplicateTorus, extendTorus, copyTorusHom, predAbove_succAbove_one]

variable {Y : MixedFactorization (configurationSpace n 2) (potential n)}

/-- The torus and the parity on the pull back are those of `Y` along the torus of the copies
chosen by the map. -/
theorem generatorAction_pullbackObj (p : ScaledTorus n 3 × ℤˣ) :
    ((diagonalInner n o).pullbackObj Y).generatorAction p =
      Y.generatorAction (restrictTorus n (diagonalInner n o).copies p.1, p.2) := by
  obtain ⟨q, u⟩ := p
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp only [EquivariantFactorization.generatorAction, signedAction_one_right,
      signedAction_neg_one] <;> rfl

variable (Y) in
/-- The torus and the parity on the free module of the pull back to the diagonal. -/
def diagonalAction (o : Fin 2) : ScaledTorus n 3 × ℤˣ →*
    Module.End ℂ ((diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier) :=
  tensorAction (diagonalSpace n o).invariantAction
    (Y.generatorAction.comp
      ((restrictTorus n (diagonalInner n o).copies).prodMap (MonoidHom.id ℤˣ)))

theorem diagonalAction_tmul (p : ScaledTorus n 3 × ℤˣ) (r : (diagonalSpace n o).InvariantForms)
    (w : Y.carrier) :
    diagonalAction Y o p (r ⊗ₜ w) = (diagonalSpace n o).invariantAction p r ⊗ₜ
      Y.generatorAction (restrictTorus n (diagonalInner n o).copies p.1, p.2) w :=
  rfl

/-- The action on the free module of the pull back is that of `diagonalAction`. -/
theorem freeAction_pullbackObj :
    ((diagonalInner n o).pullbackObj Y).freeAction = diagonalAction Y o := by
  refine MonoidHom.ext fun p => TensorProduct.ext' fun r w => ?_
  show (diagonalSpace n o).invariantAction p r ⊗ₜ[ℂ]
    ((diagonalInner n o).pullbackObj Y).generatorAction p w = _
  rw [generatorAction_pullbackObj]
  rfl

variable (Y) in
/-- Restriction to `b = 1` on the free module. -/
def unitRestriction (o : Fin 2) :
    (diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier →ₗ[ℂ]
      (configurationSpace n 2).InvariantForms ⊗[ℂ] Y.carrier :=
  (diagonalRestriction n o).toLinearMap.rTensor Y.carrier

theorem unitRestriction_tmul (r : (diagonalSpace n o).InvariantForms) (w : Y.carrier) :
    unitRestriction Y o (r ⊗ₜ w) = diagonalRestriction n o r ⊗ₜ w :=
  rfl

theorem unitRestriction_smul (r : (diagonalSpace n o).InvariantForms)
    (x : (diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier) :
    unitRestriction Y o (r • x) = diagonalRestriction n o r • unitRestriction Y o x := by
  induction x with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul r' w => simp [smul_tmul', unitRestriction_tmul]

theorem unitRestriction_eq_outerCoeff (x : (diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier) :
    unitRestriction Y o x = (outerCoeff n o).toLinearMap.rTensor Y.carrier
      ((diagonalProjection n o).toLinearMap.rTensor Y.carrier x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul r w => rfl

/-- **Naturality.** Restriction to `b = 1` commutes with maps given by their columns. -/
theorem unitRestriction_natural {Y' :
    MixedFactorization (configurationSpace n 2) (potential n)}
    (L : Y.carrier →ₗ[ℂ] (configurationSpace n 2).InvariantForms ⊗[ℂ] Y'.carrier)
    (x : (diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier) :
    unitRestriction Y' o (extend (AlgHom.id ℂ _)
        ((diagonalInner n o).invariantComap.toLinearMap.rTensor Y'.carrier ∘ₗ L) x) =
      extend (AlgHom.id ℂ _) L (unitRestriction Y o x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul r w =>
    rw [extend_tmul, AlgHom.id_apply, unitRestriction_smul, unitRestriction_tmul, extend_tmul,
      AlgHom.id_apply, LinearMap.comp_apply]
    congr 1
    generalize L w = y
    induction y with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul ω v => simp [unitRestriction_tmul, diagonalRestriction_invariantComap_inner]

/-- Restriction to `b = 1` commutes with the tori along the duplicated torus. -/
theorem unitRestriction_freeAction (p : ScaledTorus n 2 × ℤˣ)
    (x : (diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier) :
    unitRestriction Y o (diagonalAction Y o
        ((duplicateTorus n o).prodMap (MonoidHom.id ℤˣ) p) x) =
      Y.freeAction p (unitRestriction Y o x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r w =>
    rw [diagonalAction_tmul, unitRestriction_tmul, diagonalRestriction_invariantAction]
    show _ ⊗ₜ[ℂ] Y.generatorAction (restrictTorus n (diagonalInner n o).copies
      (duplicateTorus n o p.1), p.2) w = _
    rw [restrictTorus_inner_duplicateTorus]
    rfl

variable (hY : Y.LeftTrivial)
include hY

/-- The total operator on the free module of the pull back to the diagonal. -/
def diagonalTotal (o : Fin 2) :
    Module.End ℂ ((diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier) :=
  EquivariantFactorization.freeTotal (hY.pullbackObj (diagonalInner n o))

/-- The total operator of the pull back on a tensor. -/
theorem diagonalTotal_tmul (r : (diagonalSpace n o).InvariantForms) (w : Y.carrier) :
    diagonalTotal hY o (r ⊗ₜ w) =
      (diagonalSpace n o).invariantCe r ⊗ₜ w + ScalarForms.parity r •
        (diagonalInner n o).invariantComap.toLinearMap.rTensor Y.carrier
          (EquivariantFactorization.freeTotal hY (1 ⊗ₜ w)) := by
  have e : ∀ c : (diagonalSpace n o).InvariantForms,
      c • ((1 : (diagonalSpace n o).InvariantForms) ⊗ₜ[ℂ] w) = c ⊗ₜ w := fun c => by
    rw [smul_tmul', smul_eq_mul, mul_one]
  have h1 : diagonalTotal hY o (1 ⊗ₜ w) =
      (diagonalInner n o).invariantComap.toLinearMap.rTensor Y.carrier
        (EquivariantFactorization.freeTotal hY (1 ⊗ₜ w)) :=
    EquivariantFactorization.freeTotal_pullback_one_tmul (diagonalInner n o) hY w
  have h : diagonalTotal hY o (r • (1 ⊗ₜ w)) = (diagonalSpace n o).invariantCe r • (1 ⊗ₜ w) +
      ScalarForms.parity r • diagonalTotal hY o (1 ⊗ₜ w) :=
    (EquivariantFactorization.isSemilinearFactor_freeTotal
      (hY.pullbackObj (diagonalInner n o))
      ((diagonalInner n o).comp_mem_leftInvariants (potential_mem_leftInvariants n))).map_smul r _
  rw [e, e, h1] at h
  exact h

/-- Restriction to `b = 1` commutes with the total operators. -/
theorem unitRestriction_freeTotal (x : (diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier) :
    unitRestriction Y o
        (diagonalTotal hY o x) =
      EquivariantFactorization.freeTotal hY (unitRestriction Y o x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul r w =>
    rw [diagonalTotal_tmul hY, map_add, unitRestriction_smul, unitRestriction_tmul,
      unitRestriction_tmul]
    have h := (EquivariantFactorization.isSemilinearFactor_freeTotal hY
      (potential_mem_leftInvariants n)).map_smul (diagonalRestriction n o r)
        ((1 : (configurationSpace n 2).InvariantForms) ⊗ₜ w)
    simp only [smul_tmul', smul_eq_mul, mul_one] at h
    rw [h, diagonalRestriction_invariantCe, diagonalRestriction_parity]
    congr 2
    generalize EquivariantFactorization.freeTotal hY (1 ⊗ₜ w) = y
    induction y with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul ω v => simp [unitRestriction_tmul, diagonalRestriction_invariantComap_inner]

/-- The contraction lowers an exhaustive filtration of `Y` on the values of the total operator:
the root operators are locally nilpotent and the corrections raise the filtration. -/
theorem exists_lowered_contraction :
    ∃ G : ℕ → Submodule ℂ Y.carrier, G 0 = ⊥ ∧ Monotone G ∧ (∀ w, ∃ j, w ∈ G j) ∧
      ∀ j, ∀ w ∈ G (j + 1), (diagonalContraction n o).rTensor Y.carrier
        ((diagonalInner n o).invariantComap.toLinearMap.rTensor Y.carrier
          (EquivariantFactorization.freeTotal hY (1 ⊗ₜ w))) ∈
          TensorContraction.tensorFiltration (diagonalSpace n o).InvariantForms (G j) := by
  obtain ⟨m, Φ, h0, hm, -, hrep, -, hraise⟩ := Y.filtered
  set f := diagonalContraction n o ∘ₗ (diagonalInner n o).invariantComap.toLinearMap with hf
  let T : Y.carrier →ₗ[ℂ] (diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier :=
    f.rTensor Y.carrier ∘ₗ EquivariantFactorization.freeTotal hY ∘ₗ TensorProduct.mk ℂ _ _ 1
  let z₀ : (configurationSpace n 2).Point :=
    ⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩
  obtain ⟨G, hG⟩ := exists_loweredFiltration (T := T) (N := rootOperator Y.rational)
    (r := fun a => f (ScalarForms.generator _ a)) h0 hm
    (fun a i w hw => rootOperator_mem Y.rational a (hrep i) hw)
    (exists_mem_annihilatedFiltration_rootOperator (configurationSpace n 2) z₀ Y.rational)
    fun i w hw => by
      set x := EquivariantFactorization.freeTotal hY (1 ⊗ₜ w) -
        ∑ a, (ScalarForms.generator _ a : (configurationSpace n 2).InvariantForms) ⊗ₜ
          rootOperator Y.rational a w with hx
      have hTw : T w - ∑ a, f (ScalarForms.generator _ a) ⊗ₜ rootOperator Y.rational a w =
          f.rTensor Y.carrier x := by simp [T, hx, map_sum]
      have hforms : Y.toForms x = fun U z => Y.diff U z w := by
        rw [hx, map_sub, EquivariantFactorization.toForms_freeTotal,
          EquivariantFactorization.toForms_one_tmul, map_sum, sub_eq_iff_eq_add']
        show (configurationSpace n 2).ce Y.rep _ +
          (configurationSpace n 2).act Y.sign Y.sign Y.diff _ = _
        congr 1
        · rw [BorelSpace.ce, BorelSpace.ceOn_single_empty,
            Finset.filter_true_of_mem fun a _ => Finset.mem_univ _]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [BorelSpace.lie_const_eq_rootOperator, EquivariantFactorization.toForms_tmul]
          rfl
        · funext U z
          exact BorelSpace.act_single_const w U z
      obtain ⟨y, hy⟩ := exists_rTensor_ofFunction (I := Root n 2) (Y.toForms_mem x ∅)
      set x₀ := (ScalarForms.ofFunction (Root n 2)
        (configurationSpace n 2).leftInvariants).toLinearMap.rTensor Y.carrier y
      have hx₀ : f.rTensor Y.carrier x₀ = 0 := by
        show f.rTensor Y.carrier (LinearMap.rTensor _ _ y) = 0
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
          show f ∘ₗ (ScalarForms.ofFunction (Root n 2)
              (configurationSpace n 2).leftInvariants).toLinearMap = 0 from
            LinearMap.ext fun a => by
              show diagonalContraction n o ((diagonalInner n o).invariantComap
                (ScalarForms.ofFunction _ _ a)) = 0
              rw [BorelSpace.Morphism.invariantComap_ofFunction]
              exact diagonalContraction_ofFunction _, LinearMap.rTensor_zero,
          LinearMap.zero_apply]
      have hmem : x - x₀ ∈ TensorContraction.tensorFiltration _ (Φ (i + 1)) :=
        mem_tensorFiltration_of_forall fun U z => by
          rw [map_sub, hy, Pi.sub_apply, Pi.sub_apply]
          by_cases hU : U = ∅
          · subst hU
            rw [Forms.single_apply_self, sub_self]
            exact zero_mem _
          · rw [Forms.single_apply_ne hU, Pi.zero_apply, sub_zero]
            exact (congrFun (congrFun hforms U) z) ▸ hraise U hU z i w hw
      rw [hTw, ← sub_add_cancel x x₀, map_add, hx₀, add_zero]
      obtain ⟨x', hx'⟩ := hmem
      refine ⟨f.rTensor _ x', ?_⟩
      rw [← hx', ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  refine ⟨G, hG.1, hG.2.1, hG.2.2.1, fun j w hw => ?_⟩
  have h := hG.2.2.2 j w hw
  rwa [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]

/-- The contraction has invertible anticommutator with the total operator on the kernel of the
projection. -/
theorem bijOn_anticommutator :
    Set.BijOn
      (fun x => diagonalTotal hY o
          ((diagonalContraction n o).rTensor Y.carrier x) +
        (diagonalContraction n o).rTensor Y.carrier
          (diagonalTotal hY o x))
      {x | (diagonalProjection n o).toLinearMap.rTensor Y.carrier x = 0}
      {x | (diagonalProjection n o).toLinearMap.rTensor Y.carrier x = 0} := by
  obtain ⟨J, hππ, hπL, hπJ, hJL, hLJ, hmem, -, hdπ, -, hall⟩ := exists_eulerInverse (n := n) (o :=
      o)
  obtain ⟨G, hG0, hmono, hex, hG⟩ := exists_lowered_contraction (o := o) hY
  set π := (diagonalProjection n o).toLinearMap
  have hι : ∀ x, π.rTensor Y.carrier ((diagonalContraction n o).rTensor Y.carrier x) = 0 :=
    fun x => by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        show π ∘ₗ diagonalContraction n o = 0 from
          LinearMap.ext diagonalProjection_diagonalContraction,
        LinearMap.rTensor_zero, LinearMap.zero_apply]
  refine TensorContraction.bijective_anticommutator hπL hπJ hJL hLJ hG0 hmono hex
    (fun x _ => hι x) (fun x hx => ?_) (fun j x hx => ?_)
  · rw [show x = (1 - π).rTensor Y.carrier x by
      rw [LinearMap.rTensor_sub, LinearMap.sub_apply, hx, sub_zero]
      exact (LinearMap.rTensor_id_apply Y.carrier _ x).symm]
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul r w =>
      have h1 : diagonalProjection n o ((1 - π) r) = 0 := by
        show π ((1 - π) r) = 0
        rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, ← Module.End.mul_apply, hππ,
          sub_self]
      have hd : π ((diagonalSpace n o).invariantCe ((1 - π) r)) = 0 := by
        refine (LinearMap.congr_fun hdπ.eq _).symm.trans ?_
        rw [Module.End.mul_apply, show π ((1 - π) r) = 0 from h1, map_zero]
      have hσ : diagonalProjection n o (ScalarForms.parity ((1 - π) r)) = 0 := by
        rw [← invariantAction_sign, diagonalProjection_invariantAction, h1, map_zero]
      rw [LinearMap.rTensor_tmul, diagonalTotal_tmul hY, map_add, LinearMap.rTensor_tmul, hd,
        zero_tmul, zero_add]
      generalize (diagonalInner n o).invariantComap.toLinearMap.rTensor Y.carrier
        (EquivariantFactorization.freeTotal hY (1 ⊗ₜ w)) = y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [smul_add, map_add, ha, hb, add_zero]
      | tmul r' v =>
        rw [smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul]
        show diagonalProjection n o (_ * r') ⊗ₜ[ℂ] v = 0
        rw [map_mul, hσ, zero_mul, zero_tmul]
  · obtain ⟨z, rfl⟩ := hx
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      convert add_mem ha hb using 1
      simp only [map_add]
      abel
    | tmul r w =>
      have hsmul : ∀ (c : (diagonalSpace n o).InvariantForms)
          (y : (diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier),
          (diagonalContraction n o).rTensor Y.carrier (c • y) =
            diagonalContraction n o c • y +
              ScalarForms.parity c • (diagonalContraction n o).rTensor Y.carrier y := fun c y => by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [smul_add, map_add, ha, hb]; abel
        | tmul r' v => simp [smul_tmul', diagonalContraction_mul, add_tmul]
      rw [LinearMap.lTensor_tmul]
      have key : ∀ u : Y.carrier,
          diagonalTotal hY o
              ((diagonalContraction n o).rTensor Y.carrier (r ⊗ₜ u)) +
            (diagonalContraction n o).rTensor Y.carrier
              (diagonalTotal hY o (r ⊗ₜ u)) -
            ((diagonalSpace n o).invariantCe * diagonalContraction n o +
              diagonalContraction n o * (diagonalSpace n o).invariantCe).rTensor Y.carrier
                (r ⊗ₜ u) =
          r • (diagonalContraction n o).rTensor Y.carrier
            ((diagonalInner n o).invariantComap.toLinearMap.rTensor Y.carrier
              (EquivariantFactorization.freeTotal hY (1 ⊗ₜ u))) := fun u => by
        rw [LinearMap.rTensor_tmul, diagonalTotal_tmul hY, diagonalTotal_tmul hY,
          map_add, hsmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          parity_diagonalContraction, ScalarForms.parity_parity, neg_smul, LinearMap.add_apply,
          Module.End.mul_apply, Module.End.mul_apply, add_tmul]
        abel
      rw [key]
      have hr : ∀ y, r • y = (LinearMap.mulLeft ℂ r).rTensor Y.carrier y := fun y => by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => rw [smul_add, map_add, ha, hb]
        | tmul r' v => rfl
      rw [hr]
      exact TensorContraction.rTensor_mem_tensorFiltration _ (hG j w w.2)

omit hY

/-! ### The section -/

/-- The diagonal of `b` as an element of the torus. -/
def transitionWeight (z : (diagonalSpace n o).Point) : Fin n → ℂˣ := fun i =>
  ⟨(diagonalTransition n o i i : (diagonalSpace n o).Point → ℂ) z,
    (diagonalTransitionInv n o i i : (diagonalSpace n o).Point → ℂ) z,
    diagonalTransition_diag_mul z i, by rw [mul_comm]; exact diagonalTransition_diag_mul z i⟩

variable (Y) in
/-- The translate of a vector by the inverse of the diagonal of `b`, as a function. -/
def sectionField (o : Fin 2) (w : Y.carrier) : (diagonalSpace n o).Point → Y.carrier := fun z =>
  Y.rep (torusIncl (GL (Fin n) ℂ) n 2 (copyTorusHom n o (transitionWeight z)⁻¹)) w

theorem sectionField_mem (w : Y.carrier) :
    sectionField Y o w ∈ regularMaps (diagonalSpace n o).leftInvariants Y.carrier := by
  refine comp_mem_regularMaps (R' := (diagonalSpace n o).leftInvariants)
    (fun z : (diagonalSpace n o).Point =>
      torusIncl (GL (Fin n) ℂ) n 2 (copyTorusHom n o (transitionWeight z)⁻¹)) (fun a ha => ?_)
    (Y.rational w)
  have hconst : ∀ c : ℂ, (fun _ : (diagonalSpace n o).Point => c) ∈
      (diagonalSpace n o).leftInvariants := fun c => Subalgebra.algebraMap_mem _ c
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨b, hb, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨⟨k, i⟩, rfl⟩) | hx
    · exact hconst (b 1)
    · by_cases hij : i = j
      · subst hij
        by_cases hk : k = o
        · subst hk
          convert (diagonalTransitionInv n k i i).2 using 1
          funext z
          simp [-map_inv, torusIncl, strongIncl, copyTorusHom, transitionWeight]
        · convert hconst 1 using 1
          funext z
          simp [-map_inv, torusIncl, strongIncl, copyTorusHom, hk]
      · convert hconst 0 using 1
        funext z
        simp [-map_inv, torusIncl, strongIncl, hij]
    · by_cases hk : k = o
      · subst hk
        convert (diagonalTransition n k i i).2 using 1
        funext z
        have h : ((diagonalTransitionInv n k i i : (diagonalSpace n k).Point → ℂ) z)⁻¹ =
            (diagonalTransition n k i i : (diagonalSpace n k).Point → ℂ) z :=
          inv_eq_of_mul_eq_one_left (diagonalTransition_diag_mul z i)
        simp [-map_inv, torusIncl, strongIncl, copyTorusHom, transitionWeight, h]
      · convert hconst 1 using 1
        funext z
        simp [-map_inv, torusIncl, strongIncl, copyTorusHom, hk]
    · rcases hx with rfl | rfl | rfl | rfl <;>
      · convert hconst 1 using 1
        funext z
        simp [-map_inv, torusIncl, strongIncl, copyTorusHom]
  | algebraMap c => exact hconst c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

variable (Y) in
/-- The section of the restriction to `b = 1`. -/
def unitSection (o : Fin 2) :
    Y.carrier →ₗ[ℂ] (diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier :=
  (formsInEquiv _ _ _).symm.toLinearMap ∘ₗ LinearMap.codRestrict _
    { toFun := fun w => Forms.single ∅ (sectionField Y o w)
      map_add' := fun u v => by
        funext T z
        by_cases h : T = ∅
        · subst h
          simp [Forms.single_apply_self, sectionField]
        · simp [Forms.single_apply_ne h]
      map_smul' := fun c u => by
        funext T z
        by_cases h : T = ∅
        · subst h
          simp [Forms.single_apply_self, sectionField]
        · simp [Forms.single_apply_ne h] }
    fun w => single_mem_formsIn ∅ (sectionField_mem w)

theorem tensorToForms_unitSection (w : Y.carrier) :
    tensorToForms (Root n 3) (diagonalSpace n o).leftInvariants Y.carrier (unitSection Y o w) =
      Forms.single ∅ (sectionField Y o w) :=
  congrArg Subtype.val ((formsInEquiv _ _ _).apply_symm_apply _)

/-- The section splits the restriction. -/
theorem unitRestriction_unitSection (w : Y.carrier) :
    unitRestriction Y o (unitSection Y o w) = 1 ⊗ₜ w := by
  obtain ⟨y, hy⟩ := exists_rTensor_ofFunction (I := Root n 3) (sectionField_mem (o := o) w)
  have hsec : unitSection Y o w = (ScalarForms.ofFunction (Root n 3)
      (diagonalSpace n o).leftInvariants).toLinearMap.rTensor Y.carrier y :=
    tensorToForms_injective (by rw [tensorToForms_unitSection, hy])
  have hE : unitRestriction Y o (unitSection Y o w) =
      (outerCoeff n o).toLinearMap.rTensor Y.carrier (unitSection Y o w) := by
    rw [hsec]
    show (diagonalRestriction n o).toLinearMap.rTensor Y.carrier _ = _
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (f :=
        (outerCoeff n o).toLinearMap.rTensor _),
      ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
    congr 2
    exact LinearMap.ext fun a =>
      (diagonalRestriction_ofFunction a).trans (outerCoeff_ofFunction a).symm
  refine tensorToForms_injective (funext fun U => funext fun p => ?_)
  rw [hE, tensorToForms_outerCoeff, tensorToForms_unitSection]
  by_cases hU : U = ∅
  · subst hU
    rw [Finset.map_empty, Forms.single_apply_self, tensorToForms_tmul, ScalarForms.coeff_one,
      Forms.single_apply_self, one_smul]
    show Y.rep _ w = w
    have h : transitionWeight (unitPoint o p) = 1 := funext fun i => Units.ext <| by
      show (diagonalTransitionElement (unitPoint o p) : GL (Fin n) ℂ).val i i = 1
      simp [diagonalTransitionElement_unitPoint]
    rw [h, inv_one, map_one, map_one, map_one, Module.End.one_apply]
  · rw [Forms.single_apply_ne (by simpa using hU), tensorToForms_tmul, ScalarForms.coeff_one,
      Forms.single_apply_ne hU]
    simp

theorem restrictTorus_inner_mul (q : ScaledTorus n 3) :
    restrictTorus n (diagonalInner n o).copies q *
        copyTorusHom n o (q.1 (gluedCopy o) * (q.1 1)⁻¹) =
      restrictTorus n (diagonalOuter n o).copies q := by
  refine Prod.ext (funext fun i => ?_) (by simp [restrictTorus, copyTorusHom])
  show q.1 ((gluedCopy o).succAbove i) * _ = q.1 ((1 : Fin 3).succAbove i)
  by_cases hi : i = o
  · subst hi
    have h : (gluedCopy i).succAbove i = 1 := by revert i; decide
    simp [copyTorusHom, h]
  · have h : (gluedCopy o).succAbove i = (1 : Fin 3).succAbove i := by
      revert hi o i
      decide
    simp [copyTorusHom, hi, h]

/-- The section intertwines the torus of the outer copies. -/
theorem unitSection_freeAction (p : ScaledTorus n 3 × ℤˣ) (w : Y.carrier) :
    diagonalAction Y o p (unitSection Y o w) =
      unitSection Y o
        (Y.generatorAction (restrictTorus n (diagonalOuter n o).copies p.1, p.2) w) := by
  have hone : ∀ (q : ScaledTorus n 3) (v : Y.carrier),
      diagonalAction Y o (q, 1) (unitSection Y o v) =
        unitSection Y o
          (Y.generatorAction (restrictTorus n (diagonalOuter n o).copies q, 1) v) := fun q v => by
    refine tensorToForms_injective (funext fun T => funext fun z => ?_)
    refine (BorelSpace.tensorToForms_tensorAction_one _ q (unitSection Y o v) T z).trans ?_
    rw [MonoidHom.comp_apply, tensorToForms_unitSection, tensorToForms_unitSection]
    by_cases hT : T = ∅
    · subst hT
      rw [Forms.single_apply_self, Forms.single_apply_self]
      simp only [monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_smul,
        EquivariantFactorization.generatorAction, MonoidHom.coe_prodMap, Prod.map_apply,
        MonoidHom.id_apply, signedAction_one_right, MonoidHom.comp_apply, sectionField]
      rw [← Module.End.mul_apply, ← map_mul, ← map_mul, ← Module.End.mul_apply, ← map_mul,
        ← map_mul, ← restrictTorus_inner_mul q]
      congr 3
      have h : transitionWeight ((torusIncl (GL (Fin n) ℂ) n 3 q)⁻¹ • z) =
          (q.1 (gluedCopy o))⁻¹ * transitionWeight z * q.1 1 := funext fun i => Units.ext <| by
        show (diagonalTransition n o i i : (diagonalSpace n o).Point → ℂ) _ = _
        rw [diagonalTransition_torus]
        rfl
      rw [h, mul_comm (copyTorusHom n o (transitionWeight z)⁻¹),
        mul_assoc (restrictTorus n (diagonalInner n o).copies q), ← map_mul]
      congr 2
      funext i
      simp [mul_comm, mul_left_comm]
    · simp [Forms.single_apply_ne hT]
  obtain ⟨q, u⟩ := p
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact hone q w
  · have hsign : diagonalAction Y o (1, -1) (unitSection Y o w) =
        unitSection Y o (Y.generatorAction (1, -1) w) := by
      refine tensorToForms_injective (funext fun T => funext fun z => ?_)
      refine (BorelSpace.tensorToForms_tensorAction_sign _ (unitSection Y o w) T z).trans ?_
      rw [MonoidHom.comp_apply, tensorToForms_unitSection, tensorToForms_unitSection]
      by_cases hT : T = ∅
      · subst hT
        simp [EquivariantFactorization.generatorAction, signedAction_neg_one, sectionField,
          Forms.single_apply_self, Y.sign_rep, map_one]
      · simp [Forms.single_apply_ne hT]
    have h1 : ((q, -1) : ScaledTorus n 3 × ℤˣ) = (q, 1) * (1, -1) := by simp
    have h2 : ((restrictTorus n (diagonalOuter n o).copies q, -1) : ScaledTorus n 2 × ℤˣ) =
        (restrictTorus n (diagonalOuter n o).copies q, 1) * (1, -1) := by simp
    rw [h1, map_mul, Module.End.mul_apply, hsign, hone]
    show unitSection Y o _ = unitSection Y o (Y.generatorAction
      (restrictTorus n (diagonalOuter n o).copies (q * 1), 1 * -1) w)
    rw [mul_one, one_mul, h2, map_mul, Module.End.mul_apply]

/-! ### The cone -/

variable {M :
    Type*} [AddCommGroup M] [Module ℂ M] [Module (configurationSpace n 2).InvariantForms M]
  [IsScalarTower ℂ (configurationSpace n 2).InvariantForms M]
  {ρM : ScaledTorus n 2 × ℤˣ →* Module.End ℂ M}
  {Ψ : M →ₗ[ℂ] (diagonalSpace n o).InvariantForms ⊗[ℂ] Y.carrier} {DM : Module.End ℂ M}
  (hΨ : IsFixedPart (diagonalOuter n o).invariantComap
    ((extendTorus n (1 : Fin 3)).prodMap (MonoidHom.id ℤˣ))
    ((MonoidHom.inl (ScaledTorus n 3) ℤˣ).comp (copyTorusHom n (1 : Fin 3)))
    ρM (diagonalAction Y o) Ψ)
  (hY : Y.LeftTrivial)
  (hDM : ∀ x, Ψ (DM x) =
    diagonalTotal hY o (Ψ x))

include hΨ hDM

omit [IsScalarTower ℂ (configurationSpace n 2).InvariantForms M] in
/-- The invariant part is a semilinear factorisation of the potential. -/
theorem isSemilinearFactor_diagonal :
    IsSemilinearFactor ScalarForms.parity (configurationSpace n 2).invariantCe
      (EquivariantFactorization.invariantPotential (potential_mem_leftInvariants n)) DM :=
  hΨ.isSemilinearFactor (σ' := ScalarForms.parity) (d' := (diagonalSpace n o).invariantCe)
    (fun _ => BorelSpace.Morphism.invariantComap_parity _ _)
    (fun _ => BorelSpace.Morphism.invariantComap_invariantCe _ _)
    ((BorelSpace.Morphism.invariantComap_invariantPotential _ _).trans (ScalarForms.ext (by
      simp only [EquivariantFactorization.invariantPotential, ScalarForms.coeff_mk]
      exact congrArg _ (funext fun z => (potential_diagonalInner z).symm))))
    (EquivariantFactorization.isSemilinearFactor_freeTotal _
      ((diagonalInner n o).comp_mem_leftInvariants (potential_mem_leftInvariants n))) hDM

omit [IsScalarTower ℂ (configurationSpace n 2).InvariantForms M] in
/-- **Restriction to `b = 1` is a map of modules.** -/
theorem isModuleHom_unitRestriction :
    IsModuleHom (Ω := (configurationSpace n 2).InvariantForms) ρM Y.freeAction DM
      (EquivariantFactorization.freeTotal hY) (unitRestriction Y o ∘ₗ Ψ) where
  map_smul' ω x := by
    rw [LinearMap.comp_apply, hΨ.map_scalar, unitRestriction_smul,
      diagonalRestriction_invariantComap_outer]
    rfl
  comm x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hDM, unitRestriction_freeTotal hY]
  intertwines p x := by
    rw [MonoidHom.one_apply, Units.val_one, one_smul, LinearMap.comp_apply, LinearMap.comp_apply,
      hΨ.map_action]
    refine (unitRestriction_freeAction p (Ψ x)).symm.trans (congrArg _ ?_)
    obtain ⟨s, u⟩ := p
    show diagonalAction Y o (duplicateTorus n o s, u) (Ψ x) =
      diagonalAction Y o (extendTorus n (1 : Fin 3) s, u) (Ψ x)
    rw [duplicateTorus_eq, show ((extendTorus n (1 : Fin 3) s * copyTorusHom n (1 : Fin 3) (s.1 o),
        u) : ScaledTorus n 3 × ℤˣ) = (extendTorus n (1 : Fin 3) s, u) *
          (copyTorusHom n (1 : Fin 3) (s.1 o), 1) by simp, map_mul, Module.End.mul_apply]
    exact congrArg _ (hΨ.fixed x (s.1 o))

/-- **The unit law.** The cone of restriction to `b = 1` is acyclic in every degree from every
free factorisation. -/
theorem isTotallyAcyclicFrom_unitRestriction {P : Type*} [AddCommGroup P] [Module ℂ P]
    {ρ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ P}
    {DX : Module.End ℂ ((configurationSpace n 2).InvariantForms ⊗[ℂ] P)} :
    IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n 2 1) ρ DX
      (moduleConeAction (ScalarForms.parity (I := Root n 2)
          (R := (configurationSpace n 2).leftInvariants))
        (degreeCharacter n 2 1) Y.freeAction ρM)
      (moduleConeOperator ScalarForms.parity (EquivariantFactorization.freeTotal hY) DM
        (unitRestriction Y o ∘ₗ Ψ)) := by
  set act := diagonalAction Y o with hact
  set T := diagonalTotal hY o
  set ι' := (diagonalContraction n o).rTensor Y.carrier with hι'
  set π' := (diagonalProjection n o).toLinearMap.rTensor Y.carrier with hπ'
  have hq := isModuleHom_unitRestriction hΨ hY hDM
  have hχκ : ∀ c : Fin n → ℂˣ, degreeCharacter n 3 1
      ((MonoidHom.inl _ ℤˣ).comp (copyTorusHom n (1 : Fin 3)) c) = 1 :=
    fun c => degreeCharacter_copyTorusHom _ _ c
  have hιρ : IntertwinesUpTo act act (degreeCharacter n 3 1)⁻¹ ι' := by
    intro p x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
    | tmul r w =>
      show tensorAction _ _ p (diagonalContraction n o r ⊗ₜ[ℂ] w) = _
      rw [tensorAction_tmul, intertwinesUpTo_diagonalContraction p r, ← smul_tmul']
      rfl
  have hTρ : IntertwinesUpTo act act (degreeCharacter n 3 1) T :=
    by
    rw [hact, ← freeAction_pullbackObj]
    exact EquivariantFactorization.intertwinesUpTo_freeTotal (hY.pullbackObj (diagonalInner n o))
  have hιfix : ∀ x c, act
      ((MonoidHom.inl _ ℤˣ).comp (copyTorusHom n (1 : Fin 3)) c) (ι' (Ψ x)) = ι' (Ψ x) :=
    hΨ.fixed_of_intertwinesUpTo (fun c => by rw [MonoidHom.inv_apply, hχκ, inv_one]) hιρ
  let ιM := hΨ.restrictEnd ι' hιfix
  have hιM : ∀ x, Ψ (ιM x) = ι' (Ψ x) := hΨ.map_restrictEnd ι' hιfix
  have hsecfix : ∀ w c, act ((MonoidHom.inl _ ℤˣ).comp (copyTorusHom n (1 : Fin 3)) c)
      (unitSection Y o w) = unitSection Y o w := fun w c => by
    show act (copyTorusHom n (1 : Fin 3) c, 1) _ = _
    have h1 : restrictTorus n (diagonalOuter n o).copies (copyTorusHom n (1 : Fin 3) c) = 1 := by
      refine Prod.ext (funext fun i => ?_) rfl
      show Pi.mulSingle (M := fun _ : Fin 3 => Fin n → ℂˣ) 1 c ((1 : Fin 3).succAbove i) = 1
      exact Pi.mulSingle_eq_of_ne (M := fun _ : Fin 3 => Fin n → ℂˣ) (Fin.succAbove_ne _ _) c
    rw [hact, unitSection_freeAction]
    show unitSection Y o (Y.generatorAction
      (restrictTorus n (diagonalOuter n o).copies (copyTorusHom n (1 : Fin 3) c), 1) w) = _
    rw [h1,
      show ((1, 1) : ScaledTorus n 2 × ℤˣ) = 1 from rfl, map_one, Module.End.one_apply]
  let v : Y.carrier →ₗ[ℂ] M := (LinearEquiv.ofInjective Ψ hΨ.injective).symm.toLinearMap ∘ₗ
    (unitSection Y o).codRestrict (LinearMap.range Ψ)
      fun w => hΨ.mem_range_of_fixed (hsecfix w)
  have hv : ∀ w, Ψ (v w) = unitSection Y o w := fun w => by
    have h := congrArg Subtype.val ((LinearEquiv.ofInjective Ψ hΨ.injective).apply_symm_apply
      ((unitSection Y o).codRestrict (LinearMap.range Ψ)
        (fun w => hΨ.mem_range_of_fixed (hsecfix w)) w))
    rwa [LinearEquiv.ofInjective_apply] at h
  have hπι : ∀ x, π' (ι' x) = 0 := fun x => by
    rw [hπ', hι', ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show (diagonalProjection n o).toLinearMap ∘ₗ diagonalContraction n o = 0 from
        LinearMap.ext diagonalProjection_diagonalContraction,
      LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hqι : ∀ x, unitRestriction Y o (ι' x) = 0 := fun x => by
    rw [unitRestriction_eq_outerCoeff, ← hπ', hπι, map_zero]
  have hπρ : ∀ p x, π' (act p x) = act p (π' x) := fun p x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul r w =>
      show diagonalProjection n o ((diagonalSpace n o).invariantAction p r) ⊗ₜ[ℂ] _ = _
      rw [diagonalProjection_invariantAction]
      rfl
  have hππ : ∀ x, π' (π' x) = π' x := fun x => by
    obtain ⟨J, h, -⟩ := exists_eulerInverse (n := n) (o := o)
    rw [hπ', ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    exact congrArg (fun f => LinearMap.rTensor Y.carrier f x) h
  have hker : ∀ x, unitRestriction Y o (Ψ x) = 0 ↔ π' (Ψ x) = 0 := fun x => by
    refine ⟨fun h => eq_zero_of_outerCoeff_eq_zero (Y.generatorAction.comp
      ((restrictTorus n (diagonalInner n o).copies).prodMap (MonoidHom.id ℤˣ))) (hππ _) (fun c =>
          ?_)
      ((unitRestriction_eq_outerCoeff _).symm.trans h),
      fun h => by rw [unitRestriction_eq_outerCoeff, ← hπ', h, map_zero]⟩
    exact (hπρ _ _).symm.trans (congrArg π' (hΨ.fixed x c))
  obtain ⟨hmaps, hinj, hsurj⟩ := bijOn_anticommutator (o := o) hY
  refine isTotallyAcyclicFrom_retraction (isSemilinearFactor_diagonal hΨ hY hDM)
    (EquivariantFactorization.isSemilinearFactor_freeTotal hY (potential_mem_leftInvariants n))
    ScalarForms.parity_parity BorelSpace.parity_invariantCe
    (EquivariantFactorization.parity_invariantPotential _) BorelSpace.invariantAction_one
    (hΨ.map_action_smul (a' := (diagonalSpace n o).invariantAction) (fun p ω => by
        rw [BorelSpace.Morphism.invariantAction_invariantComap]
        obtain ⟨s, u⟩ := p
        show _ = (diagonalOuter n o).invariantComap ((configurationSpace n 2).invariantAction
          (restrictTorus n (diagonalOuter n o).copies (extendTorus n (1 : Fin 3) s), u) ω)
        rw [restrictTorus_outer_extendTorus])
      fun p ω x => tensorAction_smul BorelSpace.invariantAction_mul p ω x)
    (hΨ.intertwinesUpTo (fun p => degreeCharacter_extendTorus _ _ p) hTρ hDM)
    (EquivariantFactorization.intertwinesUpTo_freeTotal hY)
    hq.map_smul' (fun x => (hq.comm x).symm) hq.intertwines (v := v)
    (fun w => by rw [LinearMap.comp_apply, hv, unitRestriction_unitSection])
    (fun p w => hΨ.injective <| by
      rw [hΨ.map_action, hv, MonoidHom.one_apply, Units.val_one, one_smul, hv,
        unitSection_freeAction]
      obtain ⟨s, u⟩ := p
      show unitSection Y o (Y.generatorAction (restrictTorus n (diagonalOuter n o).copies
        (extendTorus n (1 : Fin 3) s), u) w) = _
      rw [restrictTorus_outer_extendTorus])
    (ι := ιM) (fun ω x => hΨ.injective <| by
      rw [hιM, hΨ.map_scalar, hΨ.map_scalar, hιM,
        BorelSpace.Morphism.invariantComap_parity]
      generalize Ψ x = y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, smul_add, ha, hb]
      | tmul r w =>
        rw [smul_tmul', hι', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul',
          smul_eq_mul, smul_eq_mul, diagonalContraction_mul, diagonalContraction_comap, zero_mul,
          zero_add])
    (hΨ.intertwinesUpTo (fun p => by
      rw [MonoidHom.inv_apply, MonoidHom.inv_apply, degreeCharacter_extendTorus]) hιρ hιM)
    (fun x _ => by rw [LinearMap.comp_apply, hιM, hqι]) ⟨fun x hx => ?_, fun x hx y hy e => ?_,
      fun y hy => ?_⟩
  · show unitRestriction Y o (Ψ (_ + _)) = 0
    rw [map_add, map_add, hDM, unitRestriction_freeTotal hY, hιM, hιM, hqι, hqι, map_zero,
      add_zero]
  · refine hΨ.injective (hinj ((hker x).1 hx) ((hker y).1 hy) ?_)
    simpa [map_add, hDM, hιM] using congrArg Ψ e
  · obtain ⟨x, hx, e⟩ := hsurj ((hker y).1 hy)
    obtain ⟨x', rfl⟩ := hΨ.mem_range_of_fixed (y := x) fun c => by
      refine hinj ?_ hx ?_
      · show π' (act _ x) = 0
        rw [hπρ, show π' x = 0 from hx, map_zero]
      · have hc : ∀ {f : Module.End ℂ _} {χ : ScaledTorus n 3 × ℤˣ →* ℂˣ},
            IntertwinesUpTo act act χ f →
            χ ((MonoidHom.inl _ ℤˣ).comp (copyTorusHom n (1 : Fin 3)) c) = 1 → ∀ z,
            f (act ((MonoidHom.inl _ ℤˣ).comp (copyTorusHom n (1 : Fin 3)) c) z) =
              act ((MonoidHom.inl _ ℤˣ).comp (copyTorusHom n (1 : Fin 3)) c) (f z) :=
          fun hf hχ z => by rw [hf, hχ, Units.val_one, one_smul]
        have hι1 := hc hιρ (by rw [MonoidHom.inv_apply, hχκ, inv_one])
        show T (ι' _) + ι' (T _) = T (ι' x) + ι' (T x)
        rw [hι1, hc hTρ (hχκ c), hc hTρ (hχκ c), hι1, ← map_add]
        exact (congrArg _ e).trans ((hΨ.fixed y c).trans e.symm)
    refine ⟨x', (hker x').2 hx, hΨ.injective ?_⟩
    simpa [map_add, hDM, hιM] using e

end OblomkovRozansky
