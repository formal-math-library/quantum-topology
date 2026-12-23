/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FreeModuleCone
import Canon.Lemmas.OblomkovRozansky.RootModule
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Free modules with operators of the roots

A finite-dimensional space with weights and constant operators of the roots extends to a free
module over the functions. Every finite module with operators of the roots is a quotient of one
of these: a weight vector generates a finite-dimensional space stable under the operators, as
they are locally nilpotent.

## Main definitions

* `MatrixFactorization.RootCoefficients`: the finite-dimensional spaces.
* `MatrixFactorization.RootCoefficients.baseChange`: the free module.

## Main results

* `MatrixFactorization.RootModule.exists_coefficients`: the free module onto a given one.
* `MatrixFactorization.RootCoefficients.exists_fixed_weightVector`: a common null vector.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ}

/-- A finite-dimensional space with weights and operators of the roots. -/
structure RootCoefficients (n ℓ : ℕ) where
  /-- The underlying space. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [complexModule : Module ℂ carrier]
  [finiteDimensional : FiniteDimensional ℂ carrier]
  /-- The torus and the parity. -/
  action : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ carrier
  iSup_weightVectors : ⨆ c, weightVectors action c = ⊤
  /-- The operators of the roots. -/
  operator : Root n ℓ → Module.End ℂ carrier
  operator_action : ∀ (a : Root n ℓ) (x : ScaledTorus n ℓ × ℤˣ) (m : carrier),
    operator a (action x m) = (rootScale a x.1 : ℂ) • action x (operator a m)
  relations : RootRelations operator
  nilpotent : ∀ a m, ∃ k : ℕ, (operator a ^ k) m = 0

namespace RootCoefficients

instance instAddCommGroup (C : RootCoefficients n ℓ) : AddCommGroup C.carrier :=
  C.addCommGroup

instance instComplexModule (C : RootCoefficients n ℓ) : Module ℂ C.carrier :=
  C.complexModule

instance instFiniteDimensional (C : RootCoefficients n ℓ) : FiniteDimensional ℂ C.carrier :=
  C.finiteDimensional

variable (C : RootCoefficients n ℓ)

/-- An operator maps a weight vector to one. -/
theorem operator_mem_weightVectors {c : ScaledTorus n ℓ × ℤˣ →* ℂ} {v : C.carrier}
    (hv : v ∈ weightVectors C.action c) (a : Root n ℓ) :
    C.operator a v ∈ weightVectors C.action
      (c * toCharacter ((rootScale a).comp (MonoidHom.fst _ _))⁻¹) := fun x => by
  have h := C.operator_action a x v
  rw [hv x, map_smul] at h
  refine (smul_right_injective _ (rootScale a x.1).ne_zero) ?_
  simp only
  rw [← h, smul_smul]
  simp [toCharacter, mul_comm]

/-- A nonzero space has a weight vector killed by all the operators. -/
theorem exists_fixed_weightVector [Nontrivial C.carrier] :
    ∃ v : C.carrier, v ≠ 0 ∧ (∃ c, v ∈ weightVectors C.action c) ∧ ∀ a, C.operator a v = 0 := by
  obtain ⟨c, v, hv, hne⟩ : ∃ c, ∃ v ∈ weightVectors C.action c, v ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨v, hv⟩ := exists_ne (0 : C.carrier)
    refine hv ((Submodule.mem_bot ℂ).1 ?_)
    rw [← show (⨆ c, weightVectors C.action c) = ⊥ from
      iSup_eq_bot.2 fun c => (Submodule.eq_bot_iff _).2 (h c), C.iSup_weightVectors]
    exact Submodule.mem_top
  suffices key : ∀ j, ∀ v c, v ∈ annihilatedFiltration C.operator Set.univ j →
      v ∈ weightVectors C.action c → v ≠ 0 →
        ∃ w : C.carrier, w ≠ 0 ∧ (∃ c, w ∈ weightVectors C.action c) ∧
          ∀ a, C.operator a w = 0 by
    obtain ⟨j, hj⟩ := C.relations.exists_mem_annihilatedFiltration C.nilpotent v
    exact key j v c hj hv hne
  intro j
  induction j with
  | zero => exact fun v _ hj _ hne => absurd ((Submodule.mem_bot ℂ).1 hj) hne
  | succ j ih =>
    intro v c hj hv hne
    by_cases h : ∀ a, C.operator a v = 0
    · exact ⟨v, hne, ⟨c, hv⟩, h⟩
    push Not at h
    obtain ⟨a, ha⟩ := h
    exact ih _ _ (mem_annihilatedFiltration_succ.1 hj a (Set.mem_univ a))
      (C.operator_mem_weightVectors hv a) ha

/-- A stable subspace. -/
def sub (U : Submodule ℂ C.carrier) (hact : ∀ x, ∀ v ∈ U, C.action x v ∈ U)
    (hop : ∀ a, ∀ v ∈ U, C.operator a v ∈ U) : RootCoefficients n ℓ where
  carrier := U
  action := restrictAction C.action U hact
  iSup_weightVectors := iSup_weightVectors_restrictAction _ _ fun v _ =>
    orbit_mem_span_characters C.iSup_weightVectors v
  operator a := (C.operator a).restrict (hop a)
  operator_action a x v := Subtype.ext (C.operator_action a x v)
  relations := C.relations.restrict U hop
  nilpotent a := exists_restrict_pow_apply_eq_zero U (hop a) (C.nilpotent a)

/-- The quotient by a stable subspace. -/
def quotient (U : Submodule ℂ C.carrier) (hact : ∀ x, ∀ v ∈ U, C.action x v ∈ U)
    (hop : ∀ a, ∀ v ∈ U, C.operator a v ∈ U) : RootCoefficients n ℓ where
  carrier := C.carrier ⧸ U
  action :=
    { toFun := fun x => U.mapQ U (C.action x) (hact x)
      map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp)
      map_mul' := fun x y => Submodule.linearMap_qext _ (LinearMap.ext fun v => by simp) }
  iSup_weightVectors := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U y
    have hv : v ∈ ⨆ c, weightVectors C.action c := C.iSup_weightVectors ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | zero => exact zero_mem _
    | add v w _ _ hv hw => exact add_mem (hv trivial) (hw trivial)
    | mem c v hv =>
      exact Submodule.mem_iSup_of_mem c fun x =>
        (congrArg U.mkQ (hv x)).trans (map_smul U.mkQ _ v)
  operator a := U.mapQ U (C.operator a) (hop a)
  operator_action a x y := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U y
    exact (congrArg U.mkQ (C.operator_action a x v)).trans (map_smul U.mkQ _ _)
  relations := C.relations.mapQ U hop
  nilpotent a y := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U y
    obtain ⟨k, hk⟩ := C.nilpotent a v
    refine ⟨k, ?_⟩
    have key : ∀ j, (U.mapQ U (C.operator a) (hop a) ^ j) (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk ((C.operator a ^ j) v) := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
    rw [key, hk]
    rfl

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} (S : BorelSpace G R₀ n ℓ)

/-- The torus and the parity on the free module. -/
def freeAction : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ (S.ring ⊗[ℂ] C.carrier) :=
  tensorAction ((S.ringRep.comp (torusIncl G n ℓ)).comp (MonoidHom.fst _ _)) C.action

/-- The operators of the roots on the free module. -/
def freeOperator (a : Root n ℓ) : Module.End ℂ (S.ring ⊗[ℂ] C.carrier) :=
  LinearMap.rTensor C.carrier (S.rootDerivation a) + LinearMap.lTensor S.ring (C.operator a)

theorem freeAction_tmul (x : ScaledTorus n ℓ × ℤˣ) (g : S.ring) (w : C.carrier) :
    C.freeAction S x (g ⊗ₜ w) = S.ringRep (torusIncl G n ℓ x.1) g ⊗ₜ C.action x w :=
  tensorAction_tmul _ _ x g w

theorem freeOperator_tmul (a : Root n ℓ) (g : S.ring) (w : C.carrier) :
    C.freeOperator S a (g ⊗ₜ w) = S.rootDerivation a g ⊗ₜ w + g ⊗ₜ C.operator a w := by
  simp [freeOperator]

theorem freeAction_smul (x : ScaledTorus n ℓ × ℤˣ) (f : S.ring) (m : S.ring ⊗[ℂ] C.carrier) :
    C.freeAction S x (f • m) = S.ringRep (torusIncl G n ℓ x.1) f • C.freeAction S x m :=
  tensorAction_smul (fun y g g' => S.ringRep_mul (torusIncl G n ℓ y.1) g g') x f m

theorem freeOperator_smul (a : Root n ℓ) (f : S.ring) (m : S.ring ⊗[ℂ] C.carrier) :
    C.freeOperator S a (f • m) = S.rootDerivation a f • m + f • C.freeOperator S a m := by
  induction m with
  | zero => simp
  | tmul g w =>
    simp [smul_tmul', smul_eq_mul, freeOperator_tmul, S.rootDerivation_mul, add_tmul, add_assoc]
  | add m m' hm hm' =>
    rw [smul_add, map_add, hm, hm', map_add, smul_add, smul_add]
    abel

theorem freeOperator_action (a : Root n ℓ) (x : ScaledTorus n ℓ × ℤˣ)
    (m : S.ring ⊗[ℂ] C.carrier) :
    C.freeOperator S a (C.freeAction S x m) =
      (rootScale a x.1 : ℂ) • C.freeAction S x (C.freeOperator S a m) := by
  induction m with
  | zero => simp
  | tmul g w =>
    rw [freeAction_tmul, freeOperator_tmul, S.rootDerivation_torus, C.operator_action,
      freeOperator_tmul, map_add, freeAction_tmul, freeAction_tmul, smul_add, smul_tmul',
      ← tmul_smul]
  | add m m' hm hm' => rw [map_add, map_add, hm, hm', map_add, map_add, smul_add]

theorem rootRelations_freeOperator : RootRelations (C.freeOperator S) := fun a b => by
  refine TensorProduct.ext' fun g w => ?_
  have key : ∀ p q : Root n ℓ, compOperator (C.freeOperator S) p q (g ⊗ₜ w) =
      compOperator S.rootDerivation p q g ⊗ₜ w + g ⊗ₜ compOperator C.operator p q w :=
    fun p q => by
      simp only [compOperator]
      split_ifs <;> simp [freeOperator_tmul]
  have h₁ := LinearMap.congr_fun (S.rootRelations_rootDerivation a b) g
  have h₂ := LinearMap.congr_fun (C.relations a b) w
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at h₁ h₂
  rw [LinearMap.sub_apply (compOperator (C.freeOperator S) a b), key, key, add_sub_add_comm,
    ← sub_tmul, ← tmul_sub, ← h₁, ← h₂, sub_tmul, tmul_sub]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, freeOperator_tmul, map_add]
  abel

theorem exists_freeOperator_pow_eq_zero (a : Root n ℓ) (m : S.ring ⊗[ℂ] C.carrier) :
    ∃ k : ℕ, (C.freeOperator S a ^ k) m = 0 := by
  let A := LinearMap.rTensor C.carrier (S.rootDerivation a)
  let B := LinearMap.lTensor S.ring (C.operator a)
  have hcomm : Commute A B := TensorProduct.ext' fun g w => by simp [A, B]
  induction m with
  | zero => exact ⟨0, map_zero _⟩
  | tmul g w =>
    obtain ⟨p, hp⟩ := exists_rootOperator_pow_eq_zero S.isRationalRep_ringRep a g
    obtain ⟨q, hq⟩ := C.nilpotent a w
    refine ⟨p + q, ?_⟩
    show ((A + B) ^ (p + q)) (g ⊗ₜ w) = 0
    rw [hcomm.add_pow, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [A, B, Module.End.mul_apply, Module.End.natCast_apply, LinearMap.rTensor_pow,
      LinearMap.lTensor_pow, map_nsmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    rcases le_or_gt p i with hi | hi
    · rw [show (S.rootDerivation a ^ i) g = 0 from Module.End.pow_map_zero_of_le hi hp,
        zero_tmul, nsmul_zero]
    · rw [Module.End.pow_map_zero_of_le (show q ≤ p + q - i by omega) hq, tmul_zero, nsmul_zero]
  | add m m' hm hm' =>
    obtain ⟨p, hp⟩ := hm
    obtain ⟨q, hq⟩ := hm'
    exact ⟨max p q, by rw [map_add, Module.End.pow_map_zero_of_le (le_max_left p q) hp,
      Module.End.pow_map_zero_of_le (le_max_right p q) hq, add_zero]⟩

theorem iSup_weightVectors_freeAction : ⨆ c, weightVectors (C.freeAction S) c = ⊤ := by
  have h₀ := IsRationalRep.iSup_weightVectors S.isRationalRep_ringRep
  have h₁ := iSup_weightVectors_comp h₀ (MonoidHom.fst (ScaledTorus n ℓ) ℤˣ)
  exact iSup_weightVectors_tensorAction h₁ C.iSup_weightVectors

/-- The free module on the coefficients. -/
def baseChange : RootModule S where
  carrier := S.ring ⊗[ℂ] C.carrier
  addCommGroup := TensorProduct.addCommGroup
  complexModule := TensorProduct.leftModule
  module := TensorProduct.leftModule
  action := C.freeAction S
  action_smul := C.freeAction_smul S
  iSup_weightVectors := C.iSup_weightVectors_freeAction S
  operator := C.freeOperator S
  operator_smul := C.freeOperator_smul S
  operator_action := C.freeOperator_action S
  relations := C.rootRelations_freeOperator S
  nilpotent := C.exists_freeOperator_pow_eq_zero S
  finite := inferInstanceAs (Module.Finite S.ring (S.ring ⊗[ℂ] C.carrier))

end RootCoefficients

namespace RootModule

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  (M : RootModule S)

/-- An operator maps a weight vector to one. -/
theorem operator_mem_weightVectors {c : ScaledTorus n ℓ × ℤˣ →* ℂ} {v : M.carrier}
    (hv : v ∈ weightVectors M.action c) (a : Root n ℓ) :
    M.operator a v ∈ weightVectors M.action
      (c * toCharacter ((rootScale a).comp (MonoidHom.fst _ _))⁻¹) := fun x => by
  have h := M.operator_action a x v
  rw [hv x, map_smul] at h
  refine (smul_right_injective _ (rootScale a x.1).ne_zero) ?_
  simp only
  rw [← h, smul_smul]
  simp [toCharacter, mul_comm]

/-- A vector lies in a finite-dimensional subspace stable under the weights and the operators. -/
theorem exists_stable (v : M.carrier) :
    ∃ U : Submodule ℂ M.carrier, FiniteDimensional ℂ U ∧ v ∈ U ∧
      (∀ x, ∀ u ∈ U, M.action x u ∈ U) ∧ ∀ a, ∀ u ∈ U, M.operator a u ∈ U := by
  have hv : v ∈ ⨆ c, weightVectors M.action c := M.iSup_weightVectors ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero => exact ⟨⊥, inferInstance, zero_mem _, by simp, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨U, hU, hvU, hU₁, hU₂⟩ := hv
    obtain ⟨U', hU', hwU', hU'₁, hU'₂⟩ := hw
    refine ⟨U ⊔ U', inferInstance, Submodule.add_mem_sup hvU hwU', fun x u hu => ?_,
      fun a u hu => ?_⟩ <;> obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hu <;> rw [map_add]
    · exact Submodule.add_mem_sup (hU₁ x p hp) (hU'₁ x q hq)
    · exact Submodule.add_mem_sup (hU₂ a p hp) (hU'₂ a q hq)
  | mem c v hv =>
    obtain ⟨j, hj⟩ := M.relations.exists_mem_annihilatedFiltration M.nilpotent v
    induction j generalizing v c with
    | zero =>
      exact ⟨⊥, inferInstance, hj, by simp, by simp⟩
    | succ j ih =>
      choose U hU hvU hU₁ hU₂ using fun a => ih _ _ (M.operator_mem_weightVectors hv a)
        (mem_annihilatedFiltration_succ.1 hj a (Set.mem_univ a))
      refine ⟨Submodule.span ℂ {v} ⊔ ⨆ a, U a, inferInstance,
        Submodule.mem_sup_left (Submodule.mem_span_singleton_self v), fun x u hu => ?_,
        fun b u hu => ?_⟩
      · refine (?_ : Submodule.span ℂ {v} ⊔ ⨆ a, U a ≤
          (Submodule.span ℂ {v} ⊔ ⨆ a, U a).comap (M.action x)) hu
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_sup]
        refine sup_le_sup ?_ ?_
        · rw [Submodule.map_span, Set.image_singleton, hv x, Submodule.span_singleton_le_iff_mem]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
        · rw [Submodule.map_iSup]
          exact iSup_mono fun a => Submodule.map_le_iff_le_comap.2 (hU₁ a x)
      · refine (?_ : Submodule.span ℂ {v} ⊔ ⨆ a, U a ≤
          (Submodule.span ℂ {v} ⊔ ⨆ a, U a).comap (M.operator b)) hu
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_sup]
        refine sup_le ?_ ?_
        · rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
          exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem b (hvU b))
        · rw [Submodule.map_iSup]
          exact le_sup_of_le_right
            (iSup_mono fun a => Submodule.map_le_iff_le_comap.2 (hU₂ a b))

/-- **Free covers.** A finite module is a quotient of a free one. -/
theorem exists_coefficients :
    ∃ (C : RootCoefficients n ℓ) (f : (C.baseChange S).carrier →ₗ[S.ring] M.carrier),
      Function.Surjective f ∧ RootOperators.IsHom f := by
  classical
  obtain ⟨s, hs⟩ := M.finite.fg_top
  choose U hU hvU hU₁ hU₂ using fun v : s => M.exists_stable v.1
  let V : Submodule ℂ M.carrier := ⨆ v, U v
  have hV₁ : ∀ x, ∀ u ∈ V, M.action x u ∈ V := fun x u hu => by
    refine (?_ : V ≤ V.comap (M.action x)) hu
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_iSup]
    exact iSup_mono fun v => Submodule.map_le_iff_le_comap.2 (hU₁ v x)
  have hV₂ : ∀ a, ∀ u ∈ V, M.operator a u ∈ V := fun a u hu => by
    refine (?_ : V ≤ V.comap (M.operator a)) hu
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_iSup]
    exact iSup_mono fun v => Submodule.map_le_iff_le_comap.2 (hU₂ v a)
  have : FiniteDimensional ℂ V := inferInstance
  let C : RootCoefficients n ℓ :=
    { carrier := V
      action := restrictAction M.action V hV₁
      iSup_weightVectors := iSup_weightVectors_restrictAction _ _ fun v _ =>
        orbit_mem_span_characters M.iSup_weightVectors v
      operator := fun a => (M.operator a).restrict (hV₂ a)
      operator_action := fun a x v => Subtype.ext (M.operator_action a x v)
      relations := M.relations.restrict V hV₂
      nilpotent := fun a => exists_restrict_pow_apply_eq_zero V (hV₂ a) (M.nilpotent a) }
  let f : S.ring ⊗[ℂ] C.carrier →ₗ[S.ring] M.carrier := LinearMap.liftBaseChange S.ring V.subtype
  have hf : ∀ (g : S.ring) (w : V), f (g ⊗ₜ[ℂ] w) = g • w.1 := fun g w =>
    LinearMap.liftBaseChange_tmul S.ring V.subtype g w
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    intro v hv
    exact ⟨(1 : S.ring) ⊗ₜ[ℂ] (⟨v, Submodule.mem_iSup_of_mem ⟨v, hv⟩ (hvU ⟨v, hv⟩)⟩ : V),
      (hf _ _).trans (one_smul _ v)⟩
  have hact : ∀ x (m : S.ring ⊗[ℂ] C.carrier), M.action x (f m) = f (C.freeAction S x m) := by
    intro x m
    induction m with
    | zero => simp
    | tmul g w =>
      rw [C.freeAction_tmul, hf, hf, M.action_smul]
      rfl
    | add m m' hm hm' => simp only [map_add, hm, hm']
  have hop : ∀ a (m : S.ring ⊗[ℂ] C.carrier), f (C.freeOperator S a m) = M.operator a (f m) := by
    intro a m
    induction m with
    | zero => simp
    | tmul g w =>
      rw [C.freeOperator_tmul, map_add, hf, hf, hf, M.operator_smul]
      rfl
    | add m m' hm hm' => simp only [map_add, hm, hm']
  exact ⟨C, f, hsurj, hact, hop⟩

end RootModule

end MatrixFactorization
