import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.BaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorPower

/-!
# Extension of scalars and tensor products of weight representations

Extension of scalars commutes with the unit, with tensor products and with tensor powers, and
carries an endomorphism of one factor, or of two neighbouring factors, of a tensor power to that
of the extension.

## Main definitions

* `Canon.WeightRepresentation.baseChangeUnit`, `baseChangeTensor`, `baseChangePower`: the
  isomorphisms.
* `Canon.WeightRepresentation.baseChangePair`: the extension of an endomorphism of `Z ⊗ Z`.
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory TensorProduct.AlgebraTensorModule

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

namespace WeightRepresentation

variable (T : Type u) [CommRing T] [Algebra S T] (V W : WeightRepresentation R q)

section Ext

variable {T} {M N P Q : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module T Q]

/-- Linear maps out of the extension of a tensor product agree if they agree on extended pure
tensors. -/
theorem baseChange_ext₂ {f g : T ⊗[S] (M ⊗[S] N) →ₗ[T] Q}
    (h : ∀ a b, f (1 ⊗ₜ (a ⊗ₜ b)) = g (1 ⊗ₜ (a ⊗ₜ b))) : f = g :=
  LinearMap.ext fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul t w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
      | tmul a b =>
        rw [← mul_one t, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, h]

/-- Linear maps out of the extension of a threefold tensor product agree if they agree on extended
pure tensors. -/
theorem baseChange_ext₃ {f g : T ⊗[S] ((M ⊗[S] N) ⊗[S] P) →ₗ[T] Q}
    (h : ∀ a b c, f (1 ⊗ₜ ((a ⊗ₜ b) ⊗ₜ c)) = g (1 ⊗ₜ ((a ⊗ₜ b) ⊗ₜ c))) : f = g :=
  baseChange_ext₂ fun w c => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, ha, hb]
    | tmul a b => exact h a b c

end Ext

/-- The scalars of `K i` extend with the parameter. -/
theorem map_KValue (i : I) (μ : X) :
    algebraMap S T (KValue R q i μ) = (KValue R (baseParameter T q) i μ : T) := by
  simp only [KValue, baseParameter, ← map_pow, ← map_zpow]
  rfl

/-- The operator `K i` of the extension is the extension of `K i`. -/
theorem baseChange_K (i : I) : (V.baseChange T).K i = (V.K i).baseChange T :=
  (V.baseChange T).ext_weight fun μ x hx => by
    rw [(V.baseChange T).K_apply i hx]
    have h := V.mem_of_mem_baseChangeWeightSpace T (N := ⊥)
      ((V.K i).baseChange T - (KValue R (baseParameter T q) i μ : T) • LinearMap.id)
      (fun v hv => by
        rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
          V.K_apply i hv, TensorProduct.tmul_smul, ← algebraMap_smul T, map_KValue,
          LinearMap.id_apply,
          sub_self]) hx
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h
    exact h.symm

/-- The operator `K i⁻¹` of the extension is the extension of `K i⁻¹`. -/
theorem baseChange_Kinv (i : I) : (V.baseChange T).Kinv i = (V.Kinv i).baseChange T :=
  left_inv_eq_right_inv ((V.baseChange T).Kinv_mul_K i)
    (by rw [baseChange_K, ← LinearMap.baseChange_mul, K_mul_Kinv, LinearMap.baseChange_one])

/-- Extension of scalars commutes with the tensor product. -/
def baseChangeTensor :
    (V.tensor W).baseChange T ≅ (V.baseChange T).tensor (W.baseChange T) :=
  isoOfLinearEquiv (distribBaseChange S T V.space W.space)
    (fun l x hx => (V.tensor W).mem_of_mem_baseChangeWeightSpace T
      (N := (V.baseChange T).tensorWeightSpace (W.baseChange T) l)
      (distribBaseChange S T V.space W.space).toLinearMap
      (fun z hz => V.tensorWeightSpace_le W
        (N := (((V.baseChange T).tensorWeightSpace (W.baseChange T) l).restrictScalars S).comap
          ((distribBaseChange S T V.space W.space).toLinearMap.restrictScalars S ∘ₗ
            TensorProduct.mk S T (V.space ⊗[S] W.space) 1))
        (fun μ ν h a ha b hb => by
          subst h
          exact (V.baseChange T).tmul_mem_tensorWeightSpace (W.baseChange T)
            (V.tmul_mem_baseChangeWeightSpace T 1 ha)
            (W.tmul_mem_baseChangeWeightSpace T 1 hb)) hz)
      hx)
    (fun l => (V.baseChange T).tensorWeightSpace_le (W.baseChange T)
      (N := ((V.tensor W).baseChangeWeightSpace T l).comap
        (distribBaseChange S T V.space W.space).symm.toLinearMap)
      fun μ ν h x hx y hy => by
        subst h
        exact V.mem_of_mem_baseChangeWeightSpace T
          ((distribBaseChange S T V.space W.space).symm.toLinearMap ∘ₗ
            (TensorProduct.mk T (T ⊗[S] V.space) (T ⊗[S] W.space)).flip y)
          (fun a ha => W.mem_of_mem_baseChangeWeightSpace T
            ((distribBaseChange S T V.space W.space).symm.toLinearMap ∘ₗ
              TensorProduct.mk T (T ⊗[S] V.space) (T ⊗[S] W.space) (1 ⊗ₜ a))
            (fun b hb => by
              simpa using (V.tensor W).tmul_mem_baseChangeWeightSpace T 1
                (V.tmul_mem_tensorWeightSpace W ha hb)) hy) hx)
    (fun i x => LinearMap.congr_fun
      (f := (distribBaseChange S T V.space W.space).toLinearMap ∘ₗ (V.tensorE W i).baseChange T)
      (g := (V.baseChange T).tensorE (W.baseChange T) i ∘ₗ
        (distribBaseChange S T V.space W.space).toLinearMap)
      (ext fun t z => by
        induction z with
        | zero => simp
        | tmul a b =>
          have h := (V.baseChange T).tensorE_tmul (W.baseChange T) i (t ⊗ₜ a) (1 ⊗ₜ b)
          rw [baseChange_K] at h
          simp [tensorE_tmul, TensorProduct.tmul_add]
          exact h.symm
        | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]) x)
    (fun i x => LinearMap.congr_fun
      (f := (distribBaseChange S T V.space W.space).toLinearMap ∘ₗ (V.tensorF W i).baseChange T)
      (g := (V.baseChange T).tensorF (W.baseChange T) i ∘ₗ
        (distribBaseChange S T V.space W.space).toLinearMap)
      (ext fun t z => by
        induction z with
        | zero => simp
        | tmul a b =>
          have h := (V.baseChange T).tensorF_tmul (W.baseChange T) i (t ⊗ₜ a) (1 ⊗ₜ b)
          rw [baseChange_Kinv] at h
          simp [tensorF_tmul, TensorProduct.tmul_add]
          exact h.symm
        | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]) x)

/-- The comparison of tensor products on pure tensors. -/
theorem baseChangeTensor_tmul (t : T) (a : V.space) (b : W.space) :
    (baseChangeTensor T V W).hom.toLinearMap (t ⊗ₜ (a ⊗ₜ b)) = (t ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b) :=
  distribBaseChange_tmul S T a b t

variable (R q) in
/-- Extension of scalars carries the unit to the unit. -/
def baseChangeUnit : (unit R q).baseChange T ≅ unit R (baseParameter T q) :=
  isoOfLinearEquiv (TensorProduct.AlgebraTensorModule.rid S T T)
    (fun μ x hx => (unit R q).mem_of_mem_baseChangeWeightSpace T
      (N := (unit R (baseParameter T q)).weightSpace μ)
      (TensorProduct.AlgebraTensorModule.rid S T T).toLinearMap
      (fun v hv => by
        rcases eq_or_ne μ 0 with rfl | h
        · exact mem_unit_weightSpace_zero R _ _
        · rw [unit_weightSpace_eq_bot R q h, Submodule.mem_bot] at hv
          simp [hv]) hx)
    (fun μ x hx => by
      rcases eq_or_ne μ 0 with rfl | h
      · simpa using (unit R q).tmul_mem_baseChangeWeightSpace T x
          (mem_unit_weightSpace_zero R q 1)
      · rw [unit_weightSpace_eq_bot R _ h, Submodule.mem_bot] at hx
        simp [hx])
    (fun i x => by simp [LinearMap.baseChange_zero])
    (fun i x => by simp [LinearMap.baseChange_zero])

variable (Z : WeightRepresentation R q)

/-- Extension of scalars commutes with tensor powers. -/
def baseChangePower : ∀ n, (Z.tensorPower n).baseChange T ≅ (Z.baseChange T).tensorPower n
  | 0 => baseChangeUnit R q T
  | n + 1 => baseChangeTensor T (Z.tensorPower n) Z ≪≫
      MonoidalCategory.tensorIso (baseChangePower n) (Iso.refl (Z.baseChange T))

variable {Z}

/-- The extension of an endomorphism of `Z ⊗ Z`, on the tensor square of the extension. -/
def baseChangePair (c : tensor Z Z ⟶ tensor Z Z) :
    tensor (Z.baseChange T) (Z.baseChange T) ⟶ tensor (Z.baseChange T) (Z.baseChange T) :=
  (baseChangeTensor T Z Z).inv ≫ mapBaseChange T c ≫ (baseChangeTensor T Z Z).hom

/-- An extended endomorphism of a pair extends the endomorphism. -/
theorem baseChangePair_comp (c : tensor Z Z ⟶ tensor Z Z) (z : Z.space ⊗[S] Z.space) :
    (baseChangePair T c).toLinearMap ((baseChangeTensor T Z Z).hom.toLinearMap (1 ⊗ₜ z)) =
      (baseChangeTensor T Z Z).hom.toLinearMap (1 ⊗ₜ c.toLinearMap z) :=
  LinearMap.congr_fun (congrArg Hom.toLinearMap
    ((baseChangeTensor T Z Z).hom_inv_id_assoc
      (mapBaseChange T c ≫ (baseChangeTensor T Z Z).hom))) (1 ⊗ₜ z)

/-- The extension of an endomorphism at two neighbours is that of the extensions. -/
theorem baseChangePower_powerPair (c : tensor Z Z ⟶ tensor Z Z) :
    ∀ (n i : ℕ) (h : i + 1 < n),
      mapBaseChange T (powerPair c n i h) ≫ (baseChangePower T Z n).hom =
        (baseChangePower T Z n).hom ≫ powerPair (baseChangePair T c) n i h
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, h => absurd h (by omega)
  | n + 2, i, h => by
    rcases eq_or_ne i n with rfl | e
    · have hd : powerPair c (i + 2) i h = (associator (Z.tensorPower i) Z Z).hom ≫
          tensorHom (𝟙 (Z.tensorPower i)) c ≫ (associator (Z.tensorPower i) Z Z).inv := dif_pos rfl
      have hd' : powerPair (baseChangePair T c) (i + 2) i h =
          (associator ((Z.baseChange T).tensorPower i) _ _).hom ≫
          tensorHom (𝟙 ((Z.baseChange T).tensorPower i)) (baseChangePair T c) ≫
            (associator ((Z.baseChange T).tensorPower i) _ _).inv := dif_pos rfl
      rw [hd, hd']
      refine hom_ext (baseChange_ext₃ fun p x y => ?_)
      have key := baseChange_ext₂ (f := (baseChangePower T Z (i + 2)).hom.toLinearMap ∘ₗ
            LinearMap.baseChange T
              ((TensorProduct.assoc S _ _ _).symm.toLinearMap ∘ₗ TensorProduct.mk S _ _ p))
          (g := (TensorProduct.assoc T _ _ _).symm.toLinearMap ∘ₗ
            TensorProduct.mk T _ _ ((baseChangePower T Z i).hom.toLinearMap (1 ⊗ₜ p)) ∘ₗ
              (baseChangeTensor T Z Z).hom.toLinearMap) fun a b => rfl
      refine (LinearMap.congr_fun key (1 ⊗ₜ c.toLinearMap (x ⊗ₜ y))).trans ?_
      exact congrArg (fun z => (TensorProduct.assoc T _ _ _).symm
        ((baseChangePower T Z i).hom.toLinearMap (1 ⊗ₜ p) ⊗ₜ[T] z))
        (baseChangePair_comp T c (x ⊗ₜ y)).symm
    · have hd : powerPair c (n + 2) i h = tensorHom (powerPair c (n + 1) i (by omega)) (𝟙 Z) :=
        dif_neg e
      have hd' : powerPair (baseChangePair T c) (n + 2) i h =
          tensorHom (powerPair (baseChangePair T c) (n + 1) i (by omega)) (𝟙 _) := dif_neg e
      rw [hd, hd']
      exact hom_ext (baseChange_ext₂ fun p y =>
        congrArg (· ⊗ₜ[T] ((1 : T) ⊗ₜ[S] y)) (LinearMap.congr_fun
          (congrArg Hom.toLinearMap (baseChangePower_powerPair c (n + 1) i (by omega))) (1 ⊗ₜ p)))

/-- The extension of an endomorphism at one factor is that of the extension. -/
theorem baseChangePower_powerSingle (f : Z ⟶ Z) :
    ∀ (n i : ℕ) (h : i < n),
      mapBaseChange T (powerSingle f n i h) ≫ (baseChangePower T Z n).hom =
        (baseChangePower T Z n).hom ≫ powerSingle (mapBaseChange T f) n i h
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    refine hom_ext (baseChange_ext₂ fun p x => ?_)
    rcases eq_or_ne i n with rfl | e
    · have hd : powerSingle f (i + 1) i h = tensorHom (𝟙 (Z.tensorPower i)) f := dif_pos rfl
      have hd' : powerSingle (mapBaseChange T f) (i + 1) i h =
          tensorHom (𝟙 ((Z.baseChange T).tensorPower i)) (mapBaseChange T f) := dif_pos rfl
      rw [hd, hd']
      rfl
    · have hd : powerSingle f (n + 1) i h = tensorHom (powerSingle f n i (by omega)) (𝟙 Z) :=
        dif_neg e
      have hd' : powerSingle (mapBaseChange T f) (n + 1) i h =
          tensorHom (powerSingle (mapBaseChange T f) n i (by omega)) (𝟙 _) := dif_neg e
      rw [hd, hd']
      exact congrArg (· ⊗ₜ[T] ((1 : T) ⊗ₜ[S] x)) (LinearMap.congr_fun
        (congrArg Hom.toLinearMap (baseChangePower_powerSingle f n i (by omega))) (1 ⊗ₜ p))

end WeightRepresentation

end Canon
