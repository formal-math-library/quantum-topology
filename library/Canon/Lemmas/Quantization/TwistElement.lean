import Canon.Lemmas.Quantization.FibreTwist
import Canon.Lemmas.Quantization.QuasitriangularDimodule
import Canon.Lemmas.Quantization.TwistQUE

/-!
# The twist of a quasitriangular Lie bialgebra

For a quasitriangular Lie bialgebra `(g, r)` and a Drinfeld associator `Φ` the tensor structure of
the fibre functor on `g`-modules is the left multiplication by a series `G` over `U ⊗ U`, which
twists `Φ(t₁₂, t₂₃)` for `t = r + r₂₁` to `1`, has constant term `1`, is sent to `1` by the
counits and satisfies `G₂₁ exp(h t / 2) G⁻¹ ≡ 1 + h r` modulo `h²`.

## Main definitions

* `LieBialgebra.FormalDimod.twistElement`: the coefficients of `G`.

## Main results

* `LieBialgebra.exists_twist`: the existence of such a series.
-/

open CategoryTheory MonoidalCategory FormalHom TensorProduct
open UniversalEnvelopingAlgebra (ι comulAlgHom comulLeft comulRight leg12 leg23 counitTensorLeft
  counitTensorRight)

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option maxSynthPendingDepth 3

namespace LieBialgebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g} {r : g ⊗[k] g}
  {a : Dimodule L (UniversalEnvelopingAlgebra k g)}

/-- The counit of `U(g)` used for the comonoid is the counit. -/
theorem counit_eq_counitAlgHom :
    UniversalEnvelopingAlgebra.hopfAlgebra.counit k g =
      UniversalEnvelopingAlgebra.counitAlgHom k g :=
  UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext k g fun x => by
    rw [UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι, UniversalEnvelopingAlgebra.counitAlgHom,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl

/-- The tensor square of the left regular structure acts through the coproduct. -/
theorem tensor_act_eq_comulAlgHom (hact : a.act = envAct k g) (x : g)
    (z : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    (a.tensor a).act x z = comulAlgHom k g (ι k x) * z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    rw [comulAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
    simp [Dimodule.tensor, hact, UniversalEnvelopingAlgebra.primitiveLieHom, add_mul,
      -UniversalEnvelopingAlgebra.ι_apply]
  | add s t hs ht => rw [map_add, mul_add, hs, ht]

/-- The pairing action on the square of the left regular structure is left multiplication. -/
theorem pairAction_eq_mul (hact : a.act = envAct k g) (t : g ⊗[k] g)
    (z : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    Dimodule.pairAction a a t z =
      TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap t * z := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp [Dimodule.pairAction_tmul, hact, -UniversalEnvelopingAlgebra.ι_apply]
    | add s s' hs hs' => rw [map_add, mul_add, hs, hs']
  | add s s' hs hs' => rw [map_add, map_add, LinearMap.add_apply, add_mul, hs, hs']

/-- Right multiplication is a morphism of a canonical left regular structure. -/
theorem isHom_mulRight (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g)
    (p : UniversalEnvelopingAlgebra k g) :
    Dimodule.IsHom LinearMap.id a a (LinearMap.mulRight k p) :=
  ha.isHom ha fun x v => by simp [hact, mul_assoc, -UniversalEnvelopingAlgebra.ι_apply]

/-- The coproduct followed by a right multiplication is a morphism into the tensor square. -/
theorem isHom_mulRight_comul (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g)
    (w : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    Dimodule.IsHom LinearMap.id a (a.tensor a)
      (LinearMap.mulRight k w ∘ₗ (comulAlgHom k g).toLinearMap) :=
  ha.isHom (ha.tensor ha) fun x v => by
    rw [tensor_act_eq_comulAlgHom hact]
    simp [hact, mul_assoc, -UniversalEnvelopingAlgebra.ι_apply]

/-- The counit into the unit object is a morphism. -/
theorem isHom_counitUnit (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g) :
    Dimodule.IsHom LinearMap.id a (Dimodule.trivial L (ULift.{v} k))
      ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
        (UniversalEnvelopingAlgebra.counitAlgHom k g).toLinearMap) :=
  ha.isHom Dimodule.isCanonical_trivial fun x v => ULift.ext _ _ <| by
    simp [hact, ← counit_eq_counitAlgHom, UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι,
      -UniversalEnvelopingAlgebra.ι_apply]

namespace FormalDimod

variable [Algebra ℚ k] (Φ : UnitAssociator k)

/-- The coefficients of the twist: the value of the tensor structure at `1 ⊗ 1`. -/
noncomputable def twistElement (a : Dimodule L (UniversalEnvelopingAlgebra k g)) (n : ℕ) :
    UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g :=
  fibreTwist Φ a a n (1 ⊗ₜ[k] 1)

/-- The tensor structure on the left regular modules is left multiplication by the twist. -/
theorem fibreTwist_eq_mul (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g) (n : ℕ)
    (z : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    fibreTwist Φ a a n z = twistElement Φ a n * z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    have h := fibreTwist_natural Φ (isHom_mulRight ha hact p) (isHom_mulRight ha hact q) n
      (1 ⊗ₜ[k] 1)
    simp only [TensorProduct.map_tmul, LinearMap.mulRight_apply, one_mul] at h
    rw [h, twistElement]
    induction fibreTwist Φ a a n (1 ⊗ₜ[k] 1) using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add s t hs ht => rw [map_add, add_mul, hs, ht]
  | add s t hs ht => rw [map_add, mul_add, hs, ht]

/-- The tensor structure on `U ⊗ U` and `U` at the unit is `(Δ ⊗ id) G`. -/
theorem fibreTwist_tensor_left (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g)
    (n : ℕ) :
    fibreTwist Φ (a.tensor a) a n ((1 ⊗ₜ[k] 1) ⊗ₜ[k] 1) =
      TensorProduct.map (comulAlgHom k g).toLinearMap LinearMap.id (twistElement Φ a n) := by
  have h := fibreTwist_natural Φ (isHom_mulRight_comul ha hact 1) (Dimodule.IsHom.id a) n
    (1 ⊗ₜ[k] 1)
  simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.mulRight_one,
    LinearMap.id_comp, LinearMap.id_apply] at h
  rw [Algebra.TensorProduct.one_def] at h
  exact h

/-- The tensor structure on `U` and `U ⊗ U` is left multiplication by `(id ⊗ Δ) G`. -/
theorem fibreTwist_tensor_right (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g)
    (n : ℕ) (z : UniversalEnvelopingAlgebra k g ⊗[k]
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) :
    fibreTwist Φ a (a.tensor a) n z = comulRight k g (twistElement Φ a n) * z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p w =>
    have h := fibreTwist_natural Φ (isHom_mulRight ha hact p) (isHom_mulRight_comul ha hact w) n
      (1 ⊗ₜ[k] 1)
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
      LinearMap.mulRight_apply, one_mul] at h
    rw [h, twistElement]
    induction fibreTwist Φ a a n (1 ⊗ₜ[k] 1) using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [comulRight]
    | add s t hs ht => rw [map_add, map_add, add_mul, hs, ht]
  | add s t hs ht => rw [map_add, mul_add, hs, ht]

/-- The tensor structure in the first two factors followed by the reassociation. -/
theorem assoc_rTensor_fibreTwist (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g)
    (n : ℕ) (w : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    TensorProduct.assoc k _ _ _ ((fibreTwist Φ a a n).rTensor (UniversalEnvelopingAlgebra k g)
        (TensorProduct.map (comulAlgHom k g).toLinearMap LinearMap.id w)) =
      leg12 k g (twistElement Φ a n) * comulLeft k g w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.id_apply,
      fibreTwist_eq_mul Φ ha hact]
    change Algebra.TensorProduct.assoc k k k _ _ _
        ((twistElement Φ a n * comulAlgHom k g p) ⊗ₜ[k] q) =
      Algebra.TensorProduct.assoc k k k _ _ _ (twistElement Φ a n ⊗ₜ[k] 1) *
        Algebra.TensorProduct.assoc k k k _ _ _ (comulAlgHom k g p ⊗ₜ[k] q)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]

/-- The tensor structure in the last two factors. -/
theorem lTensor_fibreTwist (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g)
    (n : ℕ) (z : UniversalEnvelopingAlgebra k g ⊗[k]
      (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) :
    (fibreTwist Φ a a n).lTensor (UniversalEnvelopingAlgebra k g) z =
      leg23 k g (twistElement Φ a n) * z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p w => simp [fibreTwist_eq_mul Φ ha hact, leg23]
  | add s t hs ht => rw [map_add, mul_add, hs, ht]

/-- The associativity constraint at `1` is the value of `Φ` at the legs of `r + r₂₁`. -/
theorem assocSeries_apply_one (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g)
    (n : ℕ) :
    Dimodule.assocSeries Φ.1 a a a n ((1 ⊗ₜ[k] 1) ⊗ₜ[k] 1) =
      PowerSeries.coeff n (Associator.eval Φ.1
        (leg12 k g (TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
          (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
          (r + TensorProduct.comm k g g r)))
        (leg23 k g (TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
          (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
          (r + TensorProduct.comm k g g r)))) := by
  let t := TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
    (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap (r + TensorProduct.comm k g g r)
  let A := UniversalEnvelopingAlgebra k g ⊗[k]
    (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
  let h := (TensorProduct.assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
    (UniversalEnvelopingAlgebra k g)).toLinearMap
  let U := UniversalEnvelopingAlgebra k g
  have h₁₂ : h ∘ₗ Dimodule.casimir (Dimodule.fst₃ a U U) (Dimodule.snd₃ a U U) =
      Algebra.lmul k A (leg12 k g t) ∘ₗ h := by
    rw [Dimodule.casimir_rTensor, ha.casimir_eq ha]
    refine TensorProduct.ext' fun z q => ?_
    change Algebra.TensorProduct.assoc k k k _ _ _
        (Dimodule.pairAction a a (r + TensorProduct.comm k g g r) z ⊗ₜ[k] q) =
      Algebra.TensorProduct.assoc k k k _ _ _ (t ⊗ₜ[k] 1) *
        Algebra.TensorProduct.assoc k k k _ _ _ (z ⊗ₜ[k] q)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pairAction_eq_mul hact]
  have h₂₃ : h ∘ₗ Dimodule.casimir (Dimodule.snd₃ a U U) (Dimodule.trd₃ a U U) =
      Algebra.lmul k A (leg23 k g t) ∘ₗ h := by
    have hA := (Dimodule.isHom_assoc_snd (V := U) (Z := U) a).casimir
      (Dimodule.isHom_assoc_trd (V := U) (W := U) a)
    rw [Dimodule.casimir_lTensor, ha.casimir_eq ha] at hA
    refine hA.trans (congrArg (· ∘ₗ h) ?_)
    refine TensorProduct.ext' fun p z => ?_
    change p ⊗ₜ[k] Dimodule.pairAction a a (r + TensorProduct.comm k g g r) z =
      ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] t) * (p ⊗ₜ[k] z)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, pairAction_eq_mul hact]
  rw [Dimodule.assocSeries, Dimodule.assocEval,
    FormalHom.const_comp_ofSeries_eval h₁₂ h₂₃ Φ.1, comp_const]
  simp only [LinearMap.comp_apply, ofSeries_apply]
  rw [← Associator.map_eval (Algebra.lmul k A), PowerSeries.coeff_map]
  exact mul_one _

/-- The twist equation, with values in `U ⊗ (U ⊗ U)`. -/
theorem twistElement_equation (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g) :
    PowerSeries.map (leg12 k g).toRingHom (PowerSeries.mk (twistElement Φ a)) *
        PowerSeries.map (comulLeft k g).toRingHom (PowerSeries.mk (twistElement Φ a)) =
      PowerSeries.map (leg23 k g).toRingHom (PowerSeries.mk (twistElement Φ a)) *
        (PowerSeries.map (comulRight k g).toRingHom (PowerSeries.mk (twistElement Φ a)) *
          Associator.eval Φ.1
            (leg12 k g (TensorProduct.map
              (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
              (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
              (r + TensorProduct.comm k g g r)))
            (leg23 k g (TensorProduct.map
              (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
              (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
              (r + TensorProduct.comm k g g r)))) := by
  ext n
  have h := LinearMap.congr_fun (congrFun (fibreTwist_assoc Φ a a a) n)
    ((1 ⊗ₜ[k] 1) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g))
  rw [const_comp] at h
  simp only [LinearMap.comp_apply, FormalHom.comp_apply, LinearMap.sum_apply, map_sum,
    LinearEquiv.coe_coe, FormalHom.rTensor, FormalHom.lTensor,
    fibreTwist_tensor_left Φ ha hact, assoc_rTensor_fibreTwist Φ ha hact,
    lTensor_fibreTwist Φ ha hact, fibreTwist_tensor_right Φ ha hact,
    assocSeries_apply_one Φ ha hact] at h
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk, Finset.mul_sum,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  simp only [Finset.mul_sum] at h
  exact h

/-- The counit in the first factor sends the twist to `1`. -/
theorem counitLeft_twistElement (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g)
    (n : ℕ) : counitTensorLeft (twistElement Φ a n) = if n = 0 then 1 else 0 := by
  have e : ∀ z : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g,
      SeriesModule.lidEquiv.{u, v} (UniversalEnvelopingAlgebra k g)
        (TensorProduct.map ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
          (UniversalEnvelopingAlgebra.counitAlgHom k g).toLinearMap) LinearMap.id z) =
        counitTensorLeft z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [counitTensorLeft]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [twistElement, ← e, ← fibreTwist_natural Φ (isHom_counitUnit ha hact) (Dimodule.IsHom.id a),
    lid_fibreTwist]
  rcases n with _ | n <;> simp

/-- The counit in the second factor sends the twist to `1`. -/
theorem counitRight_twistElement (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g)
    (n : ℕ) : counitTensorRight (twistElement Φ a n) = if n = 0 then 1 else 0 := by
  have e : ∀ z : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g,
      SeriesModule.ridEquiv.{u, v} (UniversalEnvelopingAlgebra k g)
        (TensorProduct.map LinearMap.id
          ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
            (UniversalEnvelopingAlgebra.counitAlgHom k g).toLinearMap) z) =
        counitTensorRight z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [counitTensorRight]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [twistElement, ← e, ← fibreTwist_natural Φ (Dimodule.IsHom.id a) (isHom_counitUnit ha hact),
    rid_fibreTwist]
  rcases n with _ | n <;> simp

/-- The splitting as a composite of the constraints. -/
theorem splitCoeff_eq {V W : Type (max u v)} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (a : Dimodule L V) (b : Dimodule L W) :
    splitCoeff Φ a b =
      FormalHom.comp
        (FormalHom.comp
          (FormalHom.comp
            (FormalHom.comp
              (FormalHom.comp
                (Dimodule.assocInvSeries Φ.1 (envDimod L) a ((envDimod L).tensor b))
                (FormalHom.lTensor (UniversalEnvelopingAlgebra k g)
                  (Dimodule.assocSeries Φ.1 a (envDimod L) b)))
              (FormalHom.lTensor (UniversalEnvelopingAlgebra k g)
                (FormalHom.rTensor W (Dimodule.braidSeries (envDimod L) a))))
            (FormalHom.lTensor (UniversalEnvelopingAlgebra k g)
              (Dimodule.assocInvSeries Φ.1 (envDimod L) a b)))
          (Dimodule.assocSeries Φ.1 (envDimod L) (envDimod L) (a.tensor b)))
        (const ((UniversalEnvelopingAlgebra.hopfAlgebra.comul k g).toLinearMap.rTensor
          (V ⊗[k] W))) := by
  change FormalHom.comp _ (FormalHom.rTensor (V ⊗[k] W) (const _)) = _
  exact congrArg (FormalHom.comp _) (rTensor_const _)

omit [Algebra ℚ k] in
/-- The term of index one of a composite of series. -/
theorem comp_one_index {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (f' : ℕ → B →ₗ[k] C) (f : ℕ → A →ₗ[k] B) :
    FormalHom.comp f' f 1 = f' 0 ∘ₗ f 1 + f' 1 ∘ₗ f 0 := by
  simp [FormalHom.comp_apply, Finset.Nat.antidiagonal_succ]

/-- The term of index one of the associativity constraint vanishes. -/
theorem assocSeries_index_one {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (a : Dimodule L A) (b : Dimodule L B)
    (c : Dimodule L C) : Dimodule.assocSeries Φ.1 a b c 1 = 0 := by
  simp [Dimodule.assocSeries, Dimodule.assocEval, comp_one_index, ofSeries_apply,
    Associator.coeff_eval, Φ.2.component_one]

/-- The term of index one of the inverse associativity constraint vanishes. -/
theorem assocInvSeries_index_one {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (a : Dimodule L A) (b : Dimodule L B)
    (c : Dimodule L C) : Dimodule.assocInvSeries Φ.1 a b c 1 = 0 := by
  simp [Dimodule.assocInvSeries, comp_one_index, ofSeries_apply, Associator.coeff_eval,
    Φ.2.component_one]

omit [Algebra ℚ k] in
/-- The infinitesimal braiding of the comonoid and the left regular module at `1 ⊗ 1`. -/
theorem casimir_env_apply_one (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g) :
    Dimodule.casimir ((envDimod L).rTensor (UniversalEnvelopingAlgebra k g))
        (a.lTensor (UniversalEnvelopingAlgebra k g)) (1 ⊗ₜ[k] 1) =
      TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (TensorProduct.comm k g g r) := by
  have e : ∀ s : g ⊗[k] g, ((envDimod L).rTensor (UniversalEnvelopingAlgebra k g)).actMap
      (TensorProduct.leftComm k _ g _
        ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] insertAct (envAct k g) s 1)) =
      TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [-UniversalEnvelopingAlgebra.ι_apply]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, tmul_add, hs, ht]
  simp only [Dimodule.casimir, Dimodule.contract, LinearMap.add_apply, LinearMap.comp_apply,
    Dimodule.lTensor_coact, Dimodule.rTensor_coact, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, LinearEquiv.coe_coe, envDimod_coact, envCoact_one, zero_tmul,
    map_zero, add_zero, show a.coact = _ from ha, hact]
  exact e _

/-- The twist begins with `1`. -/
theorem twistElement_zero (a : Dimodule L (UniversalEnvelopingAlgebra k g)) :
    twistElement Φ a 0 = 1 := by
  simp [twistElement, fibreTwist, splitCoeff_eq, comp_zero_index, assocSeries_zero,
    assocInvSeries_zero, Dimodule.braidSeries, ofSeries_apply, PowerSeries.coeff_halfExp,
    FormalHom.lTensor, FormalHom.rTensor, Algebra.TensorProduct.one_def,
    UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one]

/-- The term of index one of the twist is `-r / 2`. -/
theorem twistElement_one (ha : Dimodule.IsCanonical r a) (hact : a.act = envAct k g) :
    twistElement Φ a 1 = -(algebraMap ℚ k (1 / 2) •
      TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap r) := by
  have hb : Dimodule.braidSeries (envDimod L) a 1 (1 ⊗ₜ[k] 1) = algebraMap ℚ k (1 / 2) •
      TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap r := by
    simp only [Dimodule.braidSeries, comp_one_index, const_zero, const_succ, LinearMap.zero_comp,
      add_zero, LinearMap.comp_apply, ofSeries_apply, PowerSeries.coeff_halfExp, pow_one,
      Nat.factorial_one, Nat.cast_one, mul_one, one_div, LinearMap.smul_apply,
      casimir_env_apply_one ha hact, map_smul, LinearEquiv.coe_coe]
    congr 1
    clear ha
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  have hπ : ∀ s : g ⊗[k] g, TensorProduct.map (envTheta a) (envTheta a)
      ((TensorProduct.assoc k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)).symm
        ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] TensorProduct.assoc k _ _ _
          (TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
            (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap s ⊗ₜ[k]
              (1 : UniversalEnvelopingAlgebra k g)))) =
      -TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
        (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp [UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one,
        UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι, actLift_ι, hact, tmul_neg,
        -UniversalEnvelopingAlgebra.ι_apply]
    | add s t hs ht => simp only [map_add, add_tmul, tmul_add, hs, ht, neg_add]
  simp only [twistElement, fibreTwist, splitCoeff_eq, comp_one_index, comp_zero_index,
    assocSeries_zero, assocInvSeries_zero, assocSeries_index_one, assocInvSeries_index_one,
    FormalHom.lTensor, FormalHom.rTensor, const_zero, const_succ, LinearMap.zero_comp,
    LinearMap.comp_zero, LinearMap.lTensor_zero, add_zero, zero_add, LinearMap.comp_apply,
    TensorProduct.mk_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
    Algebra.TensorProduct.one_def, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul, hb, map_smul,
    ← TensorProduct.smul_tmul', tmul_smul, hπ, smul_neg]

end FormalDimod

variable [Algebra ℚ k]

open UniversalEnvelopingAlgebra (twistPair twistRSeries twistedAssociator legPair) in
/-- **The twist.**  For a quasitriangular Lie bialgebra a series over `U ⊗ U` with constant term
`1`, sent to `1` by the counits, twists `Φ(t₁₂, t₂₃)` to `1` for `t = r + r₂₁`, and the term of
index one of `G₂₁ exp(h t / 2) G⁻¹` is `r`. -/
theorem exists_twist (hL : ∀ x, L.cobracket x = ⁅x, r⁆)
    (hr : LieAlgebra.IsClassicalYangBaxter k r)
    (hinv : ∀ x : g, ⁅x, r + TensorProduct.comm k g g r⁆ = 0) (Φ : UnitAssociator k) :
    ∃ G : (PowerSeries
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g))ˣ,
      twistedAssociator k g (twistPair G)⁻¹ (Associator.eval Φ.1
          (legPair k g 3 0 1 (r + TensorProduct.comm k g g r))
          (legPair k g 3 1 2 (r + TensorProduct.comm k g g r))) = 1 ∧
      PowerSeries.coeff 0
        (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) =
          1 ∧
      PowerSeries.map (counitTensorLeft (k := k) (g := g)).toRingHom
        (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) =
          1 ∧
      PowerSeries.map (counitTensorRight (k := k) (g := g)).toRingHom
        (G : PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) =
          1 ∧
      PowerSeries.coeff 1 (twistRSeries G (r + TensorProduct.comm k g g r)) =
        TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
          (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap r := by
  let a := Dimodule.ofAction (L := L) hL hr hinv (envAct k g) (envDimod L).act_lie
  have ha : Dimodule.IsCanonical r a := Dimodule.isCanonical_ofAction hL hr hinv _ _
  have h0 : PowerSeries.constantCoeff (PowerSeries.mk (FormalDimod.twistElement Φ a)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      FormalDimod.twistElement_zero]
  obtain ⟨G, hG⟩ : IsUnit (PowerSeries.mk (FormalDimod.twistElement Φ a)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (h0 ▸ isUnit_one)
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg (PowerSeries.map (UniversalEnvelopingAlgebra.tensorTriple k g).toRingHom)
      (FormalDimod.twistElement_equation Φ ha rfl)
    simp only [← hG, map_mul, (UniversalEnvelopingAlgebra.map_tensorTriple_legs _).1,
      (UniversalEnvelopingAlgebra.map_tensorTriple_legs _).2.2.1,
      (UniversalEnvelopingAlgebra.map_tensorTriple_legs _).2.2.2.1,
      (UniversalEnvelopingAlgebra.map_tensorTriple_legs _).2.2.2.2, Associator.map_eval,
      UniversalEnvelopingAlgebra.tensorTriple_leg12, UniversalEnvelopingAlgebra.tensorTriple_leg23,
      UniversalEnvelopingAlgebra.tensorPair_map_ι,
      UniversalEnvelopingAlgebra.legs_apply_legPair] at h
    have key : ∀ {M : Type (max u v)} [Monoid M] {a b p c c' d d' : M}, d * c = a * (b * p) →
        c * c' = 1 → d * d' = 1 → a * b * p * c' * d' = 1 :=
      fun {M} _ {a b p c c' d d'} h hc hd => by
        rw [mul_assoc a b p, ← h, mul_assoc d, hc, mul_one, hd]
    simp only [twistedAssociator, inv_inv]
    have hu : ∀ f : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
        PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g),
        f (twistPair G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          f ((twistPair G)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2),
            UniversalEnvelopingAlgebra k g))ˣ) = 1 := fun f => by
      rw [← map_mul, Units.mul_inv, map_one]
    exact key h (hu _) (hu _)
  · rw [hG, PowerSeries.coeff_mk, FormalDimod.twistElement_zero]
  · ext n
    rw [hG, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    exact FormalDimod.counitLeft_twistElement Φ ha rfl n
  · ext n
    rw [hG, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    exact FormalDimod.counitRight_twistElement Φ ha rfl n
  · rw [UniversalEnvelopingAlgebra.coeff_one_twistRSeries G
      (by rw [hG, PowerSeries.coeff_mk, FormalDimod.twistElement_zero]), hG, PowerSeries.coeff_mk,
      FormalDimod.twistElement_one Φ ha rfl, map_neg, map_smul, map_add, smul_add]
    have hc : ∀ s : g ⊗[k] g,
        TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
          (TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
            (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap s) =
        TensorProduct.map (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
          (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
          (TensorProduct.comm k g g s) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp
      | add s t hs ht => simp only [map_add, hs, ht]
    have h2 : algebraMap ℚ k (1 / 2) + algebraMap ℚ k (1 / 2) = 1 := by
      rw [← map_add, add_halves, map_one]
    rw [hc]
    linear_combination (norm := module) h2 • TensorProduct.map
      (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap
      (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap r

end LieBialgebra
