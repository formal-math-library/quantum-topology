/-
The loop families after adjoining a loop.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Laws

/-!
# The loop families after adjoining a loop

* `ShortProofs.CharacterVariety.Model.exchange_newLoop`: the exchange of an old loop and the new.
* `ShortProofs.CharacterVariety.Model.isLoopFamily_newLoop`, `isLoopFamily_oldLoop`: the laws.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.Slot (p12 p13 p23)

universe u

noncomputable section

namespace ShortProofs.CharacterVariety.Model

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {B : Type*} [Ring B] [Algebra k B] {R : RFamily G k q} (hR : IsRMatrixFamily R)

/-- The equation of the values in the exchange of an old loop and the new one. -/
theorem exchange_new_values {N : Type*} [Monoid N] {a13 a12 a23 i23 c13 c23 L Z X : N}
    (h1 : a13 * a12 * i23 = i23 * (a12 * a13)) (h2 : a12 * (c23 * c13) = c13 * c23 * a12)
    (hi : i23 * a23 = 1) (hL : Commute a12 L) :
    i23 * (a12 * (a13 * (a23 * (L * (c23 * (c13 * (Z * X))))))) =
      a13 * (L * (c13 * (c23 * (a12 * (Z * X))))) :=
  calc _ = i23 * (a12 * a13) * (a23 * (L * (c23 * (c13 * (Z * X))))) := by simp only [mul_assoc]
    _ = a13 * (a12 * ((i23 * a23) * (L * (c23 * (c13 * (Z * X)))))) := by
        rw [← h1]; simp only [mul_assoc]
    _ = a13 * ((a12 * L) * (c23 * (c13 * (Z * X)))) := by
        rw [hi, one_mul]; simp only [mul_assoc]
    _ = a13 * (L * ((a12 * (c23 * c13)) * (Z * X))) := by
        rw [hL.eq]; simp only [mul_assoc]
    _ = _ := by rw [h2]; simp only [mul_assoc]

include hR

set_option maxHeartbeats 800000 in
-- the operator matrices live in tensor products over operators on natural families
/-- **The exchange of an old loop and the new one.** -/
theorem exchange_newLoop (c : Bool) (L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B) :
    Exchange R c (oldLoop hR c L) (newLoop (B := B) hR) := by
  intro V W
  set L' := oldLoop hR c L
  set N := newLoop (B := B) hR
  suffices h : Slot.sc _ (R V W)⁻¹.1 *
      (leftFactor W.obj.V (N V) * Slot.sc _ (R V W).1 * rightFactor V.obj.V (L' W)) =
      rightFactor V.obj.V (L' W) * Slot.sc _ (crossing R c V W)⁻¹.1 *
        leftFactor W.obj.V (N V) * Slot.sc _ (R V W).1 by
    have h' := congrArg (Slot.sc _ (R V W).1 * ·) h
    simp only [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] at h'
    exact h'
  refine ext_triple V W hR fun U z => ?_
  have hm : ∀ z, bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V)
      (scOp ((p12 k _ _ _) (R U V).1) * Slot.mat _ (Slot.s2 k U.obj.V V.obj.V W.obj.V) (N V)) z =
      Slot.sc B ((p12 k _ _ _) (R U V).1) * Slot.mat B (p12 k U.obj.V V.obj.V W.obj.V)
        (familyValue (U ⊗ V) z) * Slot.sc B 1 := fun z => by
    rw [map_one, mul_one]
    exact bracket_new_middle U V W hR z
  have hX : bracket (U := U ⊗ V) (p12 k U.obj.V V.obj.V W.obj.V)
      (scOp (1 : Module.End k (Triple U V W)) * (scOp ((p13 k _ _ _) (R U W).1) *
        (scOp ((p23 k _ _ _) (R V W).1) * Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V)
            (L' W)))) z =
      Slot.sc B ((p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1) *
        Slot.mat B (Slot.s3 k U.obj.V V.obj.V W.obj.V) (L W) *
        Slot.sc B ((p23 k _ _ _) (crossing R c V W)⁻¹.1 * (p13 k _ _ _) (crossing R c U W)⁻¹.1) *
        Slot.mat B (p12 k U.obj.V V.obj.V W.obj.V) (productValue z U V) *
        Slot.sc B ((p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1) := by
    rw [map_one, one_mul, ← mul_assoc, ← map_mul]
    exact bracket_old_pair U V W hR z c L
  have e₂ : scOp ((p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1) *
      Slot.mat _ (p23 k U.obj.V V.obj.V W.obj.V)
        (rightFactor V.obj.V (L' W) * Slot.sc _ (crossing R c V W)⁻¹.1 *
          leftFactor W.obj.V (N V) * Slot.sc _ (R V W).1) =
      (scOp ((p13 k _ _ _) (R U W).1) * Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (L' W)) *
        (scOp ((p12 k _ _ _) (R U V).1) * (scOp ((p23 k _ _ _) (crossing R c V W)⁻¹.1) *
          (Slot.mat _ (Slot.s2 k U.obj.V V.obj.V W.obj.V) (N V) * scOp ((p23 k _ _ _)
              (R V W).1)))) := by
    simp only [map_mul, Slot.mat_sc, rightFactor, leftFactor, Slot.mat_mat, ← Slot.mat.eq_def,
      Slot.p23_rTensor, Slot.p23_lTensor, mul_assoc]
    refine congrArg (scOp _ * ·) ?_
    exact (commute_p12_s3 U V W (FamilyOperators G k q B) (R U V).1 (L' W)).left_comm _
  have e₃ : scOp ((p13 k _ _ _) (R U W).1) * (scOp ((p12 k _ _ _) (R U V).1) *
      (scOp ((p23 k _ _ _) (crossing R c V W)⁻¹.1) *
        (Slot.mat _ (Slot.s2 k U.obj.V V.obj.V W.obj.V) (N V) * scOp ((p23 k _ _ _) (R V W).1)))) =
      scOp ((p23 k _ _ _) (crossing R c V W)⁻¹.1) *
        ((scOp ((p12 k _ _ _) (R U V).1) * Slot.mat _ (Slot.s2 k U.obj.V V.obj.V W.obj.V) (N V)) *
          scOp ((p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1)) := by
    refine (sc_three (FamilyOperators G k q B)
      (p13_p12_p23_inv hR (hR.isRMatrixFamily_crossing c) U V W) _).trans ?_
    simp only [map_mul, mul_assoc]
    refine congrArg (scOp _ * ·) (congrArg (scOp _ * ·) ?_)
    exact (commute_p13_s2 U V W (FamilyOperators G k q B) (R U W).1 (N V)).left_comm _
  refine Eq.trans ((congrArg (fun T => bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V) T z)
    (operator_eq U V W hR (N V) (L' W))).trans
      ((bracket_sc_mul (fun a => (Slot.commute_s1_p23 a _).symm) _ z).trans
        (congrArg (Slot.sc B ((p23 k _ _ _) (R V W)⁻¹.1) * ·)
          ((bracket_mul (U' := U ⊗ V) (p' := p12 k U.obj.V V.obj.V W.obj.V) hm _ z).trans
            (congrArg (fun X => Slot.sc B ((p12 k _ _ _) (R U V).1) * X) hX))))) ?_
  refine Eq.trans ?_ ((congrArg (fun T => bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V) T z)
    e₂).trans ((bracket_mul (fun z => bracket_old_last U V W hR z c L) _ z).trans
      (congrArg (_ * ·) ((congrArg (fun T => bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V) T z)
        e₃).trans ((bracket_sc_mul (fun a => (Slot.commute_s1_p23 a _).symm) _ z).trans
          (congrArg (Slot.sc B ((p23 k _ _ _) (crossing R c V W)⁻¹.1) * ·)
              ((bracket_mul_sc _ _ z).trans
            (congrArg (· * _) (bracket_new_middle U V W hR z))))))))).symm
  -- the equation of the values
  simp only [map_mul, mul_assoc]
  refine exchange_new_values ?_ ?_ ?_ (commute_p12_s3 U V W B _ _) <;>
    simp only [← map_mul, ← mul_assoc]
  · exact congrArg _ ((p13_p12_p23_inv hR hR U V W).trans (mul_assoc _ _ _).symm)
  · exact congrArg _ ((mul_assoc _ _ _).trans
      (p12_p23_inv_p13_inv hR (hR.isRMatrixFamily_crossing c) U V W))
  · rw [Units.inv_mul, map_one, map_one]

omit hR in
/-- The value of a natural family next to the unit object. -/
theorem productValue_unit (z : NaturalFamily G k q B) (U : FreeLusztigRep G k q) :
    productValue z U (𝟙_ (FreeLusztigRep G k q)) = leftFactor k (familyValue U z) := by
  let e := TensorProduct.rid k U.obj.V
  let post : (U.obj.V ⊗[k] k →ₗ[k] U.obj.V) →ₗ[k] Module.End k (U.obj.V ⊗[k] k) :=
    LinearMap.compRight k e.symm.toLinearMap (M := U.obj.V ⊗[k] k)
  have h₁ : ∀ m, post.rTensor B (afterMap B e.toLinearMap m) = m := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul f b => simp [post, ← LinearMap.comp_assoc]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂ : ∀ m, post.rTensor B (beforeMap B e.toLinearMap m) = leftFactor k m := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul f b =>
      simp only [post, beforeMap_tmul, LinearMap.rTensor_tmul, leftFactor,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      congr 1
      exact TensorProduct.ext' fun u c => by
        simp [e, rTensorAlgHom_apply, ← TensorProduct.tmul_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := intertwines_familyValue (ρ_ U).hom z
  exact (h₁ _).symm.trans ((congrArg (post.rTensor B) h).trans (h₂ _))

/-- The unit object has a slot of its own without effect. -/
theorem bracket_one_slotLeft (U : FreeLusztigRep G k q) (z : NaturalFamily G k q B) :
    bracket (slotLeft U (𝟙_ (FreeLusztigRep G k q)))
        (scOp (R U (𝟙_ _)).1 * rightFactor U.obj.V
          (1 : Module.End k (𝟙_ (FreeLusztigRep G k q)).obj.V ⊗[k] FamilyOperators G k q B)) z =
      leftFactor (𝟙_ (FreeLusztigRep G k q)).obj.V (familyValue U z) := by
  rw [hR.unit_right, map_one, Units.val_one, map_one, mul_one, Algebra.TensorProduct.one_def,
    bracket_tmul, map_one, mul_one]
  rfl

/-- The new loop is `1` on the unit object. -/
theorem unit_newLoop : newLoop (B := B) hR (𝟙_ (FreeLusztigRep G k q)) = 1 := by
  refine ext_bracket hR fun U z => ?_
  rw [bracket_one_slotLeft hR, bracket_newLoop, hR.unit_right, Units.val_one, map_one, one_mul]
  exact productValue_unit z U

/-- An old loop is `1` on the unit object. -/
theorem unit_oldLoop (b : Bool) {L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B}
    (hL : L (𝟙_ _) = 1) : oldLoop hR b L (𝟙_ (FreeLusztigRep G k q)) = 1 := by
  refine ext_bracket hR fun U z => ?_
  rw [bracket_one_slotLeft hR, bracket_oldLoop, hR.unit_right,
    (hR.isRMatrixFamily_crossing b).unit_right, hL, map_one, Units.val_one, inv_one, Units.val_one,
    map_one, one_mul, one_mul, one_mul, mul_one]

/-- **The new loop is a loop family.** -/
theorem isLoopFamily_newLoop : IsLoopFamily R (newLoop (B := B) hR) :=
  ⟨natural_newLoop hR, unit_newLoop hR, fun V W => fusion_newLoop V W hR⟩

/-- **An old loop is a loop family.** -/
theorem isLoopFamily_oldLoop (b : Bool)
    {L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B} (hL : IsLoopFamily R L) :
    IsLoopFamily R (oldLoop hR b L) :=
  ⟨natural_oldLoop hR b hL.natural, unit_oldLoop hR b hL.unit,
    fun V W => fusion_oldLoop V W hR b (hL.fusion V W)⟩

/-- **The exchange of two old loops.** -/
theorem exchange_old (e b : Bool)
    {L M : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B} (h : Exchange R e L M) :
    Exchange R e (oldLoop hR true L) (oldLoop hR b M) :=
  fun V W => exchange_oldLoop V W hR e b h

end ShortProofs.CharacterVariety.Model

end
