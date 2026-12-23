/-
Symmetries of the algebra of a loop over a point.
-/
import Canon.Lemmas.StatementNotions.TwistedTrace.FibreMaps
import Canon.Lemmas.StatementNotions.TwistedTrace.TorusRMatrix

/-!
# Symmetries of the algebra of a loop over a point

A character of the weights whose operators commute with the point of a loop acts on the algebra of
the loop over this point: it conjugates the matrices of the loop.

* `StatementNotions.TwistedTrace.IsFibre.exists_torusHom`: the symmetry.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

/-- A constant matrix of the first factor commutes with the matrices of the second one. -/
theorem commute_const_rightFactor {k U W B : Type*} [CommRing k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] [Ring B] [Algebra k B] (e : Module.End k U)
    (m : Module.End k W ⊗[k] B) :
    Commute (leftFactor W (e ⊗ₜ[k] (1 : B))) (rightFactor U m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul f b =>
    change leftFactor W (e ⊗ₜ[k] (1 : B)) * rightFactor U (f ⊗ₜ[k] b) =
      rightFactor U (f ⊗ₜ[k] b) * leftFactor W (e ⊗ₜ[k] (1 : B))
    simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact congrArg (· ⊗ₜ[k] b) ((LinearMap.rTensor_comp_lTensor U e f).trans
      (LinearMap.lTensor_comp_rTensor U e f).symm)
  | add x y hx hy => rw [map_add]; exact hx.add_right hy

/-- The conjugate of a fused product by two commuting units. -/
theorem mul_conj_eq {M : Type*} [Monoid M] {l l' r r' x y z R : M} (hl : l * l' = 1)
    (hl' : l' * l = 1) (hlr : Commute l r) (hR : R * (l * r) = l * r * R) (hx : Commute r x)
    (hy : Commute l' y) (hz : R * z = x * R * y) :
    R * (l * r * z * (l' * r')) = l * x * l' * R * (r * y * r') := by
  have h1 : r * R * l' = l' * R * r := by
    calc r * R * l' = l' * (l * r * R) * l' := by simp only [← mul_assoc, hl', one_mul]
      _ = l' * R * (r * l) * l' := by rw [← hR, hlr.eq]; simp only [mul_assoc]
      _ = l' * R * r := by simp only [mul_assoc, hl, mul_one]
  calc R * (l * r * z * (l' * r')) = R * (l * r) * z * (l' * r') := by simp only [mul_assoc]
    _ = l * r * (R * z) * (l' * r') := by rw [hR]; simp only [mul_assoc]
    _ = l * (r * x) * R * (y * l') * r' := by rw [hz]; simp only [mul_assoc]
    _ = l * x * (r * R * l') * y * r' := by rw [hx.eq, ← hy.eq]; simp only [mul_assoc]
    _ = l * x * l' * R * (r * y * r') := by rw [h1]; simp only [mul_assoc]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} 

section Conjugate

variable {B : Type*} [Ring B] [Algebra ℂ B] (c : Multiplicative Λ →* ℂˣ)
  (X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B)

theorem torusScale_mul_inv (V : FreeLusztigRep G ℂ q) :
    (torusScale c V ⊗ₜ[ℂ] (1 : B)) * (torusScale c⁻¹ V ⊗ₜ[ℂ] (1 : B)) = 1 := by
  have e : c * c⁻¹ = 1 := mul_inv_cancel c
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← torusScale_mul, e, torusScale_one, mul_one,
    Algebra.TensorProduct.one_def]

theorem torusScale_inv_mul (V : FreeLusztigRep G ℂ q) :
    (torusScale c⁻¹ V ⊗ₜ[ℂ] (1 : B)) * (torusScale c V ⊗ₜ[ℂ] (1 : B)) = 1 := by
  have e : c⁻¹ * c = 1 := inv_mul_cancel c
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← torusScale_mul, e, torusScale_one, mul_one,
    Algebra.TensorProduct.one_def]

/-- The operator of the torus on a product. -/
theorem sc_map_torusScale (V W : FreeLusztigRep G ℂ q) :
    Slot.sc B (TensorProduct.map (torusScale c V) (torusScale c W)) =
      leftFactor W.obj.V (torusScale c V ⊗ₜ[ℂ] (1 : B)) *
        rightFactor V.obj.V (torusScale c W ⊗ₜ[ℂ] (1 : B)) := by
  simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  exact congrArg (· ⊗ₜ[ℂ] (1 : B)) (LinearMap.rTensor_comp_lTensor V.obj.V _ _).symm

/-- The conjugate of a matrix by the torus. -/
abbrev torusConj (V : FreeLusztigRep G ℂ q) (x : Module.End ℂ V.obj.V ⊗[ℂ] B) :
    Module.End ℂ V.obj.V ⊗[ℂ] B :=
  (torusScale c V ⊗ₜ[ℂ] 1) * x * (torusScale c⁻¹ V ⊗ₜ[ℂ] 1)

/-- The conjugate of a fused product by the torus. -/
theorem mul_torusConj_eq {V W : FreeLusztigRep G ℂ q} {R : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V)}
    (hR : Commute (TensorProduct.map (torusScale c V) (torusScale c W)) R)
    {x : Module.End ℂ V.obj.V ⊗[ℂ] B} {y : Module.End ℂ W.obj.V ⊗[ℂ] B}
    {z : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] B}
    (hz : Slot.sc B R * z = leftFactor W.obj.V x * Slot.sc B R * rightFactor V.obj.V y) :
    Slot.sc B R * (Slot.sc B (TensorProduct.map (torusScale c V) (torusScale c W)) * z *
        Slot.sc B (TensorProduct.map (torusScale c⁻¹ V) (torusScale c⁻¹ W))) =
      leftFactor W.obj.V (torusConj c V x) * Slot.sc B R *
        rightFactor V.obj.V (torusConj c W y) := by
  have hl : ∀ a b : Module.End ℂ V.obj.V ⊗[ℂ] B, a * b = 1 →
      leftFactor W.obj.V a * leftFactor W.obj.V b = 1 := fun a b h =>
    (map_mul (leftFactor W.obj.V) a b).symm.trans
      ((congrArg _ h).trans (leftFactor W.obj.V).map_one')
  have hR' := (hR.map (Slot.sc B)).eq
  rw [sc_map_torusScale] at hR'
  have h := mul_conj_eq (hl _ _ (torusScale_mul_inv c V)) (hl _ _ (torusScale_inv_mul c V))
    (r := rightFactor V.obj.V (torusScale c W ⊗ₜ[ℂ] (1 : B)))
    (r' := rightFactor V.obj.V (torusScale c⁻¹ W ⊗ₜ[ℂ] (1 : B)))
    (commute_const_leftFactor _ _).symm hR'.symm (commute_const_leftFactor _ _)
    (commute_const_rightFactor _ _) hz
  rw [sc_map_torusScale, sc_map_torusScale, h, map_mul, map_mul, map_mul, map_mul]

variable {X}

/-- The conjugate of a loop family by the torus is a loop family. -/
theorem isLoopFamily_conj (hX : IsLoopFamily (rFamily D) X) :
    IsLoopFamily (rFamily D) fun V => torusConj c V (X V) where
  natural f := ((intertwines_sc (comp_torusScale c f)).mul (hX.natural f)).mul
    (intertwines_sc (comp_torusScale c⁻¹ f))
  unit := by rw [torusConj, hX.unit, mul_one, torusScale_mul_inv]
  fusion V W := by
    refine Eq.trans ?_ (mul_torusConj_eq c (commute_map_torusScale_rMatrix D c V W)
      (hX.fusion V W))
    rw [← torusScale_tensorObj, ← torusScale_tensorObj]
    rfl

end Conjugate

variable [hq : Fact (G.IsFrobeniusOrder q)]
  {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {C : Type*} [Ring C] [Algebra ℂ C]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C}

/-- The conjugate of a point-linear family by a character that commutes with the point. -/
theorem isPointLinear_conj {c : Multiplicative Λ →* ℂˣ}
    (hc : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V],
      Commute (torusScale c (pullFree hq.1 F) ⊗ₜ[ℂ] (1 : ℂ)) (loopPoint hq.1 π 1 F))
    (hX : IsPointLinear hq.1 ((Algebra.ofId ℂ C).comp π) 1 X) :
    IsPointLinear hq.1 ((Algebra.ofId ℂ C).comp π) 1 fun V => torusConj c V (X V) where
  natural f := ((intertwines_sc (comp_torusScale c f)).mul (hX.natural f)).mul
    (intertwines_sc (comp_torusScale c⁻¹ f))
  tensor F _ W := by
    have h1 : torusConj c (pullFree hq.1 F) (loopPoint hq.1 ((Algebra.ofId ℂ C).comp π) 1 F) =
        loopPoint hq.1 ((Algebra.ofId ℂ C).comp π) 1 F := by
      have h := (hc F).map
        (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ (pullFree hq.1 F).obj.V))
          (Algebra.ofId ℂ C))
      rw [← loopPoint_comp, Algebra.TensorProduct.map_tmul, map_one] at h
      change Commute (torusScale c (pullFree hq.1 F) ⊗ₜ[ℂ] (1 : C)) _ at h
      rw [torusConj, h.eq, mul_assoc, torusScale_mul_inv, mul_one]
    have h0 : Slot.sc C (1 : Module.End ℂ ((pullFree hq.1 F).obj.V ⊗[ℂ] W.obj.V)) = 1 := rfl
    have h2 := mul_torusConj_eq c (V := pullFree hq.1 F) (W := W) (R := 1) (Commute.one_right _)
      (x := loopPoint hq.1 ((Algebra.ofId ℂ C).comp π) 1 F) (y := X W)
      (z := tensorValue X (pullFree hq.1 F) W) ((congrArg (· * _) h0).trans ((one_mul _).trans
        ((hX.tensor F W).trans (congrArg (· * _) ((congrArg _ h0).trans (mul_one _)).symm))))
    refine Eq.trans ?_ (((one_mul _).symm.trans (congrArg (· * _) h0.symm)).trans
      (h2.trans (congrArg (· * _) (((congrArg _ h0).trans (mul_one _)).trans (congrArg _ h1)))))
    rw [← torusScale_tensorObj, ← torusScale_tensorObj]
    rfl

/-- **The symmetries of the algebra of a loop over a point** under the torus. -/
theorem IsFibre.exists_torusHom (hX : IsFibre D π X) {c : Multiplicative Λ →* ℂˣ}
    (hc : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V],
      Commute (torusScale c (pullFree hq.1 F) ⊗ₜ[ℂ] (1 : ℂ)) (loopPoint hq.1 π 1 F)) :
    ∃ Θ : C →ₐ[ℂ] C, ∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) Θ (X V) =
      (torusScale c V ⊗ₜ[ℂ] 1) * X V * (torusScale c⁻¹ V ⊗ₜ[ℂ] 1) :=
  hX.exists_algHom (isPointLinear_conj hc hX.isPointLinear) (isLoopFamily_conj c hX.isLoopFamily)

end StatementNotions.TwistedTrace

end
