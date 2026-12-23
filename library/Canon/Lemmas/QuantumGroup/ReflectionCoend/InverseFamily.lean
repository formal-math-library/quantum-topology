/-
The inverses of the matrices of a loop family.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.Coefficients
import Canon.Lemmas.StatementNotions.TwistedTrace.LoopReflection

/-!
# The inverses of the matrices of a loop family

The matrices of the inverse of a loop have the fusion for the inverse of `R₂₁`, the R-matrix of the
reversed braiding.

* `QuantumGroup.ReflectionCoend.isLoopFamily_inverse`.
* `QuantumGroup.ReflectionCoend.crossing_crossing`: reversing twice gives the braiding back.
-/

open CategoryTheory MonoidalCategory TensorProduct ChainFactorization
open ShortProofs.CharacterVariety.Model StatementNotions.TwistedTrace

noncomputable section

namespace QuantumGroup.ReflectionCoend

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [Field k] {q : kˣ} {R : RFamily G k q}
  {B : Type*} [Ring B] [Algebra k B] {X Y : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B}

private theorem aux {A : Type*} [Ring A] {s t x y z a b a' b' : A} (h1 : s * y = z * s)
    (h2 : s * x = a * s * b) (hxy : x * y = 1) (hs : s * t = 1) (hs' : t * s = 1) (ha : a' * a = 1)
    (hb : b' * b = 1) : t * z = b' * t * a' :=
  calc t * z = t * (z * s) * t := by rw [mul_assoc, mul_assoc, hs, mul_one]
    _ = y * t := by rw [← h1, ← mul_assoc, hs', one_mul]
    _ = b' * (t * ((a' * a) * s)) * b * y * t := by rw [ha, one_mul, hs', mul_one, hb, one_mul]
    _ = b' * t * a' * (a * s * b) * y * t := by simp only [mul_assoc]
    _ = b' * t * a' * s * (x * y) * t := by rw [← h2]; simp only [mul_assoc]
    _ = b' * t * a' := by rw [hxy, mul_one, mul_assoc, hs, mul_one]

/-- **The inverses of the matrices of a loop family** are a loop family for the inverse of `R₂₁`. -/
theorem isLoopFamily_inverse (hR : IsRMatrixFamily R) (hX : IsLoopFamily R X)
    (hXY : ∀ V, X V * Y V = 1) (hYX : ∀ V, Y V * X V = 1) :
    IsLoopFamily (crossing R false) Y where
  natural {V W} f := (hX.natural f).of_inverse (hXY V) (hYX W)
  unit := by rw [← mul_one (Y _), ← hX.unit, hYX, hX.unit]
  fusion V W := by
    let κ : Module.End k (W.obj.V ⊗[k] V.obj.V) →ₐ[k] Module.End k (V.obj.V ⊗[k] W.obj.V) :=
      ((TensorProduct.comm k W.obj.V V.obj.V).conjAlgEquiv k).toAlgHom
    let κ' : Module.End k (V.obj.V ⊗[k] W.obj.V) →ₐ[k] Module.End k (W.obj.V ⊗[k] V.obj.V) :=
      ((TensorProduct.comm k W.obj.V V.obj.V).symm.conjAlgEquiv k).toAlgHom
    have hκ (m : Module.End k (V.obj.V ⊗[k] W.obj.V) ⊗[k] B) :
        Slot.mat B κ (Slot.mat B κ' m) = m := by
      rw [Slot.mat_mat, show κ.comp κ' = AlgHom.id k _ from AlgHom.ext fun f =>
        LinearMap.ext fun x => by simp [κ, κ']]
      exact LinearMap.congr_fun (TensorProduct.map_id) m
    have hl (m : Module.End k V.obj.V ⊗[k] B) :
        Slot.mat B κ (rightFactor W.obj.V m) = leftFactor W.obj.V m :=
      (Slot.mat_mat κ _ m).trans (congrArg (Slot.mat B · m)
        (AlgHom.ext fun f => TensorProduct.ext' fun v w => rfl))
    have hr (m : Module.End k W.obj.V ⊗[k] B) :
        Slot.mat B κ (leftFactor V.obj.V m) = rightFactor V.obj.V m :=
      (Slot.mat_mat κ _ m).trans (congrArg (Slot.mat B · m)
        (AlgHom.ext fun f => TensorProduct.ext' fun v w => rfl))
    obtain ⟨e, he⟩ := hR.exists_iso W V
    have h := (hX.natural e.hom).of_inverse (hXY _) (hYX _)
    rw [he] at h
    have h1 : Slot.sc B (R W V).1 * tensorValue Y W V =
        Slot.mat B κ' (tensorValue Y V W) * Slot.sc B (R W V).1 :=
      sc_mul_eq_of_endIntertwines _ h
    have h2 : Slot.sc B (R W V).1 * tensorValue X W V = _ := hX.fusion W V
    have hs : Slot.sc B (R W V).1 * Slot.sc B (R W V)⁻¹.1 = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs' : Slot.sc B (R W V)⁻¹.1 * Slot.sc B (R W V).1 = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have ha : leftFactor V.obj.V (Y W) * leftFactor V.obj.V (X W) = 1 := by
      rw [← map_mul, hYX, map_one]
    have hb : rightFactor W.obj.V (Y V) * rightFactor W.obj.V (X V) = 1 := by
      rw [← map_mul, hYX, map_one]
    have h3 : Slot.sc B (R W V)⁻¹.1 * Slot.mat B κ' (tensorValue Y V W) =
        rightFactor W.obj.V (Y V) * Slot.sc B (R W V)⁻¹.1 * leftFactor V.obj.V (Y W) :=
      aux h1 h2 (hXY (W ⊗ V)) hs hs' ha hb
    have h4 := congrArg (Slot.mat B κ) h3
    rw [map_mul, map_mul, map_mul, hκ, hl, hr, Slot.mat_sc] at h4
    exact h4

/-- The reverse of the reversed braiding is the braiding. -/
theorem crossing_crossing (R : RFamily G k q) : crossing (crossing R false) false = R := by
  refine funext fun V => funext fun W => inv_eq_of_mul_eq_one_right (Units.ext ?_)
  refine LinearMap.ext fun x => ?_
  change TensorProduct.comm k _ _ (TensorProduct.comm k _ _ ((R V W)⁻¹.1
    (TensorProduct.comm k _ _ (TensorProduct.comm k _ _ ((R V W).1 x))))) = x
  rw [TensorProduct.comm_comm, TensorProduct.comm_comm, ← Module.End.mul_apply, Units.inv_mul,
    Module.End.one_apply]

end QuantumGroup.ReflectionCoend
