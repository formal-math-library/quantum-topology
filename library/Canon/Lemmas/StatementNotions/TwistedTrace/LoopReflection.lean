/-
The reflection equation of a loop family, and the Drinfeld element on its matrices.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.TwistSquare
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Invertible
import Canon.Lemmas.StatementNotions.SmallHopf.RMatrix
import Canon.Lemmas.StatementNotions.TwistedTrace.TorusRMatrix

/-!
# Loop families and the Drinfeld element

A loop family satisfies the reflection equation.  The Drinfeld element of the small quantum group
acts on the objects as the Drinfeld morphism, which is an element of the torus up to the twist, and
so it conjugates the matrices of a loop family as this element of the torus does.

## Main results

* `StatementNotions.TwistedTrace.rightFactor_mul_leftFactor_mul`: the reflection equation.
* `StatementNotions.TwistedTrace.rep_drinfeldElement`: the Drinfeld element on the objects.
* `StatementNotions.TwistedTrace.rep_drinfeldElement_mul_eq`: the conjugate of a loop family.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

section Matrices

variable {k U U' B : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
  [Ring B] [Algebra k B]

/-- Matrices intertwined by a map followed by an isomorphism. -/
theorem sc_mul_eq_of_endIntertwines (e : U ≃ₗ[k] U') {t : Module.End k U}
    {x : Module.End k U ⊗[k] B} {y : Module.End k U' ⊗[k] B}
    (h : EndIntertwines (e.toLinearMap ∘ₗ t) x y) :
    Slot.sc B t * x = Slot.mat B (e.symm.conjAlgEquiv k).toAlgHom y * Slot.sc B t := by
  let Φ : (U →ₗ[k] U') ⊗[k] B →ₗ[k] Module.End k U ⊗[k] B :=
    (LinearMap.compRight k e.symm.toLinearMap).rTensor B
  have h1 (x : Module.End k U ⊗[k] B) :
      Φ (afterMap B (e.toLinearMap ∘ₗ t) x) = Slot.sc B t * x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul f b =>
      rw [afterMap_tmul, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact congrArg (· ⊗ₜ[k] b) (LinearMap.ext fun u => e.symm_apply_apply _)
  have h2 (y : Module.End k U' ⊗[k] B) : Φ (beforeMap B (e.toLinearMap ∘ₗ t) y) =
      Slot.mat B (e.symm.conjAlgEquiv k).toAlgHom y * Slot.sc B t := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul f b =>
      rw [beforeMap_tmul, Algebra.TensorProduct.includeLeft_apply, Slot.mat,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rfl
  rw [← h1, ← h2]
  exact congrArg Φ h

end Matrices

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {B : Type*} [Ring B] [Algebra ℂ B]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}

/-- **The reflection equation** of a loop family. -/
theorem rightFactor_mul_leftFactor_mul (hX : IsLoopFamily (rFamily D) X)
    (V W : FreeLusztigRep G ℂ q) :
    rightFactor V.obj.V (X W) * Slot.sc B (rMatrixOp D V W) * leftFactor W.obj.V (X V) *
        Slot.sc B (rMatrix D V W) =
      Slot.sc B (rMatrixOp D V W) * (Slot.sc B (rMatrix D V W) * tensorValue X V W) := by
  let κ : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) →ₐ[ℂ] Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) :=
    ((TensorProduct.comm ℂ V.obj.V W.obj.V).symm.conjAlgEquiv ℂ).toAlgHom
  obtain ⟨e, he⟩ := (isRMatrixFamily_rFamily D).exists_iso V W
  have h := hX.natural e.hom
  rw [he] at h
  have h1 : Slot.sc B (rMatrix D V W) * tensorValue X V W =
      Slot.mat B κ (tensorValue X W V) * Slot.sc B (rMatrix D V W) :=
    sc_mul_eq_of_endIntertwines _ h
  have h2 := congrArg (Slot.mat B κ) (hX.fusion W V)
  have h3 : κ.comp (Module.End.rTensorAlgHom ℂ W.obj.V V.obj.V) =
      Module.End.lTensorAlgHom ℂ W.obj.V V.obj.V :=
    AlgHom.ext fun f => TensorProduct.ext' fun v w => rfl
  have h4 : κ.comp (Module.End.lTensorAlgHom ℂ V.obj.V W.obj.V) =
      Module.End.rTensorAlgHom ℂ V.obj.V W.obj.V :=
    AlgHom.ext fun f => TensorProduct.ext' fun v w => rfl
  have h5 := Slot.mat_mat (B := B) κ (Module.End.rTensorAlgHom ℂ W.obj.V V.obj.V) (X W)
  have h6 := Slot.mat_mat (B := B) κ (Module.End.lTensorAlgHom ℂ V.obj.V W.obj.V) (X V)
  rw [h3] at h5
  rw [h4] at h6
  rw [map_mul, map_mul, map_mul, Slot.mat_sc] at h2
  rw [h1, ← mul_assoc]
  exact congrArg (· * _) (h2.trans (congrArg₂ (· * _ * ·) h5 h6)).symm

/-- The R-matrix with exchanged legs, on the objects. -/
theorem pairRep_comm_eq_rMatrixOp {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}
    {V W : FreeLusztigRep G ℂ q} (hR : pairRep (rep W) (rep V) R = rMatrix D W V) :
    pairRep (rep V) (rep W) (TensorProduct.comm ℂ _ _ R) = rMatrixOp D V W := by
  let κ := (TensorProduct.comm ℂ V.obj.V W.obj.V).symm.conjAlgEquiv ℂ
  have h : (pairRep (rep V) (rep W)).toLinearMap ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap =
      κ.toLinearMap ∘ₗ (pairRep (rep W) (rep V)).toLinearMap :=
    TensorProduct.ext' fun a b => TensorProduct.ext' fun u v => rfl
  exact (LinearMap.congr_fun h R).trans (congrArg κ hR)

/-- The small quantum group acts on a dual through its antipode. -/
theorem rep_dualObj_apply (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q)
    (f : Module.Dual ℂ V.obj.V) :
    rep (dualObj V) h f = f ∘ₗ rep V (HopfAlgebra.antipode ℂ h) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
  change RestrictedUq.contragredient V.obj.ρ (a : RestrictedUq G.latticeDatum ℂ q) f = _
  rw [RestrictedUq.contragredient_eq_dualRep]
  rfl

/-- The Drinfeld element acts as the Drinfeld morphism. -/
theorem rep_drinfeldElement {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W) (V : FreeLusztigRep G ℂ q) :
    rep V (Hopf.drinfeldElement ℂ R) = drinfeldOperator D V := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine LinearMap.ext fun v => (Module.evalEquiv ℂ V.obj.V).injective (LinearMap.ext fun f => ?_)
  let Ψ : Module.End ℂ (V.obj.V ⊗[ℂ] (dualObj V).obj.V) →ₗ[ℂ] ℂ :=
    (contractLeft ℂ V.obj.V ∘ₗ
      (TensorProduct.comm ℂ V.obj.V (Module.Dual ℂ V.obj.V)).toLinearMap) ∘ₗ
        LinearMap.applyₗ (R := ℂ) (v ⊗ₜ[ℂ] f)
  have h1 : Ψ ∘ₗ (pairRep (rep V) (rep (dualObj V))).toLinearMap =
      f ∘ₗ LinearMap.applyₗ (R := ℂ) v ∘ₗ (rep V).toLinearMap ∘ₗ Hopf.drinfeldMap ℂ :=
    TensorProduct.ext' fun a b => by
      refine (LinearMap.congr_fun (rep_dualObj_apply V b f) (rep V a v)).trans ?_
      change _ = f (rep V (Hopf.drinfeldMap ℂ (a ⊗ₜ[ℂ] b)) v)
      rw [Hopf.drinfeldMap_tmul, map_mul]
      rfl
  refine (LinearMap.congr_fun h1 R).symm.trans ((congrArg Ψ (hR V (dualObj V))).trans ?_)
  exact (Module.apply_evalEquiv_symm_apply ℂ V.obj.V f (TensorProduct.curry
    (contractLeft ℂ V.obj.V ∘ₗ
      (TensorProduct.comm ℂ V.obj.V (Module.Dual ℂ V.obj.V)).toLinearMap ∘ₗ
        rMatrix D V (dualObj V)) v)).symm

/-- Conjugation of a loop family by the Drinfeld element is conjugation by the torus. -/
theorem rep_drinfeldElement_mul_eq (hX : IsLoopFamily (rFamily D) X)
    {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W)
    {γ : Multiplicative Λ →* ℂˣ} (hγ : ∀ x : Λ, γ (.ofAdd x) = D.bicharacter x G.twoRho)
    (V : FreeLusztigRep G ℂ q) :
    (rep V (Hopf.drinfeldElement ℂ R) ⊗ₜ[ℂ] (1 : B)) *
        ((torusScale γ⁻¹ V ⊗ₜ[ℂ] 1) * X V * (torusScale γ V ⊗ₜ[ℂ] 1)) =
      X V * (rep V (Hopf.drinfeldElement ℂ R) ⊗ₜ[ℂ] 1) := by
  let u : V ⟶ V := (braidTwist D).inv.app V
  let v : V ⟶ V := (braidTwist D).hom.app V
  have h1 : drinfeldOperator D V * v.hom.1 = torusScale γ V :=
    V.obj.linearMap_ext fun x w hw => by
      rw [Module.End.mul_apply, drinfeldOperator_braidTwist D V hw, torusScale_of_mem γ V hw, hγ]
  have h2 : v.hom.1 * u.hom.1 = 1 := congrArg (fun f : V ⟶ V => f.hom.1)
    ((braidTwist D).inv_hom_id_app V)
  have h3 : Commute u.hom.1 (torusScale γ V) := comp_torusScale γ u
  have h4 : rep V (Hopf.drinfeldElement ℂ R) = u.hom.1 * torusScale γ V := by
    rw [rep_drinfeldElement hR, h3.eq, ← h1, mul_assoc, h2, mul_one]
  have h5 : torusScale γ V * torusScale γ⁻¹ V = 1 := (torusScale_mul γ γ⁻¹ V).symm.trans
    ((congrArg (torusScale · V) (mul_inv_cancel γ)).trans (torusScale_one V))
  have h6 : u.hom.1 ⊗ₜ[ℂ] (1 : B) * X V = X V * u.hom.1 ⊗ₜ[ℂ] 1 := by
    have h := hX.natural u
    have h7 (m : Module.End ℂ V.obj.V ⊗[ℂ] B) :
        afterMap B u.hom.1 m = u.hom.1 ⊗ₜ[ℂ] (1 : B) * m ∧
          beforeMap B u.hom.1 m = m * u.hom.1 ⊗ₜ[ℂ] 1 := by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, add_mul, hx.1, hy.1, hx.2, hy.2, and_self]
      | tmul e b => simp [Module.End.mul_eq_comp]
    exact (h7 _).1.symm.trans (h.trans (h7 _).2)
  have h8 (a b : Module.End ℂ V.obj.V) :
      a ⊗ₜ[ℂ] (1 : B) * b ⊗ₜ[ℂ] 1 = (a * b) ⊗ₜ[ℂ] 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [h4, ← mul_assoc, ← mul_assoc, h8, mul_assoc u.hom.1, h5, mul_one, h6, mul_assoc, h8]

end StatementNotions.TwistedTrace

end
