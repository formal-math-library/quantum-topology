/-
The laws of the operators of old and new loops.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Extension

/-!
# The laws of the operators of old and new loops

The operators of the new loop and those of the old ones are loop families, and they have the
exchanges of their crossings: fusion and exchange are read on triple products, where they follow
from the Yang–Baxter equations.

* `ShortProofs.CharacterVariety.Model.fusion_oldLoop`, `fusion_newLoop`: the fusions.
* `ShortProofs.CharacterVariety.Model.exchange_oldLoop`: the exchange of two old loops.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.Slot (p12 p13 p23)

universe u

noncomputable section

namespace ShortProofs.CharacterVariety.Model

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {B : Type*} [Ring B] [Algebra k B] {R : RFamily G k q}

variable (U V W : FreeLusztigRep G k q)

/-- The triple product of the spaces. -/
abbrev Triple : Type _ := (U.obj.V ⊗[k] V.obj.V) ⊗[k] W.obj.V

/-- The value of a natural family on a triple product. -/
abbrev tripleValue (z : NaturalFamily G k q B) : Module.End k (Triple U V W) ⊗[k] B :=
  productValue z (U ⊗ V) W

/-- The conjugation by the rebracketing. -/
def rebracket : Module.End k (U.obj.V ⊗[k] (V.obj.V ⊗[k] W.obj.V)) →ₐ[k]
    Module.End k (Triple U V W) :=
  ((TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).symm.conjAlgEquiv k).toAlgHom

theorem rebracket_comp_rTensor :
    (rebracket U V W).comp (Module.End.rTensorAlgHom k U.obj.V (V.obj.V ⊗[k] W.obj.V)) =
        Slot.s1 k U.obj.V V.obj.V W.obj.V := by
  ext f u v w
  rfl

/-- The R-matrix of an object and a product, on the tensor product of the spaces. -/
abbrev pairMatrix (R : RFamily G k q) : (Module.End k (U.obj.V ⊗[k] (V.obj.V ⊗[k] W.obj.V)))ˣ :=
  R U (V ⊗ W)

/-- Evaluation on the triple product of a matrix on the product of the last two slots. -/
theorem bracket_rebracket (t : Module.End k (U.obj.V ⊗[k] (V.obj.V ⊗[k] W.obj.V)))
    (X : Module.End k (V.obj.V ⊗[k] W.obj.V) ⊗[k] FamilyOperators G k q B)
    (z : NaturalFamily G k q B) :
    bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V)
        (scOp (rebracket U V W t) * Slot.mat _ (p23 k U.obj.V V.obj.V W.obj.V) X) z =
      Slot.mat B (rebracket U V W) (bracket
        (Module.End.rTensorAlgHom k U.obj.V (V.obj.V ⊗[k] W.obj.V))
        (scOp t * rightFactor U.obj.V X) z) := by
  rw [← bracket_mat, rebracket_comp_rTensor,
    map_mul (Slot.mat (FamilyOperators G k q B) (rebracket U V W)), Slot.mat_sc,
    show Slot.mat (FamilyOperators G k q B) (rebracket U V W) (rightFactor U.obj.V X) = _ from
      Slot.mat_mat _ _ X]
  rfl

/-- The matrix on the triple product of one on a product with a factor behind. -/
theorem mat_rebracket_rightFactor (m : Module.End k (V.obj.V ⊗[k] W.obj.V) ⊗[k] B) :
    Slot.mat B (rebracket U V W) (rightFactor U.obj.V m) = Slot.mat B (p23 k _ _ _) m :=
  Slot.mat_mat _ _ m

theorem injective_mat_rebracket : Function.Injective (Slot.mat B (rebracket U V W)) := by
  let e : Module.End k (Triple U V W) →ₐ[k]
      Module.End k (U.obj.V ⊗[k] (V.obj.V ⊗[k] W.obj.V)) :=
    ((TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).symm.conjAlgEquiv k).symm.toAlgHom
  refine Function.LeftInverse.injective (g := Slot.mat B e) fun m => ?_
  rw [Slot.mat_mat]
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul f b => simp [Slot.mat, e, rebracket]
  | add x y hx hy => simp [hx, hy]

/-- The equation of the values in the exchange of two old loops. -/
theorem exchange_values {N : Type*} [Monoid N] {a13 i13 a12 a23 i23 c12 e23 L M Z : N}
    (h1 : a13 * a23 * c12 = c12 * (a23 * a13)) (h2 : a13 * a12 * i23 = i23 * (a12 * a13))
    (h3 : a12 * e23 * i13 = i13 * (e23 * a12)) (h4 : a23 * c12 * i13 = i13 * (c12 * a23))
    (h5 : a23 * a13 * a12 = a12 * a13 * a23)
    (hx : i23 * (M * (a23 * L)) = L * (e23 * (M * a23))) (hM : Commute a13 M)
    (hM' : Commute i13 M) (hc : Commute c12 L) (ha : Commute a12 L) (hZ : Commute a23 Z) :
    i23 * (a12 * (M * (c12 * (a23 * (a13 * (L * (i13 * (Z * (a13 * a12))))))))) =
      a13 * (L * (i13 * (e23 * (a12 * (M * (c12 * (Z * (a12 * (a13 * a23))))))))) :=
  calc _ = i23 * (a12 * (M * (c12 * (a23 * a13)))) * (L * (i13 * (Z * (a13 * a12)))) := by
        simp only [mul_assoc]
    _ = i23 * (a12 * ((M * a13) * (a23 * ((c12 * L) * (i13 * (Z * (a13 * a12))))))) := by
        rw [← h1]; simp only [mul_assoc]
    _ = i23 * (a12 * a13) * (M * (a23 * (L * (c12 * (i13 * (Z * (a13 * a12))))))) := by
        rw [← hM.eq, hc.eq]; simp only [mul_assoc]
    _ = a13 * (a12 * ((i23 * (M * (a23 * L))) * (c12 * (i13 * (Z * (a13 * a12)))))) := by
        rw [← h2]; simp only [mul_assoc]
    _ = a13 * ((a12 * L) * (e23 * (M * ((a23 * c12 * i13) * (Z * (a13 * a12)))))) := by
        rw [hx]; simp only [mul_assoc]
    _ = a13 * (L * (a12 * (e23 * ((M * i13) * (c12 * ((a23 * Z) * (a13 * a12))))))) := by
        rw [ha.eq, h4]; simp only [mul_assoc]
    _ = a13 * (L * ((a12 * e23 * i13) * (M * (c12 * (Z * (a23 * a13 * a12)))))) := by
        rw [← hM'.eq, hZ.eq]; simp only [mul_assoc]
    _ = _ := by
        rw [h3, h5]; simp only [mul_assoc]

section Values

variable (hR : IsRMatrixFamily R) (z : NaturalFamily G k q B)
include hR

theorem rebracket_rMatrix :
    rebracket U V W (pairMatrix U V W R).1 = (p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1 :=
  LinearMap.ext fun x => hR.tensor_right U V W x

theorem rMatrix_tensor_left :
    (R (U ⊗ V) W).1 = (p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1 :=
  LinearMap.ext fun x => hR.tensor_left U V W x

theorem rMatrix_tensor_left_inv :
    ((R (U ⊗ V) W)⁻¹ : (Module.End k (Triple U V W))ˣ).1 = (p23 k _ _ _) (R V W)⁻¹.1 *
        (p13 k _ _ _) (R U W)⁻¹.1 := by
  have h : (R (U ⊗ V) W : (Module.End k (Triple U V W))ˣ) =
      Units.map (p13 k U.obj.V V.obj.V W.obj.V).toMonoidHom (R U W) *
        Units.map (p23 k U.obj.V V.obj.V W.obj.V).toMonoidHom (R V W) :=
    Units.ext (rMatrix_tensor_left U V W hR)
  rw [h, mul_inv_rev]
  rfl

theorem rebracket_rMatrix_inv :
    rebracket U V W (pairMatrix U V W R)⁻¹.1 = (p12 k _ _ _) (R U V)⁻¹.1 * (p13 k _ _ _)
        (R U W)⁻¹.1 := by
  have h : Units.map (rebracket U V W).toMonoidHom (pairMatrix U V W R) =
      Units.map (p13 k U.obj.V V.obj.V W.obj.V).toMonoidHom (R U W) *
        Units.map (p12 k U.obj.V V.obj.V W.obj.V).toMonoidHom (R U V) :=
    Units.ext (rebracket_rMatrix U V W hR)
  have h' := congrArg (fun t => (t⁻¹).1) h
  rw [mul_inv_rev] at h'
  exact h'

omit hR in
/-- The value on a rebracketed product. -/
theorem mat_rebracket_productValue :
    Slot.mat B (rebracket U V W) (productValue z U (V ⊗ W)) = tripleValue U V W z := by
  have h := intertwines_familyValue (α_ U V W).hom z
  let e := TensorProduct.assoc k U.obj.V V.obj.V W.obj.V
  let post : (Triple U V W →ₗ[k] U.obj.V ⊗[k] (V.obj.V ⊗[k] W.obj.V)) →ₗ[k]
      Module.End k (Triple U V W) :=
    LinearMap.compRight k e.symm.toLinearMap (M := Triple U V W)
  have h₁ : ∀ m, post.rTensor B (afterMap B e.toLinearMap m) = m := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul f b => simp [post, ← LinearMap.comp_assoc]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂ : ∀ m, post.rTensor B (beforeMap B e.toLinearMap m) = Slot.mat B (rebracket U V W) m :=
    fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul f b => simp [post, Slot.mat, rebracket, LinearEquiv.conjAlgEquiv_apply, e]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (h₂ _).symm.trans ((congrArg (post.rTensor B) h).symm.trans (h₁ _))

/-- An old loop on the middle slot. -/
theorem bracket_old_middle (b : Bool)
    (L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B) :
    bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V)
        (scOp ((p12 k _ _ _) (R U V).1) * Slot.mat _ (Slot.s2 k U.obj.V V.obj.V W.obj.V)
            (oldLoop hR b L V))
        z =
      Slot.sc B ((p12 k _ _ _) (R U V).1) * Slot.mat B (Slot.s2 k U.obj.V V.obj.V W.obj.V) (L V) *
        Slot.sc B ((p12 k _ _ _) (crossing R b U V)⁻¹.1) *
        Slot.mat B (Slot.s1 k U.obj.V V.obj.V W.obj.V) (familyValue U z) *
        Slot.sc B ((p12 k _ _ _) (R U V).1) := by
  have h := congrArg (Slot.mat B (p12 k U.obj.V V.obj.V W.obj.V))
    (bracket_oldLoop hR b L U V z)
  rw [← bracket_mat] at h
  simpa only [map_mul, Slot.mat_sc, rightFactor, leftFactor, Slot.mat_mat, ← Slot.mat.eq_def,
    Slot.s1, Slot.s2] using h

/-- An old loop on the last slot, with the family on the first. -/
theorem bracket_old_last (b : Bool)
    (L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B) :
    bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V)
        (scOp ((p13 k _ _ _) (R U W).1) * Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V)
            (oldLoop hR b L W))
        z =
      Slot.sc B ((p13 k _ _ _) (R U W).1) * Slot.mat B (Slot.s3 k U.obj.V V.obj.V W.obj.V) (L W) *
        Slot.sc B ((p13 k _ _ _) (crossing R b U W)⁻¹.1) *
        Slot.mat B (Slot.s1 k U.obj.V V.obj.V W.obj.V) (familyValue U z) *
        Slot.sc B ((p13 k _ _ _) (R U W).1) := by
  have h := congrArg (Slot.mat B (p13 k U.obj.V V.obj.V W.obj.V))
    (bracket_oldLoop hR b L U W z)
  rw [← bracket_mat] at h
  simpa only [map_mul, Slot.mat_sc, rightFactor, leftFactor, Slot.mat_mat, ← Slot.mat.eq_def,
    Slot.p13_rTensor, Slot.p13_lTensor] using h

/-- An old loop on the last slot, with the family on the first two. -/
theorem bracket_old_pair (b : Bool)
    (L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B) :
    bracket (U := U ⊗ V) (p12 k U.obj.V V.obj.V W.obj.V)
        (scOp ((p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1) *
          Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (oldLoop hR b L W)) z =
      Slot.sc B ((p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1) *
        Slot.mat B (Slot.s3 k U.obj.V V.obj.V W.obj.V) (L W) *
        Slot.sc B ((p23 k _ _ _) (crossing R b V W)⁻¹.1 * (p13 k _ _ _) (crossing R b U W)⁻¹.1) *
        Slot.mat B (p12 k U.obj.V V.obj.V W.obj.V) (productValue z U V) *
        Slot.sc B ((p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1) := by
  refine Eq.trans (congrArg (fun t : Module.End k (Triple U V W) =>
      bracket (U := U ⊗ V) (p12 k U.obj.V V.obj.V W.obj.V) (scOp t *
        Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (oldLoop hR b L W)) z)
    (rMatrix_tensor_left U V W hR).symm) ((bracket_oldLoop hR b L (U ⊗ V) W z).trans ?_)
  exact congrArg₂ (fun t t' : Module.End k (Triple U V W) =>
      Slot.sc B t * Slot.mat B (Slot.s3 k U.obj.V V.obj.V W.obj.V) (L W) * Slot.sc B t' *
        Slot.mat B (p12 k U.obj.V V.obj.V W.obj.V) (productValue z U V) * Slot.sc B t)
    (rMatrix_tensor_left U V W hR)
    (rMatrix_tensor_left_inv U V W (hR.isRMatrixFamily_crossing b))

/-- The new loop on the middle slot. -/
theorem bracket_new_middle :
    bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V)
        (scOp ((p12 k _ _ _) (R U V).1) * Slot.mat _ (Slot.s2 k U.obj.V V.obj.V W.obj.V)
            (newLoop hR V))
        z =
      Slot.sc B ((p12 k _ _ _) (R U V).1) *
        Slot.mat B (p12 k U.obj.V V.obj.V W.obj.V) (productValue z U V) := by
  have h := congrArg (Slot.mat B (p12 k U.obj.V V.obj.V W.obj.V)) (bracket_newLoop hR U V z)
  rw [← bracket_mat] at h
  simpa only [map_mul, Slot.mat_sc, rightFactor, Slot.mat_mat, ← Slot.mat.eq_def, Slot.s1, Slot.s2]
    using h

/-- The new loop on the last slot, with the family on the first two. -/
theorem bracket_new_pair :
    bracket (U := U ⊗ V) (p12 k U.obj.V V.obj.V W.obj.V)
        (scOp ((p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1) *
          Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (newLoop hR W)) z =
      Slot.sc B ((p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1) * tripleValue U V W z := by
  refine Eq.trans (congrArg (fun t : Module.End k (Triple U V W) =>
      bracket (U := U ⊗ V) (p12 k U.obj.V V.obj.V W.obj.V) (scOp t *
        Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (newLoop hR W)) z)
    (rMatrix_tensor_left U V W hR).symm) ((bracket_newLoop hR (U ⊗ V) W z).trans ?_)
  exact congrArg (fun t : Module.End k (Triple U V W) => Slot.sc B t * tripleValue U V W z)
    (rMatrix_tensor_left U V W hR)

/-- An old loop on the product of the last two slots. -/
theorem bracket_old_product (b : Bool)
    (L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B) :
    bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V)
        (scOp ((p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1) *
          Slot.mat _ (p23 k _ _ _) (tensorValue (oldLoop hR b L) V W)) z =
      Slot.sc B ((p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1) * Slot.mat B (p23 k _ _ _)
          (tensorValue L V W) *
        Slot.sc B ((p12 k _ _ _) (crossing R b U V)⁻¹.1 * (p13 k _ _ _) (crossing R b U W)⁻¹.1) *
        Slot.mat B (Slot.s1 k U.obj.V V.obj.V W.obj.V) (familyValue U z) *
        Slot.sc B ((p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1) := by
  have h : bracket (Module.End.rTensorAlgHom k U.obj.V (V.obj.V ⊗[k] W.obj.V))
      (scOp (pairMatrix U V W R).1 * rightFactor U.obj.V (tensorValue (oldLoop hR b L) V W)) z =
      Slot.sc B (pairMatrix U V W R).1 * rightFactor U.obj.V (tensorValue L V W) *
        Slot.sc B (pairMatrix U V W (crossing R b))⁻¹.1 *
        leftFactor (V.obj.V ⊗[k] W.obj.V) (familyValue U z) *
        Slot.sc B (pairMatrix U V W R).1 :=
    bracket_oldLoop hR b L U (V ⊗ W) z
  rw [← rebracket_rMatrix U V W hR,
    ← rebracket_rMatrix_inv U V W (hR.isRMatrixFamily_crossing b), bracket_rebracket, h]
  simp only [map_mul, Slot.mat_sc, mat_rebracket_rightFactor]
  congr 2
  rw [← rebracket_comp_rTensor]
  exact Slot.mat_mat (rebracket U V W) _ (familyValue U z)

/-- The new loop on the product of the last two slots. -/
theorem bracket_new_product :
    bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V)
        (scOp ((p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1) *
          Slot.mat _ (p23 k _ _ _) (tensorValue (newLoop hR) V W)) z =
      Slot.sc B ((p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1) * tripleValue U V W z := by
  have h : bracket (Module.End.rTensorAlgHom k U.obj.V (V.obj.V ⊗[k] W.obj.V))
      (scOp (pairMatrix U V W R).1 * rightFactor U.obj.V (tensorValue (newLoop hR) V W)) z =
      Slot.sc B (pairMatrix U V W R).1 *
        (show Module.End k (U.obj.V ⊗[k] (V.obj.V ⊗[k] W.obj.V)) ⊗[k] B from
          productValue z U (V ⊗ W)) :=
    bracket_newLoop hR U (V ⊗ W) z
  rw [← rebracket_rMatrix U V W hR, bracket_rebracket, h, map_mul, Slot.mat_sc]
  exact congrArg (_ * ·) (mat_rebracket_productValue U V W z)

omit z in
/-- Operator matrices on a product are determined by their values on the triple products. -/
theorem ext_triple {X Y : Module.End k (V.obj.V ⊗[k] W.obj.V) ⊗[k] FamilyOperators G k q B}
    (h : ∀ (U : FreeLusztigRep G k q) (z : NaturalFamily G k q B),
      bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V)
          (scOp ((p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1) * Slot.mat _
              (p23 k _ _ _) X) z =
        bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V)
          (scOp ((p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1) * Slot.mat _
              (p23 k _ _ _) Y) z) : X = Y := by
  refine ext_bracket (W := V ⊗ W) hR fun U z => injective_mat_rebracket U V W ?_
  have e : ∀ X : Module.End k (V.obj.V ⊗[k] W.obj.V) ⊗[k] FamilyOperators G k q B,
      Slot.mat B (rebracket U V W)
          (bracket (Module.End.rTensorAlgHom k U.obj.V (V.obj.V ⊗[k] W.obj.V))
            (scOp (pairMatrix U V W R).1 * rightFactor U.obj.V X) z) =
        bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V)
          (scOp ((p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1) * Slot.mat _
              (p23 k _ _ _) X) z := fun X => by
    rw [← rebracket_rMatrix U V W hR, bracket_rebracket]
  exact (e X).trans ((h U z).trans (e Y).symm)

end Values

section Commutation

variable (C : Type*) [Ring C] [Algebra k C]

/-- A constant of the first two slots commutes with a matrix of the last one. -/
theorem commute_p12_s3 (t : Module.End k (U.obj.V ⊗[k] V.obj.V))
    (m : Module.End k W.obj.V ⊗[k] C) :
    Commute (Slot.sc C ((p12 k _ _ _) t : Module.End k (Triple U V W)))
      (Slot.mat C (Slot.s3 k U.obj.V V.obj.V W.obj.V) m) :=
  Slot.commute_sc_mat (fun e => (Slot.commute_s3_p12 e t).symm) m

/-- A constant of the outer slots commutes with a matrix of the middle one. -/
theorem commute_p13_s2 (t : Module.End k (U.obj.V ⊗[k] W.obj.V))
    (m : Module.End k V.obj.V ⊗[k] C) :
    Commute (Slot.sc C ((p13 k _ _ _) t : Module.End k (Triple U V W)))
      (Slot.mat C (Slot.s2 k U.obj.V V.obj.V W.obj.V) m) :=
  Slot.commute_sc_mat (fun e => (Slot.commute_s2_p13 e t).symm) m

/-- A constant of the last two slots commutes with a matrix of the first one. -/
theorem commute_p23_s1 (t : Module.End k (V.obj.V ⊗[k] W.obj.V))
    (m : Module.End k U.obj.V ⊗[k] C) :
    Commute (Slot.sc C ((p23 k _ _ _) t : Module.End k (Triple U V W)))
      (Slot.mat C (Slot.s1 k U.obj.V V.obj.V W.obj.V) m) :=
  Slot.commute_sc_mat (fun e => (Slot.commute_s1_p23 e t).symm) m

variable {F : Type*} [AddCommGroup F] [Module k F]

/-- An equation of three constants, in front of a matrix. -/
theorem sc_three {a b c a' b' c' : Module.End k F} (h : a * b * c = a' * (b' * c'))
    (x : Module.End k F ⊗[k] C) :
    Slot.sc C a * (Slot.sc C b * (Slot.sc C c * x)) =
      Slot.sc C a' * (Slot.sc C b' * (Slot.sc C c' * x)) := by
  simp only [← mul_assoc, ← map_mul, h]

end Commutation

section Laws

variable (hR : IsRMatrixFamily R)
include hR

set_option maxHeartbeats 400000 in
/-- Two operator matrices on the last two slots, with the family moved to the last one. -/
theorem operator_eq (X : Module.End k V.obj.V ⊗[k] FamilyOperators G k q B)
    (Y : Module.End k W.obj.V ⊗[k] FamilyOperators G k q B) :
    scOp ((p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1) * Slot.mat _
        (p23 k U.obj.V V.obj.V W.obj.V)
        (Slot.sc _ (R V W)⁻¹.1 *
          (leftFactor W.obj.V X * Slot.sc _ (R V W).1 * rightFactor V.obj.V Y)) =
      scOp ((p23 k _ _ _) (R V W)⁻¹.1) *
        ((scOp ((p12 k _ _ _) (R U V).1) * Slot.mat _ (Slot.s2 k U.obj.V V.obj.V W.obj.V) X) *
          (scOp ((p13 k _ _ _) (R U W).1) * (scOp ((p23 k _ _ _) (R V W).1) *
            Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) Y))) := by
  simp only [map_mul, Slot.mat_sc, rightFactor, leftFactor, Slot.mat_mat, ← Slot.mat.eq_def,
    Slot.p23_rTensor, Slot.p23_lTensor, mul_assoc]
  refine (sc_three (FamilyOperators G k q B) (p13_p12_p23_inv hR hR U V W) _).trans ?_
  refine congrArg (scOp _ * ·) (congrArg (scOp _ * ·) ?_)
  exact (commute_p13_s2 U V W (FamilyOperators G k q B) (R U W).1 X).left_comm _

set_option maxHeartbeats 400000 in
omit U in
/-- The fusion of an old loop. -/
theorem fusion_oldLoop (b : Bool) {L : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B}
    (hL : Slot.sc B (R V W).1 * tensorValue L V W =
      leftFactor W.obj.V (L V) * Slot.sc B (R V W).1 * rightFactor V.obj.V (L W)) :
    Slot.sc _ (R V W).1 * tensorValue (oldLoop hR b L) V W =
      leftFactor W.obj.V (oldLoop hR b L V) * Slot.sc _ (R V W).1 *
        rightFactor V.obj.V (oldLoop hR b L W) := by
  set O := oldLoop hR b L
  suffices h : tensorValue O V W = Slot.sc _ (R V W)⁻¹.1 *
      (leftFactor W.obj.V (O V) * Slot.sc _ (R V W).1 * rightFactor V.obj.V (O W)) by
    rw [h, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  refine ext_triple V W hR fun U z => ?_
  have hL' := congrArg (Slot.mat B (p23 k U.obj.V V.obj.V W.obj.V))
    (congrArg (Slot.sc B (R V W)⁻¹.1 * ·) hL)
  simp only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hL'
  simp only [map_mul, Slot.mat_sc, rightFactor, leftFactor, Slot.mat_mat, ← Slot.mat.eq_def,
    Slot.p23_rTensor, Slot.p23_lTensor] at hL'
  rw [bracket_old_product, hL']
  have e := operator_eq U V W hR (O V) (O W)
  have e' : scOp ((p12 k _ _ _) (R U V).1) * (scOp ((p13 k _ _ _) (R U W).1) * (scOp
      ((p23 k _ _ _) (R V W).1) *
      Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (O W))) =
      scOp ((p23 k _ _ _) (R V W).1) * ((scOp ((p13 k _ _ _) (R U W).1) *
        Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (O W)) * scOp ((p12 k _ _ _) (R U V).1)) :=
            by
    refine (sc_three (FamilyOperators G k q B)
      ((hR.braid_right hR U V W).symm.trans (mul_assoc _ _ _)) _).trans ?_
    refine congrArg (scOp _ * ·) ((congrArg (scOp _ * ·) ?_).trans (mul_assoc _ _ _).symm)
    exact (commute_p12_s3 U V W (FamilyOperators G k q B) (R U V).1 (O W)).eq
  have hc : ∀ a, Commute ((p23 k _ _ _) (R V W)⁻¹.1) (Slot.s1 k U.obj.V V.obj.V W.obj.V a) :=
    fun a => (Slot.commute_s1_p23 a _).symm
  have hc' : ∀ a, Commute ((p23 k _ _ _) (R V W).1) (Slot.s1 k U.obj.V V.obj.V W.obj.V a) :=
    fun a => (Slot.commute_s1_p23 a _).symm
  refine Eq.trans ?_ (congrArg (fun T => bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V) T z) e.symm)
  refine Eq.trans ?_ ((bracket_sc_mul hc _ z).trans (congrArg (_ * ·)
    (bracket_mul (fun z => bracket_old_middle U V W hR z b L) _ z))).symm
  rw [e']
  refine Eq.trans ?_ (congrArg (_ * ·) (congrArg (_ * ·)
    ((bracket_sc_mul hc' _ z).trans (congrArg (_ * ·)
      ((bracket_mul_sc _ _ z).trans (congrArg (· * _) (bracket_old_last U V W hR z b L))))))).symm
  -- the equation of the values
  simp only [map_mul, mul_assoc]
  refine (sc_three B (p13_p12_p23_inv hR hR U V W) _).trans ?_
  refine congrArg (Slot.sc B _ * ·) (congrArg (Slot.sc B _ * ·) ?_)
  refine ((commute_p13_s2 U V W B (R U W).1 (L V)).left_comm _).trans ?_
  refine congrArg (Slot.mat B _ (L V) * ·) ?_
  refine Eq.trans (congrArg (Slot.sc B _ * ·) (congrArg (Slot.sc B _ * ·)
    ((commute_p12_s3 U V W B (crossing R b U V)⁻¹.1 (L W)).symm.left_comm _))) ?_
  exact sc_three B (p13_p23_p12_inv hR (hR.isRMatrixFamily_crossing b) U V W) _

set_option maxHeartbeats 400000 in
omit U in
/-- The fusion of the new loop. -/
theorem fusion_newLoop :
    Slot.sc _ (R V W).1 * tensorValue (newLoop (B := B) hR) V W =
      leftFactor W.obj.V (newLoop hR V) * Slot.sc _ (R V W).1 *
        rightFactor V.obj.V (newLoop hR W) := by
  set N := newLoop (B := B) hR
  suffices h : tensorValue N V W = Slot.sc _ (R V W)⁻¹.1 *
      (leftFactor W.obj.V (N V) * Slot.sc _ (R V W).1 * rightFactor V.obj.V (N W)) by
    rw [h, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  refine ext_triple V W hR fun U z => ?_
  rw [bracket_new_product]
  refine Eq.trans ?_ (congrArg (fun T => bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V) T z)
    (operator_eq U V W hR (N V) (N W))).symm
  have hm : ∀ z, bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V)
      (scOp ((p12 k _ _ _) (R U V).1) * Slot.mat _ (Slot.s2 k U.obj.V V.obj.V W.obj.V) (N V)) z =
      Slot.sc B ((p12 k _ _ _) (R U V).1) * Slot.mat B (p12 k U.obj.V V.obj.V W.obj.V)
        (familyValue (U ⊗ V) z) * Slot.sc B 1 := fun z => by
    rw [map_one, mul_one]
    exact bracket_new_middle U V W hR z
  have h1 : scOp (1 : Module.End k (Triple U V W)) * (scOp ((p13 k _ _ _) (R U W).1) *
      (scOp ((p23 k _ _ _) (R V W).1) * Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (N W))) =
      scOp ((p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1) *
        Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (N W) := by
    rw [map_one, one_mul, map_mul, mul_assoc]
  refine Eq.trans ?_ (bracket_sc_mul (fun a => (Slot.commute_s1_p23 a _).symm) _ z).symm
  refine Eq.trans ?_ (congrArg (Slot.sc B ((p23 k _ _ _) (R V W)⁻¹.1) * ·)
    (bracket_mul (U' := U ⊗ V) (p' := p12 k U.obj.V V.obj.V W.obj.V) hm
      (scOp ((p13 k _ _ _) (R U W).1) * (scOp ((p23 k _ _ _) (R V W).1) *
        Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (N W))) z)).symm
  have hT : bracket (U := U ⊗ V) (p12 k U.obj.V V.obj.V W.obj.V)
      (scOp (1 : Module.End k (Triple U V W)) * (scOp ((p13 k _ _ _) (R U W).1) *
        (scOp ((p23 k _ _ _) (R V W).1) * Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V)
            (N W)))) z =
      Slot.sc B ((p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1) * tripleValue U V W z := by
    rw [h1]
    exact bracket_new_pair U V W hR z
  refine Eq.trans ?_
    (congrArg (fun X => Slot.sc B _ * (Slot.sc B ((p12 k _ _ _) (R U V).1) * X)) hT).symm
  simp only [map_mul, mul_assoc]
  refine Eq.trans ?_ (sc_three B (p13_p12_p23_inv hR hR U V W) _)
  refine congrArg (Slot.sc B _ * ·) (congrArg (Slot.sc B _ * ·) ?_)
  rw [← mul_assoc, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one, one_mul]

set_option maxHeartbeats 800000 in
omit U in
/-- The exchange of two old loops, the earlier of which has the crossing `R` with the new one. -/
theorem exchange_oldLoop (e b : Bool)
    {L M : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B} (hLM : Exchange R e L M) :
    leftFactor W.obj.V (oldLoop hR b M V) * Slot.sc _ (R V W).1 *
        rightFactor V.obj.V (oldLoop hR true L W) =
      Slot.sc _ (R V W).1 * rightFactor V.obj.V (oldLoop hR true L W) *
        Slot.sc _ (crossing R e V W)⁻¹.1 * leftFactor W.obj.V (oldLoop hR b M V) *
          Slot.sc _ (R V W).1 := by
  set M' := oldLoop hR b M
  set L' := oldLoop hR true L
  suffices h : Slot.sc _ (R V W)⁻¹.1 *
      (leftFactor W.obj.V (M' V) * Slot.sc _ (R V W).1 * rightFactor V.obj.V (L' W)) =
      rightFactor V.obj.V (L' W) * Slot.sc _ (crossing R e V W)⁻¹.1 *
        leftFactor W.obj.V (M' V) * Slot.sc _ (R V W).1 by
    have h' := congrArg (Slot.sc _ (R V W).1 * ·) h
    simp only [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] at h'
    exact h'
  refine ext_triple V W hR fun U z => ?_
  have hB := congrArg (Slot.mat B (p23 k U.obj.V V.obj.V W.obj.V))
    (congrArg (Slot.sc B (R V W)⁻¹.1 * ·) (hLM V W))
  simp only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hB
  simp only [map_mul, Slot.mat_sc, rightFactor, leftFactor, Slot.mat_mat, ← Slot.mat.eq_def,
    Slot.p23_rTensor, Slot.p23_lTensor, mul_assoc] at hB
  have e₁ : scOp ((p12 k _ _ _) (R U V).1) * (scOp ((p13 k _ _ _) (R U W).1) * (scOp
      ((p23 k _ _ _) (R V W).1) *
      Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (L' W))) =
      scOp ((p23 k _ _ _) (R V W).1) * ((scOp ((p13 k _ _ _) (R U W).1) *
        Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (L' W)) * scOp ((p12 k _ _ _) (R U V).1)) :=
            by
    refine (sc_three (FamilyOperators G k q B)
      ((hR.braid_right hR U V W).symm.trans (mul_assoc _ _ _)) _).trans ?_
    refine congrArg (scOp _ * ·) ((congrArg (scOp _ * ·) ?_).trans (mul_assoc _ _ _).symm)
    exact (commute_p12_s3 U V W (FamilyOperators G k q B) (R U V).1 (L' W)).eq
  have e₂ : scOp ((p13 k _ _ _) (R U W).1 * (p12 k _ _ _) (R U V).1) *
      Slot.mat _ (p23 k U.obj.V V.obj.V W.obj.V)
        (rightFactor V.obj.V (L' W) * Slot.sc _ (crossing R e V W)⁻¹.1 *
          leftFactor W.obj.V (M' V) * Slot.sc _ (R V W).1) =
      (scOp ((p13 k _ _ _) (R U W).1) * Slot.mat _ (Slot.s3 k U.obj.V V.obj.V W.obj.V) (L' W)) *
        (scOp ((p12 k _ _ _) (R U V).1) * (scOp ((p23 k _ _ _) (crossing R e V W)⁻¹.1) *
          (Slot.mat _ (Slot.s2 k U.obj.V V.obj.V W.obj.V) (M' V) * scOp ((p23 k _ _ _)
              (R V W).1)))) := by
    simp only [map_mul, Slot.mat_sc, rightFactor, leftFactor, Slot.mat_mat, ← Slot.mat.eq_def,
      Slot.p23_rTensor, Slot.p23_lTensor, mul_assoc]
    refine congrArg (scOp _ * ·) ?_
    exact (commute_p12_s3 U V W (FamilyOperators G k q B) (R U V).1 (L' W)).left_comm _
  have e₃ : scOp ((p13 k _ _ _) (R U W).1) * (scOp ((p12 k _ _ _) (R U V).1) *
      (scOp ((p23 k _ _ _) (crossing R e V W)⁻¹.1) *
        (Slot.mat _ (Slot.s2 k U.obj.V V.obj.V W.obj.V) (M' V) * scOp ((p23 k _ _ _) (R V W).1)))) =
      scOp ((p23 k _ _ _) (crossing R e V W)⁻¹.1) *
        ((scOp ((p12 k _ _ _) (R U V).1) * Slot.mat _ (Slot.s2 k U.obj.V V.obj.V W.obj.V) (M' V)) *
          scOp ((p13 k _ _ _) (R U W).1 * (p23 k _ _ _) (R V W).1)) := by
    refine (sc_three (FamilyOperators G k q B)
      (p13_p12_p23_inv hR (hR.isRMatrixFamily_crossing e) U V W) _).trans ?_
    simp only [map_mul, mul_assoc]
    refine congrArg (scOp _ * ·) (congrArg (scOp _ * ·) ?_)
    exact (commute_p13_s2 U V W (FamilyOperators G k q B) (R U W).1 (M' V)).left_comm _
  refine Eq.trans ((congrArg (fun T => bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V) T z)
    (operator_eq U V W hR (M' V) (L' W))).trans
    ((bracket_sc_mul (fun a => (Slot.commute_s1_p23 a _).symm) _ z).trans (congrArg (_ * ·)
      ((bracket_mul (fun z => bracket_old_middle U V W hR z b M) _ z).trans (congrArg (_ * ·)
        ((congrArg (fun T => bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V) T z) e₁).trans
          ((bracket_sc_mul (fun a => (Slot.commute_s1_p23 a _).symm) _ z).trans (congrArg (_ * ·)
            ((bracket_mul_sc _ _ z).trans
              (congrArg (· * _) (bracket_old_last U V W hR z true L))))))))))) ?_
  refine Eq.trans ?_ ((congrArg (fun T => bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V) T z)
    e₂).trans ((bracket_mul (fun z => bracket_old_last U V W hR z true L) _ z).trans
      (congrArg (_ * ·) ((congrArg (fun T => bracket (Slot.s1 k U.obj.V V.obj.V W.obj.V) T z)
        e₃).trans ((bracket_sc_mul (fun a => (Slot.commute_s1_p23 a _).symm) _ z).trans
          (congrArg (_ * ·) ((bracket_mul_sc _ _ z).trans
            (congrArg (· * _) (bracket_old_middle U V W hR z b M))))))))).symm
  -- the equation of the values
  simp only [map_mul, mul_assoc, crossing.eq_1]
  refine exchange_values ?_ ?_ ?_ ?_ ?_ hB (commute_p13_s2 U V W B _ _) (commute_p13_s2 U V W B _ _)
    (commute_p12_s3 U V W B _ _) (commute_p12_s3 U V W B _ _) (commute_p23_s1 U V W B _ _) <;>
    simp only [← map_mul]
  · exact congrArg _ (p13_p23_p12_inv hR (hR.isRMatrixFamily_crossing b) U V W)
  · exact congrArg _ (p13_p12_p23_inv hR hR U V W)
  · exact congrArg _ (p12_p23_inv_p13_self_inv hR (hR.isRMatrixFamily_crossing e) U V W)
  · exact congrArg _ (p23_p12_inv_p13_self_inv hR (hR.isRMatrixFamily_crossing b) U V W)
  · exact congrArg _ (hR.braid_right hR U V W)

end Laws

end ShortProofs.CharacterVariety.Model

end
