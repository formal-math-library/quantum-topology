/-
The matrix of powers of a loop family on the vector representation.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.DifferentialOperators
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Matrices
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionCentre
import Canon.Lemmas.QuantumGroup.ReflectionCoend.FrobeniusPower
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Extension

/-!
# The matrix of powers of a loop family

Let `R` be an R-matrix on the representations of quantum `GL_N` whose value on the square of the
vector representation `V` is `glRMatrix`.  Fusion of a loop family `X` for `R` on the powers of `V`,
read in the quantum plane, is the product of the rows `z X_V`.  So at a root of unity of odd order
the matrix of `X` on the pull-back of the classical vector representation is the matrix of `ℓ`-th
powers of the reflection equation algebra.

* `QuantumGroup.ReflectionCoend.planeProduct_loop`: the loop on the powers of basis vectors.
* `QuantumGroup.ReflectionCoend.coef_pullVector`: the loop on the pull-back.
-/

open CategoryTheory MonoidalCategory TensorProduct
open QuantumGroup.QuiverFrobenius QuantumGroup.ReductiveDatum FurtherNotions.ModuliAlgebra
open ChainFactorization ShortProofs.CharacterVariety.Model

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace QuantumGroup.ReflectionCoend

variable {N : ℕ} {q : ℂˣ}

/-- The inverse twisting operators on a product with a generator. -/
theorem planePsiInv_gen_mul (c j l : Fin N) (f : PlaneAlgebra q N) :
    planePsiInv q N true c j (planeGen q N 0 l * f) =
      ∑ e, ∑ n, glRMatrix q N (e, n) (j, l) • (planeGen q N 0 n * planePsiInv q N true c e f) := by
  have h := congrFun (congrFun (planePsiInv_cross (k := ℂ) (q := q) (N := N)) (c, (0 : Fin 1)))
    (j, l)
  rw [legOne_mul_legTwo_apply, Matrix.mul_apply, Fintype.sum_prod_type] at h
  refine (LinearMap.congr_fun h f).trans ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [legTwo_mul_legOne_apply]
  exact map_smul (Algebra.lmul ℂ (PlaneAlgebra q N) (planeGen q N 0 n) * planePsiInv q N true c e)
    (glRMatrix q N (e, n) (j, l)) f

section Coordinates

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (m : W →ₗ[ℂ] PlaneAlgebra q N)

/-- A coordinate of the first factor times the value of `m` at the second. -/
def coordMap (c : Fin N) : (Fin N → ℂ) ⊗[ℂ] W →ₗ[ℂ] PlaneAlgebra q N :=
  TensorProduct.lift ((LinearMap.lsmul ℂ (PlaneAlgebra q N)).compl₁₂
    (LinearMap.proj c.rev : (Fin N → ℂ) →ₗ[ℂ] ℂ) m)

/-- The coordinate of a pure tensor. -/
theorem coordMap_tmul (c : Fin N) (v : Fin N → ℂ) (w : W) :
    coordMap m c (v ⊗ₜ w) = v c.rev • m w :=
  rfl

/-- The vectors of the reversed basis. -/
theorem revBasis_eq_single (e : Fin N) :
    (revBasis N q e : Fin N → ℂ) = Pi.single e.rev 1 :=
  revBasis_apply N q e

/-- The coordinates of a basis vector. -/
theorem coordMap_revBasis (c e : Fin N) (w : W) :
    coordMap m c ((revBasis N q e : Fin N → ℂ) ⊗ₜ w) = if c = e then m w else 0 := by
  rw [coordMap_tmul, revBasis_eq_single, Pi.single_apply]
  simp

/-- A sum over the coordinates of a basis vector. -/
theorem sum_coordMap_revBasis (P : Fin N → Module.End ℂ (PlaneAlgebra q N)) (e : Fin N) (w : W) :
    ∑ c, P c (coordMap m c ((revBasis N q e : Fin N → ℂ) ⊗ₜ w)) = P e (m w) :=
  (Finset.sum_congr rfl fun c _ => congrArg (P c) (coordMap_revBasis m c e w)).trans
    (by simp [apply_ite])

/-- The vectors of the reversed basis are the generators of the quantum plane. -/
theorem planeVector_revBasis (e : Fin N) :
    planeVector N q (revBasis N q e : Fin N → ℂ) = planeGen q N 0 e := by
  rw [revBasis_eq_single, planeVector_single, Fin.rev_rev]

/-- The product of a vector with the value of `m`. -/
def nextMap : (Fin N → ℂ) ⊗[ℂ] W →ₗ[ℂ] PlaneAlgebra q N :=
  LinearMap.mul' ℂ (PlaneAlgebra q N) ∘ₗ TensorProduct.map (planeVector N q) m

/-- The product at a pure tensor. -/
theorem nextMap_tmul (v : Fin N → ℂ) (w : W) : nextMap m (v ⊗ₜ w) = planeVector N q v * m w :=
  rfl

/-- The product through the coordinates of the first factor. -/
theorem nextMap_eq_sum (t : (Fin N → ℂ) ⊗[ℂ] W) :
    nextMap m t = ∑ c, planeGen q N 0 c * coordMap m c t := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, mul_add, Finset.sum_add_distrib, hs, ht]
  | tmul v w =>
    rw [nextMap_tmul, planeVector, Fintype.linearCombination_apply, Finset.sum_mul,
      ← Equiv.sum_comp Fin.revPerm]
    simp [coordMap_tmul]

/-- The first coordinate passes a vector in the middle. -/
theorem coordMap_exchangeLast (c : Fin N) (v : Fin N → ℂ) (x : (Fin N → ℂ) ⊗[ℂ] W) :
    coordMap (nextMap m) c (TensorProduct.assoc ℂ (Fin N → ℂ) (Fin N → ℂ) W
      (Slot.exchangeLast ℂ (Fin N → ℂ) (Fin N → ℂ) W (x ⊗ₜ v))) =
      planeVector N q v * coordMap m c x := by
  induction x with
  | zero => simp
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, mul_add, hs, ht]
  | tmul u w =>
    change u c.rev • (planeVector N q v * m w) = planeVector N q v * (u c.rev • m w)
    rw [mul_smul_comm]

end Coordinates

/-- The R-matrix of the vector representation and `W` is carried by `m` to the inverse twisting
operators of the quantum plane. -/
def IsPlaneMap (R : RFamily (gl N) ℂ q) (W : FreeLusztigRep (gl N) ℂ q)
    (m : W.obj.V →ₗ[ℂ] PlaneAlgebra q N) : Prop :=
  ∀ c t, coordMap m c ((R (glVector N q) W).1 t) = ∑ j, planePsiInv q N true c j (coordMap m j t)

variable {R : RFamily (gl N) ℂ q} (hR : IsRMatrixFamily R)

include hR in
/-- The unit object. -/
theorem isPlaneMap_zero : IsPlaneMap R (𝟙_ _) (planeProduct N q 0) := fun c t => by
  rw [hR.unit_right]
  change (Fin N → ℂ) ⊗[ℂ] ℂ at t
  change coordMap (planeProduct N q 0) c t = _
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, Finset.sum_add_distrib, hs, ht]
  | tmul v a =>
    have h : ∀ j, coordMap (planeProduct N q 0) j (v ⊗ₜ[ℂ] a) =
        (v j.rev * a) • (1 : PlaneAlgebra q N) := fun j => by
      rw [mul_smul, ← Algebra.algebraMap_eq_smul_one a]
      rfl
    refine (h c).trans (.trans ?_ (Finset.sum_congr rfl fun j _ =>
      congrArg (planePsiInv q N true c j) (h j)).symm)
    simp [planePsiInv_one, Matrix.one_apply]

/-- The R-matrix of the vector representation with itself is `glRMatrix`. -/
def IsGlFamily (R : RFamily (gl N) ℂ q) : Prop :=
  ∀ j l, (R (glVector N q) (glVector N q)).1 (revBasis N q j ⊗ₜ revBasis N q l) =
    ∑ e, ∑ n, glRMatrix q N (e, n) (j, l) • (revBasis N q e ⊗ₜ[ℂ] revBasis N q n)

include hR in
/-- The product with the vector representation. -/
theorem IsPlaneMap.next (hV : IsGlFamily R) {W : FreeLusztigRep (gl N) ℂ q}
    {m : W.obj.V →ₗ[ℂ] PlaneAlgebra q N} (hm : IsPlaneMap R W m) :
    IsPlaneMap R (glVector N q ⊗ W) (nextMap m) := by
  intro c t
  let V := Fin N → ℂ
  let F : V ⊗[ℂ] (V ⊗[ℂ] W.obj.V) →ₗ[ℂ] PlaneAlgebra q N :=
    coordMap (nextMap m) c ∘ₗ (R (glVector N q) (glVector N q ⊗ W)).1
  let G : V ⊗[ℂ] (V ⊗[ℂ] W.obj.V) →ₗ[ℂ] PlaneAlgebra q N :=
    ∑ j, planePsiInv q N true c j ∘ₗ coordMap (nextMap m) j
  suffices h : F = G by
    exact (LinearMap.congr_fun h t).trans (LinearMap.sum_apply _ _ _)
  refine TensorProduct.ext ((revBasis N q).ext fun j => TensorProduct.ext
    ((revBasis N q).ext fun l => LinearMap.ext fun w => ?_))
  have e := hR.tensor_right (glVector N q) (glVector N q) W
    ((revBasis N q j ⊗ₜ[ℂ] revBasis N q l) ⊗ₜ[ℂ] w)
  rw [LinearEquiv.symm_apply_eq, Slot.p12_tmul, hV] at e
  change coordMap (nextMap m) c ((R (glVector N q) (glVector N q ⊗ W)).1
    (revBasis N q j ⊗ₜ[ℂ] (revBasis N q l ⊗ₜ[ℂ] w))) = _
  refine (congrArg (coordMap (nextMap m) c) e).trans ?_
  have hG : (∑ x, planePsiInv q N true c x ∘ₗ coordMap (nextMap m) x)
      (revBasis N q j ⊗ₜ[ℂ] (revBasis N q l ⊗ₜ[ℂ] w)) =
        planePsiInv q N true c j (planeGen q N 0 l * m w) := by
    refine (LinearMap.sum_apply _ _ _).trans ((sum_coordMap_revBasis (nextMap m)
      (planePsiInv q N true c) j (revBasis N q l ⊗ₜ[ℂ] w)).trans ?_)
    refine congrArg (planePsiInv q N true c j) ((nextMap_tmul m (revBasis N q l) w).trans ?_)
    rw [planeVector_revBasis]
  refine .trans ?_ hG.symm
  rw [planePsiInv_gen_mul]
  have key (e n : Fin N) : coordMap (nextMap m) c
      (TensorProduct.assoc ℂ (Fin N → ℂ) (Fin N → ℂ) W.obj.V
        (Slot.p13 ℂ (Fin N → ℂ) (Fin N → ℂ) W.obj.V (R (glVector N q) W).1
          ((revBasis N q e ⊗ₜ[ℂ] revBasis N q n) ⊗ₜ[ℂ] w))) =
      planeGen q N 0 n * planePsiInv q N true c e (m w) := by
    refine (coordMap_exchangeLast m c (revBasis N q n) ((R (glVector N q) W).1
      (revBasis N q e ⊗ₜ[ℂ] w))).trans ?_
    rw [planeVector_revBasis, hm, sum_coordMap_revBasis]
  let L : (Fin N → ℂ) ⊗[ℂ] (Fin N → ℂ) →ₗ[ℂ] PlaneAlgebra q N :=
    coordMap (nextMap m) c ∘ₗ (TensorProduct.assoc ℂ (Fin N → ℂ) (Fin N → ℂ) W.obj.V).toLinearMap ∘ₗ
      Slot.p13 ℂ (Fin N → ℂ) (Fin N → ℂ) W.obj.V (R (glVector N q) W).1 ∘ₗ
        (TensorProduct.mk ℂ ((Fin N → ℂ) ⊗[ℂ] (Fin N → ℂ)) W.obj.V).flip w
  change L (∑ e, ∑ n, glRMatrix q N (e, n) (j, l) • (revBasis N q e ⊗ₜ[ℂ] revBasis N q n)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul]
  exact congrArg _ (key e n)

include hR in
/-- **The R-matrix on the powers of the vector representation**, in the quantum plane. -/
theorem isPlaneMap_planeProduct (hV : IsGlFamily R) :
    ∀ n, IsPlaneMap R (vectorPow N q n) (planeProduct N q n)
  | 0 => isPlaneMap_zero hR
  | n + 1 => (isPlaneMap_planeProduct hV n).next hR hV

/-- The inverse of the R-matrix, in the quantum plane. -/
theorem IsPlaneMap.inv {W : FreeLusztigRep (gl N) ℂ q} {m : W.obj.V →ₗ[ℂ] PlaneAlgebra q N}
    (hm : IsPlaneMap R W m) (a : Fin N) (t : (Fin N → ℂ) ⊗[ℂ] W.obj.V) :
    coordMap m a ((R (glVector N q) W)⁻¹.1 t) = ∑ b, planePsi q N true a b (coordMap m b t) := by
  obtain ⟨s, rfl⟩ : ∃ s, (R (glVector N q) W).1 s = t :=
    ⟨(R (glVector N q) W)⁻¹.1 t, LinearMap.congr_fun (R (glVector N q) W).mul_inv t⟩
  have h : (R (glVector N q) W)⁻¹.1 ((R (glVector N q) W).1 s) = s :=
    LinearMap.congr_fun (R (glVector N q) W).inv_mul s
  rw [h]
  have e (c : Fin N) : ∑ b, planePsi q N true a b (planePsiInv q N true b c (coordMap m c s)) =
      if a = c then coordMap m c s else 0 := by
    have := LinearMap.congr_fun (congrFun (congrFun (planePsi_mul_inv (q := q) (N := N) true) a) c)
      (coordMap m c s)
    rw [Matrix.mul_apply, LinearMap.sum_apply] at this
    refine this.trans ?_
    rw [Matrix.one_apply]
    split_ifs <;> rfl
  simp only [hm _ s, map_sum]
  rw [Finset.sum_comm]
  simp [e]

section Fusion

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- The matrix of an endomorphism in the reversed basis. -/
theorem toMatrix_revBasis (f : Module.End ℂ (Fin N → ℂ)) (a b : Fin N) :
    LinearMap.toMatrix (revBasis N q) (revBasis N q) f a b = f (Pi.single b.rev 1) a.rev := by
  rw [LinearMap.toMatrix_apply, revBasis_eq_single]
  rfl

/-- An endomorphism through its matrix in the reversed basis. -/
theorem apply_eq_sum_toMatrix (f : Module.End ℂ (Fin N → ℂ)) (v : Fin N → ℂ) (a : Fin N) :
    f v a.rev = ∑ b, v b.rev * LinearMap.toMatrix (revBasis N q) (revBasis N q) f a b := by
  have h := congrArg (fun u => f u a.rev) (Finset.univ_sum_single v).symm
  simp only [map_sum, Finset.sum_apply] at h
  rw [h, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [toMatrix_revBasis, Fin.revPerm_apply,
    show (Pi.single b.rev (v b.rev) : Fin N → ℂ) = v b.rev • Pi.single b.rev 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
  rfl

/-- The coordinates after a matrix on the first factor. -/
theorem coordMap_leftFactor {W : Type*} [AddCommGroup W] [Module ℂ W] (m : W →ₗ[ℂ] PlaneAlgebra q N)
    (X : Module.End ℂ (Fin N → ℂ) ⊗[ℂ] B) (a : Fin N) (t : ((Fin N → ℂ) ⊗[ℂ] W) ⊗[ℂ] B) :
    (coordMap m a).rTensor B (applyExtend (leftFactor W X) t) =
      ∑ b, opBase q N B (entryMatrix (revBasis N q) X a b) ((coordMap m b).rTensor B t) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, Finset.sum_add_distrib, hs, ht]
  | tmul y x =>
    induction y with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, Finset.sum_add_distrib, hs, ht]
    | tmul v w =>
      rw [applyExtend_tmul]
      induction X with
      | zero => simp
      | add s t hs ht =>
        simp only [map_add, LinearMap.add_apply, Matrix.add_apply, Finset.sum_add_distrib, hs, ht]
      | tmul f c =>
        have h1 : (coordMap m a).rTensor B ((LinearMap.mulRight ℂ x).lTensor _
            (applyMatrix (leftFactor W (f ⊗ₜ[ℂ] c)) (v ⊗ₜ w))) =
              (f v a.rev • m w) ⊗ₜ[ℂ] (c * x) := rfl
        rw [h1, entryMatrix_tmul, apply_eq_sum_toMatrix (q := q), Finset.sum_smul,
          TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.map_apply, LinearMap.rTensor_tmul, coordMap_tmul, opBase_tmul, mul_assoc,
          ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul,
          mul_comm]

/-- The coordinates after a constant matrix. -/
theorem coordMap_sc {W : Type*} [AddCommGroup W] [Module ℂ W] (m : W →ₗ[ℂ] PlaneAlgebra q N)
    {r : Module.End ℂ ((Fin N → ℂ) ⊗[ℂ] W)} {P : Fin N → Module.End ℂ (PlaneAlgebra q N)}
    {a : Fin N} (h : ∀ t, coordMap m a (r t) = ∑ b, P b (coordMap m b t))
    (t : ((Fin N → ℂ) ⊗[ℂ] W) ⊗[ℂ] B) :
    (coordMap m a).rTensor B (applyExtend (Slot.sc B r) t) =
      ∑ b, opPlane q N B (P b) ((coordMap m b).rTensor B t) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, Finset.sum_add_distrib, hs, ht]
  | tmul y x =>
    rw [show Slot.sc B r = r ⊗ₜ[ℂ] 1 from rfl, applyExtend_const]
    simp [h, TensorProduct.sum_tmul, opPlane_tmul]

/-- The coordinates after a matrix on the second factor. -/
theorem coordMap_rightFactor {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : W →ₗ[ℂ] PlaneAlgebra q N) (Y : Module.End ℂ W ⊗[ℂ] B) (a : Fin N) (v : Fin N → ℂ) (w : W) :
    (coordMap m a).rTensor B (applyMatrix (rightFactor (Fin N → ℂ) Y) (v ⊗ₜ w)) =
      v a.rev • m.rTensor B (applyMatrix Y w) := by
  induction Y with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, smul_add, hs, ht]
  | tmul f c => rfl

/-- The product through the coordinates of the first factor, with coefficients. -/
theorem rTensor_nextMap {W : Type*} [AddCommGroup W] [Module ℂ W] (m : W →ₗ[ℂ] PlaneAlgebra q N)
    (t : ((Fin N → ℂ) ⊗[ℂ] W) ⊗[ℂ] B) :
    (nextMap m).rTensor B t = ∑ a, modelGen q N B 0 a ((coordMap m a).rTensor B t) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, Finset.sum_add_distrib, hs, ht]
  | tmul y x =>
    rw [LinearMap.rTensor_tmul, nextMap_eq_sum, TensorProduct.sum_tmul]
    rfl

/-- The fusion of a matrix on the first factor with one on the second, in the quantum plane. -/
theorem nextMap_fusion {W : Type*} [AddCommGroup W] [Module ℂ W] {m : W →ₗ[ℂ] PlaneAlgebra q N}
    {r r' : Module.End ℂ ((Fin N → ℂ) ⊗[ℂ] W)} (hr' : r' * r = 1)
    (h : ∀ c t, coordMap m c (r t) = ∑ e, planePsiInv q N true c e (coordMap m e t))
    (h' : ∀ a t, coordMap m a (r' t) = ∑ b, planePsi q N true a b (coordMap m b t))
    {X : Module.End ℂ (Fin N → ℂ) ⊗[ℂ] B} {Y : Module.End ℂ W ⊗[ℂ] B}
    {T : Module.End ℂ ((Fin N → ℂ) ⊗[ℂ] W) ⊗[ℂ] B}
    (hT : Slot.sc B r * T = leftFactor W X * Slot.sc B r * rightFactor (Fin N → ℂ) Y) (j : Fin N)
    (w : W) :
    (nextMap m).rTensor B (applyMatrix T ((revBasis N q j : Fin N → ℂ) ⊗ₜ w)) =
      modelRow true (entryMatrix (revBasis N q) X) 0 j (m.rTensor B (applyMatrix Y w)) := by
  have hT' : T = Slot.sc B r' * (leftFactor W X * (Slot.sc B r * rightFactor (Fin N → ℂ) Y)) := by
    have h1 : Slot.sc B r' * Slot.sc B r = 1 :=
      (map_mul (Slot.sc B) _ _).symm.trans ((congrArg (Slot.sc B) hr').trans (Slot.sc B).map_one)
    rw [← mul_assoc (leftFactor _ _), ← hT, ← mul_assoc, h1, one_mul]
  have h4 (c : Fin N) : (coordMap m c).rTensor B (applyMatrix (rightFactor (Fin N → ℂ) Y)
      ((revBasis N q j : Fin N → ℂ) ⊗ₜ w)) =
        if c = j then m.rTensor B (applyMatrix Y w) else 0 := by
    refine (coordMap_rightFactor m Y c (revBasis N q j) w).trans ?_
    rw [revBasis_eq_single, Pi.single_apply]
    simp
  rw [hT', applyMatrix_mul, applyMatrix_mul, applyMatrix_mul, rTensor_nextMap]
  simp only [coordMap_sc m (h' _), coordMap_leftFactor, coordMap_sc m (h _), h4, apply_ite,
    map_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [modelRow, modelMat, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, LinearMap.sum_apply, Module.End.mul_apply, Matrix.map_apply]

variable {X : ∀ V : FreeLusztigRep (gl N) ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
  (hX : IsLoopFamily R X)
include hR hX

/-- The matrix of a loop on the powers of the basis vectors, in the quantum plane. -/
theorem planeProduct_loop (hV : IsGlFamily R) (j : Fin N) : ∀ n,
    (planeProduct N q n).rTensor B (applyMatrix (X (vectorPow N q n)) (basisPow N q j.rev n)) =
      (modelRow true (entryMatrix (revBasis N q) (X (glVector N q))) 0 j ^ n) (1 ⊗ₜ 1)
  | 0 => by
    have h : applyMatrix (X (vectorPow N q 0)) (basisPow N q j.rev 0) =
        ((1 : ℂ) ⊗ₜ[ℂ] (1 : B) : (vectorPow N q 0).obj.V ⊗[ℂ] B) :=
      congrArg (fun T => applyMatrix T (basisPow N q j.rev 0)) hX.unit
    rw [h]
    exact congrArg (· ⊗ₜ[ℂ] (1 : B)) (map_one (algebraMap ℂ (PlaneAlgebra q N)))
  | n + 1 => by
    have hm := isPlaneMap_planeProduct hR hV n
    rw [pow_succ', Module.End.mul_apply, ← planeProduct_loop hV j n]
    have e := nextMap_fusion (B := B) (m := planeProduct N q n)
      (R (glVector N q) (vectorPow N q n)).inv_mul hm hm.inv
      (hX.fusion (glVector N q) (vectorPow N q n)) j (basisPow N q j.rev n)
    rw [revBasis_eq_single] at e
    exact e

omit hR hX in
/-- The row of the model under a map of algebras. -/
theorem lTensor_modelRow {B' : Type*} [Ring B'] [Algebra ℂ B'] (p : B →ₐ[ℂ] B') (σ : Bool)
    (A : Matrix (Fin N) (Fin N) B) (j : Fin N) (y : PlaneAlgebra q N ⊗[ℂ] B) :
    p.toLinearMap.lTensor _ (modelRow σ A 0 j y) =
      modelRow σ (A.map p) 0 j (p.toLinearMap.lTensor _ y) := by
  induction y with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f x =>
    simp [modelRow, Matrix.mul_apply, modelMat_tmul, modelGen_tmul, map_sum]

omit hR hX in
/-- The powers of the row of the model under a map of algebras. -/
theorem lTensor_modelRow_pow {B' : Type*} [Ring B'] [Algebra ℂ B'] (p : B →ₐ[ℂ] B') (σ : Bool)
    (A : Matrix (Fin N) (Fin N) B) (j : Fin N) (n : ℕ) :
    p.toLinearMap.lTensor _ ((modelRow (q := q) σ A 0 j ^ n) (1 ⊗ₜ 1)) =
      (modelRow σ (A.map p) 0 j ^ n) (1 ⊗ₜ 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      lTensor_modelRow, ih]

end Fusion

section Powers

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- Intertwined matrices, on a vector. -/
theorem rTensor_applyMatrix {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {F : V →ₗ[ℂ] W} {m : Module.End ℂ V ⊗[ℂ] B} {m' : Module.End ℂ W ⊗[ℂ] B}
    (h : EndIntertwines F m m') (v : V) : F.rTensor B (applyMatrix m v) = applyMatrix m' (F v) := by
  have h₁ : ∀ m : Module.End ℂ V ⊗[ℂ] B, (LinearMap.applyₗ v).rTensor B (afterMap B F m) =
      F.rTensor B (applyMatrix m v) := fun m => by
    induction m with
    | zero => simp
    | tmul e a => simp [afterMap]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  have h₂ : ∀ m' : Module.End ℂ W ⊗[ℂ] B, (LinearMap.applyₗ v).rTensor B (beforeMap B F m') =
      applyMatrix m' (F v) := fun m' => by
    induction m' with
    | zero => simp
    | tmul e a => simp [beforeMap]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  rw [← h₁, ← h₂, h]

/-- The values of a matrix on `ℂ ^ N` in the symmetric power, through its entries. -/
theorem symPowMap_applyMatrix (n : ℕ) (Y : Module.End ℂ (Fin N → ℂ) ⊗[ℂ] B) (v : Fin N → ℂ) :
    (symProduct N q n ∘ₗ symPowMap N q n).rTensor B (applyMatrix Y v) =
      ∑ i, (planeGen q N 0 i ^ n) ⊗ₜ[ℂ]
        coef Y v (LinearMap.proj i.rev : (Fin N → ℂ) →ₗ[ℂ] ℂ) := by
  induction Y with
  | zero => simp [coef]
  | add s t hs ht =>
    simp only [coef] at hs ht ⊢
    simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib, hs, ht]
  | tmul f b =>
    rw [applyMatrix_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply, symProduct_symPowMap,
      TensorProduct.sum_tmul, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coef_tmul, Fin.revPerm_apply, Fin.rev_rev, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
    rfl

variable {X : ∀ V : FreeLusztigRep (gl N) ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}

/-- **The pull-back of the vector representation**: the matrix of a loop is the matrix of the
powers. -/
theorem coef_pullVector (hR : IsRMatrixFamily R) (hV : IsGlFamily R) (hX : IsLoopFamily R X)
    {p : ReflectionAlgebra q N →ₐ[ℂ] B}
    (hp : (reflGen q N).map p = entryMatrix (revBasis N q) (X (glVector N q)))
    (hq : (gl N).IsFrobeniusOrder q) (i j : Fin N) :
    coef (X (pullVector hq)) (Pi.single j.rev 1 : Fin N → ℂ)
        (LinearMap.proj i.rev : (Fin N → ℂ) →ₗ[ℂ] ℂ) =
      p (reflectionCoeff q N (orderOf q) i j) := by
  have hp' : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    orderOf_units (y := q) ▸ IsPrimitiveRoot.orderOf (q : ℂ)
  have h1 := planeProduct_loop hR hX hV j (orderOf q)
  rw [← hp, ← modelRow_pow_sign hp', ← lTensor_modelRow_pow,
    modelRow_pow_eq hp' hq.odd hq.one_lt, map_sum] at h1
  have h2 := rTensor_applyMatrix (hX.natural (symProj N q (orderOf q)))
    (basisPow N q j.rev (orderOf q))
  have h3 := rTensor_applyMatrix (hX.natural (pullVectorHom hq)) (Pi.single j.rev 1 : Fin N → ℂ)
  have h4 : (symProj N q (orderOf q)).hom.1 (basisPow N q j.rev (orderOf q)) =
      (pullVectorHom hq).hom.1 (Pi.single j.rev 1 : Fin N → ℂ) := by
    change _ = symPowMap N q (orderOf q) (Pi.single j.rev 1)
    rw [symPowMap, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h5 := congrArg ((symProduct N q (orderOf q)).rTensor B) (h2.trans (h4 ▸ h3.symm))
  have h6 := symPowMap_applyMatrix (q := q) (orderOf q) (X (pullVector hq)) (Pi.single j.rev 1)
  have h7 : ∑ i, (planeGen q N 0 i ^ orderOf q) ⊗ₜ[ℂ]
      coef (X (pullVector hq)) (Pi.single j.rev 1 : Fin N → ℂ)
        (LinearMap.proj i.rev : (Fin N → ℂ) →ₗ[ℂ] ℂ) =
      ∑ i, (planeGen q N 0 i ^ orderOf q) ⊗ₜ[ℂ] p (reflectionCoeff q N (orderOf q) i j) := by
    refine (h6.symm.trans (LinearMap.rTensor_comp_apply B _ _ _)).trans (h5.symm.trans ?_)
    exact (LinearMap.rTensor_comp_apply B _ _ _).symm.trans h1
  refine sub_eq_zero.1 (eq_zero_of_sum_pow_tmul (q := q) hq.odd.pos.ne' (c := fun i =>
    coef (X (pullVector hq)) (Pi.single j.rev 1 : Fin N → ℂ)
      (LinearMap.proj i.rev : (Fin N → ℂ) →ₗ[ℂ] ℂ) - p (reflectionCoeff q N (orderOf q) i j)) ?_ i)
  simp only [TensorProduct.tmul_sub, Finset.sum_sub_distrib, h7, sub_self]

end Powers

end QuantumGroup.ReflectionCoend
