import Canon.MainEquivalence.LinePrestack

/-!
# Tensor products and the tautological line

Every line is the inverse image of the tautological line, and every tensor product of two lines is
the inverse image of the tensor product of the two tautological lines on the square of the prestack
of lines.

## Main definitions

* `LanglandsStatement.StackLine.tautologicalTensor`: the line on the square.
* `LanglandsStatement.StackLine.tensorIso`: tensor products as inverse images of it.
-/

universe u

open CategoryTheory DerivedGeometry TensorProduct

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- A module as a module over the same algebra. -/
def transportSelf {R : CommAlgCat.{u} k} (h : R = R) (M : ModuleCat.{u} R) :
    M ≃ₗ[R] transportModule h M where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- A tensor product of modules as one over the same algebra. -/
def transportTensor {R : CommAlgCat.{u} k} (M N : ModuleCat.{u} R) : (M ⊗[R] N) ≃ₗ[R]
    transportModule (rfl : R = R) (ModuleCat.of R
      (transportModule (rfl : R = R) M ⊗[R] transportModule (rfl : R = R) N)) :=
  TensorProduct.congr (transportSelf rfl M) (transportSelf rfl N) ≪≫ₗ transportSelf rfl
    (ModuleCat.of R (transportModule (rfl : R = R) M ⊗[R] transportModule (rfl : R = R) N))

/-- Additive maps from a tensor product that agree on products of vectors are equal. -/
theorem tensor_addHom_ext {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] {f g : M ⊗[R] N →+ P}
    (h : ∀ x y, f (x ⊗ₜ y) = g (x ⊗ₜ y)) : f = g := by
  ext z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x y => exact h x y
  | add x y hx hy => rw [map_add, map_add, hx, hy]

namespace StackLine

variable (k) in
/-- The tensor product of the two tautological lines on the square of the prestack of lines. -/
def tautologicalTensor : StackLine ((linePrestack k).prod (linePrestack k)) :=
  ((tautologicalLine k).pullback (ClassicalPrestack.fiberProductFst (linePrestack k).toFinal
    (linePrestack k).toFinal)).tensor ((tautologicalLine k).pullback
      (ClassicalPrestack.fiberProductSnd (linePrestack k).toFinal (linePrestack k).toFinal))

variable {Z : ClassicalPrestack k}

/-- A tensor product of lines is the inverse image of the tensor product of the tautological
lines. -/
def tensorIso (M N : StackLine Z) : Iso (M.tensor N)
    ((tautologicalTensor k).pullback (ClassicalPrestack.prodLift M.toLines N.toLines)) where
  app a := transportTensor (M.module a) (N.module a)
  naturality {a b} φ x := DFunLike.congr_fun (tensor_addHom_ext
    (f := (transportTensor (M.module b) (N.module b)).toAddMonoidHom.comp ((M.tensor N).map φ))
    (g := AddMonoidHom.comp (((tautologicalTensor k).pullback
      (ClassicalPrestack.prodLift M.toLines N.toLines)).map φ)
        (transportTensor (M.module a) (N.module a)).toAddMonoidHom) fun _ _ => rfl) x

/-- Tensoring with the trivial line on the right does nothing. -/
def tensorTrivialIso (M : StackLine Z) : Iso (M.tensor (trivial Z)) M where
  app a := TensorProduct.rid (Z.p.obj a) (M.module a)
  naturality {a b} φ x := DFunLike.congr_fun (tensor_addHom_ext
    (f := (TensorProduct.rid (Z.p.obj b) (M.module b)).toAddMonoidHom.comp
      ((M.tensor (trivial Z)).map φ))
    (g := AddMonoidHom.comp (M.map φ) (TensorProduct.rid (Z.p.obj a) (M.module a)).toAddMonoidHom)
      fun x r => (M.map_smul φ r x).symm) x

/-- Tensoring with the trivial line on the left does nothing. -/
def trivialTensorIso (M : StackLine Z) : Iso ((trivial Z).tensor M) M where
  app a := TensorProduct.lid (Z.p.obj a) (M.module a)
  naturality {a b} φ x := DFunLike.congr_fun (tensor_addHom_ext
    (f := (TensorProduct.lid (Z.p.obj b) (M.module b)).toAddMonoidHom.comp
      (((trivial Z).tensor M).map φ))
    (g := AddMonoidHom.comp (M.map φ) (TensorProduct.lid (Z.p.obj a) (M.module a)).toAddMonoidHom)
      fun r x => (M.map_smul φ r x).symm) x

end StackLine

end LanglandsStatement

end
