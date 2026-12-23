import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# The tensor product of commutative dg algebras among all of them

The tensor product of two commutative dg algebras is their coproduct.  It is symmetric, with the
Koszul sign in the exchange of the factors, associative, and the ground ring is its unit.

## Main results

* `SatakeTheory.DGTensor.nonempty_isColimit_tensor`: the coproduct;
* `SatakeTheory.DGTensor.exists_swap`: the exchange of the factors;
* `SatakeTheory.DGTensor.exists_associator`, `SatakeTheory.DGTensor.exists_leftUnitor`.
-/

universe u v

open CategoryTheory Limits CommDGAlgCat DerivedGeometry

namespace SatakeTheory.DGTensor

variable {k : Type u} [CommRing k]

section General

variable (A B C : CommDGAlgCat.{v} k)

/-- The tensor product of two commutative dg algebras, with the maps `a ↦ a ⊗ 1` and
`b ↦ 1 ⊗ b`, is their coproduct. -/
theorem nonempty_isColimit_tensor :
    Nonempty (IsColimit (BinaryCofan.mk (tensorLeft A B) (tensorRight A B))) :=
  ⟨BinaryCofan.IsColimit.mk _ (fun f g => tensorDesc f g) (fun f g => tensorLeft_tensorDesc f g)
    (fun f g => tensorRight_tensorDesc f g) fun f g _ hf hg =>
      tensor_hom_ext (hf.trans (tensorLeft_tensorDesc f g).symm)
        (hg.trans (tensorRight_tensorDesc f g).symm)⟩

variable {A B C}

/-- The map out of the tensor product given by two maps multiplies their values. -/
theorem tensorDesc_tm (f : A ⟶ C) (g : B ⟶ C) (a : A.obj.carrier) (b : B.obj.carrier) :
    (tensorDesc f g).hom.toAlgHom (tm a b) = f.hom.toAlgHom a * g.hom.toAlgHom b :=
  tensorDescAlgHom_tm f g a b

/-- A tensor is the product of the images of its factors. -/
theorem tensorLeft_mul_tensorRight (a : A.obj.carrier) (b : B.obj.carrier) :
    (tensorLeft A B).hom.toAlgHom a * (tensorRight A B).hom.toAlgHom b = tm a b := by
  show tm a (1 : B.obj.carrier) * tm (1 : A.obj.carrier) b = tm a b
  rw [tm_mul (i := 0) (j := 0) a b (SetLike.one_mem_graded _) (SetLike.one_mem_graded _), mul_one,
    one_mul, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]

variable (A B C)

/-- The exchange of the factors is an isomorphism of dg algebras; on homogeneous elements it is
`a ⊗ b ↦ (-1)^(ij) b ⊗ a`. -/
theorem exists_swap : ∃ e : tensor A B ≅ tensor B A,
    ∀ (i j : ℤ) (a : A.obj.carrier) (b : B.obj.carrier), a ∈ A.obj.deg i → b ∈ B.obj.deg j →
      e.hom.hom.toAlgHom (tm a b) = ((i * j).negOnePow : ℤ) • tm b a := by
  refine ⟨⟨tensorDesc (tensorRight B A) (tensorLeft B A),
    tensorDesc (tensorRight A B) (tensorLeft A B), tensor_hom_ext ?_ ?_,
    tensor_hom_ext ?_ ?_⟩, fun i j a b ha hb => ?_⟩
  · simp
  · simp
  · simp
  · simp
  · refine (tensorDesc_tm _ _ a b).trans ?_
    show tm (1 : B.obj.carrier) a * tm b (1 : A.obj.carrier) = _
    rw [tm_mul (A := B) (B := A) 1 1 ha hb, one_mul, mul_one]

/-- The tensor product is associative. -/
theorem exists_associator : ∃ e : tensor (tensor A B) C ≅ tensor A (tensor B C),
    ∀ (a : A.obj.carrier) (b : B.obj.carrier) (c : C.obj.carrier),
      e.hom.hom.toAlgHom (tm (A := tensor A B) (tm a b) c) =
        tm (B := tensor B C) a (tm b c) := by
  let f : tensor (tensor A B) C ⟶ tensor A (tensor B C) :=
    tensorDesc (tensorDesc (tensorLeft A _) (tensorLeft B C ≫ tensorRight A _))
      (tensorRight B C ≫ tensorRight A _)
  let g : tensor A (tensor B C) ⟶ tensor (tensor A B) C :=
    tensorDesc (tensorLeft A B ≫ tensorLeft _ C)
      (tensorDesc (tensorRight A B ≫ tensorLeft _ C) (tensorRight _ C))
  refine ⟨⟨f, g, tensor_hom_ext (tensor_hom_ext ?_ ?_) ?_,
    tensor_hom_ext ?_ (tensor_hom_ext ?_ ?_)⟩, fun a b c => ?_⟩
  · simp [f, g]
  · simp [f, g]
  · simp [f, g]
  · simp [f, g]
  · simp [f, g]
  · simp [f, g]
  · refine (tensorDesc_tm _ _ _ c).trans ?_
    rw [tensorDesc_tm]
    refine (mul_assoc ((tensorLeft A (tensor B C)).hom.toAlgHom a) _ _).trans ?_
    refine (congrArg (_ * ·) (map_mul (tensorRight A (tensor B C)).hom.toAlgHom
      ((tensorLeft B C).hom.toAlgHom b) ((tensorRight B C).hom.toAlgHom c)).symm).trans ?_
    refine (tensorLeft_mul_tensorRight (B := tensor B C) a _).trans ?_
    exact congrArg (tm (B := tensor B C) a) (tensorLeft_mul_tensorRight b c)

end General

/-- The ground ring is the unit of the tensor product: `c ⊗ b ↦ c b` is an isomorphism. -/
theorem exists_leftUnitor (B : CommDGAlgCat.{u} k) : ∃ e : tensor (groundAlgebra k) B ≅ B,
    ∀ (c : k) (b : B.obj.carrier),
      e.hom.hom.toAlgHom (tm (A := groundAlgebra k) c b) = c • b := by
  refine ⟨⟨tensorDesc (fromGround B) (𝟙 B), tensorRight _ B,
    tensor_hom_ext (groundAlgebra_hom_ext _ _) (by simp), by simp⟩, fun c b => ?_⟩
  refine (tensorDesc_tm _ _ _ b).trans ?_
  exact (congrArg (· * b) ((fromGround B).hom.toAlgHom.commutes c)).trans (Algebra.smul_def c b).symm

end SatakeTheory.DGTensor
