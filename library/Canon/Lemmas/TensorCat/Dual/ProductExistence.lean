/-
Existence of the Deligne tensor product of two finite tensor categories as a finite tensor
category: in general given the rigidity of the product, and for semisimple categories over a
perfect field.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.Dual.DeligneSemisimple
import Canon.Lemmas.TensorCat.Dual.ProductMonoidal
import Canon.Lemmas.TensorCat.ExactPairingRetract
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.TensorCat.TC.Product
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Products of finite tensor categories

Two finite tensor categories `C` and `D` over a field `k` have a Deligne tensor product `P`
as linear categories, and `P` has a monoidal structure, with tensor product right exact and
linear in each variable, for which the universal functor `(c, d) ↦ c ⊠ d` is monoidal. It is
a finite tensor category as soon as it is rigid.

* `TensorCat.IsDeligneTensorProduct.nonempty_rigidCategory_of_isSplitEpi`: if every
  epimorphism of `P` splits, then `P` is rigid, every object being a retract of an object
  `c ⊠ d`, which has the duals `cᘁ ⊠ dᘁ` and `ᘁc ⊠ ᘁd`.
* `TensorCat.FinTensorCat.exists_product_of_rigid`: `C` and `D` have a product
  (`FinTensorCat.Product`) if their Deligne tensor products, with such monoidal structures,
  are rigid.
* `TensorCat.FinTensorCat.Product.isSemisimple`: over a perfect field, a product of semisimple
  finite tensor categories is semisimple.
* `TensorCat.FinTensorCat.exists_product_of_isSemisimple`: over a perfect field, two semisimple
  finite tensor categories have a product.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The componentwise exact pairing of a product of two monoidal categories. -/
theorem nonempty_exactPairing_prod {D : Type*} [Category D] [MonoidalCategory D] (X X' : C)
    (Y Y' : D) [ExactPairing X X'] [ExactPairing Y Y'] :
    Nonempty (ExactPairing (C := C × D) (X, Y) (X', Y')) :=
  ⟨{  coevaluation' := Prod.mkHom (η_ X X') (η_ Y Y')
      evaluation' := Prod.mkHom (ε_ X X') (ε_ Y Y')
      coevaluation_evaluation' :=
        Prod.ext (ExactPairing.coevaluation_evaluation X X')
          (ExactPairing.coevaluation_evaluation Y Y')
      evaluation_coevaluation' :=
        Prod.ext (ExactPairing.evaluation_coevaluation X X')
          (ExactPairing.evaluation_coevaluation Y Y') }⟩

variable [IsIdempotentComplete C]

/-- A monoidal category where idempotents split is rigid as soon as every object is a
retract of an object with a right dual and a left dual. -/
theorem nonempty_rigidCategory_of_retract
    (h : ∀ X : C, ∃ (Z : C) (i : X ⟶ Z) (r : Z ⟶ X), i ≫ r = 𝟙 X ∧
      Nonempty (HasRightDual Z) ∧ Nonempty (HasLeftDual Z)) : Nonempty (RigidCategory C) := by
  have hr : ∀ X : C, Nonempty (HasRightDual X) := fun X => by
    obtain ⟨Z, i, r, hir, ⟨hZ⟩, -⟩ := h X
    exact HasRightDual.nonempty_of_retract i r hir
  have hl : ∀ X : C, Nonempty (HasLeftDual X) := fun X => by
    obtain ⟨Z, i, r, hir, -, ⟨hZ⟩⟩ := h X
    exact HasLeftDual.nonempty_of_retract i r hir
  exact ⟨{ toRightRigidCategory := { rightDual := fun X => (hr X).some }
           toLeftRigidCategory := { leftDual := fun X => (hl X).some } }⟩

end CategoryTheory

namespace TensorCat

variable {k : Type w} [Field k]

section Deligne

variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
  [MonoidalCategory C]
variable {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [IsFiniteAbelian k D]
  [MonoidalCategory D]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
variable {T : C ⥤ D ⥤ P}

/-- A Deligne tensor product of two rigid monoidal finite linear abelian categories, with a
monoidal structure for which the universal functor is monoidal, is rigid as soon as all its
epimorphisms split: every object is a retract of an object `c ⊠ d`, whose duals are
`cᘁ ⊠ dᘁ` and `ᘁc ⊠ ᘁd`. -/
theorem IsDeligneTensorProduct.nonempty_rigidCategory_of_isSplitEpi
    (hT : IsDeligneTensorProduct k T) [(Functor.uncurry.obj T).Monoidal]
    (hC : Nonempty (RigidCategory C)) (hD : Nonempty (RigidCategory D))
    (hs : ∀ {p q : P} (f : p ⟶ q), Epi f → IsSplitEpi f) : Nonempty (RigidCategory P) := by
  obtain ⟨a, ha⟩ := hT.abelian
  subst ha
  obtain ⟨_⟩ := hC
  obtain ⟨_⟩ := hD
  refine nonempty_rigidCategory_of_retract fun p => ?_
  obtain ⟨c, d, π, hπ⟩ := hT.exists_epi p
  obtain ⟨⟨s, hs⟩⟩ := hs π hπ
  refine ⟨(Functor.uncurry.obj T).obj (c, d), s, π, hs, ?_, ?_⟩
  · obtain ⟨e⟩ := nonempty_exactPairing_prod c (cᘁ) d (dᘁ)
    exact ⟨{  rightDual := (Functor.uncurry.obj T).obj ((cᘁ : C), (dᘁ : D))
              exact := Functor.Monoidal.mapExactPairing (Functor.uncurry.obj T) (c, d)
                ((cᘁ : C), (dᘁ : D)) }⟩
  · obtain ⟨e⟩ := nonempty_exactPairing_prod (ᘁc) c (ᘁd) d
    exact ⟨{  leftDual := (Functor.uncurry.obj T).obj ((ᘁc : C), (ᘁd : D))
              exact := Functor.Monoidal.mapExactPairing (Functor.uncurry.obj T)
                ((ᘁc : C), (ᘁd : D)) (c, d) }⟩

end Deligne

namespace FinTensorCat

variable (C D : FinTensorCat.{w, v, v + 1} k)

/-- Two finite tensor categories `C` and `D` have a product, a finite tensor category
presented as their Deligne tensor product, as soon as a Deligne tensor product of the
underlying linear categories is rigid for the monoidal structures that make the universal
functor monoidal and the tensor product right exact and linear in each variable. -/
theorem exists_product_of_rigid
    (hr : ∀ (P : Type (v + 1)) [Category.{v} P] [Preadditive P] [Linear k P]
      [MonoidalCategory P] (T : C.carrier ⥤ D.carrier ⥤ P) [(Functor.uncurry.obj T).Monoidal],
      IsDeligneTensorProduct k T → IsRightExactBilinear k (curriedTensor P) →
        Nonempty (RigidCategory P)) :
    ∃ E : FinTensorCat.{w, v, v + 1} k, Nonempty (Product C D E) := by
  obtain ⟨P, _, _, _, T, -, hT⟩ :=
    IsFiniteAbelian.exists_isDeligneTensorProduct k C.carrier D.carrier
  obtain ⟨_, _, hP⟩ := hT.exists_monoidalCategory C.tensor_bilinear D.tensor_bilinear
  refine ⟨{ carrier := P
            isFiniteAbelian := hT.isFiniteAbelian
            tensor_bilinear := hP
            rigid := hr P T hT hP }, ⟨{ functor := Functor.uncurry.obj T
                                        isDeligneTensorProduct := ?_ }⟩⟩
  rw [Functor.curry_obj_uncurry_obj]
  exact hT

variable {C D}

/-- Over a perfect field, a product of two semisimple finite tensor categories is
semisimple. -/
theorem Product.isSemisimple [PerfectField k] {E : FinTensorCat.{w, v, v + 1} k}
    (T : Product C D E) [IsSemisimple C.carrier] [IsSemisimple D.carrier] :
    IsSemisimple E.carrier :=
  T.isDeligneTensorProduct.isSemisimple

variable (C D)

/-- Over a perfect field, two semisimple finite tensor categories have a product, a finite
tensor category presented as their Deligne tensor product. -/
theorem exists_product_of_isSemisimple [PerfectField k] [IsSemisimple C.carrier]
    [IsSemisimple D.carrier] : ∃ E : FinTensorCat.{w, v, v + 1} k, Nonempty (Product C D E) :=
  exists_product_of_rigid C D fun P _ _ _ _ T _ hT _ => by
    have := hT.isFiniteAbelian
    have := hT.isSemisimple
    exact hT.nonempty_rigidCategory_of_isSplitEpi C.rigid D.rigid fun f _ =>
      IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k f

end FinTensorCat

end TensorCat
