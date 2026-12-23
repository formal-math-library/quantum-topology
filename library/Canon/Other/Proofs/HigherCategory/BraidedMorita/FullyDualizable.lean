import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraAdjunction
import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleAdjunction
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Duality
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Subcategory
import Canon.Other.Proofs.HigherCategory.TensorMorita.Adjunction

/-!
# Full dualizability in the Morita 4-category of braided tensor categories

A collection of cells of the Morita 4-category is fully dualizable when its objects have duals and
its morphisms of degree 1, 2 and 3 have left and right adjoints, all by cells of the collection.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

section

universe w v u

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}

/-- A central algebra between braiding reverses, read as one in the other direction between the
categories themselves: the same tensor category with its two central functors exchanged. -/
noncomputable def CentralAlgebra.unrev (C : CentralAlgebra A.rev B.rev) : CentralAlgebra B A where
  toTensorCat := C.toTensorCat
  central :=
    { left := C.central.right
      leftBraided :=
        { toMonoidal := C.central.rightMonoidal
          braided := fun x y ↦ C.central.right_braided x y }
      right := C.central.left
      rightMonoidal := C.central.leftBraided.toMonoidal
      right_braided := fun x y ↦ C.central.leftBraided.braided x y
      centralize := fun b a ↦ by
        rw [(Iso.comp_hom_eq_id _).1 (C.central.centralize a b), Iso.hom_inv_id]
      left_additive := C.central.right_additive
      left_linear := C.central.right_linear
      left_preservesColimits := C.central.right_preservesColimits
      right_additive := C.central.left_additive
      right_linear := C.central.left_linear
      right_preservesColimits := C.central.left_preservesColimits }

/-- The same bimodule category with its two centred structures exchanged. -/
noncomputable def CenteredBimodule.unrev {C D : CentralAlgebra A.rev B.rev}
    (M : CenteredBimodule C D) : CenteredBimodule C.unrev D.unrev where
  toTensorCatBimodule := M.toTensorCatBimodule
  centeredLeft := M.centeredRight
  centeredRight := M.centeredLeft

end

end Canon

namespace Canon.BraidedMoritaCells

universe w

variable {k : Type w} [Field k] (S : BraidedMoritaCells k)

/-- A duality whose objects, evaluation, coevaluation and zigzags are cells of the collection,
the zigzag at the dual read as one from the dual to itself. -/
def ContainsDuality {A : BraidedTensorCat.{w, w, w + 1} k} (D : BraidedDuality A) : Prop :=
  S.object D.dual ∧ S.object D.evSource ∧ S.object D.coevTarget ∧
    S.algebra D.ev ∧ S.algebra D.coev ∧
    S.algebra D.zigzagComposite ∧ S.bimodule D.zigzag.hom ∧ S.bimodule D.zigzag.inv ∧
    S.algebra D.zigzagDualComposite.unrev ∧ S.bimodule D.zigzagDual.hom.unrev ∧
      S.bimodule D.zigzagDual.inv.unrev

/-- An adjunction of central algebras whose composites, unit and counit are cells of the
collection. -/
def ContainsAlgebraAdjunction {A B : BraidedTensorCat.{w, w, w + 1} k} {C : CentralAlgebra A B}
    {D : CentralAlgebra B A} (h : CentralAlgebraAdjunction C D) : Prop :=
  S.algebra h.unitTarget ∧ S.algebra h.counitSource ∧ S.bimodule h.unit ∧ S.bimodule h.counit

/-- An adjunction of centred bimodules whose composites, unit and counit are cells of the
collection. -/
def ContainsBimoduleAdjunction {A B : BraidedTensorCat.{w, w, w + 1} k}
    {C D : CentralAlgebra A B} {M : CenteredBimodule C D} {N : CenteredBimodule D C}
    (h : CenteredBimoduleAdjunction M N) : Prop :=
  S.bimodule h.unitTarget ∧ S.bimodule h.counitSource ∧ S.functor h.unit ∧ S.functor h.counit

/-- A collection of cells is fully dualizable: each object has a dual, and each 1-morphism,
2-morphism and 3-morphism has a left and a right adjoint, by cells of the collection.


-/
structure IsFullyDualizable : Prop where
  /-- Objects have duals. -/
  dual : ∀ A : BraidedTensorCat.{w, w, w + 1} k, S.object A →
    ∃ D : BraidedDuality A, S.ContainsDuality D
  /-- 1-morphisms have left and right adjoints. -/
  algebra_adjoints : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, S.object A → S.object B →
    ∀ C : CentralAlgebra A B, S.algebra C →
      (∃ (D : CentralAlgebra B A) (h : CentralAlgebraAdjunction D C),
        S.algebra D ∧ S.ContainsAlgebraAdjunction h) ∧
      ∃ (D : CentralAlgebra B A) (h : CentralAlgebraAdjunction C D),
        S.algebra D ∧ S.ContainsAlgebraAdjunction h
  /-- 2-morphisms have left and right adjoints. -/
  bimodule_adjoints : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, S.object A → S.object B →
    ∀ {C D : CentralAlgebra A B}, S.algebra C → S.algebra D →
      ∀ M : CenteredBimodule C D, S.bimodule M →
        (∃ (N : CenteredBimodule D C) (h : CenteredBimoduleAdjunction N M),
          S.bimodule N ∧ S.ContainsBimoduleAdjunction h) ∧
        ∃ (N : CenteredBimodule D C) (h : CenteredBimoduleAdjunction M N),
          S.bimodule N ∧ S.ContainsBimoduleAdjunction h
  /-- 3-morphisms have left and right adjoints. -/
  functor_adjoints : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, S.object A → S.object B →
    ∀ {C D : CentralAlgebra A B}, S.algebra C → S.algebra D →
      ∀ {M N : CenteredBimodule C D}, S.bimodule M → S.bimodule N →
        ∀ F : CenteredBimodule.Hom M N, S.functor F →
          ∃ T T' : CenteredBimodule.Hom N M, S.functor T ∧ S.functor T' ∧
            Nonempty (BimoduleFunctorAdjunction T.functor F.functor) ∧
            Nonempty (BimoduleFunctorAdjunction F.functor T'.functor)

end Canon.BraidedMoritaCells
