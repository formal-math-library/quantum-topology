/-
The transposed adjunctions of the internal Hom and the internal co-Hom on the dual of a
bimodule category.
-/
import Canon.Lemmas.TensorCat.Dual.CohomPairingDualOp
import Canon.Lemmas.TensorCat.Dual.DualOpHom
import Canon.Lemmas.TensorCat.Dual.PairingAdjunction

/-!
# The transposed adjunctions on the dual of a bimodule category

Let `M` be a bimodule category, with left rigid monoidal categories `A` acting on the left
and `B` acting on the right, and let `ih` and `ch` be choices of internal Homs `Hom(m₁, m)`
in `A` and of internal co-Homs `⟨m₂, m⟩` in `B`. On the opposite category `Mᵒᵖ` the category
`A` acts on the right and `B` on the left through left duals
(`TensorCat.dualOpRightAction`, `TensorCat.dualOpLeftAction`). The transposed bijections of
`Canon.Lemmas.TensorCat.Dual.PairingAdjunction` are the bijections of two adjunctions:

* `TensorCat.ihomTransposeAdjunction ih m`: the functor `a ↦ op m ⊙ᵣ a` from `A` to `Mᵒᵖ` is
  left adjoint to `op m₁ ↦ Hom(m₁, m)`. Its counit is the transposed evaluation
  (`ihomTransposeAdjunction_counit_app_unop`) and commutes with the right lineators
  (`ihomTransposeAdjunction_counit_app_actionObj`).
* `TensorCat.cohomTransposeAdjunction ch n`: the functor `op m₂ ↦ ⟨m₂, n.unop⟩` from `Mᵒᵖ` to
  `B` is left adjoint to `b ↦ b ⊙ₗ n`. Its unit is the transposed coevaluation
  (`cohomTransposeAdjunction_unit_app_unop`).

For a finite bimodule category `M` with exact internal Homs
(`TensorCat.FinBimodCat.HasExactInternalHom`) these are the adjunctions
`corep m ⊙ᵣ - ⊣ hom (m, -)` and `cohom (-, rep n) ⊣ - ⊙ₗ n` of the dual pairing of `M` with
its dual `M.dualOp`, with `corep m = op m` and `rep n = n.unop`:
`TensorCat.FinBimodCat.dualOpHomAdj'`, whose counit commutes with the right lineators
(`TensorCat.FinBimodCat.dualOpHomAdj'_counit`), and `TensorCat.FinBimodCat.dualOpCohomAdj`.
-/

universe w v u

open CategoryTheory MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat

section Hom

variable {A M : Type u} [Category.{v} A] [MonoidalCategory A] [LeftRigidCategory A]
  [Category.{v} M] [MonoidalLeftAction A M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)

open Ostrik ExactPairing

/-- The inverses of the bijections `ihomTransposeEquiv` for the chosen left duals are natural
in the acting object: precomposing with `f : a' ⟶ a` corresponds to acting by the left dual
of `f`. -/
theorem ihomTransposeEquiv_symm_leftDual_comp {a a' : A} (f : a' ⟶ a) {m₁ m : M}
    (g : a ⟶ (ih m₁ m).obj) :
    (ihomTransposeEquiv ih a' (ᘁa' : A) m₁ m).symm (f ≫ g) =
      (ihomTransposeEquiv ih a (ᘁa : A) m₁ m).symm g ≫ (ᘁf) ⊵ₗ m := by
  rw [Equiv.symm_apply_eq,
    ihomTransposeEquiv_mate ih f (ᘁf) (leftAdjointMate_comp_evaluation f),
    Equiv.apply_symm_apply]

/-- The transposed evaluations for the chosen left duals commute with the right lineator of
the internal Hom: the transposed evaluation of `Hom(ᘁa ⊙ₗ m₁, m)` is that of `Hom(m₁, m)`
acted on by `ᘁa`, followed by the isomorphism `ᘁa ⊗ ᘁHom(m₁, m) ≅ ᘁ(Hom(m₁, m) ⊗ a)` and
the left dual of the inverse of the right lineator. -/
theorem pairingEv_leftDual_ihomRightLineatorIso_inv (a : A) (m₁ m : M) :
    pairingEv ih ((ᘁa : A) ⊙ₗ m₁) m (ᘁ(ih ((ᘁa : A) ⊙ₗ m₁) m).obj : A) =
      (ᘁa : A) ⊴ₗ pairingEv ih m₁ m (ᘁ(ih m₁ m).obj : A) ≫
        ((αₗ (ᘁa : A) (ᘁ(ih m₁ m).obj : A) m).inv ≫
          (leftDualTensorIso (ih m₁ m).obj a).inv ⊵ₗ m) ≫
            (ᘁ(ihomRightLineatorIso ih a m₁ m).inv) ⊵ₗ m := by
  have hm : AreMates ((leftDualTensorIso (ih m₁ m).obj a).inv ≫
      (ᘁ(ihomRightLineatorIso ih a m₁ m).inv)) ((ihomRightLineatorIso ih a m₁ m).inv ≫ 𝟙 _) :=
    (areMates_leftDualTensorIso_inv (ih m₁ m).obj a).comp
      (areMates_leftAdjointMate (ihomRightLineatorIso ih a m₁ m).inv)
  rw [Category.comp_id] at hm
  rw [pairingEv_ihomRightLineator ih a (ᘁa : A) m₁ m (ᘁ(ih m₁ m).obj : A)
    (ᘁ(ih ((ᘁa : A) ⊙ₗ m₁) m).obj : A) (ihomRightLineatorIso ih a m₁ m).inv
    (ihomRightLineatorIso ih a m₁ m).inv_hom_id _ hm, MonoidalLeftAction.comp_actionHomLeft,
    Category.assoc]

attribute [local instance] dualOpRightAction

/-- For an object `m` of a category `M` on which a left rigid monoidal category `A` acts on
the left, the functor `a ↦ op m ⊙ᵣ a = op (ᘁa ⊙ₗ m)` from `A` to the opposite category of
`M` is left adjoint to the internal Hom functor `op m₁ ↦ Hom(m₁, m)`: a morphism
`op m ⊙ᵣ a ⟶ op m₁` is a morphism `m₁ ⟶ ᘁa ⊙ₗ m` of `M`, and these correspond to the
morphisms `a ⟶ Hom(m₁, m)`. -/
noncomputable def ihomTransposeAdjunction (m : M) :
    (MonoidalRightAction.curriedAction A Mᵒᵖ).flip.obj (op m) ⊣ (ihomFunctor ih).obj m :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun a n => (opEquiv _ _).trans (ihomTransposeEquiv ih a (ᘁa : A) n.unop m)
      homEquiv_naturality_left_symm := fun f g =>
        Quiver.Hom.unop_inj (ihomTransposeEquiv_symm_leftDual_comp ih f g)
      homEquiv_naturality_right := fun {a _ _} f g =>
        ihomTransposeEquiv_comp ih a (ᘁa : A) g.unop f.unop }

/-- The counit `op m ⊙ᵣ Hom(m₁, m) ⟶ op m₁` of the adjunction `ihomTransposeAdjunction` is
the transposed evaluation `m₁ ⟶ ᘁHom(m₁, m) ⊙ₗ m`. -/
theorem ihomTransposeAdjunction_counit_app_unop (m : M) (n : Mᵒᵖ) :
    ((ihomTransposeAdjunction ih m).counit.app n).unop =
      pairingEv ih n.unop m (ᘁ(ih n.unop m).obj : A) :=
  ihomTransposeEquiv_symm_id ih n.unop m (ᘁ(ih n.unop m).obj : A)

end Hom

section Cohom

variable {B M : Type u} [Category.{v} B] [MonoidalCategory B] [Category.{v} M]
  [MonoidalRightAction B M] (ch : ∀ m₁ m : M, CoHom B m₁ m)

/-- The inverses of the bijections `cohomTransposeEquiv` are natural in the first variable of
the internal co-Hom. -/
theorem cohomTransposeEquiv_symm_comp (b b' : B) [ExactPairing b' b] {m' m'' : M}
    (h : m' ⟶ m'') {m₁ : M} (γ : m₁ ⊙ᵣ b' ⟶ m') :
    (cohomTransposeEquiv ch b b' m'' m₁).symm (γ ≫ h) =
      CoHom.map ch h (𝟙 m₁) ≫ (cohomTransposeEquiv ch b b' m' m₁).symm γ := by
  rw [Equiv.symm_apply_eq, cohomTransposeEquiv_map, Equiv.apply_symm_apply]

variable [LeftRigidCategory B]

attribute [local instance] dualOpLeftAction

/-- For an object `n` of the opposite of a category `M` on which a left rigid monoidal
category `B` acts on the right, the internal co-Hom functor `op m₂ ↦ ⟨m₂, n.unop⟩` from the
opposite category of `M` to `B` is left adjoint to the functor
`b ↦ b ⊙ₗ n = op (n.unop ⊙ᵣ ᘁb)`: a morphism `op m₂ ⟶ b ⊙ₗ n` is a morphism
`n.unop ⊙ᵣ ᘁb ⟶ m₂` of `M`, and these correspond to the morphisms `⟨m₂, n.unop⟩ ⟶ b`. -/
noncomputable def cohomTransposeAdjunction (n : Mᵒᵖ) :
    (CoHom.functor ch).flip.obj n.unop ⊣ (MonoidalLeftAction.curriedAction B Mᵒᵖ).flip.obj n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun n' b =>
        (cohomTransposeEquiv ch b (ᘁb : B) n'.unop n.unop).trans (opEquiv _ _).symm
      homEquiv_naturality_left_symm := fun {_ _ b} f g =>
        cohomTransposeEquiv_symm_comp ch b (ᘁb : B) f.unop g.unop
      homEquiv_naturality_right := fun f g =>
        Quiver.Hom.unop_inj
          (cohomTransposeEquiv_mate ch g (ᘁg) (leftAdjointMate_comp_evaluation g) f) }

/-- The unit `op m₂ ⟶ ⟨m₂, n.unop⟩ ⊙ₗ n` of the adjunction `cohomTransposeAdjunction` is the
transposed coevaluation `n.unop ⊙ᵣ ᘁ⟨m₂, n.unop⟩ ⟶ m₂`. -/
theorem cohomTransposeAdjunction_unit_app_unop (n n' : Mᵒᵖ) :
    ((cohomTransposeAdjunction ch n).unit.app n').unop =
      pairingCoev ch n'.unop n.unop (ᘁ(ch n'.unop n.unop).obj : B) :=
  cohomTransposeEquiv_id ch n'.unop n.unop (ᘁ(ch n'.unop n.unop).obj : B)

end Cohom

section Counit

open Ostrik

open Functor.LaxRightLinear Functor.OplaxRightLinear

attribute [local instance] opLinear dualOpLeftAction dualOpRightAction dualOpBimoduleCategory

variable {k : Type w} [Field k] {A B M : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [RigidCategory A] [Category.{v} B] [MonoidalCategory B]
  [LeftRigidCategory B] [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [BimoduleCategory A B M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)
  (h : IsRightExactBilinear k (ihomFunctor ih))

/-- The counit `op m ⊙ᵣ Hom(m₁, m) ⟶ op m₁` of the adjunction `ihomTransposeAdjunction`
commutes with the right lineators: the counit at `op m₁ ⊙ᵣ a` is the right lineator
`Hom(ᘁa ⊙ₗ m₁, m) ⟶ Hom(m₁, m) ⊗ a` of the internal Hom pairing acted on by `op m`, followed
by the associator of the action and the counit at `op m₁` acted on by `a`. -/
theorem ihomTransposeAdjunction_counit_app_actionObj (m : M) (n : Mᵒᵖ) (a : A) :
    letI := homPairingRightLinear (B := B) ih h
    op m ⊴ᵣ δᵣ ((homPairing (B := B) ih h).functor.obj m) n a ≫
        (αᵣ (op m) (ih n.unop m).obj a).hom ≫
          (ihomTransposeAdjunction ih m).counit.app n ⊵ᵣ a =
      (ihomTransposeAdjunction ih m).counit.app (n ⊙ᵣ a) := by
  have h₂ : ((ihomTransposeAdjunction ih m).counit.app (n ⊙ᵣ a)).unop =
      pairingEv ih ((ᘁa : A) ⊙ₗ n.unop) m (ᘁ(ih ((ᘁa : A) ⊙ₗ n.unop) m).obj : A) :=
    ihomTransposeAdjunction_counit_app_unop ih m (n ⊙ᵣ a)
  have key := pairingEv_leftDual_ihomRightLineatorIso_inv ih a n.unop m
  rw [← Category.assoc, ← h₂, ← ihomTransposeAdjunction_counit_app_unop ih m n] at key
  exact Quiver.Hom.unop_inj key.symm

end Counit

namespace FinBimodCat

open Functor.LaxRightLinear Functor.OplaxRightLinear

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k} (M : FinBimodCat k A B)
  [M.HasExactInternalHom]

attribute [local instance] FinTensorCat.rigidCategory opLinear dualOpHomRightLinear

/-- For every object `m` of a finite bimodule category `M` with exact internal Homs, the
functor `op m₁ ↦ Hom(m₁, m)` on the dual of `M` is right adjoint to `a ↦ op m ⊙ᵣ a`. -/
noncomputable def dualOpHomAdj' (m : M.carrier) :
    (Composite.rightUnit M.dualOp).functor.functor.obj (op m) ⊣ M.dualOpHom.functor.obj m :=
  ihomTransposeAdjunction (A := A.carrier) M.dualOpInternalHom m

/-- The unit `a ⟶ Hom(ᘁa ⊙ₗ m, m)` of the adjunction `op m ⊙ᵣ - ⊣ Hom(-, m)` is the morphism
that the transposed bijection of the internal Hom matches with the identity. -/
theorem dualOpHomAdj'_unit_app (m : M.carrier) (a : A.carrier) :
    (M.dualOpHomAdj' m).unit.app a =
      ihomTransposeEquiv M.dualOpInternalHom a (ᘁa : A.carrier) ((ᘁa : A.carrier) ⊙ₗ m) m
        (𝟙 _) :=
  rfl

/-- The counit `op m ⊙ᵣ Hom(m₁, m) ⟶ op m₁` of the adjunction `op m ⊙ᵣ - ⊣ Hom(-, m)` commutes
with the right lineators. -/
theorem dualOpHomAdj'_counit (m : M.carrier) (n : M.dualOp.carrier) (a : A.carrier) :
    letI := Composite.instRightLinear (Composite.rightUnit M.dualOp) (op m)
    ((Composite.rightUnit M.dualOp).functor.functor.obj (op m)).map
          (δᵣ (M.dualOpHom.functor.obj m) n a) ≫
        δᵣ ((Composite.rightUnit M.dualOp).functor.functor.obj (op m))
            ((M.dualOpHom.functor.obj m).obj n) a ≫
          ((M.dualOpHomAdj' m).counit.app n ⊵ᵣ a) =
      (M.dualOpHomAdj' m).counit.app (n ⊙ᵣ a) :=
  ihomTransposeAdjunction_counit_app_actionObj (A := A.carrier) (B := B.carrier)
    M.dualOpInternalHom M.isRightExactBilinear_ihomFunctor_dualOpInternalHom m n a

omit [M.HasExactInternalHom] in
/-- For every object `n` of the dual of a finite bimodule category `M`, the functor
`op m₂ ↦ ⟨m₂, n.unop⟩` on the dual of `M` is left adjoint to `b ↦ b ⊙ₗ n`. -/
noncomputable def dualOpCohomAdj (n : M.dualOp.carrier) :
    M.dualOpCohom.functor.flip.obj (unop n) ⊣
      (Composite.leftUnit M.dualOp).functor.functor.flip.obj n :=
  cohomTransposeAdjunction (B := B.carrier) M.dualOpInternalCoHom n

omit [M.HasExactInternalHom] in
/-- The unit `op m₂ ⟶ ⟨m₂, n.unop⟩ ⊙ₗ n` of the adjunction `⟨-, n.unop⟩ ⊣ - ⊙ₗ n` is the
transposed coevaluation `n.unop ⊙ᵣ ᘁ⟨m₂, n.unop⟩ ⟶ m₂`. -/
theorem dualOpCohomAdj_unit_app_unop (n n' : M.dualOp.carrier) :
    ((M.dualOpCohomAdj n).unit.app n').unop =
      pairingCoev M.dualOpInternalCoHom (unop n') (unop n)
        (ᘁ(M.dualOpInternalCoHom (unop n') (unop n)).obj : B.carrier) :=
  cohomTransposeAdjunction_unit_app_unop (B := B.carrier) M.dualOpInternalCoHom n n'

end FinBimodCat

end TensorCat
