/-
The comparison of the internal Hom and the internal co-Hom of a finite bimodule category
with its dual.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.TensorCat.Dual.CohomPairingDualOp
import Canon.Lemmas.TensorCat.Dual.DualOpHom
import Canon.Lemmas.TensorCat.Dual.DualPairing
import Canon.Lemmas.TensorCat.Dual.PairingCoassocBalancing

/-!
# The comparison `n ⊙ᵣ hom (m, n') ⟶ cohom (n, m) ⊙ₗ n'` on the dual of a bimodule category

Let `M` be a finite bimodule category from `A` to `B` with exact internal Homs
(`TensorCat.FinBimodCat.HasExactInternalHom`), and let `M.dualOp` be its dual, the opposite
category with the actions twisted by left duals. The internal Homs and the internal co-Homs
of `M` form the pairings `M.dualOpHom : M × M.dualOp → A` and
`M.dualOpCohom : M.dualOp × M → B`. This file gives the comparison of the two bracketings of
`M.dualOp × M × M.dualOp → M.dualOp`,

`TensorCat.FinBimodCat.dualOpCoassoc M n m n' : n ⊙ᵣ hom (m, n') ⟶ cohom (n, m) ⊙ₗ n'`,

the field `coassoc` of a dual pairing of `M` with `M.dualOp`
(`TensorCat.FinBimodCat.DualPairing`). For `n = op m₂` and `n' = op m₁` it is the opposite of
the morphism `m₁ ⊙ᵣ ᘁ⟨m₂, m⟩ ⟶ ᘁHom(m₁, m) ⊙ₗ m₂` of `M` composed of the transposed
evaluation of the internal Hom and the transposed coevaluation of the internal co-Hom
(`TensorCat.pairingCoassoc`), for the chosen left duals.

## Main results

* `TensorCat.pairingCoassoc_leftDual_naturality`, `TensorCat.pairingCoassoc_leftDual_tau`,
  `TensorCat.pairingCoassoc_leftDual_leftLineator`,
  `TensorCat.pairingCoassoc_leftDual_ihomRightLineator`,
  `TensorCat.pairingCoassoc_leftDual_unit`: the naturality of `TensorCat.pairingCoassoc`, its
  compatibility with balancings and lineators and its unit law, in `M`, for the chosen left
  duals in left rigid categories `A` and `B`: the mates are the left adjoint mates, composed
  with the isomorphisms `ᘁ(x ⊗ y) ≅ ᘁy ⊗ ᘁx` and `ᘁ𝟙 ≅ 𝟙`. The compatibility with the
  lineator of the internal co-Hom and the balancing of the internal Hom is
  `TensorCat.pairingCoassoc_leftDual_ihomBalancing`.
* `TensorCat.FinBimodCat.dualOp_isColaxAssociator_coassoc`: the comparison is natural and
  compatible with the balancings and the lineators of the two pairings
  (`TensorCat.IsColaxAssociator`), the field `isColaxAssociator_coassoc` of a dual pairing.
* `TensorCat.FinBimodCat.dualOpCoassoc_unit`: the unit of the internal Hom `Hom(m, m)`,
  followed by the comparison, is the transposed coevaluation of the internal co-Hom; this
  is the right-hand side of the field `cohomAdj_unit` of a dual pairing.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace CategoryTheory

open ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- For a morphism `f : z ⟶ x ⊗ y` of a left rigid category, the isomorphism
`ᘁy ⊗ ᘁx ≅ ᘁ(x ⊗ y)` followed by the left adjoint mate of `f` is a mate of `f`, for the
exact pairing of `ᘁy ⊗ ᘁx` with `x ⊗ y`. -/
theorem areMates_leftDualTensorIso_inv_comp {X Y Z : C} (f : Z ⟶ X ⊗ Y) :
    AreMates ((leftDualTensorIso X Y).inv ≫ ᘁf) f := by
  have h := (areMates_leftDualTensorIso_inv X Y).comp (areMates_leftAdjointMate f)
  rwa [Category.comp_id] at h

/-- For a morphism `f : x ⊗ y ⟶ z` of a left rigid category, the left adjoint mate of `f`
followed by the isomorphism `ᘁ(x ⊗ y) ≅ ᘁy ⊗ ᘁx` is a mate of `f`, for the exact pairing of
`ᘁy ⊗ ᘁx` with `x ⊗ y`. -/
theorem areMates_comp_leftDualTensorIso_hom {X Y Z : C} (f : X ⊗ Y ⟶ Z) :
    AreMates ((ᘁf) ≫ (leftDualTensorIso X Y).hom) f := by
  have h := (areMates_leftAdjointMate f).comp (areMates_leftDualTensorIso_hom X Y)
  rwa [Category.id_comp] at h

end CategoryTheory

namespace TensorCat

section LeftDual

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [LeftRigidCategory A]
  [Category.{v} B] [MonoidalCategory B] [LeftRigidCategory B] [Category.{v} M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
  (ih : ∀ m₁ m : M, InternalHom A m₁ m) (ch : ∀ m₁ m : M, CoHom B m₁ m)

open Ostrik ExactPairing

/-- The comparison `m₁ ⊙ᵣ ᘁ⟨m₂, m⟩ ⟶ ᘁHom(m₁, m) ⊙ₗ m₂` for the chosen left duals is natural
in its three variables: for `f : m₂' ⟶ m₂`, `g : m ⟶ m'` and `h : m₁' ⟶ m₁`, the left adjoint
mates of the morphisms induced on the internal Homs and on the internal co-Homs intertwine
the two comparisons. -/
theorem pairingCoassoc_leftDual_naturality {m₁ m₁' m m' m₂ m₂' : M} (f : m₂' ⟶ m₂)
    (g : m ⟶ m') (h : m₁' ⟶ m₁) :
    pairingCoassoc ih ch m₁' m' m₂' (ᘁ(ih m₁' m').obj) (ᘁ(ch m₂' m').obj) ≫
        (ᘁ(ihomMap (ih m₁) g ≫ ihomPre ih h m')) ⊵ₗ m₂' ≫ (ᘁ(ih m₁ m).obj : A) ⊴ₗ f =
      (h ⊵ᵣ (ᘁ(ch m₂' m').obj : B) ≫
          m₁ ⊴ᵣ (ᘁ(CoHom.map ch f (𝟙 m) ≫ CoHom.map ch (𝟙 m₂') g))) ≫
        pairingCoassoc ih ch m₁ m m₂ (ᘁ(ih m₁ m).obj) (ᘁ(ch m₂ m).obj) := by
  have hc : CoHom.map ch f (𝟙 m) ≫ CoHom.map ch (𝟙 m₂') g = CoHom.map ch f g := by
    rw [← CoHom.map_comp, Category.id_comp, Category.id_comp]
  rw [hc, Category.assoc]
  exact (pairingCoassoc_naturality ih ch f g h _ _ _ _ _
    (areMates_leftAdjointMate _) _ (areMates_leftAdjointMate _)).symm

/-- The comparison for the chosen left duals takes the balancing
`⟨ᘁa ⊙ₗ m₂, m⟩ ≅ ⟨m₂, a ⊙ₗ m⟩` of the internal co-Hom to the lineator
`a ⊗ Hom(m₁, m) ⟶ Hom(m₁, a ⊙ₗ m)` of the internal Hom, up to the isomorphism
`ᘁ(a ⊗ Hom(m₁, m)) ≅ ᘁHom(m₁, m) ⊗ ᘁa` and the associator of the left action. -/
theorem pairingCoassoc_leftDual_tau (a : A) (m₁ m m₂ : M) :
    m₁ ⊴ᵣ (ᘁ(CoHom.balancing ch m₂ m a (ᘁa)).hom) ≫
        pairingCoassoc ih ch m₁ m ((ᘁa : A) ⊙ₗ m₂) (ᘁ(ih m₁ m).obj)
          (ᘁ(ch ((ᘁa : A) ⊙ₗ m₂) m).obj) =
      (pairingCoassoc ih ch m₁ (a ⊙ₗ m) m₂ (ᘁ(ih m₁ (a ⊙ₗ m)).obj)
            (ᘁ(ch m₂ (a ⊙ₗ m)).obj) ≫
          (ᘁ(tau (ih m₁) a m)) ⊵ₗ m₂) ≫
        (leftDualTensorIso a (ih m₁ m).obj).hom ⊵ₗ m₂ ≫
          (αₗ (ᘁ(ih m₁ m).obj : A) (ᘁa : A) m₂).hom := by
  have h := pairingCoassoc_tau ih ch a (ᘁa) m₁ m m₂ (ᘁ(ih m₁ m).obj) (ᘁ(ih m₁ (a ⊙ₗ m)).obj)
    (ᘁ(ch m₂ (a ⊙ₗ m)).obj) (ᘁ(ch ((ᘁa : A) ⊙ₗ m₂) m).obj) _
    (CoHom.coev_balancing_hom ch m₂ m a (ᘁa)) _ (areMates_leftAdjointMate _) _
    (areMates_comp_leftDualTensorIso_hom (tau (ih m₁) a m))
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc] at h
  rw [Category.assoc]
  exact h

/-- The comparison for the chosen left duals takes the left lineator
`⟨m₂ ⊙ᵣ ᘁb, m⟩ ≅ b ⊗ ⟨m₂, m⟩` of the internal co-Hom to the middle associator: the
comparison for `m₂ ⊙ᵣ ᘁb` is the comparison for `m₂` acted on by `ᘁb`, up to the associator
of the right action and the isomorphism `ᘁ⟨m₂, m⟩ ⊗ ᘁb ≅ ᘁ(b ⊗ ⟨m₂, m⟩)`. -/
theorem pairingCoassoc_leftDual_leftLineator (b : B) (m₁ m m₂ : M) :
    (((αᵣ m₁ (ᘁ(ch m₂ m).obj : B) (ᘁb : B)).inv ≫
            m₁ ⊴ᵣ (leftDualTensorIso b (ch m₂ m).obj).inv) ≫
          m₁ ⊴ᵣ (ᘁ(CoHom.leftLineator ch m₂ m b (ᘁb)).hom)) ≫
        pairingCoassoc ih ch m₁ m (m₂ ⊙ᵣ (ᘁb : B)) (ᘁ(ih m₁ m).obj)
          (ᘁ(ch (m₂ ⊙ᵣ (ᘁb : B)) m).obj) =
      pairingCoassoc ih ch m₁ m m₂ (ᘁ(ih m₁ m).obj) (ᘁ(ch m₂ m).obj) ⊵ᵣ (ᘁb : B) ≫
        (BimoduleCategory.middleAssocIso (ᘁ(ih m₁ m).obj : A) m₂ (ᘁb : B)).hom := by
  have h := pairingCoassoc_leftLineator ih ch b (ᘁb) m₁ m m₂ (ᘁ(ih m₁ m).obj)
    (ᘁ(ch m₂ m).obj) (ᘁ(ch (m₂ ⊙ᵣ (ᘁb : B)) m).obj) _
    (CoHom.coev_leftLineator_hom ch m₂ m b (ᘁb)) _
    (areMates_leftDualTensorIso_inv_comp (CoHom.leftLineator ch m₂ m b (ᘁb)).hom)
  rw [MonoidalRightAction.actionHomRight_comp, Category.assoc] at h
  rw [Category.assoc, Category.assoc]
  exact h

/-- The comparison for the chosen left duals and the right lineator of the internal Hom: for
a right inverse `ρ` of the right lineator `Hom(m₁, m) ⊗ a ⟶ Hom(ᘁa ⊙ₗ m₁, m)`, the comparison
for `ᘁa ⊙ₗ m₁` is the comparison for `m₁` acted on by `ᘁa`, followed by the associator of the
left action, the isomorphism `ᘁa ⊗ ᘁHom(m₁, m) ≅ ᘁ(Hom(m₁, m) ⊗ a)` and the left adjoint
mate of `ρ`, up to the middle associator. -/
theorem pairingCoassoc_leftDual_ihomRightLineator (a : A) (m₁ m m₂ : M)
    (ρ : (ih ((ᘁa : A) ⊙ₗ m₁) m).obj ⟶ (ih m₁ m).obj ⊗ a)
    (hρ : ρ ≫ ihomRightLineator ih a (ᘁa) m₁ m = 𝟙 _) :
    (BimoduleCategory.middleAssocIso (ᘁa : A) m₁ (ᘁ(ch m₂ m).obj : B)).inv ≫
        pairingCoassoc ih ch ((ᘁa : A) ⊙ₗ m₁) m m₂ (ᘁ(ih ((ᘁa : A) ⊙ₗ m₁) m).obj)
          (ᘁ(ch m₂ m).obj) =
      ((ᘁa : A) ⊴ₗ pairingCoassoc ih ch m₁ m m₂ (ᘁ(ih m₁ m).obj) (ᘁ(ch m₂ m).obj) ≫
          (αₗ (ᘁa : A) (ᘁ(ih m₁ m).obj : A) m₂).inv ≫
            (leftDualTensorIso (ih m₁ m).obj a).inv ⊵ₗ m₂) ≫ (ᘁρ) ⊵ₗ m₂ := by
  have h := pairingCoassoc_ihomRightLineator ih ch a (ᘁa) m₁ m m₂ (ᘁ(ih m₁ m).obj)
    (ᘁ(ih ((ᘁa : A) ⊙ₗ m₁) m).obj) (ᘁ(ch m₂ m).obj) ρ hρ _
    (areMates_leftDualTensorIso_inv_comp ρ)
  rw [MonoidalLeftAction.comp_actionHomLeft] at h
  rw [Category.assoc, Category.assoc]
  exact h

/-- The unit law of the comparison for the chosen left duals: the comparison
`m ⊙ᵣ ᘁ⟨m₂, m⟩ ⟶ ᘁHom(m, m) ⊙ₗ m₂`, followed by the left adjoint mate of the unit
`𝟙 ⟶ Hom(m, m)` of the internal Hom, the isomorphism `ᘁ𝟙 ≅ 𝟙` and the unit constraint of the
action, is the transposed coevaluation `m ⊙ᵣ ᘁ⟨m₂, m⟩ ⟶ m₂` of the internal co-Hom. -/
theorem pairingCoassoc_leftDual_unit (m m₂ : M) :
    (pairingCoassoc ih ch m m m₂ (ᘁ(ih m m).obj) (ᘁ(ch m₂ m).obj) ≫
          (@leftAdjointMate A _ _ (𝟙_ A) (ih m m).obj (LeftRigidCategory.leftDual _) _
            (ih m m).unit) ⊵ₗ m₂) ≫
        (leftDualUnitIso A).hom ⊵ₗ m₂ ≫ (λₗ m₂).hom =
      pairingCoev ch m₂ m (ᘁ(ch m₂ m).obj) := by
  have hu := (@areMates_leftAdjointMate A _ _ (𝟙_ A) (ih m m).obj
    (LeftRigidCategory.leftDual _) _ (ih m m).unit).comp areMates_leftDualUnitIso_hom
  rw [Category.id_comp] at hu
  have h := pairingCoassoc_unit ih ch m m₂ (ᘁ(ih m m).obj) (ᘁ(ch m₂ m).obj) _ hu
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc] at h
  rw [Category.assoc]
  exact h

end LeftDual

namespace FinBimodCat

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k} (M : FinBimodCat k A B)
  [M.HasExactInternalHom]

attribute [local instance] FinTensorCat.rigidCategory opLinear dualOpHomLeftLinear
  dualOpHomRightLinear dualOpCohomLeftLinear dualOpCohomRightLinear

/-- The comparison `n ⊙ᵣ hom (m, n') ⟶ cohom (n, m) ⊙ₗ n'` between the internal Hom pairing
and the internal co-Hom pairing of a finite bimodule category `M` with its dual: for
`n = op m₂` and `n' = op m₁`, the opposite of the morphism
`m₁ ⊙ᵣ ᘁ⟨m₂, m⟩ ⟶ ᘁHom(m₁, m) ⊙ₗ m₂` of `M` composed of the transposed evaluation, the middle
associator and the transposed coevaluation. -/
noncomputable def dualOpCoassoc (n : M.dualOp.carrier) (m : M.carrier)
    (n' : M.dualOp.carrier) :
    ((Composite.rightUnit M.dualOp).functor.functor.obj n).obj
        ((M.dualOpHom.functor.obj m).obj n') ⟶
      ((Composite.leftUnit M.dualOp).functor.functor.obj
        ((M.dualOpCohom.functor.obj n).obj m)).obj n' :=
  (pairingCoassoc M.dualOpInternalHom M.dualOpInternalCoHom (unop n') m (unop n)
    (ᘁ(M.dualOpInternalHom (unop n') m).obj : A.carrier)
    (ᘁ(M.dualOpInternalCoHom (unop n) m).obj : B.carrier)).op

/-- The comparison `n ⊙ᵣ hom (m, n') ⟶ cohom (n, m) ⊙ₗ n'` of a finite bimodule category
with its dual is natural and compatible with the balancings and the lineators of the
internal Hom pairing and of the internal co-Hom pairing. -/
theorem dualOp_isColaxAssociator_coassoc :
    IsColaxAssociator (A := B.carrier) (D := A.carrier) M.dualOpCohom
      (Composite.leftUnit M.dualOp).functor M.dualOpHom (Composite.rightUnit M.dualOp).functor
      M.dualOpCoassoc := by
  refine ⟨fun {n n₂ m m' n' n'₂} f g h => ?_, fun n a m n' => ?_, fun n m b n' => ?_,
    fun b n m n' => ?_, fun n m n' a => ?_⟩
  · apply Quiver.Hom.unop_inj
    exact pairingCoassoc_leftDual_naturality M.dualOpInternalHom M.dualOpInternalCoHom
      f.unop g h.unop
  · apply Quiver.Hom.unop_inj
    exact pairingCoassoc_leftDual_tau M.dualOpInternalHom M.dualOpInternalCoHom a
      (unop n') m (unop n)
  · rw [dualOpCohom_δᵣ]
    apply Quiver.Hom.unop_inj
    exact pairingCoassoc_leftDual_ihomBalancing M.dualOpInternalHom M.dualOpInternalCoHom b
      (unop n') m (unop n)
  · apply Quiver.Hom.unop_inj
    exact pairingCoassoc_leftDual_leftLineator M.dualOpInternalHom M.dualOpInternalCoHom b
      (unop n') m (unop n)
  · apply Quiver.Hom.unop_inj
    exact pairingCoassoc_leftDual_ihomRightLineator M.dualOpInternalHom
      M.dualOpInternalCoHom a (unop n') m (unop n) _
      (M.dualOpHom_δᵣ_comp_ihomRightLineator m n' a)

/-- The unit `𝟙 ⟶ hom (m, op m)` of the adjunction between `- ⊙ₗ m` and the internal Hom,
acting on an object `n'` of the dual and followed by the comparison, is the opposite of the
transposed coevaluation `m ⊙ᵣ ᘁ⟨m₂, m⟩ ⟶ m₂` of the internal co-Hom, where `n' = op m₂`. -/
theorem dualOpCoassoc_unit (n n' : M.dualOp.carrier) :
    (ρᵣ n').inv ≫
        ((Composite.rightUnit M.dualOp).functor.functor.obj n').map
            ((M.dualOpHomAdj n).unit.app (𝟙_ A.carrier : (regular A).carrier) ≫
              (M.dualOpHom.functor.map (λₗ (unop n)).hom).app n) ≫
          M.dualOpCoassoc n' (unop n) n =
      (pairingCoev M.dualOpInternalCoHom (unop n') (unop n)
        (ᘁ(M.dualOpInternalCoHom (unop n') (unop n)).obj : B.carrier)).op := by
  have hu : (M.dualOpHomAdj n).unit.app (𝟙_ A.carrier : (regular A).carrier) ≫
      (M.dualOpHom.functor.map (λₗ (unop n)).hom).app n =
        (M.dualOpInternalHom (unop n) (unop n)).unit := by
    apply (M.dualOpInternalHom (unop n) (unop n)).hom_ext_ev
    rw [InternalHom.unit_ev]
    change ((M.dualOpInternalHom (unop n) (𝟙_ A.carrier ⊙ₗ unop n)).homEquiv (𝟙_ A.carrier)
      (𝟙 _) ≫ Ostrik.ihomMap (M.dualOpInternalHom (unop n)) (λₗ (unop n)).hom) ⊵ₗ unop n ≫
        (M.dualOpInternalHom (unop n) (unop n)).ev = _
    rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, Ostrik.ihomMap_ev,
      ← Category.assoc, InternalHom.homEquiv_actionHomLeft_comp_ev, Category.id_comp]
  rw [hu]
  apply Quiver.Hom.unop_inj
  exact pairingCoassoc_leftDual_unit M.dualOpInternalHom M.dualOpInternalCoHom (unop n)
    (unop n')

end FinBimodCat

end TensorCat
