import Canon.Other.Proofs.Category.FusionSymbols.Rigid
import Canon.Other.Proofs.Lemmas.Category.FusionBases.StandardBraiding
import Canon.Other.Proofs.Lemmas.Category.FusionSymbols.Unitary
import Canon.Other.Proofs.Lemmas.Category.GradedVect.SmallModel
import Canon.Other.Proofs.Lemmas.Category.Unitary.Comap
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Braided fusion categories of given symbols in given universes

Finitely many labels, 6j-symbols with duals and scalars solving both hexagon equations are realised
by a braided fusion category with objects and morphisms in any universes, which is unitary when
the symbols are unitary and the scalars have modulus one.
-/

open CategoryTheory MonoidalCategory Limits Canon.GradedVect

namespace Canon.FusionSymbols

universe u v

variable {L : Type} [Fintype L] (S : FusionSymbols ℂ L)

/-- A braided fusion category in given universes with the given symbols and braiding scalars; it is
unitary if the symbols are unitary and the scalars have modulus one. -/
theorem exists_realisation (d : L → L) (hr : ∀ x, S.IsDualPair x (d x))
    (hl : ∀ x, S.IsDualPair (d x) x) (hcomm : ∀ x y, S.fusion x y = S.fusion y x)
    (R : L → L → L → ℂˣ) (h : S.Hexagon R) (h' : S.Hexagon fun x y z => (R y x z)⁻¹) :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D) (_ : MonoidalCategory D)
      (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D) (_ : RigidCategory D)
      (_ : BraidedCategory D) (_ : IsFusionCategory ℂ D) (B : FusionBases ℂ D S.fusion S.unit),
      (∀ x y z w p q, B.symbol x y z w p q = S.F x y z w p q) ∧ B.HasBraiding R ∧
      ((∀ x y z w p q, p ∈ S.fusion x y → w ∈ S.fusion p z → q ∈ S.fusion y z →
          w ∈ S.fusion x q → S.Finv x y z w q p = starRingEnd ℂ (S.F x y z w p q)) →
        (∀ x y z, ‖(R x y z : ℂ)‖ = 1) → IsUnitary D) := by
  let _ : RigidCategory S.Cat := S.rigidCategory d hr hl
  let _ : BraidedCategory S.Cat := braidedCategory hcomm R h h'
  let e : S.Cat ≌ SmallModel.{u} ℂ L := SmallModel.equivalence.{u, v, 0} ℂ L
  let D := Monoidal.Transported e
  let _ : Preadditive D := GradedVect.SmallModel.preadditive.{u, v, 0}
  let _ : Abelian D := GradedVect.SmallModel.abelian.{u, v, 0}
  let _ : Linear ℂ D := GradedVect.SmallModel.linear.{u, v, 0}
  let G : D ⥤ S.Cat := (Monoidal.equivalenceTransported e).inverse
  let _ : G.Monoidal :=
    (inferInstance : (Monoidal.equivalenceTransported e).inverse.Monoidal)
  have : G.IsEquivalence :=
    (inferInstance : (Monoidal.equivalenceTransported e).inverse.IsEquivalence)
  have : G.Additive := ⟨rfl⟩
  have : G.Linear ℂ := ⟨fun _ _ => rfl⟩
  let _ : MonoidalPreadditive D := monoidalPreadditive_of_faithful G
  have : MonoidalLinear ℂ D := MonoidalLinear.ofFaithful ℂ G
  let F : S.Cat ⥤ D := (Monoidal.equivalenceTransported e).functor
  let _ : F.Braided := (inferInstance : (Monoidal.equivalenceTransported e).functor.Braided)
  have : F.IsEquivalence :=
    (inferInstance : (Monoidal.equivalenceTransported e).functor.IsEquivalence)
  have : F.Additive := @Equivalence.inverse_additive _ _ _ _ _ _
    (Monoidal.equivalenceTransported e).symm ‹G.Additive›
  have : F.Linear ℂ := @Equivalence.inverseLinear _ _ _ _ _ _ _ _ _ _
    (Monoidal.equivalenceTransported e).symm ‹G.Linear ℂ›
  let _ : RigidCategory D :=
    rigidCategoryOfEquivalence (Monoidal.equivalenceTransported e).symm.toAdjunction
  let B := (FusionBases.standard S).map F
  have hS : IsSplittingFamily ℂ B.obj := B.isSplittingFamily
  have : IsFusionCategory ℂ D :=
    { isSemisimpleObject := fun X => by
        obtain ⟨n, idx, b, ⟨hb⟩, hpt⟩ := hS.exists_fin_bicone X
        exact ⟨n, fun a => B.obj (idx a), fun a => hS.simple (idx a), b, ⟨hb⟩,
          ⟨eqToIso hpt.symm⟩⟩
      finiteDimensional_hom := fun X Y =>
        have : Module.Finite ℂ (G.obj X ⟶ G.obj Y) := GradedVect.finite_hom (k := ℂ) (ι := L) _ _
        Module.Finite.equiv (M := (G.obj X ⟶ G.obj Y))
          (LinearEquiv.ofBijective (G.mapLinearMap ℂ) ⟨G.map_injective, G.map_surjective⟩).symm
      finite_simpleClass := by
        refine Finite.of_surjective (fun x => have := hS.simple x; SimpleClass.mk (B.obj x))
          fun s => ?_
        obtain ⟨X, hX, rfl⟩ := SimpleClass.mk_surjective s
        obtain ⟨x, ⟨i⟩⟩ := hS.exists_iso_of_simple X
        have := hS.simple x
        exact ⟨x, SimpleClass.mk_eq_mk_iff.2 ⟨i.symm⟩⟩
      finrank_end_unit := by
        rw [HomFinrank.finrank_hom_congr B.unitIso.symm B.unitIso.symm]
        exact hS.finrank_end_eq_one _ }
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, B, fun x y z w p q => ?_, ?_,
    fun hS hn => ?_⟩
  · exact ((FusionBases.standard S).symbol_map F x y z w p q).trans
      (FusionBases.symbol_standard S x y z w p q)
  · exact (FusionBases.hasBraiding_standard S hcomm R h h').map F
  · have hspace : ∀ X : S.Cat, PointedBraided.adjoint (SmallModel.spaceIso.{u} X).inv =
        (SmallModel.spaceIso.{u} X).hom := fun X => by
      conv_lhs => rw [show (SmallModel.spaceIso.{u} X).inv =
        PointedBraided.adjoint (SmallModel.spaceIso.{u} X).hom from
          (PointedBraided.adjoint_monomialIso fun _ => by simp).symm]
      exact PointedBraided.adjoint_adjoint _
    have hR : ∀ x y z, starRingEnd ℂ (R x y z : ℂ) = ((R x y z)⁻¹ : ℂˣ) := fun x y z => by
      rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (hn x y z)]
    exact ⟨(braidedUnitaryStructure hS hcomm R h h' hR).comap G
      (fun X Y => hspace _) (hspace _)⟩

end Canon.FusionSymbols
