import Canon.Lemmas.LanglandsStatement.RankOne.JacobianPieces
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts
import Canon.Lemmas.SatakeTheory.Tori.LineEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterLines
import Canon.Lemmas.SatakeTheory.Tori.Modification.DiagonalTorsor
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.CharacterClass

/-!
# The maps of the Picard stack given by bundles of the multiplicative group

Line bundles are bundles of the multiplicative group. The product of such bundles gives a tensor
product map of the Picard stack, and the torsors at points of the curve an Abel–Jacobi map.

## Main results

* `SatakeTheory.Tori.exists_isGroupTensorMap`: the tensor product map.
* `SatakeTheory.Tori.hasPointValues_pointFunctor`: the Abel–Jacobi map.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.TrivialisedTorsor DerivedGeometry
  LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.Tori

attribute [local instance] isAffineHom_tensorObj flat_tensorObj
  locallyOfFinitePresentation_tensorObj flat_hopfGroup locallyOfFinitePresentation_hopfGroup

section Lift

variable {k : Type u} [CommRing k] {Y Z V : ClassicalPrestack k}

/-- Transformations between composites with a fully faithful morphism come from the factors. -/
theorem nonempty_hom_of_comp_fullyFaithful {A B : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {F : Z.toBasedCategory ⥤ᵇ V.toBasedCategory} [F.toFunctor.Full] [F.toFunctor.Faithful]
    (α : A.comp F ⟶ B.comp F) : Nonempty (A ⟶ B) := by
  choose t ht using fun y => F.toFunctor.map_surjective (α.app y)
  exact ⟨{ app := t
           naturality := fun a b m => F.toFunctor.map_injective (by
             rw [Functor.map_comp, Functor.map_comp, ht, ht]
             exact α.naturality m)
           isHomLift' := fun a => (F.isHomLift_iff _ _).1 (ht a ▸ α.isHomLift' a) }⟩

/-- A fully faithful morphism that reaches every point has an inverse. -/
theorem exists_inverse_of_fullyFaithful {U : ClassicalPrestack k}
    {F : Z.toBasedCategory ⥤ᵇ V.toBasedCategory} [F.toFunctor.Full] [F.toFunctor.Faithful]
    (hF : ReachesPoints F) (M : Z.toBasedCategory ⥤ᵇ U.toBasedCategory) :
    ∃ Ψ : V.toBasedCategory ⥤ᵇ Z.toBasedCategory,
      Nonempty (Ψ.comp F ⟶ BasedFunctor.id _) ∧ Nonempty (F.comp (Ψ.comp M) ⟶ M) := by
  obtain ⟨Ψ, ⟨τ⟩⟩ := HeckeKernel.exists_lift_through F hF (BasedFunctor.id _)
  obtain ⟨β⟩ : Nonempty (F.comp Ψ ⟶ BasedFunctor.id _) :=
    nonempty_hom_of_comp_fullyFaithful (F := F) (BasedCategory.whiskerLeft F τ)
  exact ⟨Ψ, ⟨τ⟩, ⟨BasedCategory.whiskerRight β M⟩⟩

end Lift

section Picard

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The pair of lines of a bundle of the square of the multiplicative group is an equivalence. -/
theorem fullyFaithful_bunLinePair : (bunLinePair X).toFunctor.Full ∧
    (bunLinePair X).toFunctor.Faithful ∧ ReachesPoints (bunLinePair X) := by
  let q₁ := fst (multiplicativeGroup k) (multiplicativeGroup k)
  let q₂ := snd (multiplicativeGroup k) (multiplicativeGroup k)
  have : IsIso (lift q₁ q₂) := by rw [lift_fst_snd]; infer_instance
  have := bunStackPair_full X q₁ q₂
  have := bunStackPair_faithful X q₁ q₂
  have := bunLineMap_full X
  have := bunLineMap_faithful X
  exact ⟨prodLift_comp_full _ _ _ _, prodLift_comp_faithful _ _ _ _,
    (reachesPoints_bunStackPair X q₁ q₂).prodLift_comp (reachesPoints_bunLineMap X)
      (reachesPoints_bunLineMap X)⟩

variable {X} in
/-- The class of a line bundle moved along a map over an equality of algebras. -/
theorem along_pointClass_of_hom {a b : (picardPrestack X).obj} (t : a ⟶ b)
    (h : (picardPrestack X).p.obj b = (picardPrestack X).p.obj a)
    (ht : (picardPrestack X).p.map t = eqToHom h.symm) :
    Scheme.LineClass.along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom h).op)
      (RankOne.pointClass b) = RankOne.pointClass a := by
  rw [← RankOne.pointClass_naturality t, RankOne.along_algSpec_along, ht, eqToHom_trans,
    eqToHom_refl, op_id, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id]
  exact Scheme.LineClass.pullback_id _

/-- **The tensor product map given by the product of bundles** of the multiplicative group. -/
theorem exists_isGroupTensorMap :
    ∃ m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
      HasTensorValues m ∧ IsGroupTensorMap m := by
  obtain ⟨_, _, h⟩ := fullyFaithful_bunLinePair X
  obtain ⟨Ψ, ⟨τ⟩, hm⟩ := exists_inverse_of_fullyFaithful h ((bunStackMap X
    (μ : multiplicativeGroup k ⊗ multiplicativeGroup k ⟶ _)).comp (bunLineMap X))
  refine ⟨_, fun P => ?_, hm⟩
  let t : (bunLinePair X).obj (Ψ.obj P) ⟶ P := τ.app P
  have ht : ((picardPrestack X).prod (picardPrestack X)).p.IsHomLift
    (𝟙 ((picardSquare X).p.obj P)) t := τ.isHomLift' P
  obtain ⟨ht₁, ht₂⟩ := isHomLift_prod_hom t (R := (picardSquare X).p.obj P)
  have h₁ := ((picardSquareFst X).obj P :
    Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property
  have h₂ := ((picardSquareSnd X).obj P :
    Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property
  have h₃ : fst (multiplicativeGroup k) (multiplicativeGroup k) * snd _ _ = μ := by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  refine (Scheme.LineClass.mk_eq_mk_iff (hM := (h₁.pullback _).tensorObj (h₂.pullback _))).1
    ((lineClassAlong_mul h₃ (BunPoint.torsor (Ψ.obj P))).trans (congrArg₂
      (fun c c' : (X ⊗ (algSpec (CommRingCat.of k)).obj
        (op (BunPoint.algebra (Ψ.obj P)))).left.LineClass => c * c')
      (along_pointClass_of_hom t.fst _ ?_).symm (along_pointClass_of_hom t.snd _ ?_).symm))
  · exact (IsHomLift.fac' (picardPrestack X).p (𝟙 ((picardSquare X).p.obj P)) t.fst).trans
      (by simp)
  · exact (IsHomLift.fac' (picardPrestack X).p (𝟙 ((picardSquare X).p.obj P)) t.snd).trans
      (by simp)

/-- **The torsors of the diagonal at points** form an Abel–Jacobi map. -/
theorem hasPointValues_pointFunctor [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    {D : OffDiagonal X (multiplicativeGroup k)}
    (hD : Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine =
      (Autoduality.graphIdealClass (𝟙 X))⁻¹) :
    HasPointValues (D.pointFunctor.comp (bunLineMap X)) := by
  intro p
  let ξ : (algSpec (CommRingCat.of k)).obj (op p.1) ⟶ X := p.2
  have hkey : Scheme.LineClass.mk _ (D.atPoint ξ).isInvertible_characterLine *
      Autoduality.graphIdealClass ξ = 1 := by
    rw [mk_characterLine_atPoint hD, inv_mul_cancel]
  obtain ⟨e⟩ := Scheme.LineClass.mk_eq_one_iff.1 hkey
  refine ⟨Scheme.Modules.tensorMapIso (Iso.refl _) (eqToIso ?_) ≪≫ e⟩
  exact congrArg (fun z : (algSpec (CommRingCat.of k)).obj (op p.1) ⟶ X =>
    Scheme.Modules.idealModule (lift z (𝟙 ((algSpec (CommRingCat.of k)).obj (op p.1)))).left)
    (Functor.map_id_apply ((Scheme.schemePoints (CommRingCat.of k)).obj X) p.1 p.2)

end Picard

end SatakeTheory.Tori

end
