import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StartSupport
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StepClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.LeafCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CoveredSupport

/-!
# Products with a member that vanishes at a set of points

The value of a section of sheaves at the start of an output is the tuple of its values at the
inputs.  If one of these vanishes at a set of points, the tensor product of the pullback of the
tuple along a morphism vanishes at the points that go there.

## Main results

* `MainEquivalence.mem_zeroCrystals_of_leafCrystal`: the statement.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke LanglandsTheory.HeckeAction SatakeTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open LanglandsTheory.Kashiwara (zeroCrystals)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {σ : ComposableArrows O 1}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)
  (r : Fin (π.obj (σ.obj 1)).card) (i : Fin (startPart (π := π) r).leaves.card)
  {Z : ClassicalPrestack k}
  (Ψ : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac (startPart (π := π) r)).toBasedCategory)

/-- **A tensor product with a member that vanishes at a set of points** vanishes at the points that
go there. -/
theorem mem_zeroCrystals_of_leafCrystal {M : HoCrystals Z}
    {v : (sectionsFunctor (moduleFamilyProj k) _ (partMapOf_base hc hW _ Ψ)).obj
      (valueObj hs (startPart r)) ⟶ ((toSheafColours _).obj M).1}
    (hv : IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) v)
    (hv' : (sectionsIndex (moduleFamilyProj k) _).IsHomLift
      ((SubOperation.toFinPtd σ).map (pushHom r) ≫ eqToHom (toFinPtd_endPart r)) v)
    {A : Set Z.obj} (hA : ∀ {a b : Z.obj}, (a ⟶ b) → a ∈ A → b ∈ A)
    {B : Set (partFibre hlift hfac (leafPart r i)).obj}
    (hB : ∀ a ∈ A, (operationTransport p hlift hfac
      ((SubOperation.toOperation σ).map (leafHom r i))).obj (Ψ.obj a) ∈ B)
    (hl : leafCrystal hlift hfac hc hW hs r i ∈ zeroCrystals _ B) :
    M.as.as ∈ zeroCrystals _ A := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, hT⟩ := exists_partTransport_transport hlift hfac hc hW (σ := σ) (leafHom r i)
  let D := operationTransport p hlift hfac ((SubOperation.toOperation σ).map (leafHom r i))
  have hS := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) T.target_base).trans
    (partMapOf_base hc hW (startPart r) Ψ))
  let S := pulledSheaf hs (leafPart r i) (card_leaves_eq_one _ rfl)
    (partMapOf hc hW (startPart r) Ψ ≫ T.target) hS
  have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app
    (sectionsPullback_comp (moduleFamilyProj k) T.target T.target_base
      (partMapOf hc hW (startPart r) Ψ) (partMapOf_base hc hW _ Ψ)) (op ⦋0⦌))
        (SSet.yonedaEquiv (partValue (leafPart r i) hs))
  have key : ∀ (B : Prestack.qcohHo.obj (op Z.deRham)) (w : SectionsHo (moduleFamilyProj k)
        (Prestack.dgPoints.algebra Z.deRham))
      (π : (sectionsFunctor (moduleFamilyProj k) _ (partMapOf_base hc hW _ Ψ)).obj
        (valueObj hs (startPart r)) ⟶ w),
      IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) π → ((toSheafColours _).obj B).1 = w →
      ∃ π' : (sectionsFunctor (moduleFamilyProj k) _ (partMapOf_base hc hW _ Ψ)).obj
        (valueObj hs (startPart r)) ⟶ ((toSheafColours _).obj B).1,
          IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) π' := by
    rintro B _ π hπ rfl
    exact ⟨π, hπ⟩
  obtain ⟨ξ, hξ⟩ := key (hoObj S) _ _ ((sectionsOperatorMap hq (partMapOf hc hW (startPart r) Ψ)
    (partMapOf_base hc hW _ Ψ)).preservesUniversal _
      (T.isUniversalArrow_valueHom_of_level_eq hq hs (Eq.refl _)))
    (congrArg (fun z : (sectionsOn (moduleFamilyProj k)
      (Prestack.dgPoints.algebra Z.deRham)) _⦋0⦌ =>
        (Truncated.HomotopyCategory.mk z : SectionsHo (moduleFamilyProj k) _)) hcomp.symm)
  have hsome : ∀ j, selection (x := (toSheafColours _).obj M) v j ≠ none := fun j => by
    rw [selection_of_isHomLift (x := (toSheafColours _).obj M) v hv']
    have : ∀ {a b : FinPtd.{u + 1}} (e : a = b) (φ : b ⟶ FinPtd.of 1),
        (∀ j, φ j ≠ none) → ∀ i, (eqToHom e ≫ φ) i ≠ none := by
      rintro a _ rfl φ h i
      simpa using h i
    exact this _ _ (fun l => (map_pushHom_apply r l).symm ▸ Option.some_ne_none _) j
  have hSl : Nonempty ((hoObj S : Prestack.qcohHo.obj (op Z.deRham)) ≅
      (hoPullback (Ψ.comp D)).obj (hoObj (leafCrystal hlift hfac hc hW hs r i))) :=
    Prestack.sheafClass_eq_iff.1 ((partClass_transport hc hW hs (card_leaves_eq_one _ rfl) T hT
      (NatOver.transport Ψ _)).trans (Prestack.pullbackClass_sheafClass _ _))
  obtain ⟨e⟩ := hSl
  refine (OneLabel.mem_zeroCrystals_iff (M := M)).2 fun y hy n =>
    homologyVanishes_of_member hA hξ hv (fun j _ => hsome j) (fun w hw m => ?_) hy n
  refine (forall_homologyVanishes_iff_of_hoObj_iso e w m).2
    ((OneLabel.homologyVanishes_crystalPullback_iff (Ψ.comp D) _ w m).2
      ((OneLabel.mem_zeroCrystals_iff
        (M := hoObj (leafCrystal hlift hfac hc hW hs r i))).1 hl _ ?_ m))
  rw [classicalPointAt_dgPointsMap]
  exact hB _ hw

end MainEquivalence

end
