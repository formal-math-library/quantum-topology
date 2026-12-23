import Canon.Lemmas.Supplements.CobordismAction.Proofs.ClassifiedByCells
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedNerve

/-!
# Maps to `Brd` are determined by their rigid braided categories

Let a map from a space `X` to the ∞-groupoid `Brd` of graphical calculi be the nerve of a functor
from the simplices of `X` to rigid braided categories.  Its composite with a map from the nerve of a
small category `R` to `X` is the nerve of any functor on `R` that has the same values.

## Main result

* `Supplements.mk_comp_eq_of_areEquivalent`
-/

open CategoryTheory Simplicial HigherCat HigherFusion CobordismLurie
open CobordismGeneral.FirstVertex (firstObject firstVertex firstVertex_naturality
  isWeakEquivalence_firstVertex nerveMap_firstObject)

noncomputable section

namespace Supplements

/-- Equivalent functors to rigid braided categories are joined by natural equivalences. -/
theorem exists_transformations_rigidBraided {C : Type} [SmallCategory C] {A B : C ⥤ RigidBraided}
    (h : AreEquivalent (Functor.uncurry.obj (A ⋙ EquivalenceCategory.forget _))
      (Functor.uncurry.obj (B ⋙ EquivalenceCategory.forget _))) :
    ∃ S : C ⥤ RigidBraided, Nonempty (A ⟶ S) ∧ Nonempty (B ⟶ S) := by
  obtain ⟨N, a, b, hN, ha, hb⟩ := h
  let e (F : C ⥤ NUpleSimplicialSpace.{0} 3) : F ≅ Functor.curry.obj (Functor.uncurry.obj F) :=
    Functor.currying.unitIso.app F
  let a' := (e _).hom ≫ Functor.curry.map a
  let b' := (e _).hom ≫ Functor.curry.map b
  have ha' (c d) : IsWeakEquivalence ((a'.app c).app d) :=
    (isWeakEquivalence_of_isIso (((e _).hom.app c).app d)).comp (ha (c, d))
  have hb' (c d) : IsWeakEquivalence ((b'.app c).app d) :=
    (isWeakEquivalence_of_isIso (((e _).hom.app c).app d)).comp (hb (c, d))
  let S : C ⥤ RigidBraided := EquivalenceCategory.lift (Functor.curry.obj N)
    (fun c => (isKMonoidal_and_hasAdjoints_iff (a'.app c) (A.obj c).kanComplex (fun d => hN (c, d))
      (ha' c)).1 (A.obj c).property)
    fun {c c'} g d => .of_comp_left (ha' c d) ((congrArg IsWeakEquivalence
      (congrArg (fun t => t.app d) (a'.naturality g))).mp (((A.map g).2 d).comp (ha' c' d)))
  exact ⟨S, ⟨EquivalenceCategory.liftHom a' ha'⟩, ⟨EquivalenceCategory.liftHom b' hb'⟩⟩

/-- **Maps to `Brd` are determined by their rigid braided categories.**  Let a map `Φ` from `X` to
`Brd` be the nerve of a functor `T` on the simplices of `X`.  If `T` has over a map `s` from the
nerve of `R` to `X` the values of a functor `r`, then `s` before `Φ` is the nerve of `r`. -/
theorem mk_comp_eq_of_areEquivalent {X : SSet.{0}} {Φ : liftSSet.{1} X ⟶ Brd}
    {f : nerve RigidBraided ⟶ Brd} {T : X.Elements ⥤ RigidBraided}
    (h : HomotopyClass.mk (nerveMap (lowerElements X ⋙ T) ≫ f) =
      HomotopyClass.mk (firstVertex (liftSSet.{1} X) ≫ Φ))
    {R : Type} [SmallCategory R] {r : R ⥤ RigidBraided} {s : nerve R ⟶ X}
    (hs : AreEquivalent (Functor.uncurry.obj (firstObject R ⋙ r ⋙ EquivalenceCategory.forget _))
      (Functor.uncurry.obj (CategoryOfElements.map s ⋙ T ⋙ EquivalenceCategory.forget _))) :
    HomotopyClass.mk (liftSSet.map.{1} s ≫ Φ) = HomotopyClass.mk (liftedNerveMap r ≫ f) := by
  have := kanComplex_brd
  let L := lowerElements (nerve R)
  obtain ⟨S, ⟨a⟩, ⟨b⟩⟩ := exists_transformations_rigidBraided (A := firstObject R ⋙ r)
    (B := CategoryOfElements.map s ⋙ T) hs
  have h₁ : HomotopyClass.mk (nerveMap (L ⋙ CategoryOfElements.map s ⋙ T)) =
      HomotopyClass.mk (nerveMap (L ⋙ firstObject R ⋙ r)) :=
    (homotopyClass_nerveMap_eq (Functor.whiskerLeft L b)).trans
      (homotopyClass_nerveMap_eq (Functor.whiskerLeft L a)).symm
  have h₂ : HomotopyClass.mk (nerveMap (L ⋙ firstObject R ⋙ r)) =
      HomotopyClass.mk (firstVertex (liftSSet.{1} (nerve R)) ≫ liftedNerveMap r) :=
    (homotopyClass_nerveMap_eq (Functor.whiskerLeft L (liftedFirstObject r).hom)).trans
      (congrArg HomotopyClass.mk
        ((congrArg (nerveMap (CategoryOfElements.map (liftedNerveMap r)) ≫ ·)
          nerveMap_firstObject).trans (firstVertex_naturality (liftedNerveMap r))))
  refine ((isWeakEquivalence_firstVertex (liftSSet.{1} (nerve R))) Brd).1 ?_
  refine (congrArg (fun t => HomotopyClass.mk (t ≫ Φ))
    (firstVertex_naturality (liftSSet.map.{1} s))).symm.trans ?_
  refine (HomotopyClass.mk_comp_congr_right (nerveMap (CategoryOfElements.map (liftSSet.map.{1} s)))
    h).symm.trans ?_
  exact HomotopyClass.mk_comp_congr_left (h₁.trans h₂) f

end Supplements

end
