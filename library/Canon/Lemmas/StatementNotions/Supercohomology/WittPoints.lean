import Canon.Lemmas.SharedLemmasB.SuperWittGroup
import Canon.Lemmas.HigherFusion.FusionTwo.RenamedObjects
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CondensedContext
import Canon.Lemmas.ShortProofs.WittVertices.Comparison
import Canon.Lemmas.StatementNotions.Supercohomology.ReachedComponents
import Canon.Lemmas.StatementNotions.Supercohomology.WittSurjective
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.WittGroup.SuperInvolution

/-!
# Classes of the point in every component of the Witt space

Every component of the Witt space over `sVect` contains `C ⊠ sVect` for a non-degenerate braided
fusion category `C`, and the parity of `sVect` extends to a monoidal involution of the identity of
this category.  So the maps of signed words act on a category in the component, with the change of
all signs as the parity.  The classifying space of these maps is contractible, and it gives a map of
superspaces from the point to the component.

## Main results

* `StatementNotions.reaches_witt`: the components are reached from the point.
* `StatementNotions.exists_values_eq`: the same for a Kan complex equivalent to the Witt space.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion TensorCat
open SharedLemmasB ShortProofs.HigherFusion.WittVertices SuperBraidedFusionCat SVectNondegenerate
open FurtherProofs.MultifusionClassification (homotopyClass_nerveMap_eq_of_zigzag)

namespace StatementNotions

/-- The point has one simplex in each dimension. -/
instance (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((Superspace.lift.obj (classifyingSuperspace .point)).X.obj n) :=
  ⟨fun _ _ => ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => rfl)⟩

/-- The map of a superspace to the point. -/
noncomputable def collapse (X : Superspace.{1}) :
    X ⟶ Superspace.lift.obj (classifyingSuperspace .point) where
  hom :=
    { app := fun n => ↾fun _ => ⟨(Functor.const _).obj (SingleObj.star _)⟩
      naturality := fun _ _ _ => by ext; exact Subsingleton.elim _ _ }
  isModHom := ⟨by ext; exact Subsingleton.elim _ _⟩

/-- The classifying space of the maps of signed words is a contractible superspace. -/
theorem isEquivariantWeakEquivalence_collapse :
    IsEquivariantWeakEquivalence (collapse SignedWords.signs.superspace) := by
  let g : (Superspace.lift.obj (classifyingSuperspace .point)).X ⟶ nerve SignedWords.{1} :=
    { app := fun n => ↾fun _ => ((Functor.const _).obj .star : ComposableArrows SignedWords _)
      naturality := fun _ _ _ => rfl }
  refine isWeakEquivalence_of_homotopyInverse (X := nerve SignedWords.{1}) _ g
    (homotopyClass_nerveMap_eq_of_zigzag SignedWords.zigzag_const) (congrArg HomotopyClass.mk ?_)
  ext
  exact Subsingleton.elim _ _

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful preadditiveRenamed linearRenamed

/-- Every super Witt class is that of a category to which the parity of `sVect` extends, and on
which maps of signed words act. -/
theorem exists_wordFunctor (x : SuperClass ℂ) :
    ∃ F : SignedWords.{1} ⥤ SVectNondegenerate ℂ, (F.obj .star).superClass = x ∧
      ∀ X, F.map (SignedWords.signs.app X) = parityAction.app (F.obj X) := by
  obtain ⟨C, P, ⟨T, _, hT, hb, ⟨i⟩⟩, hP⟩ :=
    exists_isSuperization_of ((superWittGroupEquiv ℂ).symm x)
  obtain ⟨D, _, _, _, _, _, G, _, _, _⟩ :=
    exists_small_isFusion_isTensorEquivalent.{0, 0, 0} ℂ P.Obj
  let r := fun X : D × List Bool => G.obj X.1
  have : (inducedFunctor r).EssSurj :=
    ⟨fun Y => ⟨(G.objPreimage Y, []), ⟨G.objObjPreimageIso Y⟩⟩⟩
  have he := essImage_emb_eq_mugerCenter P
  let B : SVectNondegenerate.{0} ℂ := copies G.obj P.emb he
  let R : P.Obj ⥤ Renamed r := (rename r).functor
  have : MonoidalPreadditive (Renamed r) :=
    IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B.carrier)
  obtain ⟨θ, hθ⟩ := MonoidalInvolution.exists_of_isSuperization (k := ℂ) (C := C.Obj)
    ⟨T ⋙ R, inferInstance, hT.comp_isEquivalence R, comp_braided_braiding T R hb,
      ⟨Functor.isoWhiskerRight i R⟩⟩
  refine ⟨wordFunctor (he := he) θ.toIdInvolution, ?_, wordFunctor_map_signs θ hθ⟩
  have h : IsBraidedEquivalent ℂ (Renamed r) P.Obj :=
    ⟨(rename r).inverse, inferInstance, IsTensorFunctor.of_isEquivalence (rename r).inverse,
      inferInstance⟩
  have hx : x = superClass P := (superWittGroupEquiv ℂ).symm.injective
    (hP.symm.trans (superWittGroupEquiv_symm_superClass P).symm)
  rw [hx]
  exact superClass_eq_of_isBraidedEquivalent
    ((exists_isBraidedEquivalent_superBraidedFusionCat B.essImage_embedding).choose_spec.trans h)

/-- Every component of the Witt space is reached from the point. -/
theorem reaches_witt (c : SSet.π₀ (witt ℂ).X) :
    Superspace.Reaches (Superspace.lift.obj (classifyingSuperspace .point)) (witt ℂ) c := by
  obtain ⟨F, hF, hp⟩ := exists_wordFunctor (superClassOfComponent c)
  let f : SignedWords.signs.superspace ⟶ bmfNondegenerate ℂ :=
    IdInvolution.superspaceMap (θ := SignedWords.signs.{1})
      (η := SVectNondegenerate.parityAction (k := ℂ)) F hp
  let v : (wittVertices ℂ).X _⦋0⦌ := ComposableArrows.mk₀ (Delooping.context (F.obj .star))
  have hc : SSet.mapπ₀ (HigherFusion.wittClass ℂ).hom (SSet.π₀.mk v) = c := by
    refine superClassOfComponent_bijective.injective (Eq.trans ?_ hF)
    exact (SVectNondegenerate.superClass_eq_of_hom (toContextUnit _)).symm
  have hv : SSet.mapπ₀ f.hom (SSet.π₀.mk (ComposableArrows.mk₀ .star)) =
      SSet.mapπ₀ (omega ℂ).hom (SSet.π₀.mk v) := by
    have h {x y : (bmfNondegenerate ℂ).X _⦋0⦌}
        (m : (nerveEquiv x : SVectNondegenerate ℂ) ⟶ nerveEquiv y) :
        SSet.π₀.mk x = SSet.π₀.mk y := SSet.π₀.sound (nerve.homEquiv.symm m)
    exact h (toContextUnit (F.obj .star))
  refine .of_source isEquivariantWeakEquivalence_collapse
    (fun x => ⟨ComposableArrows.mk₀ .star, Subsingleton.elim _ _⟩) ?_
  rw [← hc]
  refine .map (.of_map (isEquivariantWeakEquivalence_omega ℂ) ?_) _
  rw [← hv]
  refine .map (.self fun x : ComposableArrows SignedWords 0 =>
    congrArg SSet.π₀.mk (ComposableArrows.ext₀ ?_)) f
  exact SignedWords.casesOn (motive := fun y => y = .star) (x.obj 0) rfl

/-- **Every component of the Witt space has a class of the point.**  Let the Kan complex `K` be
equivalent to the Witt space as a superspace.  For each component of `K` there is a map of
superspaces from the point to `K` with values in this component. -/
theorem exists_values_eq {K : Superspace.{1}} [SSet.KanComplex K.X]
    (hK : Superspace.AreEquivalent (witt ℂ) K) (c : SSet.π₀ K.X) :
    ∃ x : SSet.π₀ (Superspace.mapSpace (Superspace.lift.obj (classifyingSuperspace .point)) K),
      ∀ p, Superspace.values x p = c := by
  obtain ⟨x, hx⟩ := (Superspace.forall_reaches_iff hK).1 reaches_witt c K (𝟙 K)
  refine ⟨x, fun p => (hx p).trans ?_⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  rfl

end StatementNotions
