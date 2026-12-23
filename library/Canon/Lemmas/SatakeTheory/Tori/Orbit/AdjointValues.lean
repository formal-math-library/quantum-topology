import Canon.Lemmas.InfinityCat.AdjunctionOverFibre
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitSections

/-!
# Values of the embedding of a family in the sections of colours

Colours over a module with new labels may be given in other terms, as by sheaves on a prestack.  In
these terms the value of the section of an object is the image of the object under the right adjoint
to the values of colours.  Along maps of labels these values are joined by coCartesian edges as soon
as the universal colours keep such edges.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.ColourEmbedding.exists_adjoint_fibreValue`: the values of a section.
* `SatakeTheory.ColourEmbedding.isCoCartesianEdge_fibreMap_map`: values along maps of labels.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.ColourEmbedding

variable {A R : SSet.{w}} {q : A ⟶ nerve PlainOperator.{w}} [InnerFibration q]
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : A ⟶ R} (Y : ColourEmbedding q r col)

/-- **The values of sections of objects**, for colours in other terms: they are given by the right
adjoint to the values of colours. -/
theorem exists_adjoint_fibreValue [InnerFibration r] {s : (nerve PlainOperator.{w}) _⦋0⦌}
    (d : (fibre (nerveMap LabelledOperator.proj) s : SSet.{w}) _⦋0⦌) {C : SSet.{w}}
    {E : C ⟶ fibre (pullback.snd r (nerveMap LabelledOperator.colours)) ((fibre _ s).ι.app _ d)}
    (hE : IsEquivalence E) :
    ∃ P : (fibre (pullback.snd q (nerveMap LabelledOperator.relabel)) ((fibre _ s).ι.app _ d) :
        SSet.{w}) ⟶ C,
      Nonempty ((hoFunctor.map (E ≫ InfinityCat.fibreMap Y.orbit Y.orbit_comp _)).toFunctor ⊣
        (hoFunctor.map P).toFunctor) ∧
      AreNaturallyEquivalent ((SectionFamily.pairValue d Y.restrict Y.restrict_comp ≫ P) ≫ E)
        (InfinityCat.fibreMap Y.map Y.map_proj s ≫ SectionFamily.fibreValue d) := by
  have : InnerFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have : InnerFibration (pullback.snd q (nerveMap LabelledOperator.relabel)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  obtain ⟨a⟩ := Y.isOver.exists_fibreAdjunction ((fibre _ s).ι.app _ d)
  obtain ⟨P, ⟨b⟩, -, -, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence (C := ⟨_, hE.1⟩) (D := ⟨_, hE.2.1⟩)
    (Φ := ObjectProperty.homMk E) hE
  obtain ⟨b'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨b⟩
  obtain ⟨c⟩ := b'.nonempty_comp a
  have h := (areNaturallyEquivalent_comp_of_iso (𝟙 (⟨_, quasicategory_fibre
    (pullback.snd q (nerveMap LabelledOperator.relabel)) _⟩ : SSet.QCat.{w}))
      (ObjectProperty.homMk (InfinityCat.fibreMap Y.adjoint Y.isOver.2.1 _)) ε).comp_left
        (SectionFamily.pairValue d Y.restrict Y.restrict_comp)
  rw [fibreMap_map_fibreValue]
  exact ⟨_, ⟨c.homotopyCategoryAdjunction⟩, h⟩

/-- **Values of sections of objects along maps of labels** are joined by coCartesian edges, if the
universal colours keep these. -/
theorem isCoCartesianEdge_fibreMap_map (hr : IsCoCartesianFibration r) {X : PlainOperator.{w}}
    {b b' : NewLabels.{w} X.size} (f : b ⟶ b')
    (hY : ∀ e : (relabelled q) _⦋1⦌, (pullback.snd q (nerveMap LabelledOperator.relabel)).app _ e =
      ComposableArrows.mk₁ ((NewLabels.over X).map f) → IsCoCartesianEdge (pullback.snd _ _) e →
        IsCoCartesianEdge (pullback.snd _ _) (Y.adjoint.app _ e)) {N : SSet.{w}}
    (i : N ⟶ fibre q (nerveEquiv.symm X)) (x : N _⦋0⦌) :
    IsCoCartesianEdge r ((colourSectionValues r X).app _ ((nerve.edgeMk f).edge,
      (colourSectionsOver r X).σ 0 ((i ≫ InfinityCat.fibreMap Y.map Y.map_proj _).app _ x))) := by
  have hi : (i ≫ (fibre _ _).ι) ≫ q = SSet.const (nerveEquiv.symm X) :=
    (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
  let a := i ≫ InfinityCat.fibreMap Y.map Y.map_proj _
  let y : (nerve (NewLabels.{w} X.size) ⊗ N : SSet.{w}) _⦋1⦌ := ⟨(nerve.edgeMk f).edge, N.σ 0 x⟩
  let z := (withLabels hi).app (op ⦋1⦌) y
  have ha : a ≫ (fibre _ _).ι = (i ≫ (fibre _ _).ι) ≫ Y.map :=
    (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (Subcomplex.lift_ι _ _)).trans
      (Category.assoc _ _ _).symm)
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Y.whiskerLeft_colourSectionValues hi ha) (op ⦋1⦌)) y
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  have hz : IsCoCartesianEdge q z.1.1 :=
    (congrArg (IsCoCartesianEdge q) (σ_naturality_apply (i ≫ (fibre _ _).ι) 0 x)).mpr
      (isCoCartesianEdge_σ inferInstance _)
  have hf : (pullback.snd q (nerveMap LabelledOperator.relabel)).app _ (Y.restrict.app _ z) =
      ComposableArrows.mk₁ ((NewLabels.over X).map f) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app Y.restrict_comp (op ⦋1⦌)) z).trans
      (CategoryTheory.nerveMap_app_mk₁ _ f)
  have key := hr.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _)
    (hY (Y.restrict.app _ z) hf (Y.isCoCartesianEdge_restrict z hz))
  rw [← h] at key
  exact (congrArg (fun t => IsCoCartesianEdge r ((colourSectionValues r X).app (op ⦋1⦌)
    ((nerve.edgeMk f).edge, t))) (σ_naturality_apply a 0 x)).mp key

end SatakeTheory.ColourEmbedding

end
