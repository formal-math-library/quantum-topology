import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.LanglandsTheory.Family.LocalFromGlobal
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ForgetColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Embedding
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Operators
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport

/-!
# The embedding of a family by the orbit of an object

A family over the operators without scalar colours and an object `y` of it over the module without
labels give a map to the sections of colours: an object `M` goes to the colours `V` with labels `J`
that are universal with an arrow from their value `V · y` to `M`, where `M` is pulled back to the
labels `J`.  The same can be done with other values of colours that are compatible with the
operators.  The maps of families of which it consists are chosen by existence theorems; all
statements about it refer to one choice of them.

See more: Lurie, *Higher algebra*, Sections 4.8.4 and 7.3.2.

## Main definitions

* `SatakeTheory.PlainOperator.besideModule`: colours beside the module without labels.
* `SatakeTheory.ColourEmbedding`: values of colours, their right adjoint and the pullback of the
  module to further labels.
* `SatakeTheory.ColourEmbedding.map`: the map to the sections.
* `SatakeTheory.OrbitEmbedding`: the case where the values are those on an object `y`.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

namespace PlainOperator

/-- The colours of an operator. -/
def colours : PlainOperator.{w} ⥤ FactorisationOperad.{w} :=
  toHecke ⋙ HeckeActionOperad.algebraPart

/-- Colours beside the module without labels. -/
def besideModule : FactorisationOperad.{w} ⥤ PlainOperator.{w} where
  obj P := ⟨P, 0⟩
  map f := LanglandsTheory.withModule.map f
  map_id P := LanglandsTheory.withModule.map_id P
  map_comp f g := LanglandsTheory.withModule.map_comp f g

/-- The module alone. -/
abbrev moduleObject (n : ℕ) : PlainOperator.{w} :=
  ⟨⟨FinPtd.of 0, Fin.elim0⟩, n⟩

/-- The colours beside the module are forgotten. -/
noncomputable def forgetColours :
    besideModule.{w} ⟶ (Functor.const _).obj (moduleObject 0) where
  app P := ModuleFibre.forgetColours P 0
  naturality P _ f := (ModuleFibre.ofPoints_comp_forgetColours f id).trans
    (congrArg (ModuleFibre.forgetColours P 0 ≫ ·) (HeckeActionOperad.Hom.ext_of rfl
      (funext fun i => Fin.elim0 i) (fun a => Fin.elim0 a) rfl fun a => Fin.elim0 a))

end PlainOperator

variable {E R : SSet.{w}}

/-- The objects of a family whose modules have the new labels. -/
abbrev relabelled (q : E ⟶ nerve PlainOperator.{w}) : SSet.{w} :=
  pullback q (nerveMap LabelledOperator.relabel)

/-- The colours with one more for the new labels. -/
abbrev newColours (r : R ⟶ nerve FactorisationOperad.{w}) : SSet.{w} :=
  pullback r (nerveMap LabelledOperator.colours)

/-- Choices of the maps behind an embedding of a family `q` with colours `col` in the sections of
colours: colours with one more for the new labels act on a module with these labels, with a right
adjoint that keeps the other colours. -/
structure ColourEmbedding (q : E ⟶ nerve PlainOperator.{w}) (r : R ⟶ nerve FactorisationOperad.{w})
    (col : E ⟶ R) where
  /-- The values of colours. -/
  orbit : newColours r ⟶ relabelled q
  orbit_comp : orbit ≫ pullback.snd _ _ = pullback.snd _ _
  isCoCartesianEdge_orbit {e : (newColours r) _⦋1⦌} (he : IsCoCartesianEdge (pullback.snd _ _) e) :
    IsCoCartesianEdge (pullback.snd _ _) (orbit.app _ e)
  /-- The pullback of a module to the new labels. -/
  restrict : (matchedPairs q (nerveMap LabelledOperator.proj) : SSet.{w}) ⟶ relabelled q
  restrict_comp : restrict ≫ pullback.snd _ _ =
    (matchedPairs q (nerveMap LabelledOperator.proj)).ι ≫ snd _ _
  isTransportOf_restrict : IsTransportOf q LabelledOperator.toRelabel
    ((matchedPairs q (nerveMap LabelledOperator.proj)).ι ≫ snd _ _)
    ((matchedPairs q (nerveMap LabelledOperator.proj)).ι ≫ fst _ _) (restrict ≫ pullback.fst _ _)
  isCoCartesianEdge_restrict
    (z : (matchedPairs q (nerveMap LabelledOperator.proj) : SSet.{w}) _⦋1⦌)
    (hz : IsCoCartesianEdge q z.1.1) : IsCoCartesianEdge (pullback.snd _ _) (restrict.app _ z)
  quasicategory_newColours : Quasicategory (newColours r)
  quasicategory_relabelled : Quasicategory (relabelled q)
  /-- The universal colours with an arrow from their value. -/
  adjoint : relabelled q ⟶ newColours r
  /-- They are right adjoint to the values. -/
  adjunction : InfinityCat.Adjunction
    (C := (⟨newColours r, quasicategory_newColours⟩ : SSet.QCat.{w}))
    (D := (⟨relabelled q, quasicategory_relabelled⟩ : SSet.QCat.{w}))
    (ObjectProperty.homMk orbit) (ObjectProperty.homMk adjoint)
  isOver : adjunction.IsOver (pullback.snd _ _) (pullback.snd _ _)
  /-- The colours beside the new ones, when these have acted. -/
  kept : newColours r ⟶ R
  isTransportOf_kept : IsTransportOf r
    (Functor.whiskerRight LabelledOperator.act PlainOperator.colours) (pullback.snd _ _)
    (pullback.fst _ _) kept
  orbit_kept : AreNaturallyEquivalentOver r (orbit ≫ pullback.fst _ _ ≫ col) kept
  adjoint_kept : AreNaturallyEquivalentOver r (adjoint ≫ kept) (pullback.fst _ _ ≫ col)

/-- Choices of the maps behind the embedding of a family `q` with colours `col` by the orbit of an
object `y` over the module without labels: colours go to their values on `y`. -/
structure OrbitEmbedding (q : E ⟶ nerve PlainOperator.{w}) (r : R ⟶ nerve FactorisationOperad.{w})
    (col : E ⟶ R)
    (y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌) extends
    ColourEmbedding q r col where
  /-- Colours beside the object `y`. -/
  beside : R ⟶ E
  beside_comp : beside ≫ q = r ≫ nerveMap PlainOperator.besideModule
  isCoCartesianEdge_beside {e : R _⦋1⦌} (he : IsCoCartesianEdge r e) :
    IsCoCartesianEdge q (beside.app _ e)
  beside_colours : AreNaturallyEquivalentOver r (beside ≫ col) (𝟙 R)
  /-- The object over the module that stands beside colours. -/
  module : R ⟶ (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w})
  isTransportOf_module : IsTransportOf q PlainOperator.forgetColours r beside
    (module ≫ (fibre q _).ι)
  module_equivalent : AreNaturallyEquivalent module (SSet.const y)
  isTransportOf_orbit : IsTransportOf q LabelledOperator.act (pullback.snd _ _)
    (pullback.fst r (nerveMap LabelledOperator.colours) ≫ beside) (orbit ≫ pullback.fst _ _)

/-- The family of sections of colours with labels under those of the module. -/
abbrev colourSections (r : R ⟶ nerve FactorisationOperad.{w}) : SSet.{w} :=
  sectionFamily (nerveMap LabelledOperator.proj)
    (pullback.snd r (nerveMap LabelledOperator.colours))

namespace ColourEmbedding

variable {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}
  (Y : ColourEmbedding q r col)

/-- **The embedding in the sections of colours**: an object goes to the universal colours with an
arrow from their value to its pullback to the labels of the colours. -/
def map : E ⟶ colourSections r :=
  SectionFamily.lift (Y.restrict ≫ Y.adjoint)
    (SectionFamily.comp_comp_proj Y.restrict_comp Y.isOver.2.1)

/-- It lies over the operators. -/
theorem map_proj : Y.map ≫ SectionFamily.proj _ _ = q :=
  rfl

/-- Its values. -/
theorem eval_map {n : SimplexCategoryᵒᵖ} (x : E.obj n) (s : (nerve LabelledOperator.{w}).obj n)
    (h) (h') : SectionFamily.eval (Y.map.app n x) s h =
      Y.adjoint.app n (Y.restrict.app n ⟨(x, s), h'⟩) :=
  SectionFamily.eval_lift _ _ x s h h'

/-- It keeps coCartesian edges if the universal colours do along cartesian arrows. -/
theorem isCoCartesianEdge_map (hr : IsCoCartesianFibration r)
    (h : ∀ {S T : LabelledOperator.{w}} (f : S ⟶ T),
      LabelledOperator.proj.IsCartesian (LabelledOperator.proj.map f) f →
        ∀ e : (relabelled q) _⦋1⦌, (pullback.snd q (nerveMap LabelledOperator.relabel)).app _ e =
          ComposableArrows.mk₁ f → IsCoCartesianEdge (pullback.snd _ _) e →
            IsCoCartesianEdge (pullback.snd _ _) (Y.adjoint.app _ e))
    {e : E _⦋1⦌} (he : IsCoCartesianEdge q e) :
    IsCoCartesianEdge (SectionFamily.proj _ _) (Y.map.app _ e) :=
  SectionFamily.isCoCartesianEdge_lift_comp Y.restrict_comp Y.isOver.2.1
    (.of_isPullback (IsPullback.of_hasPullback _ _) hr) Y.isCoCartesianEdge_restrict h he

end ColourEmbedding

end SatakeTheory
