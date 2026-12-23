import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanLiftsBijective
import Canon.Lemmas.LanglandsSpectral.SL.RelativeSections

/-!
# The prestack of horizontal sections

Let `S` be a prestack and `q : E ⟶ S × X_dR` a left fibration of prestacks.  The horizontal
sections of `q` are the points of `S` with a section of `q` over `X_dR`.  Over the Ran space one has
the points of `S` with a finite subset of the curve and a section near it.

## Main definitions

* `MainEquivalence.sections z g q`: sections over a family `z` of the pullback of `q` along `g`.
* `MainEquivalence.horizontalSections X q`, `MainEquivalence.ranSections X q`: the two cases.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k]

section

variable {T Γ Y E : Prestack k} (z : Γ ⟶ T) (g : Γ ⟶ Y) (q : E ⟶ Y)
  (hq : SSet.leftFibrations (Prestack.Hom.points q))

/-- The points of a prestack form a quasicategory. -/
theorem quasicategory_points (T : Prestack k) : SSet.Quasicategory T.points :=
  have := animatedAlgebras.quasicategory k
  quasicategory_of_leftFibrations T.property

/-- The sections over the family `z` of the pullback of `q` along `g`. -/
def sections : Prestack k :=
  ⟨Over.mk ((relativeSections (Prestack.Hom.points z) (Prestack.Hom.points g)
      (Prestack.Hom.points q)).hom ≫ T.proj),
    have := quasicategory_points T
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
      (relativeSections.leftFibrations_hom hq) T.property⟩

/-- The point of the base of a section. -/
def sectionsBase : sections z g q hq ⟶ T :=
  ObjectProperty.homMk (Over.homMk (relativeSections (Prestack.Hom.points z)
    (Prestack.Hom.points g) (Prestack.Hom.points q)).hom rfl)

/-- Sections form a left fibration over the base. -/
theorem leftFibrations_sectionsBase :
    SSet.leftFibrations (Prestack.Hom.points (sectionsBase z g q hq)) :=
  have := quasicategory_points T
  relativeSections.leftFibrations_hom hq

end

variable (X : Over (Spec (CommRingCat.of k))) {S E : Prestack k}
  (q : E ⟶ Prestack.prod S (schemeDeRham X)) (hq : SSet.leftFibrations (Prestack.Hom.points q))

/-- The points of `S` with a section of `q` over the de Rham curve. -/
abbrev horizontalSections : Prestack k :=
  sections (Prestack.prod.fst S (schemeDeRham X)) (𝟙 _) q hq

/-- The point of `S` of a horizontal section. -/
abbrev horizontalBase : horizontalSections X q hq ⟶ S :=
  sectionsBase (Prestack.prod.fst S (schemeDeRham X)) (𝟙 _) q hq

/-- The finite subsets with a point in their graphs, times `S`, over the finite subsets. -/
abbrev incidenceBase (S : Prestack k) :
    Prestack.prod S ((functorDeRham k).obj (markedInGraphs X).toFunctor) ⟶
      Prestack.prod S (Prestack.ranSpace X) :=
  (timesDeRham S).map ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst)

/-- The points of `S` with a finite subset of the curve and a section of `q` near it. -/
abbrev ranSections : Prestack k :=
  sections (incidenceBase X S) (incidenceTimes X S) q hq

/-- The point of `S` and the finite subset of a section near it. -/
abbrev ranSectionsBase : ranSections X q hq ⟶ Prestack.prod S (Prestack.ranSpace X) :=
  sectionsBase (incidenceBase X S) (incidenceTimes X S) q hq

end MainEquivalence

end
