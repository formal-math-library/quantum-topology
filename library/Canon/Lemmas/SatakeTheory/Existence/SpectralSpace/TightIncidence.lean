import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Space
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.TightPairs

/-!
# Tight incidences

The tight incidences over the tuples form a full simplicial subset of all incidences, and each has a
class of labels.  An edge of incidences gives a map of the ordinary algebras of components, and one
of their reductions, over which the pairs lie.

## Main definitions

* `SatakeTheory.tightIncidences X`: the tight incidences.
* `SatakeTheory.classOfTight X`: their classes of labels.
* `SatakeTheory.pairRing`: the reduction from the ring of components under an incidence to the ring of
  its pair.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The chains of incident pairs of the incidences. -/
abbrev incidentChains :
    (operationIncidence X).left ⟶ nerve (operationIncidenceProperty X).FullSubcategory :=
  pullback.snd _ _

/-- The incidences have the chains of tuples of their pairs. -/
theorem incidentChains_tuple : incidentChains X ≫ nerveMap ((operationIncidenceProperty X).ι ⋙
      NatTrans.mapElements (operationPairTuple X)) = (operationIncidence X).hom ≫ tupleNerve X :=
  (pullback.lift_snd _ _ _).symm

/-- The algebras of the incidences. -/
abbrev incidenceAlgebras : (operationIncidence X).left ⟶ animatedAlgebras k :=
  (operationIncidence X).hom ≫ operationTuples.toAlgebras X

/-- The algebras of chains of operations with algebras. -/
theorem reducedChains_algebras : reducedChains (k := k) ≫ nerveMap (CategoryTheory.Prod.snd
    FactorisationOperation.{u + 1} (CommAlgCat.{u} k)) =
      snd _ _ ≫ animatedAlgebras.reducedPiZero k := by
  have h : operationChains (k := k) ≫ nerveMap (CategoryTheory.Prod.snd
    FactorisationOperation.{u + 1} (CommAlgCat.{u} k)) = snd _ _ := rfl
  rw [reducedChains, Category.assoc, h, whiskerLeft_snd]

/-- The algebras of the pairs are the reduced algebras of components. -/
theorem incidentChains_algebras :
    incidentChains X ≫ nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X) ⋙ CategoryTheory.Prod.snd _ _) =
        incidenceAlgebras X ≫ animatedAlgebras.reducedPiZero k := by
  have h : (operationIncidence X).hom ≫ (operationTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  have h' : incidentChains X ≫ nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X)) =
        (operationIncidence X).hom ≫ (operationTuples X).hom ≫ reducedChains := by
    rw [← Category.assoc, h]
    exact pullback.condition.symm
  have e : nerveMap ((operationIncidenceProperty X).ι ⋙ CategoryOfElements.π
      (operationPairFunctor X) ⋙ CategoryTheory.Prod.snd _ _) =
    nerveMap ((operationIncidenceProperty X).ι ⋙ CategoryOfElements.π (operationPairFunctor X)) ≫
      nerveMap (CategoryTheory.Prod.snd FactorisationOperation.{u + 1} (CommAlgCat.{u} k)) := rfl
  rw [e, ← Category.assoc, h']
  simp only [Category.assoc, reducedChains_algebras]

variable {X}

/-- The pair of an incidence. -/
abbrev incidentPair (z : (operationIncidence X).left _⦋0⦌) : (operationPairFunctor X).Elements :=
  (nerveEquiv ((incidentChains X).app _ z)).obj

/-- The map of pairs of an edge of incidences. -/
abbrev incidentMap {z z' : (operationIncidence X).left _⦋0⦌} (ε : SSet.Edge z z') :
    incidentPair z ⟶ incidentPair z' :=
  (nerve.homEquiv (ε.map (incidentChains X))).hom

variable (X) in
/-- The tight incidences. -/
def tightIncidences : (operationIncidence X).left.Subcomplex :=
  fullSubcomplex _ {z | IsTight X (incidentPair z)}

variable (X) in
/-- The chains of tight pairs of the tight incidences. -/
def tightChains : (tightIncidences X : SSet.{u + 1}) ⟶ nerve (IsTight X).FullSubcategory :=
  toNerveFull.{u, u + 1} (IsTight X)
    ((tightIncidences X).ι ≫ incidentChains X ≫ nerveMap (operationIncidenceProperty X).ι)
    fun z => (vertex_mem_fullSubcomplex_iff z.1).1 z.2

variable (X) in
/-- The classes of labels of the tight incidences. -/
def classOfTight [IsSeparated X.hom] : (tightIncidences X : SSet.{u + 1}) ⟶ (classesOver X).left :=
  pullback.lift ((tightIncidences X).ι ≫ (operationIncidence X).hom)
    (tightChains X ≫ nerveMap (tightClasses X)) (by
      rw [Category.assoc, ← incidentChains_tuple, Category.assoc]
      rfl)

/-- The class of a tight incidence lies over its tuple. -/
@[reassoc]
theorem classOfTight_hom [IsSeparated X.hom] :
    classOfTight X ≫ (classesOver X).hom = (tightIncidences X).ι ≫ (operationIncidence X).hom :=
  pullback.lift_fst _ _ _

/-- Maps to a nerve that agree have the same morphisms. -/
theorem homEquiv_map_eqToHom {C : Type*} [Category* C] {Z : SSet} {f g : Z ⟶ nerve C} (h : f = g)
    {z z' : Z _⦋0⦌} (ε : SSet.Edge z z') :
    nerve.homEquiv (ε.map f) ≫ eqToHom (congrArg (fun m : Z ⟶ nerve C => nerveEquiv (m.app _ z')) h)
      = eqToHom (congrArg (fun m : Z ⟶ nerve C => nerveEquiv (m.app _ z)) h) ≫
        nerve.homEquiv (ε.map g) := by
  subst h
  simp

/-- The reduction from the ring of components under an incidence to the ring of its pair. -/
def pairRing (z : (operationIncidence X).left _⦋0⦌) :
    pointRing (animatedAlgebras.piZero k) (incidenceAlgebras X) z ⟶ (incidentPair z).1.2 :=
  (CommAlgCat.toReduction k).app _ ≫ eqToHom (congrArg
    (fun m : (operationIncidence X).left ⟶ nerve (CommAlgCat.{u} k) => nerveEquiv (m.app _ z))
      (incidentChains_algebras X).symm)

/-- The reductions commute with the maps of an edge. -/
theorem pairRing_naturality {z z' : (operationIncidence X).left _⦋0⦌} (ε : SSet.Edge z z') :
    pointMap (animatedAlgebras.piZero k) (incidenceAlgebras X) ε ≫ pairRing z' =
      pairRing z ≫ (incidentMap ε).1.2 := by
  have h := (CommAlgCat.toReduction k).naturality
    (pointMap (animatedAlgebras.piZero k) (incidenceAlgebras X) ε)
  have h' := homEquiv_map_eqToHom (incidentChains_algebras X).symm ε
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (h'.trans ?_))
  · exact congrArg (· ≫ _) (homEquiv_map_nerveMap (CommAlgCat.nilradicalReduction k)
      (ε.map (incidenceAlgebras X ≫ animatedAlgebras.piZero k))).symm
  · exact congrArg (_ ≫ ·) (homEquiv_map_nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X) ⋙ CategoryTheory.Prod.snd _ _)
        (ε.map (incidentChains X)))

end SatakeTheory
