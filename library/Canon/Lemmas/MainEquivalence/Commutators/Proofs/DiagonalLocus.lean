import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.MainEquivalence.Commutators.DiagonalPairs
import Canon.Lemmas.SatakeTheory.Existence.AgreementLocus
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleLabels

/-!
# The diagonal of a curve as a locus

The diagonal of a separated scheme is the locus of the pairs of equal points, which is cut out, with
the pairs of disjoint points as the complementary locus.  The second point of the pairs with a given
second point is constant.

## Main definitions and results

* `SatakeTheory.MainEquivalence.doublePoints X`: the pairs of equal points.
* `SatakeTheory.MainEquivalence.cutOut_offDiagonal`, `SatakeTheory.MainEquivalence.coversLocus_diagonal`
* `SatakeTheory.MainEquivalence.exists_withSecond_comp_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement ClassicalLanglands SemiCartesianMonoidalCategory
open LanglandsTheory (deRhamMap_comp_eq)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- The pairs of equal points. -/
abbrev doublePoints : (pointsStack X (Labels.{u} 0)).toBasedCategory ⥤ᵇ
    (pointsStack X (Labels.{u} 1)).toBasedCategory :=
  pointsStackMap X fun _ => ⟨0⟩

/-- Maps of points are those of the pairs. -/
theorem bijective_doublePoints_map (a b : (pointsStack X (Labels.{u} 0)).obj) :
    Function.Bijective ((doublePoints X).map : (a ⟶ b) → _) :=
  ⟨fun _ _ h => Subtype.ext (congrArg (pointsStack X (Labels.{u} 1)).p.map h), fun f =>
    ⟨⟨f.1, funext fun ⟨i⟩ => Subsingleton.elim (α := Fin 1) 0 i ▸ congrFun f.2 ⟨0⟩⟩, rfl⟩⟩

/-- **The diagonal** is the locus of the pairs of equal points. -/
theorem coversLocus_diagonal : CoversLocus (doublePoints X)
    {a : (pointsStack X (Labels.{u} 1)).obj | a.2 ⟨0⟩ = a.2 ⟨1⟩} where
  mem _ _ := rfl
  exists_smooth a ha _ p := ⟨⟨a.1, fun _ => a.2 ⟨0⟩⟩, CategoryOfElements.homMk _ _ (𝟙 a.1)
    ((Functor.map_id_apply _ _ _).trans (funext fun ⟨i⟩ => by
      refine Fin.cases rfl (fun j => ?_) i
      rw [Subsingleton.elim (α := Fin 1) j 0]
      exact ha.symm)), RingHom.Smooth.id _, p, rfl⟩

/-- **The pairs of disjoint points** are complementary to the diagonal. -/
theorem cutOut_offDiagonal [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    LanglandsTheory.Kashiwara.CutOut (pointsStack X (Labels.{u} 1))
      {a : (pointsStack X (Labels.{u} 1)).obj | a.2 ⟨0⟩ = a.2 ⟨1⟩} (offDiagonal X) :=
  cutOut_agree (W := pointsStack X (Labels.{u} 1)) (x := fun a => a.2 ⟨0⟩) (y := fun a => a.2 ⟨1⟩)
    (fun φ => congrFun φ.2 _) fun φ => congrFun φ.2 _

variable (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

/-- The given point over all algebras. -/
def pointOverBase : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
    (pointsStack X (Labels.{u} 0)).toBasedCategory where
  obj (R : CommAlgCat.{u} k) := ⟨R, fun _ => toUnit (testScheme R) ≫ z⟩
  map φ := ⟨φ, funext fun _ => comp_toUnit_assoc (testHom φ) z⟩
  w := rfl

/-- **The second point** of the pairs with a given second point is constant. -/
theorem exists_withSecond_comp_eq : ∃ ζ : point k ⟶ tuplesDeRham X (Labels.{u} 0),
    (ClassicalPrestack.deRhamMap (withSecond z) ≫ stackTuples X (Labels.{u} 1)) ≫
      (tuplesDiagonal X fun _ => ⟨1⟩) = toPoint _ ≫ ζ := by
  obtain ⟨p⟩ := LanglandsTheory.nonempty_pointToBase k
  refine ⟨p ≫ ClassicalPrestack.deRhamMap (pointOverBase z) ≫ stackTuples X (Labels.{u} 0), ?_⟩
  have h : ClassicalPrestack.deRhamMap (schemePrestack X).toFinal = toPoint _ ≫ p :=
    LanglandsTheory.hom_deRham_base_ext _ _
  rw [Category.assoc, ← Tori.pointsStackMap_stackTuples, ← Category.assoc,
    ← Category.assoc (toPoint _), ← h, ← Category.assoc]
  exact congrArg (· ≫ _) ((deRhamMap_comp_eq _ _).trans (deRhamMap_comp_eq _ _).symm)

end SatakeTheory.MainEquivalence

end
