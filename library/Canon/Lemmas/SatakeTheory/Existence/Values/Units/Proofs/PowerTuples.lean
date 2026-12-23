import Canon.LanglandsStatement.Hecke.Stack
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.SchemeRestriction
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.PowerDiagonals

/-!
# Crystals on tuples of points and on powers of a curve

The tuples of points of a scheme are the points of its power, and those of the diagonal of two
labels are the tuples where these agree.  So crystals on tuples are those on the power.

## Main definitions and results

* `SatakeTheory.powerTuples`: the tuple of a point of the power.
* `SatakeTheory.isEquivalence_hoPullback_powerTuples`: crystals on tuples.
* `SatakeTheory.coversLocus_diagonalPoints`: the points of a diagonal.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsTheory SSet InfinityCat
open AlgebraicGeometry.BeilinsonDrinfeld
open LanglandsTheory.CrystalPoint (schemePrestack)

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (I : Type u) [Finite I]

/-- The tuple of the coordinates of a point of the power, for all algebras. -/
def powerTupleHom : (Scheme.schemePoints (CommRingCat.of k)).obj (power X I) ⟶
    (algSpec (CommRingCat.of k)).rightOp ⋙ markedPoints X I where
  app _ := ↾fun x i => coord x i
  naturality _ _ f :=
    ConcreteCategory.hom_ext _ _ fun x => funext fun i => coord_comp (testHom f) x i

/-- Points of the power are tuples of points. -/
theorem isIso_powerTupleHom : IsIso (powerTupleHom X I) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun _ => (isIso_iff_bijective _).2
    ⟨fun _ _ h => power_hom_ext fun i => congrFun h i, fun x =>
      ⟨tuple x, funext fun i => coord_tuple _ i⟩⟩

/-- **The tuple of a point of the power.** -/
@[reducible] def powerTuples : (schemePrestack (power X I)).toBasedCategory ⥤ᵇ
    (pointsStack X I).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap (powerTupleHom X I)

/-- Crystals on isomorphic functors of points are equivalent. -/
theorem isEquivalence_hoPullback_ofFunctorMap [CharZero k] {F F' : CommAlgCat.{u} k ⥤ Type u}
    (α : F ≅ F') : (hoPullback (ClassicalPrestack.ofFunctorMap α.hom)).IsEquivalence := by
  have h {F F' : CommAlgCat.{u} k ⥤ Type u} (α : F ≅ F') :
      hoPullback (ClassicalPrestack.ofFunctorMap α.inv) ⋙
        hoPullback (ClassicalPrestack.ofFunctorMap α.hom) = 𝟭 _ :=
    (hoPullback_comp _ _).trans (hoPullback_eq_id (congrArg
      (fun α => (ClassicalPrestack.ofFunctorMap α).toFunctor) α.hom_inv_id))
  exact (CategoryTheory.Equivalence.mk _ (hoPullback (ClassicalPrestack.ofFunctorMap α.inv))
    (eqToIso (h α.symm).symm) (eqToIso (h α))).isEquivalence_functor

/-- **Crystals on tuples are those on the power.** -/
theorem isEquivalence_hoPullback_powerTuples [CharZero k] :
    (hoPullback (powerTuples X I)).IsEquivalence :=
  have := isIso_powerTupleHom X I
  isEquivalence_hoPullback_ofFunctorMap (asIso (powerTupleHom X I))

variable {X I} {i j : I} (hij : i ≠ j)

/-- The points of a diagonal, in the power. -/
@[reducible] def diagonalPoints : (schemePrestack (power X {l // l ≠ j})).toBasedCategory ⥤ᵇ
    (schemePrestack (power X I)).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap
    ((Scheme.schemePoints (CommRingCat.of k)).map (powerDiagonal X hij))

/-- **The points of a diagonal** are those of the power with two equal coordinates. -/
theorem coversLocus_diagonalPoints :
    CoversLocus (diagonalPoints (X := X) hij) {z | coord z.2 i = coord z.2 j} where
  mem b _ := coord_comp_powerDiagonal hij b.2
  exists_smooth a ha _ p := by
    let b : (schemePrestack (power X {l // l ≠ j})).obj :=
      ⟨a.1, (show testScheme a.1 ⟶ power X I from a.2) ≫ powerMap X Subtype.val⟩
    refine ⟨b, CategoryOfElements.homMk _ _ (𝟙 a.1) ((Functor.map_id_apply _ _ _).trans
      (comp_powerMap_comp_powerDiagonal hij ha).symm), RingHom.Smooth.id _, p, rfl⟩

/-- Maps of points of a diagonal are those in the power. -/
theorem bijective_map_diagonalPoints (a b : (schemePrestack (power X {l // l ≠ j})).obj) :
    Function.Bijective ((diagonalPoints (X := X) hij).map : (a ⟶ b) → _) := by
  have : Mono (powerDiagonal X hij) := mono_of_mono_fac (powerDiagonal_comp_powerMap hij)
  refine ⟨fun f g h => CategoryOfElements.ext _ _ _ (congrArg (fun φ => φ.1) h), fun φ =>
    ⟨CategoryOfElements.homMk _ _ φ.1 ((cancel_mono (powerDiagonal X hij)).1 ?_),
      CategoryOfElements.ext _ _ _ rfl⟩⟩
  exact (Category.assoc (testHom φ.1) a.2 (powerDiagonal X hij)).trans φ.2

end SatakeTheory

end
