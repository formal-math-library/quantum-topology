import Canon.Lemmas.InfinityCat.MappingFibrationPaths

/-!
# Lifts along composition with a map

Let `f : W ⟶ V` be a map over `S`.  Lifts along composition with `f`, from maps `N ⟶ V` over `S` to
maps `N ⟶ W`, are lifts along `f` of maps out of triples.

## Main definitions

* `InfinityCat.mappingFibration.curriedLifts f e`: the isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W V T : Over S} {f : W ⟶ V} {e : T ⟶ mappingFibration N V}

/-- The triples of a cylinder, without the parameter. -/
theorem cylinderTriple_fst {B T' Z : SSet.{u}} (q : T' ⟶ B) (z : Z ⟶ B) (A : SSet.{u}) :
    cylinderTriple q z A ≫ arrowTriplesMap (fst T' A) rfl z = fst _ A := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, arrowTriplesMap, triplesLift_point,
      ← Category.assoc _ (triplePoint _ _), cylinderTriple_point, lift_fst]
  · rw [Category.assoc, arrowTriplesMap, triplesLift_arrow, cylinderTriple_arrow]
  · rw [Category.assoc, arrowTriplesMap, triplesLift_end, cylinderTriple_end]

/-- The map out of triples of a constant cylinder. -/
theorem cylinderAdjunct_const (A : SSet.{u}) :
    cylinderAdjunct ((Over.homMk (fst _ _) rfl : cylinderOver T A ⟶ T) ≫ e) =
      fst _ _ ≫ adjunctMap e := by
  rw [cylinderAdjunct, adjunctMap_comp, ← Category.assoc]
  exact congrArg (· ≫ adjunctMap e) (cylinderTriple_fst T.hom N.hom A)

/-- A cylinder of lifts along composition with `f`, as a cylinder of maps. -/
abbrev cylinderLift {A : SSet.{u}} (x : T.left ⊗ A ⟶ (mappingFibration N W).left)
    (hx : x ≫ (postcomp N f).left = fst _ _ ≫ e.left) :
    cylinderOver T A ⟶ mappingFibration N W :=
  Over.homMk x (by
    refine (congrArg (x ≫ ·) (Over.w (postcomp N f)).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w e)))))

/-- The maps out of triples of lifts along composition with `f` are lifts along `f`. -/
theorem cylinderAdjunct_cylinderLift {A : SSet.{u}}
    (x : T.left ⊗ A ⟶ (mappingFibration N W).left)
    (hx : x ≫ (postcomp N f).left = fst _ _ ≫ e.left) :
    cylinderAdjunct (cylinderLift x hx) ≫ f.left = fst _ _ ≫ adjunctMap e :=
  (cylinderAdjunct_postcomp f (cylinderLift x hx) _ hx.symm).symm.trans (cylinderAdjunct_const A)

variable (f e) in
/-- Lifts along composition with `f`, as lifts along `f` of maps out of triples. -/
def curriedLifts : mapOver e.left (postcomp N f).left ⟶ mapOver (adjunctMap e) f.left where
  app _ := ↾fun h ↦ ⟨cylinderAdjunct (cylinderLift h.1 h.2), cylinderAdjunct_cylinderLift h.1 h.2⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext
    (cylinderAdjunct_comp (SSet.stdSimplex.map θ.unop) (cylinderLift h.1 h.2)
      (cylinderLift ((mapOver e.left (postcomp N f).left).map θ h).1
        ((mapOver e.left (postcomp N f).left).map θ h).2) rfl)

instance : IsIso (curriedLifts f e) := by
  suffices ∀ n, Function.Bijective ((curriedLifts f e).app n) from by
    have : ∀ n, IsIso ((curriedLifts f e).app n) := fun n ↦ (isIso_iff_bijective _).2 (this n)
    exact NatIso.isIso_of_isIso_app _
  refine fun n ↦ ⟨fun a b hab ↦ Subtype.ext (congrArg CommaMorphism.left
    (cylinderAdjunct_injective (congrArg Subtype.val hab))), fun g ↦ ?_⟩
  have hg : g.1 ≫ W.hom = fst _ _ ≫ arrowTriples.hom T.hom N.hom := by
    rw [← Over.w f, ← Category.assoc, g.2, Category.assoc, adjunctMap_hom]
  let c := cylinderOfAdjunct g.1 hg
  have hc : c ≫ postcomp N f = Over.homMk (fst _ _) rfl ≫ e :=
    cylinderAdjunct_injective ((cylinderAdjunct_postcomp f c _ rfl).trans
      ((congrArg (· ≫ f.left) (cylinderAdjunct_cylinderOfAdjunct g.1 hg)).trans
        (g.2.trans (cylinderAdjunct_const _).symm)))
  exact ⟨⟨c.left, congrArg CommaMorphism.left hc⟩,
    Subtype.ext (cylinderAdjunct_cylinderOfAdjunct g.1 hg)⟩

end InfinityCat.mappingFibration

end
