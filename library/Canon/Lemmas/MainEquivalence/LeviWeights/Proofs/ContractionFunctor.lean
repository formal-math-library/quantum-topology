import Canon.Lemmas.MainEquivalence.LeviWeights.GroupContraction
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.PairActions

/-!
# The contraction of trivial torsors

Let an affine group `P` contract onto a subgroup `M`. The action of the affine line on `P` and the
central one-parameter group of `M` give an action of the quotient of the affine line by scaling on
trivial torsors of `P`. The parameter `1` acts as the identity and `0` as the projection to `M`, and
on torsors of `M` the action is the twist by the one-parameter group.

## Main definitions

* `SatakeTheory.MainEquivalence.scaledLine`: the affine line with scaling.
* `SatakeTheory.MainEquivalence.contractionFunctor`: the action on trivial torsors.
* `SatakeTheory.MainEquivalence.centralTwistFunctor`: the twist of trivial torsors.

## Main results

* `SatakeTheory.MainEquivalence.lineSection_one`, `SatakeTheory.MainEquivalence.lineSection_zero`: the
  action of constant parameters.
* `SatakeTheory.MainEquivalence.contractionFunctor_comp`: the action on torsors of `M`.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- Morphisms of prestacks in groupoids agree if their functors do. -/
theorem basedFunctor_ext {X Y : ClassicalPrestack k} {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F
  cases h
  rfl

variable (k) in
/-- The affine line with the action of the multiplicative group by scaling. -/
def scaledLine : ActedFunctor (affineGroupFunctor k (AddMonoidAlgebra k ℤ)) where
  space := forget (CommAlgCat.{u} k)
  act R :=
    { toFun := fun (u : Points k (AddMonoidAlgebra k ℤ) R) (s : R) => coordinate u * s
      map_one' := funext fun (s : R) => (congrArg (· * s) coordinate_one).trans (one_mul s)
      map_mul' := fun (u v : Points k (AddMonoidAlgebra k ℤ) R) => funext fun (s : R) =>
        (congrArg (· * s) (coordinate_mul u v)).trans (mul_assoc _ _ _) }
  natural {R _} f (u : Points k (AddMonoidAlgebra k ℤ) R) (s : R) := map_mul f.hom (coordinate u) s

section Constant

variable (K : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- Forgetting the automorphisms of trivial torsors. -/
def toTrivial : (classifying K).toBasedCategory ⥤ᵇ
    (classifying (affineGroupFunctor k k)).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map f := ⟨f.base, 1, rfl⟩
  map_id _ := rfl
  map_comp _ g := ActedFunctor.QuotientPoint.Hom.ext rfl ((mul_one _).symm.trans
    (congrArg (_ * ·) (map_one ((affineGroupFunctor k k).map g.base).hom).symm))
  w := rfl

/-- A constant point of the scaled line. -/
def linePoint (c : k) : (classifying (affineGroupFunctor k k)).toBasedCategory ⥤ᵇ
    (quotient (scaledLine k)).toBasedCategory where
  obj a := ⟨a.base, algebraMap k a.base c⟩
  map {_ b} f := ⟨f.base, 1, (congrFun ((scaledLine k).act b.base).map_one _).trans
    (f.base.hom.commutes c)⟩
  map_id _ := rfl
  map_comp _ g := ActedFunctor.QuotientPoint.Hom.ext rfl ((mul_one _).symm.trans (congrArg (_ * ·)
    (map_one ((affineGroupFunctor k (AddMonoidAlgebra k ℤ)).map g.base).hom).symm))
  w := rfl

/-- Trivial torsors with a constant point of the scaled line. -/
def lineSection (c : k) : (classifying K).toBasedCategory ⥤ᵇ
    (quotient (withFactor (scaledLine k) K)).toBasedCategory where
  obj a := ⟨a.base, algebraMap k a.base c⟩
  map f := ⟨f.base, (1, f.elem), ((linePoint c).map ((toTrivial K).map f)).act_map⟩
  map_id _ := rfl
  map_comp f g := ActedFunctor.QuotientPoint.Hom.ext rfl (Prod.ext
    (congrArg (fun t => t.elem) ((linePoint c).map_comp ((toTrivial K).map f)
      ((toTrivial K).map g))) rfl)
  w := rfl

theorem lineSection_fst (c : k) :
    (lineSection K c).comp (withFactorFst (scaledLine k) K) = (toTrivial K).comp (linePoint c) :=
  rfl

theorem lineSection_snd (c : k) :
    (lineSection K c).comp (withFactorSnd (scaledLine k) K) = BasedFunctor.id _ :=
  rfl

end Constant

section Contraction

variable {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]

variable (k C) in
/-- Pairs of a trivial torsor of the multiplicative group and one of the group of `C`. -/
abbrev torsorPairs : ClassicalPrestack k :=
  quotient (withFactor (ActedFunctor.point (affineGroupFunctor k (AddMonoidAlgebra k ℤ)))
    (affineGroupFunctor k C))

/-- The twist of trivial torsors by a central one-parameter group. -/
def centralTwistFunctor {z : C →ₐc[k] AddMonoidAlgebra k ℤ} (hz : IsCentralCocharacter z) :
    (torsorPairs k C).toBasedCategory ⥤ᵇ
      (classifying (affineGroupFunctor k C)).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map {_ b} f := ⟨f.base, twistElement (R := b.base) z f.elem.1 f.elem.2, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl <|
    (mul_one _).trans (map_one (pointsPrecomp z a.base))
  map_comp {_ _ c} _ g := ActedFunctor.QuotientPoint.Hom.ext rfl <|
    (hz.twistElement_mul (R := c.base) _ _ _ _).trans (congrArg (_ * ·)
      (pointsMap_twistElement z g.base _ _).symm)
  w := rfl

/-- The pair of trivial torsors under a point of the scaled line and a trivial torsor, along a
homomorphism given on functions. -/
def linePairFunctor (π : C →ₐc[k] B) :
    (quotient (withFactor (scaledLine k) (affineGroupFunctor k B))).toBasedCategory ⥤ᵇ
      (torsorPairs k C).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map {_ b} f := ⟨f.base, (f.elem.1, pointsPrecomp π b.base f.elem.2), rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl
    (Prod.ext rfl (map_one (pointsPrecomp π a.base)))
  map_comp {_ _ c} _ g := ActedFunctor.QuotientPoint.Hom.ext rfl
    (Prod.ext rfl (map_mul (pointsPrecomp π c.base) g.elem.2 _))
  w := rfl

theorem linePairFunctor_fst (π : C →ₐc[k] B) : (linePairFunctor π).comp (withFactorFst _ _) =
    (withFactorFst _ _).comp (scaledLine k).projection :=
  rfl

theorem linePairFunctor_snd (π : C →ₐc[k] B) : (linePairFunctor π).comp (withFactorSnd _ _) =
    (withFactorSnd _ _).comp (classifyingFunctor π) :=
  rfl

variable {ι : B →ₐc[k] C} {π : C →ₐc[k] B} {z : C →ₐc[k] AddMonoidAlgebra k ℤ}
  (c : GroupContraction ι π z)

/-- The action of the scaled line on trivial torsors. -/
def contractionFunctor :
    (quotient (withFactor (scaledLine k) (affineGroupFunctor k B))).toBasedCategory ⥤ᵇ
      (classifying (affineGroupFunctor k B)).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map {a b} f := ⟨f.base, c.elem (R := b.base) (f.base.hom a.point) f.elem.1 f.elem.2, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl (c.elem_one_one (R := a.base) _)
  map_comp {a b c'} f g := ActedFunctor.QuotientPoint.Hom.ext rfl <| by
    have hb : g.base.hom b.point = coordinate (pointsMap k _ g.base.hom f.elem.1) *
        g.base.hom (f.base.hom a.point) :=
      (congrArg g.base.hom f.act_map.symm).trans (map_mul g.base.hom _ _)
    refine (c.elem_mul (R := c'.base) _ _ _ _ _).trans ?_
    exact congrArg₂ (· * ·) (congrArg (c.elem (R := c'.base) · _ _) hb.symm)
      (c.pointsMap_elem g.base _ _ _).symm
  w := rfl

/-- **The parameter `1` acts as the identity.** -/
theorem lineSection_one :
    (lineSection (affineGroupFunctor k B) 1).comp (contractionFunctor c) = BasedFunctor.id _ := by
  refine basedFunctor_ext (CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq
    (ActedFunctor.QuotientPoint.Hom.ext rfl ?_))
  have h : f.base.hom (algebraMap k a.base 1) = 1 := by rw [map_one, map_one]
  exact (congrArg (c.elem (R := b.base) · _ _) h).trans (c.elem_one (R := b.base) _)

/-- **The parameter `0` acts as the projection** onto the subgroup. -/
theorem lineSection_zero :
    (lineSection (affineGroupFunctor k B) 0).comp (contractionFunctor c) =
      (classifyingFunctor π).comp (classifyingFunctor ι) := by
  refine basedFunctor_ext (CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq
    (ActedFunctor.QuotientPoint.Hom.ext rfl ?_))
  have h : f.base.hom (algebraMap k a.base 0) = 0 := by rw [map_zero, map_zero]
  exact (congrArg (c.elem (R := b.base) · _ _) h).trans (c.elem_zero (R := b.base) _)

/-- **On torsors of the subgroup** the action is the twist by the one-parameter group. -/
theorem contractionFunctor_comp :
    (contractionFunctor c).comp (classifyingFunctor π) =
      (linePairFunctor π).comp (centralTwistFunctor c.central) :=
  basedFunctor_ext (CategoryTheory.Functor.hext (fun _ => rfl) fun _ b _ => heq_of_eq
    (ActedFunctor.QuotientPoint.Hom.ext rfl (c.pointsPrecomp_elem (R := b.base) _ _ _)))

end Contraction

end SatakeTheory.MainEquivalence

end
