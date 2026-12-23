import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedFamily
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Products of families of finite subsets with a common point

The families of finite subsets of a curve that contain a point `x` have finite products: the product
of two families is their union and the empty product is the set `{x}`.  All subsets that contain `x`
are a commutative monoid for the union.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.cartesianMonoidalCategory`: the products.
* `SatakeTheory.CoarseFunctor.FramedFamily.monObjAll`,
  `SatakeTheory.CoarseFunctor.FramedFamily.isCommMonObj_all`: the commutative monoid.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : (Prestack.algebraPoints X).sections}

/-- The point alone is terminal. -/
def isTerminalPoint : IsTerminal (point x) :=
  .ofUniqueHom toPoint fun _ _ => rfl

/-- The union of two families is their product. -/
def isLimitExtend (A B : FramedFamily x) :
    IsLimit (BinaryFan.mk (A.forget B.obj)
      (ObjectProperty.homMk SubsetFamily.union.snd : A.extend B.obj ⟶ B)) :=
  BinaryFan.isLimitMk (fun s => ObjectProperty.homMk (SubsetFamily.union.lift s.fst.hom s.snd.hom))
    (fun _ => rfl) (fun _ => rfl) fun s m h₁ h₂ => by
      rw [← h₁, ← h₂]
      rfl

/-- Families of subsets with a common point have finite products. -/
instance cartesianMonoidalCategory : CartesianMonoidalCategory (FramedFamily x) :=
  .ofChosenFiniteProducts ⟨_, isTerminalPoint⟩ fun A B => ⟨_, isLimitExtend A B⟩

instance braidedCategory : BraidedCategory (FramedFamily x) :=
  .ofCartesianMonoidalCategory

/-- The finite subsets that contain a point are a monoid for the union. -/
instance monObjAll : MonObj (all x) where
  one := toAll _
  mul := toAll _
  one_mul := by
    refine ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_)
    ext R n
    exact Subtype.ext (Subtype.ext (Set.union_eq_self_of_subset_left
      (Set.singleton_subset_iff.2 n.2.2)))
  mul_one := by
    refine ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_)
    ext R n
    exact Subtype.ext (Subtype.ext (Set.union_eq_self_of_subset_right
      (Set.singleton_subset_iff.2 n.1.2)))
  mul_assoc := by
    refine ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_)
    ext R n
    exact Subtype.ext (Subtype.ext (Set.union_assoc _ _ _))

/-- The union is commutative. -/
instance isCommMonObj_all : IsCommMonObj (all x) where
  mul_comm := by
    refine ObjectProperty.hom_ext _ (SubsetFamily.Hom.ext ?_)
    ext R n
    exact Subtype.ext (Subtype.ext (Set.union_comm _ _))

end SatakeTheory.CoarseFunctor.FramedFamily

end
