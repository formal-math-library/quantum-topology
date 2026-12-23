import Canon.Other.Proofs.Category.Center.QuantumDouble
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory

/-!
# Identity 1-morphisms of the Morita 4-category of braided tensor categories

A braided tensor category is a central algebra from itself to itself, by its braiding and by the
inverse of its braiding.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal

namespace Canon

universe w v u

variable {k : Type w} [CommRing k]

section

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The functor into the centre by the braiding is braided. -/
noncomputable instance DrinfeldCenter.ofBraidedBraided : (DrinfeldCenter.ofBraided A).Braided where
  braided X Y := by
    apply DrinfeldCenter.hom_ext
    exact (Category.id_comp (β_ X Y).hom).trans (Category.comp_id _).symm

end

/-- The identity of a braided tensor category `A` in the Morita 4-category: `A` as an
`A`-`A`-central algebra, `A` acting by the braiding and its reverse by the inverse braiding.


-/
noncomputable def CentralAlgebra.id (A : BraidedTensorCat.{w, v, u} k) : CentralAlgebra A A where
  toTensorCat := A.toTensorCat
  central :=
    { left := DrinfeldCenter.ofBraided A.carrier
      right := DrinfeldCenter.ofBraidedInv A.carrier
      right_braided := fun x y => by
        apply DrinfeldCenter.hom_ext
        exact (Category.id_comp (β_ y x).inv).trans (Category.comp_id _).symm
      centralize := fun a b => DrinfeldCenter.hom_ext (β_ a b).hom_inv_id
      left_additive := inferInstanceAs (𝟭 A.carrier).Additive
      left_linear := inferInstanceAs ((𝟭 A.carrier).Linear k)
      left_preservesColimits := inferInstanceAs (PreservesColimitsOfSize.{v, v} (𝟭 A.carrier))
      right_additive := inferInstanceAs (𝟭 A.carrier).Additive
      right_linear := inferInstanceAs ((𝟭 A.carrier).Linear k)
      right_preservesColimits := inferInstanceAs (PreservesColimitsOfSize.{v, v} (𝟭 A.carrier)) }

end Canon
