import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Deformation

/-!
# The inclusion into the extension by the odd objects

The objects coming from `B` lie in the extension, so `B` is a full subcategory of it.

## Main definitions

* `Canon.OddAmbient.Coefficients.inclExtension`
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

namespace Coefficients

variable {A : OddAmbient B} (K : A.Coefficients)

/-- The functor from `B` to the extension. -/
def inclExtension : B ⥤ K.Extension :=
  A.inExtension.lift A.incl fun b => A.inExtension_of_even (A.even_prop_obj b)

instance : K.inclExtension.Faithful :=
  inferInstanceAs (A.inExtension.lift A.incl _).Faithful

instance : K.inclExtension.Full :=
  inferInstanceAs (A.inExtension.lift A.incl _).Full

instance : K.inclExtension.Additive where
  map_add := K.hom_ext (Functor.map_add A.incl)

instance : K.inclExtension.Linear ℂ where
  map_smul f r := K.hom_ext (Functor.Linear.map_smul (F := A.incl) f r)

end Coefficients

end OddAmbient

end Canon

end
