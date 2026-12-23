import Canon.Other.Proofs.Category.NegligibleQuotient
import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical

/-!
# The braiding and twist of the quotient by negligible morphisms

When `C` is braided, the classes of its braiding make `NegligibleQuotient C` braided; when `C` is
ribbon, the classes of its twist make the quotient ribbon. The pivotal structure of a ribbon
category is spherical, so it has such a quotient.
-/

open CategoryTheory MonoidalCategory

namespace Canon.NegligibleQuotient

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C] [IsSpherical C]
  [BraidedCategory C]

/-- The braiding of `C/J` is the class of that of `C`.

-/
instance instBraidedCategory : BraidedCategory (NegligibleQuotient C) where
  braiding X Y := (functor C).mapIso (β_ X.as Y.as)
  braiding_naturality_right := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ ⟨f⟩
    exact congrArg (functor C).map (BraidedCategory.braiding_naturality_right X f)
  braiding_naturality_left := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩ ⟨Z⟩
    exact congrArg (functor C).map (BraidedCategory.braiding_naturality_left f Z)
  hexagon_forward := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    exact congrArg (functor C).map (BraidedCategory.hexagon_forward X Y Z)
  hexagon_reverse := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    exact congrArg (functor C).map (BraidedCategory.hexagon_reverse X Y Z)

variable [RibbonCategory C]

/-- The twist of `C/J` is the class of that of `C`.

-/
instance instRibbonCategory : RibbonCategory (NegligibleQuotient C) where
  twist X := (functor C).mapIso (RibbonCategory.twist X.as)
  twist_naturality := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
    exact congrArg (functor C).map (RibbonCategory.twist_naturality f)
  twist_tensor := by
    rintro ⟨X⟩ ⟨Y⟩
    exact (congrArg (functor C).map (RibbonCategory.twist_tensor X Y)).trans
      (congrArg (functor C).map (by rw [MonoidalCategory.tensorHom_def]))
  twist_rightDual X := congrArg (functor C).map (RibbonCategory.twist_rightDual X.as)

end Canon.NegligibleQuotient
