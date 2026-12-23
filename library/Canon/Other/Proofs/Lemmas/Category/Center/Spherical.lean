import Canon.Other.Proofs.Category.Center.Pivotal

/-!
# The Drinfeld centre of a spherical category is spherical
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

namespace DrinfeldCenter

/-- The centre of a spherical category is spherical. -/
instance [IsSpherical C] : IsSpherical (DrinfeldCenter C) where
  trace_eq {X} f := hom_ext <| by
    rw [catTrace_f, rightCatTrace_f]
    exact IsSpherical.trace_eq f.f

end DrinfeldCenter

end Canon
