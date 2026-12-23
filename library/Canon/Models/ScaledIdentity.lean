import Mathlib.Algebra.Field.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.NatIso

universe w v u

namespace ScaledIdentity

open CategoryTheory

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]

/-- Multiplication by a nonzero scalar `c`, `c • 𝟙 X` on each object `X`, as a natural
isomorphism of the identity functor; its inverse is multiplication by `c⁻¹`.
See more: none printed; our model, serving qt-def-bigroupoid-of-calabi-yau-objects.
-/
def scaledIdIso (c : K) (hc : c ≠ 0) : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun X =>
      { hom := c • 𝟙 X
        inv := c⁻¹ • 𝟙 X
        hom_inv_id := by simp [smul_smul, hc]
        inv_hom_id := by simp [smul_smul, hc] })
    (fun f => by
      simp only [Functor.id_map, Functor.id_obj, Linear.comp_smul, Linear.smul_comp,
        Category.comp_id, Category.id_comp])

/-- The component of `scaledIdIso c hc` at `X` is `c • 𝟙 X`.
See more: none printed; our model, serving qt-def-bigroupoid-of-calabi-yau-objects.
-/
theorem scaledIdIso_hom_app (c : K) (hc : c ≠ 0) (X : C) :
    (scaledIdIso c hc).hom.app X = c • 𝟙 X :=
  rfl

/-- The component of the inverse of `scaledIdIso c hc` at `X` is `c⁻¹ • 𝟙 X`.
See more: none printed; our model, serving qt-def-bigroupoid-of-calabi-yau-objects.
-/
theorem scaledIdIso_inv_app (c : K) (hc : c ≠ 0) (X : C) :
    (scaledIdIso c hc).inv.app X = c⁻¹ • 𝟙 X :=
  rfl

end ScaledIdentity
