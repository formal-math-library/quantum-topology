/-
Images of idempotents in a multitensor category.
-/
import Canon.Lemmas.TensorCat.LocallyFinite
import Mathlib.CategoryTheory.Limits.Shapes.Images

/-!
# Images of idempotents in a multitensor category

A multitensor category is abelian, so every morphism has an image, and the image of an
idempotent `p : X ⟶ X` is a direct summand of `X`: the inclusion of the image followed by the
projection onto it is the identity.

* `TensorCat.IsMultitensor.hasImages`: a multitensor category has images.
* `TensorCat.IsMultitensor.image_ι_comp_factorThruImage`: the image of an idempotent is a
  retract.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A multitensor category has images. -/
theorem IsMultitensor.hasImages [IsMultitensor k C] : HasImages C :=
  letI := IsLocallyFinite.toAbelian k C
  inferInstance

variable {C}

/-- In a multitensor category the inclusion of the image of an idempotent, followed by the
projection onto the image, is the identity of the image. -/
theorem IsMultitensor.image_ι_comp_factorThruImage [IsMultitensor k C] [HasImages C] {X : C}
    (p : X ⟶ X) (hp : p ≫ p = p) : image.ι p ≫ factorThruImage p = 𝟙 (image p) := by
  let := IsLocallyFinite.toAbelian k C
  rw [← cancel_mono (image.ι p), Category.assoc, image.fac, Category.id_comp,
    ← cancel_epi (factorThruImage p), image.fac_assoc, image.fac, hp]

end TensorCat
