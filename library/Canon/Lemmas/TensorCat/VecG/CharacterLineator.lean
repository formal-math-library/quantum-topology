import Canon.Lemmas.PrTensor.TwistedIdHom
import Canon.Lemmas.TensorCat.VecG.TwistedIdentity
import Mathlib.Analysis.Complex.Basic

/-!
# Lineators twisted by a character

A character of `G` gives the identity functor of `Vec_G^ω`, acting on itself, a second structure
of module functor.

* `TensorCat.VecG.twistedLineator ω χ`: this structure.
-/

noncomputable section

namespace TensorCat.VecG

open CategoryTheory MonoidalCategory groupCohomology

variable {G : Type} [Group G] (ω : mulCocycles₃ G ℂˣ) (χ : G →* ℂˣ)

/-- The action of a character is a monoidal natural transformation. -/
theorem isMonoidal_characterIso : NatTrans.IsMonoidal (VecG.characterIso ω χ).hom where
  unit := (Category.id_comp _).trans (VecG.characterIso_hom_app_unit ω χ)
  tensor X Y := (Category.id_comp _).trans
    ((VecG.characterIso_hom_app_tensor ω χ X Y).trans (Category.comp_id _).symm)

/-- The identity functor of graded vector spaces with lineators twisted by `χ`. -/
@[instance_reducible]
def twistedLineator : (𝟭 (VecG ℂ ω)).LeftLinear (VecG ℂ ω) :=
  @PrTensorLemmas.leftLinearIdTwist (VecG ℂ ω) _ _ (VecG.characterIso ω χ)
    (isMonoidal_characterIso ω χ)

end TensorCat.VecG

end
