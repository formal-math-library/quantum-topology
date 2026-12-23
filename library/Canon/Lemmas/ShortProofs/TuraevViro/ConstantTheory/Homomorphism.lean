/-
The constant symmetric monoidal homomorphism at the unit category of the Deligne product.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Braiding
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.ChiEquivalence
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Coherence
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Natural

/-!
# The constant homomorphism at the unit category

For every symmetric monoidal bicategory `M` the homomorphism to the finite semisimple linear
categories with value the unit category on objects and the identity on 1-cells is symmetric
monoidal, with the left unitor `1 ⊠ 1 ↦ 1` as comparison.  All its cells are identities at the
pure tensors of the object `1`, so all its axioms hold.

* `ShortProofs.TuraevViroConstant.constHom`: this homomorphism.
-/

universe w₁ v₁ u₁ v u

open CategoryTheory Bicategory TensorCat
open BordismPresentation.DeligneUnit

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ShortProofs.TuraevViroConstant

variable (k : Type) [Field k] [IsAlgClosed k] (M : SymMonBicat.{w₁, v₁, u₁})

/-- The constant symmetric monoidal homomorphism at the unit category. -/
def constHom : SymmetricMonoidalHomomorphism M (sumStructure.{v, u} k).toSymMonBicat where
  toPseudofunctor := constPseudofunctor k M
  χ := constChi k M
  ι := Bicategory.Equivalence.id (unitCat.{v, u} k)
  ω _ _ _ := constOmegaCell k
  ω_naturality := constOmega_natural k
  γ _ := constGammaCell k
  γ_naturality := constGamma_natural k
  δ _ := constDeltaCell k
  δ_naturality := constDelta_natural k
  hta1 := const_hta1 k
  hta2 := const_hta2 k
  u _ _ := constBraidCell k
  u_naturality := constBraid_natural k
  bha1 := const_bha1 k
  bha2 := const_bha2 k
  sha1 := const_sha1 k

end ShortProofs.TuraevViroConstant
