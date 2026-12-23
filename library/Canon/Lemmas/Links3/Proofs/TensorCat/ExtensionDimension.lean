import Canon.Bridge.Proofs.CraneYetter.Category
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.TwistRatio
import Canon.TensorCat.QuantumDimension

/-!
# The dimensions of the simple objects of a minimal modular extension

The dimension of a simple object of a minimal modular extension is the real part of its quantum
dimension for the twist of the extension.

## Main results

* `dimension_eq`: the two dimensions agree.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.Links.ExtensionDimension

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- **The dimension of a simple object** is the real part of its quantum dimension. -/
theorem dimension_eq (M : Canon.MinimalModularExtension B) (s : Canon.SimpleClass M.carrier) :
    letI := M.ribbon
    M.dimension s = (quantumDimension ℂ (otherTwist M.carrier) s.rep).re := by
  let := M.ribbon
  rw [quantumDimension, if_pos (isRibbon_otherTwist M.carrier)]
  exact congrArg Complex.re (CraneYetter.Bridge.qdim_eq_ribbonScalarDim (fun _ => rfl) s.rep)

end Published3.Links.ExtensionDimension
