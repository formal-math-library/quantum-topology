import Canon.Other.Proofs.HigherCategory.TensorMorita.Bundled
import Canon.Other.Proofs.Lemmas.Category.FGModuleCat.Finite

/-!
# Vector spaces as a finite tensor category

The category of finite-dimensional vector spaces, bundled as a finite tensor category.
-/

namespace Canon

universe w

variable (k : Type w) [Field k]

/-- Finite-dimensional vector spaces as a finite tensor category: the unit object of the Morita
3-category. -/
noncomputable def FiniteTensorCat.vect : FiniteTensorCat.{w, w, w + 1} k where
  carrier := FGModuleCat.{w} k
  rigid := FGModuleCat.rigidCategory k

end Canon
