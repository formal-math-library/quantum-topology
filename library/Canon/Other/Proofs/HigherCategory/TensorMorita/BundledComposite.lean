import Canon.Other.Proofs.HigherCategory.TensorMorita.Bundled
import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition

/-!
# Composites of finite bimodule categories
-/

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C D E : FiniteTensorCat.{w, v, u} k}

/-- A finite bimodule category `P` is the relative Deligne tensor product bimodule of two others,
their composite: its underlying linear category corepresents balanced right exact bilinear
functors, by a balanced functor which commutes up to coherent isomorphism with the two outer
actions, so that these are the ones that functoriality of the product in each factor gives.


-/
def FiniteBimoduleCat.IsComposite (M : FiniteBimoduleCat.{w, v, u} k C.carrier D.carrier)
    (N : FiniteBimoduleCat.{w, v, u} k D.carrier E.carrier)
    (P : FiniteBimoduleCat.{w, v, u} k C.carrier E.carrier) : Prop :=
  IsBimoduleComposite k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier

end Canon
