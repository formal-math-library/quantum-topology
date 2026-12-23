import Canon.Lemmas.PrTensor.InternalHomAction
import Canon.Published3.ModuleCategory.InternalHomComparison

/-!
# The comparison maps of internal Homs, by a right adjoint

Let a monoidal category `A` act on a category `N`, and let `R` be right adjoint to the action on an
object `d` of `N`.  The values of `R` are internal Homs out of `d`.  For these the official
comparison maps `Published3.internalHomComparison` are the maps
`PrTensorLemmas.actionHomComparison`.

## Main definition

* `Published3.Links.internalHomOfAdjunction`: the internal Homs given by a right adjoint.

## Main result

* `Published3.Links.internalHomComparison_internalHomOfAdjunction`: the comparison maps agree.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace Published3.Links

variable {A : Type*} [Category A] [MonoidalCategory A] {N : Type*} [Category N]
  [MonoidalLeftAction A N] {d : N} {R : N ⥤ A} (adj : (curriedAction A N).flip.obj d ⊣ R)

/-- The values of a right adjoint of the action on `d` are internal Homs out of `d`. -/
def internalHomOfAdjunction (n : N) : TensorCat.InternalHom A d n where
  obj := R.obj n
  homEquiv Z := adj.homEquiv Z n
  homEquiv_naturality := adj.homEquiv_naturality_left

/-- The comparison map of the internal Homs given by a right adjoint of the action on `d` is the
adjunct of the evaluation acted on by `b`. -/
theorem internalHomComparison_internalHomOfAdjunction (b : A) (n : N) :
    internalHomComparison (internalHomOfAdjunction adj) b n =
      PrTensorLemmas.actionHomComparison adj b n := by
  have h : (internalHomOfAdjunction adj n).ev = PrTensorLemmas.actionEval adj n := by
    change (adj.homEquiv (R.obj n) n).symm (𝟙 _) = _
    rw [adj.homEquiv_counit]
    simp [PrTensorLemmas.actionEval]
  rw [internalHomComparison, TensorCat.Ostrik.tau, h]
  rfl

end Published3.Links
