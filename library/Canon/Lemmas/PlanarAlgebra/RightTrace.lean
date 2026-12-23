/-
The right trace and the normalised trace of a planar algebra in terms of the closure of tangles.
-/
import Canon.PlanarAlgebra.RightTrace

/-!
# The right trace and the closure of tangles

The right trace and the normalised trace of `Canon.PlanarAlgebra.RightTrace` are the partition
function of the closure `PlanarAlgebraB.TangleB.closure` and the function
`PlanarAlgebraB.Presentation.trace`; the lemmas about these two apply to them.
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u} {K : Type w} {P : ℕ → Type v}

/-- Closing all the strings around the right is the operation `TangleB.closure`, as
functions. -/
theorem TangleB.closureRight_eq {s : Bool} (k : ℕ) :
    (TangleB.closureRight k : TangleB L s k k → TangleB L s 0 0) = TangleB.closure k :=
  funext (TangleB.closureRight_eq_closure k)

section CommRing

variable [CommRing K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The right trace of the image of a combination of tangles is the partition function of its
closure. -/
theorem Presentation.rightTrace_toFun_eq_closure (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false k k)) :
    Φ.rightTrace k (Φ.toFun k y) =
      Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closure k) y) := by
  rw [Presentation.rightTrace_toFun, TangleB.closureRight_eq]

/-- The right trace of the image of a tangle is the partition function of its closure. -/
theorem Presentation.rightTrace_toFun_of (Φ : Presentation K L P incl) (k : ℕ)
    (T : TangleB L false k k) :
    Φ.rightTrace k (Φ.toFun k (MonoidAlgebra.of K _ T)) =
      Φ.partitionFunction false (MonoidAlgebra.of K _ (TangleB.closure k T)) := by
  rw [Presentation.rightTrace_toFun_eq_closure, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomain_single]
  rfl

end CommRing

section Field

variable [Field K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The normalised trace is the function `Presentation.trace`. -/
theorem Presentation.normalizedTrace_eq_trace (Φ : Presentation K L P incl) (k : ℕ) (x : P k) :
    Φ.normalizedTrace k x = Φ.trace k x := by
  unfold Presentation.normalizedTrace Presentation.trace Presentation.rightTrace
  rw [TangleB.closureRight_eq]

end Field

end PlanarAlgebraB
