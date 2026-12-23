/-
The graded category of a twisted extension.
-/
import Canon.TensorCat.Picard.LiftedExtension

/-!
# The graded category of a twisted extension

A braided `G`-crossed extension with its associativity constraint multiplied by a cocycle
(`TensorCat.LiftedExtension.cocycleTwist`) has as its monoidal category the twist of the graded
monoidal category of the extension (`TensorCat.Grading.Twist`).

## Main results

* `SharedLemmasB.TwistedExtensions.twist_eq`
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology

noncomputable section

namespace SharedLemmasB.TwistedExtensions

universe w v u t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

open Classical in
/-- The linear monoidal category of the twist of an extension is the twist of the graded linear
monoidal category of the extension. -/
theorem twist_eq (E : LiftedExtension L) (ω : G → G → G → kˣ) (hω : IsNormalizedMulCocycle₃ ω) :
    haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
    haveI := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
    E.extension.total.crossed.grading.Twist ω hω.1 =
      ⟨(E.cocycleTwist ω hω).extension.total.carrier, inferInstance, inferInstance, inferInstance,
        inferInstance⟩ :=
  rfl

/-- The grading stays as it is. -/
theorem component_eq (E : LiftedExtension L) (ω : G → G → G → kˣ)
    (hω : IsNormalizedMulCocycle₃ ω) :
    (E.cocycleTwist ω hω).extension.total.crossed.grading.component =
      E.extension.total.crossed.grading.component :=
  rfl

end SharedLemmasB.TwistedExtensions
