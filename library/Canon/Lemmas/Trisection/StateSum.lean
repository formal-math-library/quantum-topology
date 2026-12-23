/-
The sum of a trisection datum for arbitrary elements on the curves.
-/
import Canon.Trisection.Code

/-!
# The state sum of a trisection datum

The trisection bracket puts the cotraces of three Hopf algebras on the curves of a datum.  It is a
value of a sum that is multilinear in the elements on the curves and makes sense for all of them;
proofs compute with it.

* `Trisection.Code.stateSum D P Q R ΛA ΛB ΛC`: the sum.
* `Trisection.Code.bracket_eq_stateSum`: at the cotraces it is the bracket.
-/

open Coalgebra WithConv

namespace Trisection.Code

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C] {g : ℕ}

/-- The sum that gives the trisection bracket of the datum `D`, with any elements `ΛA`, `ΛB`, `ΛC`
of the three algebras in place of the cotraces. -/
noncomputable def stateSum (D : Code g) (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) (ΛA : A) (ΛB : B) (ΛC : C) : k :=
  ∑ a : Fin D.numAB → Fin (Module.finrank k A),
    ∑ b : Fin D.numBC → Fin (Module.finrank k B),
      ∑ c : Fin D.numCA → Fin (Module.finrank k C),
        (∏ i, ((D.curveA i).map (Sum.elim
            (fun x => toConv ((Module.finBasis k A).coord (a x)))
            (fun z => toConv (R (signMap k (D.signCA z) (Module.finBasis k C (c z))))))).prod
          ΛA) *
        (∏ i, ((D.curveB i).map (Sum.elim
            (fun x => toConv (P (signMap k (D.signAB x) (Module.finBasis k A (a x)))))
            (fun y => toConv ((Module.finBasis k B).coord (b y))))).prod ΛB) *
        ∏ i, ((D.curveC i).map (Sum.elim
            (fun y => toConv (Q (signMap k (D.signBC y) (Module.finBasis k B (b y)))))
            (fun z => toConv ((Module.finBasis k C).coord (c z))))).prod ΛC

/-- The trisection bracket is the sum with the cotraces on the curves. -/
theorem bracket_eq_stateSum (D : Code g) (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) :
    D.bracket P Q R =
      D.stateSum P Q R (Hopf.regularElement k A) (Hopf.regularElement k B)
        (Hopf.regularElement k C) :=
  rfl

end Trisection.Code
