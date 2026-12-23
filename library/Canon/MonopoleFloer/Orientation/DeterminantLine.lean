/-
Orientations of the determinant line of a linear operator.
-/
import Canon.InstantonFloer.Framing

/-!
# Orientations of determinant lines

The determinant line of a linear operator `D` whose kernel and cokernel have finite dimension is
`det (ker D) ⊗ det (coker D)^*`.  A framing of `D` consists of finitely many unknowns and equations
that make `D` invertible.  It orients the line, and two framings orient it in the same way if their
relative sign is one.

## Main definitions

* `Supplements.OperatorOrientation D U0 T0 Q0`: the orientations of the determinant line of `D`.
* `Supplements.OperatorOrientation.ofFraming`: the orientation that a framing gives.
* `Supplements.OperatorOrientation.framing`: one of the framings that give an orientation.
-/

open SingularInstanton (Border relSign)

noncomputable section

namespace Supplements

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- **The orientations of the determinant line** `det (ker D) ⊗ det (coker D)^*` of the linear
operator `D` from the space `U0` to the space `T0`.  A framing of `D` adds unknowns in `T0` and
equations in `Q0` that make `D` invertible.  It orients the line, and two framings orient it in the
same way if their relative sign is one.  These classes of framings are the two rays of that line, by
`Supplements.OperatorOrientation.exists_equiv_ray_isInducedBy`.

See more: standard textbooks
Convention: a linear `D` with a framing has two orientations if `Q0` contains 0 and is closed under sign; so has every Fredholm operator of normed spaces, `Q0` being the continuous linear forms. Without framings there is no orientation, even if the line exists; for `D` not linear the formula is kept. -/
def OperatorOrientation (D : U → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ)) : Type _ :=
  Quot fun f g : {f : Border U T // f.IsFraming D U0 T0 Q0} => relSign D U0 T0 Q0 f g = 1

namespace OperatorOrientation

variable {D : U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}

/-- The orientation that the framing `f` gives. -/
def ofFraming {f : Border U T} (hf : f.IsFraming D U0 T0 Q0) : OperatorOrientation D U0 T0 Q0 :=
  Quot.mk _ ⟨f, hf⟩

variable (o : OperatorOrientation D U0 T0 Q0)

/-- One of the framings that give the orientation `o`. -/
def framing : Border U T :=
  (Quot.out o).1

/-- It is a framing. -/
theorem isFraming_framing : o.framing.IsFraming D U0 T0 Q0 :=
  (Quot.out o).2

/-- It gives the orientation `o`. -/
@[simp]
theorem ofFraming_framing : ofFraming o.isFraming_framing = o :=
  Quot.out_eq o

end OperatorOrientation

end Supplements
