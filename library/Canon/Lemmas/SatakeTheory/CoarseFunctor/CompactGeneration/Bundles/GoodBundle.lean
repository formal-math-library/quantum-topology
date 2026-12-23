import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EvaluationBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EvaluationConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.FrameTrace

/-!
# The vector bundles that generate

Over a family of torsors with a frame, the tensor powers of the sections of an associated bundle on
a divisor are twisted by multiples of a closed form and of the trace of the frame.

## Main definitions

* `SatakeTheory.CoarseFunctor.GoodBundle`: the twisted tensor powers.
-/

noncomputable section

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)

namespace SatakeTheory.CoarseFunctor

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R} {a : ℕ}
  {m : ℤ} {v : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- The multiple of exponent `i` of a closed form minus `2 l` times the trace of a frame. -/
def goodForm (hv : T.IsFrame c m v) (χ : closedForms R (Atiyah T)) (i : ℤ) (l : ℕ) :
    closedForms R (Atiyah T) :=
  i • χ - (2 * l) • frameTrace hv

/-- The tensor powers of the sections on a divisor, twisted by the form of a frame. -/
abbrev GoodBundle (hv : T.IsFrame c m v) (χ : closedForms R (Atiyah T)) (I : Ideal C.A₀) (i : ℤ)
    (l j : ℕ) : Type u :=
  Twist (goodForm hv χ i l) (TensorPower R (Atiyah T) (EvalModule T.P₀ c I) j)

/-- **They are vector bundles.** -/
theorem GoodBundle.finite_projective (hc : FDComod.IsComatrix (k := k) c) (hv : T.IsFrame c m v)
    (χ : closedForms R (Atiyah T)) (I : Ideal C.A₀) [Module.Finite k (C.A₀ ⧸ I)] (i : ℤ)
    (l j : ℕ) :
    Module.Finite R (GoodBundle hv χ I i l j) ∧ Module.Projective R (GoodBundle hv χ I i l j) := by
  obtain ⟨_, _⟩ := EvalModule.finite_projective T.P₀ hc I
  obtain ⟨_, _⟩ := finite_projective_tensorPower R (Atiyah T) (EvalModule T.P₀ c I) j
  exact ⟨inferInstance, inferInstance⟩

end SatakeTheory.CoarseFunctor
