/-
The sign of a continuation at complex linear limits.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Signs

/-!
# The sign of a continuation at complex linear limits

The linearised monopole equations on a four-manifold which leads from one datum to another are
oriented for all limits at the ends, also for complex linear ones.  There the orientation is the
complex one, up to one sign for all such limits and all metrics.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.IsPairI`: the complex structure of pairs in the frames
  of a metric.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsComplexSign`: the sign of a continuation.
-/

open MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

/-- The map `A` of the pairs of class `L²_1` is the complex structure of pairs, in the orthonormal
frames of the metric `G`. -/
def SpincBundle.IsPairI (S : SpincBundle T) (G : T.Metric)
    (A : S.pairs.jets →L[ℝ] S.pairs.jets) : Prop :=
  ∀ u, (fun x => matrixMap (G.toFun x) (S.pairs.jetValue (A u) x)) =ᵐ[T.volume]
    fun x => pairI (matrixMap (G.toFun x) (S.pairs.jetValue u x))

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {S : SpincBundle T}
  {N N' : CountedDatum}

/-- The orientations of `W` are `η` times the complex ones if the limits are complex linear. -/
def SpincBundle.Continuation.IsComplexSign (W : S.Continuation N N') (η : ℤˣ) : Prop :=
  ∃ (ρ : ∀ k, (slices N N' k).metric.FormTerm) (o : FormSigns T)
    (σ : W.NormalSigns (fun _ => 0) parity (endSigns N N') ρ o),
    W.signs = (σ.areClassSigns isRegular_slices (orientations N N') parity_eq).signSystem
      isRegular_slices ∧
    ∀ (x : ∀ k, (slices N N' k).ComplexTerm) (G : T.Metric) A, S.IsPairI G A →
      IsMultiple η (W.operators (fun k => .inr (x k)) G)
        (complexSigns A (pairI.compLpL 2 T.volume)) (σ.sign (fun k => .inr (x k)) G)

end FurtherProofs.MonopoleKnot
