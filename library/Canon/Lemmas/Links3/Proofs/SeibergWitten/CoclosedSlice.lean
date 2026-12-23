import Canon.Lemmas.SeibergWitten.Invariance.Spaces
import Canon.Published3.SeibergWitten.LocalSlice

/-!
# Co-closed one-forms and the local slice

The configurations with co-closed one-form, `SeibergWitten.coclosedSlice`, are the official local
slice of the gauge action at a reducible configuration, where the spinor is zero.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory SeibergWitten

namespace Published3.Links.CoclosedSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The configurations with co-closed one-form are the official slice at the spinor zero, for every
vector field `u`. -/
theorem coclosedSlice_eq_localSlice (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) :
    coclosedSlice he = Published3.SeibergWitten.localSlice he u fun _ => 0 := by
  ext c
  rw [mem_coclosedSlice, Published3.SeibergWitten.localSlice, LinearMap.mem_ker]
  refine Iff.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_))
    Filter.Germ.coe_eq.symm
  change _ ↔ -2 * ∑ i, _ - (spinorInner (direction he u x) (c.1 x).1.1 0).im = 0
  simp [spinorInner, spinorSMul, Quaternion.re_zero]

end Published3.Links.CoclosedSlice
