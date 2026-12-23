/-
Linear combinations of closed two-forms.
-/
import Canon.SeibergWitten.Count

/-!
# Linear combinations of closed two-forms
-/

open scoped Manifold ContDiff
open Set MeasureTheory Manifold Matrix

noncomputable section

namespace SeibergWitten

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {k : ℕ}
  {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- A combination `s • η + t • η'` of two closed two-forms of class `L²_k` is a closed two-form
of class `L²_k`. -/
theorem smul_add_smul_mem_closedTwoForms (s t : ℝ) (h : η ∈ closedTwoForms he k)
    (h' : η' ∈ closedTwoForms he k) : s • η + t • η' ∈ closedTwoForms he k := by
  refine ⟨fun i j => ((h.1 i j).const_smul s).add ((h'.1 i j).const_smul t), fun w hw hc => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 w hw hc
  obtain ⟨h1', h2'⟩ := h'.2 w hw hc
  have h0 : (fun x => ∑ i : Fin 3, frameDeriv e i w x *
      (s • η + t • η') x ![e (i + 1) x, e (i + 2) x]) = fun x =>
      s * (∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x]) +
        t * ∑ i : Fin 3, frameDeriv e i w x * η' x ![e (i + 1) x, e (i + 2) x] := by
    funext x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change frameDeriv e i w x * (s * η x ![e (i + 1) x, e (i + 2) x] +
      t * η' x ![e (i + 1) x, e (i + 2) x]) = _
    ring
  rw [h0]
  exact ⟨(h1.const_mul s).add (h1'.const_mul t),
    by rw [integral_add (h1.const_mul s) (h1'.const_mul t), integral_const_mul,
      integral_const_mul, h2, h2', mul_zero, mul_zero, add_zero]⟩

/-- The difference of two closed two-forms of class `L²_k` is a closed two-form of class
`L²_k`. -/
theorem sub_mem_closedTwoForms (h : η ∈ closedTwoForms he k) (h' : η' ∈ closedTwoForms he k) :
    η - η' ∈ closedTwoForms he k := by
  have h1 : η - η' = (1 : ℝ) • η + (-1 : ℝ) • η' := by
    funext x
    ext v
    simp [sub_eq_add_neg]
  rw [h1]
  exact smul_add_smul_mem_closedTwoForms 1 (-1) h h'

end General

end SeibergWitten
