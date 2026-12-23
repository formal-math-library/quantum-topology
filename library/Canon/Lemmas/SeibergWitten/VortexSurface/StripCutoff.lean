/-
Functions that cut off the edges of a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSizes

/-!
# Cut-off functions for the edges of a wide strip

For each component of a wide strip we choose a function that cuts off its edges. It depends on the
numbers of this component alone.

## Main definition

* `SeibergWitten.VortexSurface.StripSize.cutoff`: the functions.

## Main results

* `SeibergWitten.VortexSurface.StripSize.isEdgeCutoff_cutoff`: they cut off the edges.
* `SeibergWitten.VortexSurface.StripSize.cutoff_eq`: components with the same numbers have the same
  function.
-/

open FloerAnalysis

noncomputable section

namespace SeibergWitten.VortexSurface.StripSize

variable {g : ℕ} (Z : StripSize g)

/-- Functions that cut off the edges of the strip, one for each component. -/
def cutoff (i : Fin g) : ℝ → ℝ :=
  Classical.epsilon fun f => IsEdgeCutoff (fun _ : Fin 1 => Z.p₁ i) (fun _ => Z.q i) fun _ => f

variable {Z}

/-- **The chosen functions cut off the edges** if this is possible. -/
theorem isEdgeCutoff_cutoff (h : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) :
    IsEdgeCutoff Z.p₁ Z.q Z.cutoff := by
  obtain ⟨η, hη⟩ := h
  have h1 (i : Fin g) : IsEdgeCutoff (fun _ : Fin 1 => Z.p₁ i) (fun _ => Z.q i)
      fun _ => Z.cutoff i :=
    Classical.epsilon_spec (p := fun f => IsEdgeCutoff (fun _ : Fin 1 => Z.p₁ i) (fun _ => Z.q i)
      fun _ => f) ⟨η i, fun _ => hη.contDiff i, fun _ => hη.mem_Icc i, hη.eq_one, hη.eq_zero⟩
  exact ⟨fun i => (h1 i).contDiff 0, fun i => (h1 i).mem_Icc 0, fun {i} _ => (h1 i).eq_one (j := 0),
    fun {i} _ => (h1 i).eq_zero (j := 0)⟩

/-- Components with the same numbers have the same function. -/
theorem cutoff_eq {i j : Fin g} (h : Z.p₁ i = Z.p₁ j) (h' : Z.q i = Z.q j) :
    Z.cutoff i = Z.cutoff j := by
  rw [cutoff, cutoff, h, h']

end SeibergWitten.VortexSurface.StripSize
