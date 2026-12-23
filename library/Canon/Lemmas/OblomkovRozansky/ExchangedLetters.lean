/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Export.FiniteType.StrandInclusion
import Canon.Lemmas.Braid.Mirror
import Canon.Lemmas.Braid.Stabilisation
import Canon.OblomkovRozansky.BraidComplex

/-!
# The homology of a braid with its letters exchanged

If the letter `σ_i` of a braid stands for the negative crossing instead of the positive one, the
homology of the braid becomes that of the mirrored braid.

## Main definitions

* `OblomkovRozansky.exchangedHypercohomology`

## Main results

* `OblomkovRozansky.mirror_strandInclusion_mul`: the mirror image of a stabilised braid.
-/

noncomputable section

open Braid

namespace OblomkovRozansky

/-- The homology of a braid whose letter `σ_i` stands for the negative crossing, defined on pp. 68
and 78, and whose letter `σ_i⁻¹` stands for the positive one: that of the mirrored braid. -/
abbrev exchangedHypercohomology {n : ℕ} (β : BraidGroup n) (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    ModuleCat ℂ :=
  braidHypercohomology (BraidGroup.mirror n β) k q t ε

/-- The mirror image of a stabilised braid is the mirrored braid stabilised with the other sign. -/
theorem mirror_strandInclusion_mul (n : ℕ) (β : BraidGroup n) (i : Fin (n + 1 - 1)) (s : Bool) :
    BraidGroup.mirror (n + 1) (Export.strandInclusion n β *
        if s then BraidGroup.σ i else (BraidGroup.σ i)⁻¹) =
      Export.strandInclusion n (BraidGroup.mirror n β) *
        if !s then BraidGroup.σ i else (BraidGroup.σ i)⁻¹ := by
  have h : (BraidGroup.mirror (n + 1)).comp (BraidGroup.inclSucc n) =
      (BraidGroup.inclSucc n).comp (BraidGroup.mirror n) :=
    BraidGroup.hom_ext fun j => by simp
  have h' : BraidGroup.mirror (n + 1) (Export.strandInclusion n β) =
      Export.strandInclusion n (BraidGroup.mirror n β) := DFunLike.congr_fun h β
  rw [map_mul, h']
  cases s <;> simp

end OblomkovRozansky

end
