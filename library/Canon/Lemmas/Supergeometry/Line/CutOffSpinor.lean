import Canon.Lemmas.Supergeometry.Line.IntervalSpinors
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A spinor that is not harmonic

## Main results

* `Supermanifold.exists_cutOffSpinor`: there is an odd function on the line that is the odd
  coordinate near time zero and zero near time one.
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace Supermanifold

open LineFamily (productCoords)

theorem IsMultipleAt.restrict {M : Supermanifold.{0}} {U V V' : Opens M.space} {a : M.functions U}
    {θ : M.functions V'} {y : M.space} {r : ℝ} (h : IsMultipleAt a θ y r) (hV : V ≤ U)
    (hy : y ∈ V) : IsMultipleAt (M.restrict hV a) θ y r := by
  obtain ⟨W, h₁, h₂, hW, e⟩ := h
  refine ⟨W ⊓ V, inf_le_right, inf_le_left.trans h₂, ⟨hW, hy⟩, ?_⟩
  have e' := congrArg (M.restrict (inf_le_left : W ⊓ V ≤ W)) e
  rw [map_smul, M.restrict_restrict, M.restrict_restrict] at e'
  rwa [M.restrict_restrict]

/-- There is an odd function on the line that is the odd coordinate at times less than `1 / 3` and
zero at times greater than `2 / 3`. -/
theorem exists_cutOffSpinor : ∃ b ∈ pointObject.total.oddFunctions ⊤,
    (∀ y, lineTime (W := (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) y < 1 / 3 →
      IsMultipleAt b (productCoords (p := 0) 0 ⊤).coords.odd y 1) ∧
    ∀ y, 2 / 3 < lineTime (W := (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) y →
      IsMultipleAt b (productCoords (p := 0) 0 ⊤).coords.odd y 0 := by
  let W := overOpens (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))
  let F (x : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.smoothTransition (2 - 3 * x (Fin.last 0))
  have hF (x : EuclideanSpace ℝ (Fin 1)) : ContDiffAt ℝ ∞ F x := by
    refine Real.smoothTransition.contDiff.contDiffAt.comp x (contDiffAt_const.sub
      (contDiffAt_const.mul ?_))
    exact (EuclideanSpace.proj (Fin.last 0) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contDiffAt
  let f : smoothFunctions (openImage (⊤ : Opens W)) :=
    ⟨fun x => F x.1, mem_smoothFunctions fun x _ => hF x⟩
  have key (V : Opens W) (r : ℝ) (hV : ∀ x ∈ V, F x.1 = r) (y : W) (hy : y ∈ V) :
      IsMultipleAt (M := pointObject.total) (timesOdd (W := W) f)
        (productCoords (p := 0) 0 ⊤).coords.odd y r := by
    refine ⟨V, le_top, le_top, hy, Subtype.ext (funext ?_)⟩
    rintro ⟨_, x, hx, rfl⟩
    change algebraMap ℝ _ (F x.1) * ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ) =
      r • ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ)
    rw [← Algebra.smul_def, hV x hx]
  refine ⟨timesOdd (W := W) f, parity_timesOdd (W := W) f, fun y hy => ?_, fun y hy => ?_⟩
  · refine key ⟨{x | lineTime (W := ⊤) x < 1 / 3}, isOpen_lt continuous_lineTime continuous_const⟩ 1
      (fun x hx => Real.smoothTransition.one_of_one_le ?_) y hy
    have : x.1 (Fin.last 0) < 1 / 3 := hx
    linarith
  · refine key ⟨{x | 2 / 3 < lineTime (W := ⊤) x}, isOpen_lt continuous_const continuous_lineTime⟩ 0
      (fun x hx => Real.smoothTransition.zero_of_nonpos ?_) y hy
    have : 2 / 3 < x.1 (Fin.last 0) := hx
    linarith

end Supermanifold

end
