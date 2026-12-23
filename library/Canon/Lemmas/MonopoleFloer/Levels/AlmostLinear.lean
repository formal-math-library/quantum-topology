/-
Turned monopole equations over a slice are almost complex linear where the spinor is parallel.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ChangedPartners
import Canon.Lemmas.MonopoleFloer.Levels.TurnedFamilies
import Canon.Lemmas.SeibergWitten.VortexSurface.LinearParts

/-!
# Turned equations that are almost complex linear

Where the spinor of a pair is nearly parallel to the unit field `v`, the part of order zero of the
linearised monopole equations is almost complex linear. This stays true if the one-forms are turned
from `v` to another unit field `w`, with one bound for a family of metrics.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isAlmostLinear`
-/

open Manifold MonopoleFloer SeibergWitten SeibergWitten.LargeField SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **Turned equations are almost complex linear** off `L` if the spinor is nearly parallel to the
unit field `v` there. -/
theorem exists_forall_isAlmostLinear {v w : V → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => v p.1 p.2)
    (hw : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => w p.1 p.2)
    {S : Set V} (h : ∀ s ∈ S, ∀ y, 0 < 1 + w s y ⬝ᵥ v s y) (hS : IsCompact S) : ∃ C : ℝ, ∀ s ∈ S,
      ∀ {L : Set Y} {m ε : ℝ} {n : Y → Fin 3 → ℝ} {a φ : Y → ℍ[ℝ]}
        {K T T' : C(Y, SpinorPair →L[ℝ] SpinorPair)},
      (∀ y ∉ L, n y ⬝ᵥ n y = 1 ∧ v s y ⬝ᵥ v s y = 1 ∧ w s y ⬝ᵥ w s y = 1) →
      (∀ y ∉ L, ∀ p, K y p = ε • VortexSurface.turnPair (w s y) (n y) p) → ε ^ 2 = 1 →
      (∀ y p, T y p = fieldTerm 1 (n y) (a y) (φ y) p) →
      (∀ y ∉ L, ‖betaPart (v s y) (n y) (φ y)‖ ≤ m) →
      (∀ y, T' y = (P.datum s).turnedPart (v s) (w s) T 1 y) →
      IsAlmostLinear K L (2 * (m + C)) T' := by
  obtain ⟨C, hC⟩ := P.exists_norm_turnedPart_sub_le hS hv hw h
  refine ⟨C, fun s hs L m ε n a φ K T T' h1 hK hε hT hm hT' y hy p => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h1 y hy
  refine (norm_add_comp_comp_le h4 h2 (norm_turnPath (h s hs y) (r := 1) (by simp))
    (turnPath_mul_imQ h3 h4) hε (hK y hy) (C := C) (s := 1) (a := a y) (φ := φ y) (fun p => ?_)
      p).trans ?_
  · rw [hT']
    exact hC s hs 1 y (hT y) p
  · gcongr
    exact hm y hy

end FurtherProofs.MonopoleKnot.DataPath
