/-
The closed two-form of the zeros of a path of spinors exists.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineForm

/-!
# Existence of the two-form of the zeros

The part `α` of a path of spinors is a section of a complex line bundle over `ℝ × Y`. So its zeros
are described by a two-form on `ℝ × Y`.

## Main result

* `SeibergWitten.LargeField.exists_isWindingForm`
-/

open scoped ContDiff Manifold
open Set Manifold FurtherProofs.MonopoleKnot

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}

/-- **The two-form of the zeros** of a path exists. Only the points where `v` is a unit vector
matter. -/
theorem exists_isWindingForm (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hz : MonopoleFloer.IsSmoothFamily z) :
    ∃ τ, IsWindingForm he u v z τ := by
  obtain ⟨τ, hτ⟩ := exists_boxForm_eq_windingForm (a := fun t => (z t).1) hdir hn hz.1 isOpen_univ
    (v := fun r => v r.2) (hv.comp contMDiff_snd).contMDiffOn
    (isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz).contMDiffOn
  exact ⟨τ, fun Φ q W hW => hτ Φ q W hW (mapsTo_univ _ _)⟩

end SeibergWitten.LargeField
