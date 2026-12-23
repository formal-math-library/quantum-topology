/-
The zeros of a path of spinors in the letters of sections of a line bundle.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.SpinorFlow.BrokenFollows

/-!
# The zeros of paths of pairs

## Main result

* `SeibergWitten.SpinorFlow.countsZeros_alphaPath`: the parts `α` of a path of pairs have their
  zeros in the set where they are small, and the two-form of the zeros counts them.
-/

open EmbeddedContact Manifold MonopoleFloer Set SeibergWitten.LargeField
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {c : (ℂ → ℝ × Y) → ℤ}

/-- **The zeros of a path of pairs** are counted by their two-form. -/
theorem countsZeros_alphaPath (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hz : IsSmoothFamily z)
    (hτ : IsWindingForm he u v z τ) (hc : IsCountingForm (smallSet he u v z) c τ) :
    CountsZeros v (direction he u) (fun q => alphaPath he u v z q.1 q.2) (smallSet he u v z) c where
  continuous := (isSmoothFunctionFamily_alphaPath hdir hv hz).continuous
  imQ_mul q := imQ_mul_alphaPart (hv1 _) (hn _)
  mem_of_eq_zero q hq := by
    rw [smallSet, mem_setOf_eq, hq]
    norm_num
  hasWinding D φ₀ hD hDZ hφ₀ := by
    obtain ⟨c', -, hc', h⟩ := hτ.exists_isDiscCount hdir hn hv hv1 hz
    have h1 : c D = c' D := by
      exact_mod_cast (hc.eq_integral D hD hDZ).trans (hc'.eq_integral D hD hDZ).symm
    rw [h1]
    exact h D φ₀ hD hDZ hφ₀

end SeibergWitten.SpinorFlow
