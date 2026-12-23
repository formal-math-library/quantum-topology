/-
Fields of the plug with thinner and thinner handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field

/-!
# Thin handles

The curves of a Heegaard diagram are the boundary condition of holomorphic discs. In the plug they
appear only when the handles become thin. So we need sequences of fields of the plug which have the
same lines, and whose handles shrink to points.

## Main definition

* `SeibergWitten.HeegaardPlug.IsThinning F`: these sequences.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}

/-- The fields `F n` have the same primitive, the same lines and the same complex time. Near each
point of the lines, and near the short orbit, they have no handles for large `n` and are equal, with
their frames. The times of their handles tend to `1` and `2`. -/
structure IsThinning (F : ∀ n, PlugField o ι a b c (thin n) T L) : Prop where
  form_eq (n : ℕ) : (F n).form = (F 0).form
  page_eq (n : ℕ) : (F n).page = (F 0).page
  height_eq (n : ℕ) : (F n).height = (F 0).height
  back_eq (n : ℕ) : (F n).back = (F 0).back
  backHeight_eq (n : ℕ) : (F n).backHeight = (F 0).backHeight
  winding_eq (n : ℕ) : (F n).winding = (F 0).winding
  short_eq (n : ℕ) : (F n).short.radius = (F 0).short.radius ∧ ∀ p, (F n).short p = (F 0).short p
  eventually_notMem (q : S × ℝ) (hq : q ∈ (F 0).page.source) : ∀ᶠ n in atTop, (thin n)ᶜ ∈ 𝓝 q
  exists_frame_eq (x : M) (hx : x ∈ (F 0).page.target ∪ (F 0).back.target ∪
    (F 0).short.image (F 0).short.radius) :
    ∃ N, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, ∀ k, (F n).frame k y = (F N).frame k y
  eventually_notMem_handles (x : M) (hx : x ∈ (F 0).page.target ∪ (F 0).back.target ∪
    (F 0).short.image (F 0).short.radius) : ∀ᶠ p in atTop ×ˢ 𝓝 x, p.2 ∉ (F p.1).handles
  handles_subset (n : ℕ) : (F n).handles ⊆ interior {x | ‖(F 0).winding x‖ = 1}
  eventually_handles (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ (F n).handles, ∃ t : ℝ,
    (|t - 1| < ε ∨ |t - 2| < ε) ∧ (F 0).winding x = exp (2 * π / T * (t * I))

end SeibergWitten.HeegaardPlug
