/-
A direction map carried to the result of a surgery.
-/
import Canon.Lemmas.Manifold.Propagator.EndField
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.NewTorus

/-!
# A direction map on the result of a surgery

A direction map of the manifold is carried to the pairs of points of the result of a surgery which
come from points off the cores.  At the other pairs it is completed by the difference of the end
field, which is its value where one of the points is near infinity.

## Main definitions and results

* `Manifold3.ParallelGluing.pushDirection`, with `pushDirection_map`, `pushDirection_of_notMem`
  and `pushDirection_swap`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.ParallelGluing

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN)
  (e : E₃ → M) (r : ℝ) (H : M × M → E₃)

open Classical in
/-- A direction map carried to the pairs of old points, completed by the difference of the end
field. -/
def pushDirection (q : N × N) : E₃ :=
  if h : ∃ z : M × M, z ∈ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ ∧ Prod.map G.map G.map z = q then
    H h.choose
  else invertedEndField (G.map ∘ e) r q.2 - invertedEndField (G.map ∘ e) r q.1

/-- At the images of two points off the cores it is the direction map. -/
theorem pushDirection_map {x y : M} (hx : x ∉ coresOn κ I) (hy : y ∉ coresOn κ I) :
    G.pushDirection e r H (G.map x, G.map y) = H (x, y) := by
  have h : ∃ z : M × M, z ∈ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ ∧
      Prod.map G.map G.map z = (G.map x, G.map y) := ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h.choose_spec.2
  rw [pushDirection, dif_pos h]
  exact congrArg H (Prod.ext (G.injOn_map h.choose_spec.1.1 hx h1)
    (G.injOn_map h.choose_spec.1.2 hy h2))

/-- At the other pairs it is the difference of the end field. -/
theorem pushDirection_of_notMem {q : N × N} (hq : q.1 ∉ G.oldImage ∨ q.2 ∉ G.oldImage) :
    G.pushDirection e r H q =
      invertedEndField (G.map ∘ e) r q.2 - invertedEndField (G.map ∘ e) r q.1 := by
  refine dif_neg ?_
  rintro ⟨z, hz, rfl⟩
  exact hq.elim (fun h => h (mem_image_of_mem _ hz.1)) fun h => h (mem_image_of_mem _ hz.2)

/-- It changes sign with the exchange if the direction map does. -/
theorem pushDirection_swap (hH : ∀ z : M × M, H z.swap = -H z) (q : N × N) :
    G.pushDirection e r H q.swap = -G.pushDirection e r H q := by
  by_cases h : ∃ z : M × M, z ∈ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ ∧ Prod.map G.map G.map z = q
  · obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := h
    simp only [Prod.map_apply, Prod.swap_prod_mk, G.pushDirection_map e r H hy hx,
      G.pushDirection_map e r H hx hy]
    exact hH (x, y)
  · have h' : ¬∃ z : M × M, z ∈ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ ∧
        Prod.map G.map G.map z = q.swap :=
      fun ⟨z, hz, e'⟩ => h ⟨z.swap, ⟨hz.2, hz.1⟩, by
        rw [← Prod.swap_swap q, ← e']; rfl⟩
    rw [pushDirection, pushDirection, dif_neg h, dif_neg h', neg_sub]
    rfl

end Manifold3.ParallelGluing

end
