/-
The product of a narrow strip and a Heegaard surface is embedded between the pages of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetSurface

/-!
# Narrow strips in the pages

The points of the surfaces of discs are points of the product of the strip and the Heegaard surface.
If the strip is made narrower, this product is embedded smoothly in the pages of a plug.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.pageMap_narrowPoint_inj`
* `SeibergWitten.HeegaardPlug.PlugField.contMDiffAt_pageMap_narrowPoint`
-/

open Complex Manifold Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L) {ε μ : ℝ} (hε : ε ∈ Ioc 0 (1 / 4)) {x y : ℂ × S}
  (hx : ε - μ + (1 - 2 * ε + 2 * μ) * x.1.re ∈ Ioo ε (1 - ε) ∧ x.2 ≠ c.symm 0)

include hε hx

/-- The points of the narrow strip are in the pages. -/
theorem PlugField.mem_source_narrowPoint : (x.2, 2 - (narrowPoint ε μ x).1.re) ∈ F.page.source ∧
    2 - (narrowPoint ε μ x).1.re ∈ Ioo (1 + ε) (2 - ε) := by
  have h1 : (narrowPoint ε μ x).1.re = ε - μ + (1 - 2 * ε + 2 * μ) * x.1.re := by
    simp [narrowPoint]
  have h2 : 2 - (narrowPoint ε μ x).1.re ∈ Ioo (1 + ε) (2 - ε) := by
    rw [h1]
    constructor <;> linarith [hx.1.1, hx.1.2]
  have := hε.1
  refine ⟨?_, h2⟩
  rw [F.page_source]
  exact ⟨hx.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, fun h => absurd h (by linarith [h2.1]),
    fun h => absurd h (by linarith [h2.2])⟩

/-- The narrow strip is **embedded** in the pages. -/
theorem PlugField.pageMap_narrowPoint_inj (hμ : 0 < μ)
    (hy : ε - μ + (1 - 2 * ε + 2 * μ) * y.1.re ∈ Ioo ε (1 - ε) ∧ y.2 ≠ c.symm 0)
    (h : F.pageMap (narrowPoint ε μ x) = F.pageMap (narrowPoint ε μ y)) : x = y := by
  have h1 := F.page.injOn (F.mem_source_narrowPoint hε hx).1 (F.mem_source_narrowPoint hε hy).1
    (congrArg Prod.snd h)
  have h2 : x.2 = y.2 := congrArg Prod.fst h1
  have h3 : (narrowPoint ε μ x).1.im - F.height x.2 = (narrowPoint ε μ y).1.im - F.height y.2 :=
    congrArg Prod.fst h
  rw [h2, sub_left_inj] at h3
  have h4 : (narrowPoint ε μ x).1 = (narrowPoint ε μ y).1 :=
    Complex.ext (sub_right_injective (congrArg Prod.snd h1)) h3
  have h5 : 1 - 2 * ε + 2 * μ ≠ 0 := by linarith [hε.2]
  exact Prod.ext (mul_left_cancel₀ (ofReal_ne_zero.2 h5) (add_left_cancel h4)) h2

/-- The narrow strip is **smooth** in the pages. -/
theorem PlugField.contMDiffAt_pageMap_narrowPoint (hF : ∀ x ∈ F.page.source,
      x.2 ∈ Ioo (1 + ε) (2 - ε) → F.toExactField.IsProductAt F.height F.page x) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun x => F.pageMap (narrowPoint ε μ x)) x := by
  obtain ⟨h1, h2⟩ := F.mem_source_narrowPoint hε hx
  exact (contMDiffAt_discMap (q := narrowPoint ε μ x) (hF _ h1 h2).contMDiffAt
    (F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds h1))).comp x
      (contMDiff_narrowPoint ε μ).contMDiffAt

end SeibergWitten.HeegaardPlug
