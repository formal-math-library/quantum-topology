import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Window

/-!
# The levels of a window as spheres

A level strictly between the poles is a sphere, and a middle level of a window meets the knot, so
it lies in no piece off the knot.

## Main results

* `Canon.Sutured.nonempty_homeomorph_levelHeight`
* `Canon.Sutured.Window.not_level_subset`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A level strictly between the poles is a sphere. -/
theorem nonempty_homeomorph_levelHeight {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    Nonempty ((levelHeight ⁻¹' {r} : Set SphereThree) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨c, hc, -, hL, -⟩ := ThinPosition.exists_levelCollar hr
  have hi : IsEmbedding fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => c (y, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  exact ⟨(hi.toHomeomorph.trans (Homeomorph.setCongr (Set.ext fun x => (hL x).symm :
    range (fun y => c (y, 0)) = levelHeight ⁻¹' {r}))).symm⟩

/-- A middle level of a window is in no set off the knot. -/
theorem Window.not_level_subset {K : Knot} (W : Window K) {r : ℝ} (hr : r ∈ Icc W.bottom W.top)
    {S : Set SphereThree} (hS : Disjoint S K.1.sphereImage) : ¬ levelHeight ⁻¹' {r} ⊆ S := by
  obtain ⟨θ, hθ⟩ := W.straight.meets r hr
  exact fun h => disjoint_left.1 hS (h hθ) (W.seifert.1.range_core ▸ mem_range_self θ)

end Canon.Sutured

end
