/-
The union of two flat half planes with a common edge is flat.
-/
import Canon.Lemmas.SkeinStructure.Sector.Join
import Canon.Lemmas.SkeinStructure.Sector.Lift

/-!
# The union of two flat half planes with a common edge

Let `G` fix the axis `{0} × ℝ` of `ℂ × ℝ` pointwise near the origin and carry the half plane
`H = {(r, y) | 0 ≤ r}` off itself outside the axis. Then in one chart about the origin `H ∪ G⁻¹ H`
is the plane `im w = 0`, the chart being the identity on `H` and the inverse of `G` on the
opposite half plane.

## Main results

* `SkeinStructure.exists_halfPlaneJoin`
-/

noncomputable section

open Set Filter Topology

namespace SkeinStructure

/-- Two flat half planes with the same edge, disjoint off the edge, form a flat plane near each
point of the edge. -/
theorem exists_halfPlaneJoin (G : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ))
    (h0 : (0 : ℂ × ℝ) ∈ G.source)
    (hG : ∀ y : ℝ, ((0 : ℂ), y) ∈ G.source → G (0, y) = (0, y))
    (hd : ∀ᶠ p : ℂ × ℝ in 𝓝 0, p.1.im = 0 → 0 < p.1.re →
      ¬ ((G p).1.im = 0 ∧ 0 ≤ (G p).1.re)) :
    ∃ d > 0, ∃ Om : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ),
      Om.source = {p | ‖p.1‖ < d ∧ |p.2| < d} ∧ Om.target ⊆ G.source ∧
      (∀ r y : ℝ, 0 ≤ r → r < d → |y| < d →
        Om ((r : ℂ), y) = ((r : ℂ), y) ∧ G (Om (-(r : ℂ), y)) = ((r : ℂ), y)) ∧
      ∀ p : ℂ × ℝ, ‖p.1‖ < d → |p.2| < d → p.1.im ≠ 0 →
        ¬ ((Om p).1.im = 0 ∧ 0 ≤ (Om p).1.re) ∧
          ¬ ((G (Om p)).1.im = 0 ∧ 0 ≤ (G (Om p)).1.re) := by
  obtain ⟨G', hG', V, hV, L, hL⟩ := exists_sheetLift G h0 hG hd
  rcases hG' with rfl | rfl
  · exact L.exists_join G' V hV h0 hG (fun x hx => (hL x hx).1) fun x hx => (hL x hx).2
  let c : ℂ × ℝ ≃ₜ ℂ × ℝ := Complex.conjCLE.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  obtain ⟨d, hd0, Om, hsrc, htgt, hreal, havoid⟩ := L.exists_join (G.transHomeomorph c) V hV h0
    (fun y hy => by simp [c, hG y hy]) (fun x hx => (hL x hx).1) fun x hx => (hL x hx).2
  refine ⟨d, hd0, Om, hsrc, htgt, fun r y h1 h2 h3 => ?_, fun p h1 h2 h3 => ?_⟩
  · obtain ⟨e1, e2⟩ := hreal r y h1 h2 h3
    refine ⟨e1, ?_⟩
    exact c.injective (e2.trans (by simp [c]))
  · simpa [c] using havoid p h1 h2 h3

end SkeinStructure
