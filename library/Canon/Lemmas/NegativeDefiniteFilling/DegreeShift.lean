/-
The degree of a map of a two-handle cobordism and the bound it gives on the bottoms of the towers.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.HeegaardFloer.DiagramTower
import Canon.Lemmas.NegativeDefiniteFilling.TowerMap
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-!
# Maps of rational degree

Degrees of the generators are integers shifted by a rational constant.  A chain map given by
coefficients whose non-zero entries raise these degrees by `r + 2 n` and that is onto on `HF^∞`
gives the bound `d + r ≤ d'` of the bottoms.  For the triangles of a two-handle triple the absolute
grading supplies this degree, with `r` the number `(c₁² - 2 χ - 3 σ) / 4`.

## Main results

* `FloerAnalysis.GradedTower.bottom_add_le_of_degree`: the bound.
* `FloerAnalysis.IsAbsoluteGrading.deg_sub_of_triangle`: the degree of a rigid triangle.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace GradedTower

variable {R : Type*} [CommRing R] {G G' : Type*} [Finite G] [Finite G']
  {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {M : G → ℤ} {M' : G' → ℤ}
  {f : G → G' → ℤ → R}

/-- **The bound of a map of rational degree** `r`. -/
theorem bottom_add_le_of_degree (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hcomm : ∀ v, levelDifferential c' Flavour.infinity.levels
      (levelMap f Flavour.infinity.levels v) =
        levelMap f Flavour.infinity.levels (levelDifferential c Flavour.infinity.levels v))
    (hsurj : ∀ v', levelDifferential c' Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential c Flavour.infinity.levels v = 0 ∧
        levelMap f Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential c' Flavour.infinity.levels))
    {a a' r d d' : ℚ}
    (hdeg : ∀ x y n, f x y n ≠ 0 → (M' y + a') - (M x + a) = r + 2 * n)
    (hd : IsLevelTowerBottom c M a d) (hd' : IsLevelTowerBottom c' M' a' d') : d + r ≤ d' := by
  by_cases hne : ∃ x y n, f x y n ≠ 0
  · obtain ⟨x₀, y₀, n₀, h₀⟩ := hne
    have e₀ := hdeg x₀ y₀ n₀ h₀
    have hf : IsTowerMap c c' M M' (M' y₀ - M x₀ - 2 * n₀) f := by
      refine ⟨hneg, fun x y n hn => ?_, hcomm⟩
      have e := hdeg x y n hn
      have : ((M' y : ℤ) : ℚ) = ((M x + (M' y₀ - M x₀ - 2 * n₀) + 2 * n : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast this
    have := hf.bottom_add_le H H' hsurj hd hd'
    push_cast at this
    linarith
  · have hf : IsTowerMap c c' M M' ⌈r + a - a'⌉ f :=
      ⟨hneg, fun x y n hn => (hne ⟨x, y, n, hn⟩).elim, hcomm⟩
    have h1 := hf.bottom_add_le H H' hsurj hd hd'
    have h2 := Int.le_ceil (r + a - a')
    linarith

end GradedTower

namespace IsAbsoluteGrading

variable {deg : DegreeFamily}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
  {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}

/-- **A triangle of index zero and multiplicity `m` raises the absolute degree by `r + 2 m`**, for
`r` the number of its `Spin^c` structure on the trace of the surgery. -/
theorem deg_sub_of_triangle (hdeg : IsAbsoluteGrading deg) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} (hs : HasTorsionChernClass o s)
    (hs' : HasTorsionChernClass o' s') {x : D.Generator} {y : D'.Generator}
    (hx : x ∈ D.spinGenerators s) (hy : y ∈ D'.spinGenerators s') (hg : 0 < D.genus)
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (he : HasSameLowerHalf D D' e)
    {h : D.genus + 1 - 1 = D'.genus + 1 - 1}
    {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hc : ∀ i u, c i u = e.symm (D'.upper (Fin.cast h i) u)) {n : ℕ}
    (hT : IsTwoHandleTriple D.lower D.upper c D.basepoint n) {θ : D.SymProduct}
    (hθ : IsTopIntersectionPoint (range ∘ D.upper) (range ∘ c) D.basepoint θ)
    {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hp : SymmetricProductSpace.mk (fun i => e (p (Fin.cast h.symm i))) = y.1)
    {ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (torus (range ∘ c))
      x.1 θ (SymmetricProductSpace.mk p)} {r : ℚ} (hr : HasTriangleShift D.basepoint n ψ r)
    {m : ℤ} (hμ : IsTriangleIndex (range ∘ D.lower) (range ∘ D.upper) (range ∘ c) ψ 0)
    (hm : IsTriangleMultiplicity D.basepoint ψ m) : deg D' y - deg D x = r + 2 * m := by
  have := hdeg.cobordisms.1 D D' s s' e h c n x y θ p ψ r (0 - 2 * m) hs hs' hx hy hg he hc hp hT hθ
    ⟨0, m, hμ, hm, rfl⟩ hr
  rw [triangleDegree] at this
  push_cast at this
  linarith

end IsAbsoluteGrading

end FloerAnalysis

end
