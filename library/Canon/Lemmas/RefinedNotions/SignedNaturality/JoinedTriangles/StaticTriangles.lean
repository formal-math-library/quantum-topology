/-
Representatives of triangles that stand still near the three corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.FlatSection
import Canon.Lemmas.FurtherNotions.TriangleIndex.Representative

/-!
# Static representatives of triangles

In coordinates along a triangle the zero section has a representative that stands still near the
three corners, for every family of structures over the triangle.

## Main results

* `RefinedNotions.exists_isTriangleStatic`: static representatives of every class.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FarFloer.Signs
open FarFloer.ContactIndependence (IsOverTriangle IsTriangleStatic)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **Static representatives exist** over every class of triangles. -/
theorem exists_isTriangleStatic (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hK : IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) B V g Jab Jbc Jac T K)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hno : torus (range ∘ a) ∩ torus (range ∘ b) ∩ torus (range ∘ c) = ∅)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃ (r : StripRep d (SymmetricProductSpace S d)) (R₀ : ℝ), IsOverTriangle r K ψ ∧
      ∀ R ≥ R₀, IsTriangleStatic r K Jab Jbc Jac R := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, R', hΦ, hcoef, hr⟩ :=
    FurtherNotions.TriangleIndex.exists_isOverTriangle_triangleRep ha hb hc has hbs hcs hK hab hbc hac
      hno ψ
  obtain ⟨T₀, -, hT₀⟩ := exists_endPaths_of_isTriangleFamily hK
  have hN : 1 ≤ max R 0 + 1 ∧ R < max R 0 + 1 :=
    ⟨by linarith [le_max_right R 0], by linarith [le_max_left R 0]⟩
  exact ⟨_, max (max R 0 + 1 + 4) T₀, isOverTriangle_cornerStill hr
      (isCornerFlat_triangleRep hΦ hcoef hN.1 hN.2 fun _ _ => rfl),
    fun R₁ hR₁ => isTriangleStatic_cornerStill_triangleRep (T₀ := T₀) (Jab := Jab) (Jbc := Jbc)
      (Jac := Jac) hΦ hcoef hN.1 hN.2 (fun _ _ _ => rfl) (isFramedOn_triangle hr)
      (fun q hq h => (hT₀ q.1 hq.1 q.2 h).1)
      (fun q hq h => by simpa using (hT₀ q.1 hq.1 (-q.2) (neg_le_neg h)).2.1)
      (fun q hq h => (hT₀ q.1 hq.1 q.2 h).2.2) ((le_max_left _ T₀).trans hR₁)
      ((le_max_right _ _).trans hR₁)⟩

end RefinedNotions

end
