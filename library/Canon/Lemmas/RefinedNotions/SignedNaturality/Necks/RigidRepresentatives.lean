/-
The representatives of holomorphic triangles of a multi-diagram in chart families.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.GoodSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.ModuliSpace
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.TriangleCoordinate
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularOpen

/-!
# Representatives of holomorphic triangles

A holomorphic triangle of a multi-diagram that is a section of a chart family has a representative
there.  It lies over the class of the triangle, and its operator is the linearised equation.  For a
regular zero of index zero this operator is bijective.

## Main results

* `RefinedNotions.SignedNecks.map_triangleRep`: its map.
* `RefinedNotions.SignedNecks.isOverTriangle_of_moduli`: the representative.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer SingularInstanton FloerAnalysis FarFloer.Signs
open FarFloer.ContactIndependence (IsOverTriangle IsTriangleLinearization triangleOperator
  triangleSections triangleTargets)

noncomputable section

namespace RefinedNotions.SignedNecks

/-- The map of the representative of a section. -/
theorem map_triangleRep {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ρ : ℝ}
    {f : ℝ × ℝ → Fin d → ℂ} {u : C(closedBall (0 : ℂ) 1, X)} (hf : IsTriangleSection Φ ρ f u)
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    (triangleRep Φ K f).map p = diskExtension u (stripPoint p) := by
  rw [Orientation.stripPoint_eq_stripMap]
  exact (hf.2 p hp).symm

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
  (hfam : IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
  {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l} {ψ : N.TriClass x y v}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
  (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ)
  {Φ : (ℝ × ℝ) × (Fin N.d → ℂ) → SymmetricProductSpace N.Surface N.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace N.Surface N.d → Fin N.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin N.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace N.Surface N.d)} {ρ R : ℝ}
  (hΦ : IsTriangleChart (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
    (torus (range ∘ N.curve l)) x.1 y.1 v.1 Φ Ψ V W ρ R)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {ξ : Punctured.PuncturedSections N.d isSpaced_zero p}
  (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
include Δ hij hjl hil hab hbc hac hfam hu hΦ hp hp' hξ

/-- **The representative** of a holomorphic triangle in a chart family.  It lies over the class of
the triangle and has the linearised equation as its operator, which is bijective if the triangle is
a regular zero of index zero. -/
theorem isOverTriangle_of_moduli :
    Punctured.rep ξ ∈ triangleSections N.d ∧
      IsOverTriangle (triangleRep Φ K (Punctured.rep ξ)) K ψ ∧
        IsTriangleLinearization (triangleRep Φ K (Punctured.rep ξ)) K ∧
          (IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0 →
            Punctured.IsRegularZero (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
              (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ) →
            BijOn (triangleOperator (triangleRep Φ K (Punctured.rep ξ)) K) (triangleSections N.d)
              (triangleTargets N.d)) := by
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsq : ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace N.Surface N.d)
      (v : TangentSpace 𝓘(ℝ, Fin N.d → ℂ) q), K z q (K z q v) = -v := fun z hz =>
    (hfam.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hS : IsTriangleSetting (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) x.1 y.1 v.1 Jab Jbc Jac K :=
    isTriangleSetting_of_ends x.2 y.2 v.2 hab.1 hbc.1 hac.1 hfam.1 hsq hfam.2.2.1 hfam.2.2.2.1
      hfam.2.2.2.2 fun _ _ _ _ _ _ hc =>
        (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const hc ⟨_, hfam⟩ 0
  have hgood := rep_mem_triangleSections_of_moduli Δ hij hjl hil hab hbc hac hfam hu hΦ hξ
  have hsm := exists_norm_rep_le_of_isTriangleSection hΦ hξ
  obtain ⟨r, hr, hle⟩ := id hsm
  have hsol := Δ.isSmoothTriangle_of_mem hij hjl hil hab hbc hac (J := ⟨K, hfam⟩) hu
  obtain ⟨hW, hψ, -⟩ := id hu
  refine ⟨hgood, hψ ▸ isOverTriangle_of_section hS hp hp' hΦ hW hξ hgood hr fun q _ => hle q,
    isTriangleLinearization_of_zero hΦ hS hp hp' hgood hsm
      (triangleEquation_eq_zero_of_solution hΦ hsq hsol hξ), fun hindex hreg =>
    bijOn_triangleRep_of_bijective hS hp hp' hΦ hgood hsm ?_⟩
  have hF := Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T ⟨K, hfam⟩ _ _ _ u hsol Φ Ψ V W ρ
    R hΦ ξ hξ
  have hn := Δ.hasTriangleFredholmIndex hij hjl hil hab hbc hac hp hp' T ⟨K, hfam⟩ _ _ _ u hsol hW 0
    (hψ ▸ hindex) Φ Ψ V W ρ R hΦ ξ hξ
  rw [(contDiffAt_triangleEquation hS hp hp' hΦ hsm).2]
  rw [LinearMap.index_of_surjective hreg.2] at hn
  have := hF.finite_ker
  exact ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by exact_mod_cast hn)), hreg.2⟩

end RefinedNotions.SignedNecks

end
