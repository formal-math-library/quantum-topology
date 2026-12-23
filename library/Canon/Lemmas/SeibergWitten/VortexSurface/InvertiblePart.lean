/-
Parts of a surface along which the linearised equation can be solved.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DualUnion

/-!
# Invertible parts of a surface

A surface in the product of the line and a closed three-manifold has many normal sections that
vanish along it. We name the open parts of the surface on which the linearised equation and its
adjoint can be solved for all of them, with the same bound.

## Main definition

* `SeibergWitten.VortexSurface.IsInvertiblePart`

## Main result

* `SeibergWitten.VortexSurface.IsInvertiblePart.iUnion`: finitely many parts.
-/

open Manifold Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- If a normal section vanishes along the surface `X`, then on the open part `E` of its zeros the
linearised equation and its adjoint can be solved by fields near `X`, with the bound `K` and an
error with the factor `δ`. -/
def IsInvertiblePart {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (X E : Set (ℝ × Y)) (K δ : ℝ) :
    Prop :=
  ∀ ⦃Ω Z : Set (ℝ × Y)⦄ ⦃σ P B : ℝ → Y → ℍ[ℝ]⦄ ⦃d : ℝ⦄ ⦃foot : ℝ × Y → ℝ × Y⦄
    ⦃R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]⦄, IsCurveSetting he u v Ω σ P B d foot R → IsClosed Z →
    Z ⊆ interior Ω → (∀ p ∈ X, p ∈ Z ∧ σ p.1 p.2 = 0) →
      IsSolvablePart he u v σ P B d foot E Z K δ ∧
        ∀ ⦃n : ℕ⦄ ⦃s : Fin n → ℝ → Y → ℍ[ℝ]⦄, (∀ i, Continuous fun p : ℝ × Y => s i p.1 p.2) →
          IsDualSolvablePart he u v σ P B d foot s E Z K δ

variable [T2Space Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

/-- The bounds and the errors of finitely many parts add up. -/
theorem IsInvertiblePart.iUnion {ι : Type*} [Fintype ι] {X : Set (ℝ × Y)} {E : ι → Set (ℝ × Y)}
    {K δ : ι → ℝ} (hK : ∀ i, 0 ≤ K i ∧ 0 ≤ δ i)
    (h : ∀ i, IsInvertiblePart he u v X (E i) (K i) (δ i)) :
    IsInvertiblePart he u v X (⋃ i, E i) (∑ i, K i) (∑ i, δ i) := by
  intro Ω Z σ P B d foot R hS hZ hΩ hX
  exact ⟨.iUnion hS hZ hΩ hK fun i => (h i hS hZ hΩ hX).1,
    fun n s hs => .iUnion hS hZ hΩ hs hK fun i => (h i hS hZ hΩ hX).2 hs⟩

/-- The bound and the error may grow. -/
theorem IsInvertiblePart.mono {X E : Set (ℝ × Y)} {K K' δ δ' : ℝ}
    (h : IsInvertiblePart he u v X E K δ) (hK : 0 ≤ K) (hK' : K ≤ K') (hδ : 0 ≤ δ) (hδ' : δ ≤ δ') :
    IsInvertiblePart he u v X E K' δ' := by
  intro Ω Z σ P B d foot R hS hZ hΩ hX
  exact ⟨(h hS hZ hΩ hX).1.mono hS hΩ hK hK' hδ hδ',
    fun n s hs => ((h hS hZ hΩ hX).2 hs).mono hS hZ hΩ hK hK' hδ hδ'⟩

end SeibergWitten.VortexSurface
