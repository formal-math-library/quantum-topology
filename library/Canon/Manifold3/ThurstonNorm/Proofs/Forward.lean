/-
A smoothly fibred class has a map forward along a field.
-/
import Canon.Manifold3.SmoothlyFibred
import Canon.Lemmas.CircleFibration.ForwardCone
import Canon.Lemmas.CircleFibration.SmoothForward

/-!
# Forward maps of fibred classes

## Main results

* `Manifold3.exists_forward_of_isSmoothlyFibred`: the map and the field.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {N : Type} [TopologicalSpace N] {x₀ : N} [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- A smoothly fibred class has a map forward along a field tangent to the boundary. -/
theorem exists_forward_of_isSmoothlyFibred {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : IsSmoothlyFibred φ) :
    ∃ g : C(N, Circle), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (g y : ℂ)) ∧
      ∃ v : (x : N) → TangentSpace (𝓡∂ 3) x,
        ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)) ∧
        (∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0) ∧
        (∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) g x (v x)) ∧
        ∀ γ : FundamentalGroup N x₀,
          Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ := by
  obtain ⟨g, htriv, hclass⟩ := hφ
  have hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ) :=
    Circle.contMDiff_of_trivializations (J := 𝓡∂ 2) fun b => by
      obtain ⟨F, _, _, _, e, hb, he, -⟩ := htriv b
      exact ⟨F, _, _, e, hb, he⟩
  obtain ⟨v, hv, htan, hpos⟩ := Circle.exists_field_angularSpeed_pos hg fun x => by
    obtain ⟨F, _, _, _, e, hb, -, he⟩ := htriv (g x)
    exact Circle.exists_forward_vector_of_trivialization hg e hb he
  exact ⟨g, hg, v, hv, htan, hpos, hclass⟩

end Manifold3
