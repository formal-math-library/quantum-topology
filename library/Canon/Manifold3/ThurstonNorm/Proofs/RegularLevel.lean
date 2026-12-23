/-
Regular levels of smooth maps to the circle as dual surfaces.
-/
import Canon.Lemmas.CircleFibration.RegularFibre
import Canon.Manifold3.ThurstonNorm.Proofs.ForwardField
import Canon.Manifold3.ThurstonNormOfHom

/-!
# Regular levels are dual surfaces

A regular fibre, boundary included, of a smooth map to the circle of a compact oriented
3-manifold that induces a class is dual to it and has a complexity, so it bounds the norm of the
class from above.

## Main results

* `Manifold3.isDualSurface_of_regular`
* `Manifold3.exists_thurstonNormOfHom_le_of_regular`
-/

open scoped Topology Manifold ContDiff
open Set

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}
  {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- Over the value `1` the angular speed of a map to the circle is the derivative of its imaginary
part. -/
theorem angularSpeed_eq_mfderiv_im {g : N → Circle} {x : N} (hx : g x = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Circle.angularSpeed (𝓡∂ 3) g x v =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => (g y : ℂ).im) x v := by
  simp [Circle.angularSpeed, Circle.realDifferential, hx]
  rfl

/-- A regular fibre of a smooth map to the circle is dual to the class of the map. -/
theorem isDualSurface_of_regular {g : C(N, Circle)}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (b : Circle)
    (hreg : ∀ x, g x = b → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) g x X ≠ 0)
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ) :
    IsDualSurface φ (g ⁻¹' {b}) := by
  obtain ⟨U, h, hU, hb, hh⟩ := Circle.exists_homeomorph_prod_of_regular hg b hreg
  exact ⟨g, b, U, h, hU, hb, rfl, hh, hφ⟩

/-- A regular fibre of a smooth map to the circle of an oriented manifold has a complexity, and
this bounds the norm of the class of the map. -/
theorem exists_thurstonNormOfHom_le_of_regular (o : Manifold.Orientation (𝓡∂ 3) N)
    {g : C(N, Circle)} (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) (b : Circle)
    (hreg : ∀ x, g x = b → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) g x X ≠ 0)
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ) :
    ∃ c : ℕ, Surface.HasChiMinus ↥(g ⁻¹' {b}) c ∧ thurstonNormOfHom φ ≤ c := by
  obtain ⟨c, hc⟩ := Circle.exists_hasChiMinus_fibre o hg b hreg
  exact ⟨c, hc, iInf_le_of_le _ (iInf_le_of_le c (iInf_le_of_le
    (isDualSurface_of_regular hg b hreg hφ) (iInf_le _ hc)))⟩

end Manifold3
