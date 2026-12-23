/-
Uniqueness of the Pontryagin number of a framing standard at infinity.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Filling
import Canon.Manifold.Orientation.Sphere

/-!
# Uniqueness of the number at infinity

When closed framings have one Pontryagin number and the number of the filled frame of
translations does not depend on the parametrisations of the sphere, a framing standard at
infinity has at most one Pontryagin number.

* `Manifold3.KKT.eq_of_isAsymptoticFramingNumber`: the reduction.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : VecThree → M}

open Classical in
/-- Any framing of the closed ball is carried by the end to a filling. -/
theorem exists_isFilledFraming (he : IsEndParametrisation o e) {ρ : ℝ} (hρ : ρ < 1)
    (h : VecThree → VecThree ≃ₗ[ℝ] VecThree) (τ : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x) :
    ∃ σ, IsFilledFraming e ρ h τ σ := by
  have hsub : Metric.closedBall (0 : VecThree) ρ ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hρ
  let A : (w : Metric.ball (0 : VecThree) 1) → VecThree ≃ₗ[ℝ] VecThree := fun w =>
    ((he.1 w).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  refine ⟨fun x => if hx : ∃ u ∈ Metric.closedBall (0 : VecThree) ρ, e u = x then
      (h hx.choose).trans (A ⟨hx.choose, hsub hx.choose_spec.1⟩) else τ x,
    fun x hx => dif_neg fun ⟨u, hu, hue⟩ => hx ⟨u, hu, hue⟩, fun w hw v => ?_⟩
  have hx : ∃ u ∈ Metric.closedBall (0 : VecThree) ρ, e u = e w := ⟨w, hw, rfl⟩
  have hu : hx.choose = w := he.2.1 (hsub hx.choose_spec.1) (hsub hw) hx.choose_spec.2
  have hA : ∀ u : Metric.ball (0 : VecThree) 1, u.1 = w → A u (h u.1 v) =
      (show VecThree from mfderiv (𝓡 3) (𝓡 3) e w (h w v)) := by
    rintro u rfl
    exact DFunLike.congr_fun ((he.1 u).mfderivToContinuousLinearEquiv_coe (by simp)) _
  exact (congrArg (fun L : VecThree ≃ₗ[ℝ] VecThree => L v) (dif_pos hx)).trans
    (hA ⟨hx.choose, hsub hx.choose_spec.1⟩ hu)

/-- **At most one number**, when closed framings have one each and the filled translations of two
spheres with one filling have the same. -/
theorem eq_of_isAsymptoticFramingNumber [T2Space M] [CompactSpace M]
    (huniq : ∀ σ a b, IsFramingNumber o σ a → IsFramingNumber o σ b → a = b)
    (huniq₀ : ∀ σ a b, IsFramingNumber (sphereOrientation 3) σ a →
      IsFramingNumber (sphereOrientation 3) σ b → a = b)
    (hsphere : ∀ (ρ : ℝ) (h : VecThree → VecThree ≃ₗ[ℝ] VecThree)
      (e₀ φ₀ e₀' φ₀' : VecThree → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (τ₀ τ₀' σ σ' : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (q : ℝ), 0 < ρ → ρ < 1 →
      IsEndParametrisation (sphereOrientation 3) e₀ → IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₀ →
      Function.Injective φ₀ → range φ₀ = {e₀ 0}ᶜ →
      (∀ w, w ≠ 0 → ‖w‖ < 1 → φ₀ (EuclideanGeometry.inversion 0 1 w) = e₀ w) →
      (∀ x v, τ₀ (φ₀ x) v = mfderiv (𝓡 3) (𝓡 3) φ₀ x v) →
      IsEndParametrisation (sphereOrientation 3) e₀' → IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₀' →
      Function.Injective φ₀' → range φ₀' = {e₀' 0}ᶜ →
      (∀ w, w ≠ 0 → ‖w‖ < 1 → φ₀' (EuclideanGeometry.inversion 0 1 w) = e₀' w) →
      (∀ x v, τ₀' (φ₀' x) v = mfderiv (𝓡 3) (𝓡 3) φ₀' x v) →
      IsFilledFraming e₀ ρ h τ₀ σ → IsFilledFraming e₀' ρ h τ₀' σ' →
      IsFramingNumber (sphereOrientation 3) σ q → IsFramingNumber (sphereOrientation 3) σ' q)
    {r : ℝ} {τ : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {p p' : ℝ}
    (hp : IsAsymptoticFramingNumber o e r τ p) (hp' : IsAsymptoticFramingNumber o e r τ p') :
    p = p' := by
  obtain ⟨hs, ρ₁, h₁, e₁, φ₁, τ₁, σ₁', σ₁, q₁, q₁', hρ₁, hρ₁r, he₁, hd₁, hi₁, hr₁, hv₁, ht₁, hf₁,
    hf₁', hq₁, hq₁', rfl⟩ := hp
  obtain ⟨-, ρ₂, h₂, e₂, φ₂, τ₂, σ₂', σ₂, q₂, q₂', hρ₂, hρ₂r, he₂, hd₂, hi₂, hr₂, hv₂, ht₂, hf₂,
    hf₂', hq₂, hq₂', rfl⟩ := hp'
  have hρ₂1 : ρ₂ < 1 := hρ₂r.trans_le hs.2.2.1
  obtain ⟨σ, hσ⟩ := exists_isFilledFraming he₁ hρ₂1 h₂ τ₁
  exact sub_eq_sub_of_fillings hs he₁ hv₁ ht₁ hρ₁ hρ₁r hρ₂ hρ₂r hf₁ hf₁' hf₂ hσ (huniq σ₂)
    (huniq₀ σ) hq₁ hq₁' hq₂
    (hsphere ρ₂ h₂ e₂ φ₂ e₁ φ₁ τ₂ τ₁ σ₂' σ q₂' hρ₂ hρ₂1 he₂ hd₂ hi₂ hr₂ hv₂ ht₂ he₁ hd₁ hi₁ hr₁
      hv₁ ht₁ hf₂' hσ hq₂')

end Manifold3.KKT

end
