/-
Monopoles whose curvature is bounded in the mean have a bounded energy, and labels for all discs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VacuumIntegrable
import Canon.Lemmas.SeibergWitten.LargeField.Divergence
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature

/-!
# Labels of monopoles with bounded curvature

The energy of a monopole is bounded if its curvature is bounded in the mean. So for large
perturbations the label of such a monopole does not depend on the size of the discs.

## Main results

* `SeibergWitten.HeegaardPlug.exists_energy_le_of_starCurvature_le`: the energy.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.eventually_hasLabel_of_integral_le`: **labels for
  all fine discs.**
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot (IsStationary)
open SeibergWitten.LargeField SymmetricProductSpace
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y}

/-- The energy of a pair is bounded in terms of its curvature. -/
theorem exists_energy_le_of_starCurvature_le
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {l W : M → Fin 3 → ℝ}
    (hl : Continuous l) (hW : Integrable W (frameVolume e)) (D : ℝ) : ∃ C : ℝ,
      ∀ x : MonopoleFloer.Field M, IsSmoothField x →
        ∫ y, ‖starCurvature he u x.1 y‖ ∂frameVolume e ≤ D → VortexLine.energy he u l W x ≤ C := by
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hl.continuousOn
  refine ⟨(4 * Real.pi)⁻¹ * (3 * |L| * ((∫ y, ‖W y‖ ∂frameVolume e) + D)), fun x hx hD => ?_⟩
  have h1 : Continuous (starCurvature he u x.1) := continuous_pi fun k =>
    ((isSmoothFunctionFamily_starCurvature (a := fun _ => x.1) hu
      (hx.1.comp contMDiff_snd) k).contMDiff 0).continuous
  have h2 := MonopoleFloer.integrable_frameVolume he h1.norm
  have h3 := norm_integral_le_of_norm_le ((hW.norm.add h2).const_mul (3 * |L|))
    (f := fun y => l y ⬝ᵥ (W y - starCurvature he u x.1 y)) (ae_of_all _ fun y => by
      refine (abs_dotProduct_le _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ((hL y trivial).trans (le_abs_self L))
        (norm_sub_le _ _) (norm_nonneg _) (abs_nonneg L)) zero_le_three)
  rw [integral_const_mul, integral_add' hW.norm h2] at h3
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h3.trans (by gcongr))) (by positivity)

/-- **Labels for all fine discs.** For large perturbations the label of a stationary solution, whose
curvature is bounded in the mean, does not depend on the size of the discs. -/
theorem PlugField.IsVariant.eventually_hasLabel_of_integral_le {M : Type} {S : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ ε ε' D : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {G G' : ExactField o}
    {y : SymmetricProductSpace S g} {k : ℕ} {n : M → Fin 3 → ℝ} (hD : IsPlugDiagram a b c T)
    (h : F.IsVariant A G' E μ) (hG : G'.field = G.field)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (hGe : G.frame = e)
    (hGe' : G'.frame = e) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hε : F.IsFine ε) (hε' : F.IsFine ε')
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    {x : ℝ → MonopoleFloer.Field M} (hx : ∀ᶠ r in atTop,
      IsStationary he (fun y => G.vector (n y) y) (fun _ => (r • G.field, 0)) (x r) ∧
      F.HasLabel n ε y k ((x r).1, (√r)⁻¹ • (x r).2) ∧
      ∫ q, ‖starCurvature he (fun y => G.vector (n y) y) (x r).1 q‖ ∂frameVolume e ≤ D) :
    ∀ᶠ r in atTop, F.HasLabel n ε' y k ((x r).1, (√r)⁻¹ • (x r).2) := by
  have hu : (fun y => G.vector (n y) y) = fun y => G'.vector (n y) y :=
    funext fun y => by simp only [ExactField.vector, hGe, hGe']
  rw [hu, ← hG] at hx
  subst hGe'
  have hn0 (x : M) : n x ≠ 0 := fun h => by simpa [h] using hn1 x
  obtain ⟨W, τ, hW, -⟩ := G'.exists_isVacuumData (n := fun _ => n)
    (LargeField.isSmoothFunctionFamily_const hn) fun _ => hn0
  have hWi := h.hasMildZeros.integrable hn hn1 (hW 0)
  have hdir := ExactField.direction_eq (G := G') hn1
  obtain ⟨C, hC⟩ := exists_energy_le_of_starCurvature_le (he := G'.isFrame)
    (u := fun y => G'.vector (n y) y) (by rwa [hdir])
    (l := fun y k => G'.form y fun _ => G'.frame k y) G'.contMDiff_form.continuous hWi D
  refine h.eventually_hasLabel_of_isFine hD hn hn1 (hW 0) hWi hε hε' hy (C := C)
    (hx.mono fun r ⟨h1, h2, h3⟩ => ⟨h1, hC _ ⟨h1.smooth.1, ?_⟩ h3, h2⟩)
  exact ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h1.smooth.2

end SeibergWitten.HeegaardPlug
