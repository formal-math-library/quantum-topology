import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Meridians inside a chart

A meridian of a piece off a set that contains all outside a chart of space comes from a meridian
of the piece read in the chart.

## Main results

* `Canon.IsMeridianLoop.exists_comap`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- A meridian off a set containing all outside the range of an orientation preserving chart is
carried by the chart from a meridian off the preimage of the set. -/
theorem IsMeridianLoop.exists_comap {φ : E3 → M}
    (hφ : IsLocalDiffeomorph (𝓡 3) I ∞ φ) (hi : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) o φ) {K : Set M} {K₀ : Set E3}
    (hK₀ : ∀ x, φ x ∈ K ↔ x ∈ K₀) (hK : ∀ y ∉ range φ, y ∈ K) {a : ℝ → M} {a₀ : ℝ → E3}
    {D : Set ℝ} (ha : ∀ t ∈ D, φ (a₀ t) = a t) {γ : C(Circle, ↥Kᶜ)}
    (hγ : IsMeridianLoop o K a D γ) :
    ∃ γ₀ : C(Circle, ↥K₀ᶜ), IsMeridianLoop (standardOrientation 3) K₀ a₀ D γ₀ ∧
      ∀ w, φ (γ₀ w : E3) = (γ w : M) := by
  obtain ⟨χ, hloc, hinj, hor, haxis, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
  set P := hφ.toPartialDiffeomorphOfInjective hi
  have hr : ∀ x, χ x ∈ range φ := fun x => by
    by_contra hx
    obtain ⟨h0, h1⟩ := (haxis x).1 (hK _ hx)
    have hz : x = !₂[0, 0, x 2] := by ext k; fin_cases k <;> simp [h0, h1]
    rw [hz, (hsa _).2, ← ha _ (hsa _).1] at hx
    exact hx (mem_range_self _)
  choose χ₀ hχ₀ using hr
  have hχ : φ ∘ χ₀ = χ := funext hχ₀
  have hsymm : ∀ x, P.symm (φ x) = x := fun x => P.left_inv (mem_univ x)
  have heq : χ₀ = P.symm ∘ χ := funext fun x => by rw [comp_apply, ← hχ₀ x, hsymm]
  have hl₀ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ₀ x := fun x => by
    rw [heq]
    exact (hloc x).comp (K := 𝓡 3) (P := E3) ⟨P.symm, P.map_source (show χ₀ x ∈ univ from
      mem_univ _) |> fun h => (hχ₀ x ▸ h : χ x ∈ P.target), fun _ _ => rfl⟩
  have ho₀ : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) χ₀ :=
    fun x => PreservesOrientationAt.of_comp_left (ho (χ₀ x)) (by rw [hχ]; exact hor x)
      ((hφ _).mdifferentiableAt (by simp)) ((hl₀ x).mdifferentiableAt (by simp))
  have hmem : ∀ w : Circle, χ₀ !₂[(w : ℂ).re, (w : ℂ).im, 0] ∈ K₀ᶜ := fun w h =>
    (γ w).2 (by rw [hw, ← hχ₀]; exact (hK₀ _).2 h)
  refine ⟨⟨fun w => ⟨_, hmem w⟩, ((continuous_iff_continuousAt.2 fun x =>
      (hl₀ x).contMDiffAt.continuousAt).comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop))).subtype_mk _⟩,
    ⟨χ₀, hl₀, fun x y e => hinj (by rw [← hχ₀, ← hχ₀, e]), ho₀,
      fun x => ((hK₀ _).symm.trans (by rw [hχ₀]; exact haxis x)),
      ⟨s, hs, hsc, fun z => ⟨(hsa z).1, hi ?_⟩⟩, fun w => rfl⟩,
    fun w => (hχ₀ _).trans (hw w).symm⟩
  rw [hχ₀, (hsa z).2, ha _ (hsa z).1]

end Canon

end
