/-
General position of a knot and its band for a height.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Morse
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Separate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# General position

Let the critical set of a height consist of finitely many points and of finitely many curves,
with a nondegenerate critical point on every plane across such a curve.  An isotopy of the
manifold puts a knot and its band in general position: two generic small motions, the first to
leave the critical set and the second to make the height Morse, and a small shift of the values.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isGeneralPosition`
-/

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {γ : ℝ → M} {α : ℕ}
  {a : ℝ × ℝ → M}

/-- **General position.** -/
theorem exists_isGeneralPosition (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a)
    {ι : Type*} [Finite ι] {c : ι → ℝ → M} (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i))
    {S : Finset M}
    (hcrit : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0 → x ∈ S ∨ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, c i t = x)
    (hval : (h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0}).Finite)
    (hnd : ∀ i t, ∀ ψ : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ → ∀ z, ψ z = c i t →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (c i t) = 0 → IsTransverseMeeting (c i) ψ z t →
        ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ (h ∘ ψ)) z u v ≠ 0) :
    ∃ T : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => T q.1 q.2) ∧
      T 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧ IsBandMap (T 1 ∘ γ) α (T 1 ∘ a) ∧
      AvoidsCritical h c S (T 1 ∘ γ) (T 1 ∘ a) ∧ IsGeneralPosition h (T 1 ∘ γ) (T 1 ∘ a) := by
  obtain ⟨n, Φ, hΦ⟩ := exists_isGenericFamily hh
  set μ : Measure (Fin n → ℝ) := volume
  have := neBot_ae_inf_nhds μ (0 : Fin n → ℝ)
  -- off the critical set
  obtain ⟨v₁, hv₁⟩ := (hΦ.eventually_avoidsCritical μ B hc hcrit).exists
  have B₁ := B.comp_diffeomorph (Φ v₁)
  -- Morse
  obtain ⟨v₂, hA₂, hγm, ham⟩ := ((hΦ.eventually_avoidsCritical μ B₁ hc hcrit).and
    (hΦ.eventually_morse μ hh B₁ hv₁ hnd)).exists
  have B₂ := B₁.comp_diffeomorph (Φ v₂)
  -- separated values
  obtain ⟨Θ, hΘ, hΘ0, hA₃, hG, -⟩ := exists_separated hh B₂ hA₂ hval hγm ham (P := fun _ => True)
    fun _ _ _ => Eventually.of_forall fun _ => trivial
  have hsmul : ∀ v : Fin n → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin n → ℝ) ∞ fun q : ℝ × M => q.1 • v := fun v =>
    (contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_fst
  refine ⟨fun s => ((Φ (s • v₁)).trans (Φ (s • v₂))).trans (Θ s), ?_, ?_, ?_⟩
  · exact hΘ.comp (contMDiff_fst.prodMk (hΦ.smooth.comp ((hsmul v₂).prodMk
      (hΦ.smooth.comp ((hsmul v₁).prodMk contMDiff_snd)))))
  · simp only [zero_smul, hΦ.map_zero, hΘ0]
    rfl
  · simp only [one_smul]
    exact ⟨B₂.comp_diffeomorph (Θ 1), hA₃, hG⟩

end Manifold3.SeifertIsotopy.Thin
