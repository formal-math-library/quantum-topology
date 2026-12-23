/-
The two-forms of the zeros of a sequence of solutions where the fields do not change.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn

/-!
# The two-forms of the zeros where the fields do not change

Where the fields of a sequence of solutions do not change from some index on, the two-forms of the
zeros are smooth and closed for large indices, and they vanish where the spinor is large.

## Main result

* `SeibergWitten.HeegaardPlug.PathSequence.IsSteadyOn.eventually_form_eq_zero`
-/

open EmbeddedContact Filter SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o} {D : ℝ} {N : ℕ} {O : Set M}

/-- **The two-forms of the zeros** are smooth and closed where the fields do not change, and they
vanish where the spinor is large. -/
theorem IsSteadyOn.eventually_form_eq_zero (h : P.IsSteadyOn D N O) : ∀ᶠ n in atTop,
    (∀ p : ℝ × M, p.2 ∈ O → p ∉ P.smallSet n → P.form n p = 0) ∧
      ∀ (Φ : ℂ × ℂ → ℝ × M) (W : Set (ℂ × ℂ)), IsOpen W →
        ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W → (∀ p ∈ W, (Φ p).2 ∈ O) →
          ContDiffOn ℝ ∞ (boxForm Φ (P.form n)) W ∧
            ∀ p ∈ W, extDeriv (boxForm Φ (P.form n)) p = 0 := by
  filter_upwards [h.isPathOn 1, eventually_ge_atTop N] with n hz hn
  have h1 (y : M) (hy : y ∈ O) : (P.field n).field y ⬝ᵥ (P.field n).field y = 1 := by
    rw [h.field_eq n hn y hy]
    exact h.dotProduct_self y hy
  have hdir := P.contMDiff_direction_field n
  have hn1 := P.direction_field_self n
  refine ⟨fun p hp hpZ => (P.isWindingForm n).eq_zero_of_eventually hdir hn1 (P.field n).contMDiff
    (hz.isPathAt 0 (by simp) _ hp).smooth (eventually_of_mem (h.isOpen.mem_nhds hp) h1) hpZ,
    fun Φ W hW hΦ hΦO => ?_⟩
  rcases W.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  · exact (P.isWindingForm n).contDiffOn_boxForm_of_forall hdir hn1 (P.field n).contMDiff
      (hz.isPathAt 0 (by simp) _ (hΦO p hp)).smooth hW hΦ fun p hp => h1 _ (hΦO p hp)

end SeibergWitten.HeegaardPlug.PathSequence
