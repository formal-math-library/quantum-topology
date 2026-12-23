/-
Labels of monopole Floer theory that one perturbation keeps.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Labels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance

/-!
# Labels kept by one perturbation

A blend of one perturbation without an additional one-form is this perturbation. So the perturbation
keeps the labels if they do not rise along its trajectories.

## Main result

* `FurtherProofs.MonopoleKnot.KeepsLabels.of_forall_exists_le`
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

include he in
/-- A blend of one perturbation without an additional one-form is this perturbation. -/
private theorem eq_of_isBlend {q : Unit → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {B : ℕ → ℝ} {n : ℕ} {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (h : IsBlend e q B n 0 p) : p = fun _ => q () := by
  obtain ⟨c, w, b, hw, hb, h⟩ := h
  have h0 (t : ℝ) : ((b t, 0) : MonopoleFloer.Field Y) = 0 := by
    refine eq_of_fieldNorm_sub_le_zero he (k := 0) ⟨hb.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩ ⟨contMDiff_const, contMDiff_const⟩ ?_
    have h1 := hb.fieldNorm_timeDeriv_le 0 0 t (by simp)
    rwa [sub_zero, show (b t, 0) = timeDeriv 0 (fun s => ((b s, 0) : MonopoleFloer.Field Y)) t by
      simp only [timeDeriv, iteratedDeriv_zero]]
  funext t x
  have h1 : w () t = 1 := by simpa using hw.sum_eq_one t
  rw [h, h0, add_zero, Finset.univ_unique, Finset.sum_singleton]
  exact (congrArg (· • q () x) h1).trans (one_smul ℝ _)

variable {u : (x : Y) → TangentSpace (𝓡 3) x} {Λ : Type*} [Preorder Λ]
  {lab : Λ → Set (MonopoleFloer.Field Y)} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **A perturbation keeps the labels** if they do not rise along its trajectories, and stationary
limits of pairs with labels have labels. -/
theorem KeepsLabels.of_forall_exists_le {E : ℝ}
    (h : ∀ x, IsStationary he u q x →
      (∀ k, ∀ r > 0, ∃ l, ∃ y ∈ lab l, IsSmoothField y ∧ fieldNorm e k (y - x) < r) →
        ∃ l, x ∈ lab l)
    (h' : ∀ z, IsFlowOn he u (fun _ => q) univ z →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E) → ∀ l,
        (∀ᶠ t in atBot, z t ∈ lab l) → ∃ m ≤ l, ∀ᶠ t in atTop, z t ∈ lab m)
    (B : ℕ → ℝ) (n : ℕ) : KeepsLabels he u lab (fun _ : Unit => q) B n 0 E := by
  refine ⟨fun {w x} _ hw hx => h x ?_, fun {p z l} hp hz hE => ?_⟩
  · have h1 : w () = 1 := by simpa using hw
    simpa [h1] using hx
  · obtain rfl := eq_of_isBlend (he := he) hp
    exact h' z hz hE l

end FurtherProofs.MonopoleKnot
