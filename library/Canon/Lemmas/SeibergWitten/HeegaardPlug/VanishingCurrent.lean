/-
Functionals on one-forms that vanish near the points of a manifold.
-/
import Canon.Lemmas.Manifold.SmallSupports
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Current

/-!
# Where a current vanishes

A functional that vanishes near all points is zero, by a partition of unity.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsInvariant.eq_zero`: functionals that vanish near all
  points off the zeros of the field.
* `SeibergWitten.HeegaardPlug.ExactField.IsCurrent.isInvariant`: currents are carried along by the
  flow.
-/

open Manifold Set
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o}
  {Λ : (M → Fin 3 → ℝ) → ℝ} {η : M → Fin 3 → ℝ}

/-- A functional that vanishes near all points off the zeros is zero. -/
theorem IsInvariant.eq_zero [T2Space M] [CompactSpace M] (h : G.IsInvariant Λ)
    (h0 : ∀ x, G.field x ≠ 0 → G.VanishesAt Λ x) (hη : G.IsTestForm η) : Λ η = 0 := by
  have hz : Λ 0 = 0 := h.eq_zero_of_dotProduct ⟨contMDiff_const, fun _ _ => .rfl⟩ fun x => by simp
  have hs {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : G.IsTestForm (f • η) :=
    ⟨hf.smul hη.contMDiff, fun x hx => (hη.eventuallyEq x hx).mono fun y hy => by simp [hy]⟩
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (1 : M → ℝ) ∧ Λ ((1 : M → ℝ) • η) = 0 := by
    refine induction_on_tsupport (I := 𝓡 3) contMDiff_const (.of_compactSpace _)
      (p := fun f => ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ Λ (f • η) = 0)
      ⟨contMDiff_const, by rwa [zero_smul]⟩ (fun f g hf hg => ⟨hf.1.add hg.1, ?_⟩) fun x _ => ?_
    · rw [add_smul, h.map_add (hs hf.1) (hs hg.1), hf.2, hg.2, add_zero]
    · by_cases hx : G.field x = 0
      · refine ⟨_, hη.eventuallyEq x hx, fun f hf hU => ⟨hf, ?_⟩⟩
        have h2 : f • η = 0 := funext fun y => by
          by_cases hy : f y = 0
          · simp [hy]
          · have h3 : η y = 0 := (hU (subset_tsupport f hy)).1
            simp [h3]
        rwa [h2]
      · obtain ⟨U, hU, h2⟩ := h0 x hx
        exact ⟨U, hU, fun f hf hfU => ⟨hf, h2 _ (hs hf)
          ((tsupport_smul_subset_left f η).trans (hfU.trans inter_subset_left))⟩⟩
  simpa using h1.2

/-- Currents from zeros to zeros are carried along by the flow. -/
theorem IsCurrent.isInvariant {J : Type*} [Fintype J] {x y : J → M} (h : G.IsCurrent x y Λ)
    (hx : ∀ j, G.field (x j) = 0) (hy : ∀ j, G.field (y j) = 0) : G.IsInvariant Λ where
  map_add hη hζ := h.map_add hη.contMDiff hζ.contMDiff
  eq_zero_of_dotProduct {η} hη h0 := by
    have h1 : Λ 0 = Λ 0 + Λ 0 := by
      simpa using h.map_add (η := 0) (ζ := 0) contMDiff_const contMDiff_const
    have h2 : Λ (η + -η) = Λ η + Λ (-η) := h.map_add hη.contMDiff hη.contMDiff.neg
    have h3 (z : M) (hz : G.field z = 0) : η z = 0 := (hη.eventuallyEq z hz).self_of_nhds
    have h4 : 0 ≤ Λ η := h.nonneg hη.contMDiff (fun z => (h0 z).ge) h3
    have h5 : 0 ≤ Λ (-η) := h.nonneg hη.contMDiff.neg (fun z => by simp [h0 z]) fun z hz => by
      simp [h3 z hz]
    rw [add_neg_cancel] at h2
    linarith
  map_gradient {f} hf h0 := by
    have h1 (z : M) (hz : G.field z = 0) : f z = 0 := (h0 z hz).self_of_nhds
    rw [h.map_gradient hf fun z hz => (h0 z hz).mono fun w hw => hw.trans (h1 z hz).symm]
    simp [h1 _ (hx _), h1 _ (hy _)]

end SeibergWitten.HeegaardPlug.ExactField
