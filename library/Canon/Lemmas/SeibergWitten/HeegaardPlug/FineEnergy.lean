/-
The energy of solutions for moving fields, for all fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsRisingTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InnerPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScreenMass

/-!
# The energy of solutions for fine fields

For all fine fields there is a function that grows along the field, off some closed pages. So the
energy of the solutions for moving fields that run forward is bounded in unit intervals of time, if
their masses on these pages are.

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.exists_integral_energyDensity_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The energy of the solutions for moving fields** that run forward, in unit intervals of time,
from their masses on some closed pages, for all fine fields. -/
theorem IsThinning.exists_integral_energyDensity_le {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T) (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀)
    (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ N =>
      ∀ ⦃e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x⦄
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) ⦃C : Set M⦄
        ⦃G : ℝ → ExactField o⦄ ⦃u : (x : M) → TangentSpace (𝓡 3) x⦄, N.RunsForward e C G →
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) →
        (∀ x, direction he u x ⬝ᵥ direction he u x = 1) → ∀ D E : ℝ,
        ∃ K, ∀ r ≥ K, ∀ v, IsMeanField e D G v → ∀ z,
          IsFlowOn he u (fun t _ => (r • v t, 0)) univ z →
          (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E * r) →
          (∀ s, ∫ p in Icc s (s + 1) ×ˢ (F n).screen, |r - ‖(z p.1).2 p.2‖ ^ 2|
            ∂(volume.prod (frameVolume e)) ≤ E) → ∀ s,
          ∫ p in Icc s (s + 1) ×ˢ univ, MovingPath.energyDensity he u (fun t => r • v t) z p.1 p.2
            ∂(volume.prod (frameVolume e)) ≤ K * r := by
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun _ d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
  filter_upwards [hA.eventually_disjoint_inner hF hD hshort
    (hA.eventually_isProductAt.mono fun n h q hq hq2 => (h q hq hq2).1),
    hA.tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n hdis hεn
  refine .of_forall fun α H' hH' _ => ?_
  filter_upwards [eventually_gt_atTop (H'.radius 0)] with B hB
  refine .of_forall fun η => ?_
  filter_upwards [hF.exists_rising hD ht hpos hw H' ((H'.le_radius 0 le_rfl).trans_lt hB),
    self_mem_nhdsWithin] with μ hrise hμ N hN
  intro e he C G u h hu hu1 D E
  obtain ⟨τ, hτ, hτN⟩ := hrise n (A n) P ν (ε n) (δ n) N hN
  exact h.exists_integral_energyDensity_le he hμ hB (hA.isClosed n)
    (hdis.mono_right ((F n).screen_subset_inner hD.lt hεn)).symm hτ hτN hu hu1 D E

end SeibergWitten.HeegaardPlug
