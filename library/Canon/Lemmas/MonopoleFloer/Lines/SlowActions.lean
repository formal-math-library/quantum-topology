/-
The maps of slow lines and the action.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ControlledLimits
import Canon.Lemmas.MonopoleFloer.Lines.LineMaps
import Canon.Lemmas.MonopoleFloer.Lines.NearEquations

/-!
# The maps of slow lines and the action

The map of a slow moving cylinder commutes with the action of `U` up to a homotopy, which hardly
raises the values.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_action_sub_eq_of_isMapOf`
-/

open Finsupp MonopoleFloer
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open SpincBundle.Continuation (IsMapOf)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- **The action**: the maps of slow lines commute with it up to a homotopy, whose entries hardly
raise the values. -/
theorem exists_action_sub_eq_of_isMapOf (P : DataPath Y T) (t : T) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0,
    ∀ {s s'} {L : TimeLine s s'}, L.bound = 1 → L.IsSlow t ρ 1 → ∀ {c : (P.datum s).Change}
      {c' : (P.datum s').Change}, P.IsNearChange ρ c → P.IsNearChange ρ c' →
      ∀ {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'},
        let N := hr.counted d
        let N' := hr'.counted d'
        let V := (P.toLine L).change c c'
        ∀ {B}, V.bundle.IsFormRange V.core B → (∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ ρ) → ∀ {F},
          IsMapOf (N := N) (N' := N') V.ends (V.equation 1) B F → ∀ {p p'}
            (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
            (σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}),
            ∃ Z : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ),
              matrixEndomorphism
                  (fun a b : N'.CriticalClass => integralCut N'.orientation σ' a b) ∘ₗ F -
                F ∘ₗ matrixEndomorphism
                  (fun a b : N.CriticalClass => integralCut N.orientation σ a b) =
                N'.differential ∘ₗ Z + Z ∘ₗ N.differential ∧
              ∀ {a b}, Z (single a 1) b ≠ 0 → N.IsNext N'.toSliceDatum (-1) η a b := by
  obtain ⟨ρ, hρ, h⟩ := (P.isWideControl_isNext t).exists_relation hη 2
  refine ⟨ρ, hρ, ?_⟩
  intro s s' L hL1 hL c c' hn hn' hr d hr' d' N N' V B hB hBρ F hF p p' σ σ'
  obtain ⟨Q, hQ, hQo, ⟨ζ, hζ, h1⟩, rfl⟩ := hF
  have := N.isRegular.finite_criticalClass
  have := N'.isRegular.finite_criticalClass
  obtain ⟨A, hA, h2⟩ := SpincBundle.Continuation.exists_map_action_sub_eq (W := V.ends) (by simp)
    hQo hQ (fun A A' _ _ ht ht' => V.exists_isSection A A' ht ht') σ σ'
  refine ⟨-A, ?_, fun {a b} hab => ?_⟩
  · simp only [mapOfMatrix_eq_matrixEndomorphism] at hA
    rw [LinearMap.comp_neg, LinearMap.neg_comp, ← neg_add, ← hA, neg_sub]
  · obtain ⟨v, hv, h3, h4⟩ := h2 a b (by simpa using hab)
    have h5 : Q.problem (fun _ _ => ()) = V.bundle.problem ((V.equation 1).add fun _ => ζ) :=
      h1 ▸ rfl
    rw [h5] at h3 h4
    exact h (by rw [hL1]; norm_num) (hL.of_le one_le_two) hn hn' hr d hr' d' (hB.isForm hζ)
      (hB.tsupport_subset hζ) (hBρ ζ hζ) (by norm_num) hv h3 (by rwa [neg_neg])

end FurtherProofs.MonopoleKnot.DataPath
