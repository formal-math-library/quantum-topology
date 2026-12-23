import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.Sectioned
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.LowerOrOff
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheetSwap

/-!
# A good sheet that lowers the children or sections the cores

A sheet that is off the cores above half the height of their fingers is changed, and the frame with
it, so that it meets each core in cross-sections only.

## Main results

* `Canon.Sutured.Frame.exists_lower_or_sectioned`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {O : Set SphereThree} {P : Piece SphereThree} {φ : SphereThree → ℂ}

/-- A good sheet of a class that is not zero is swapped so that the children are lower in the
measure, or so that it meets each core of a frame of the same measure in cross-sections only. -/
theorem Frame.exists_lower_or_sectioned {G : (SphereThree → ℂ) → Prop}
    (hswap : ∀ φ φ', G φ → P.IsSheet φ' → P.MeetsEdge φ' → EqOn φ' φ P.edge →
      (∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) →
      (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      eulerCharacteristic (P.sheet φ) ≤ eulerCharacteristic (P.sheet φ') → G φ')
    (hG : ∀ χ, G χ → P.IsSheet χ ∧ P.MeetsEdge χ ∧ (∀ Q, P.IsChild χ Q → Q.IsTaut) ∧
      (∀ Q, P.IsChild χ Q → Q.sutures.Nonempty) ∧
      ∀ a : {y | 0 < P.height y ∧ χ y = 1}, Injective (FundamentalGroup.map
        (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
          C({y | 0 < P.height y ∧ χ y = 1}, {y | 0 < P.height y})) a))
    (hE : IsConnected P.edge) (F : Frame O P) (hφ : G φ) (hne : ¬ IsNullSheet P φ) :
    ∃ φ', G φ' ∧ ¬ IsNullSheet P φ' ∧
      ((∃ ε, P.IsAdmissibleWidth φ' ε ∧ ∀ P', P.IsChildOfWidth φ' ε P' →
          ∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) ∨
        ∃ F' : Frame O P, F'.measure = F.measure ∧ ∀ i, F'.IsSectioned φ' i) := by
  obtain ⟨η, hη, hfinger⟩ := F.exists_fingerHeight
  obtain ⟨φ₁, ⟨hG₁, hne₁⟩, h⟩ := F.exists_lower_or_off
    (G := fun χ => G χ ∧ ¬ IsNullSheet P χ)
    (fun χ χ' hχ h1 h2 h3 h4 h5 h6 => ⟨hswap χ χ' hχ.1 h1 h2 h3 h4 h5 h6,
      fun h => hχ.2 (h.of_class h4)⟩)
    (fun χ hχ => hG χ hχ.1) hE ⟨hφ, hne⟩ (half_pos hη)
  rcases h with h | hoff
  · exact ⟨φ₁, hG₁, hne₁, .inl h⟩
  obtain ⟨hs, hm, -⟩ := hG φ₁ hG₁
  obtain ⟨φ₂, h1, h2, h3, h4, h5, h6, h⟩ := F.exists_sectioned_of_off hη hfinger hs hm hoff
  exact ⟨φ₂, hswap φ₁ φ₂ hG₁ h1 h2 h3 h4 h5 h6, fun h' => hne₁ (h'.of_class h4), .inr h⟩

end Canon.Sutured

end
