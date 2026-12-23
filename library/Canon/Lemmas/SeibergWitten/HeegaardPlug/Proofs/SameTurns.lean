/-
Turns between data near the same still field.
-/
import Canon.Lemmas.MonopoleFloer.Lines.SameTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillMonopoles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillSegments

/-!
# Out and back in the plug

Normal maps lead from data near a still field to data near the field of the plug, and back to data
near the same still field.  Between the generators with one label they have the product of the
signs as their entry.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForStars_hasTurn_self`
-/

open Filter HeegaardFloer Manifold FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ}
  (hw : 0 < w) {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx ha hm hm1

/-- **Out and back.**  The normal maps between data near one still field, through data near the
field of the plug, have no sign. -/
theorem exists_holdsForStars_hasTurn_self {y : E.spinGenerators s}
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hy' : ∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) :
    HoldsForStars F w A P ν ε δ a x' m (fun _ : Unit => y')
      fun {n _ _ _ _} _ _ _ Q r G₀ _ G' lab =>
      let B := Q.opposite.datum r
      let v := r • (G' ()).field
      ∀ {ρ κ}, B.IsLimitLine ρ → SliceDatum.IsPathSign ρ κ → ∀ k : ℕ, (F n).action y.1.1 + k ≤ a →
        ∃ r₁ > 0, Q.opposite.HasTurn r ((F n).reducibleValue (A n) / 4 * r ^ 2) (r • G₀.field) v v
          (y, k) (fun v (X : B.LabelledDatum lab a) g μ => X.HasSign ρ κ r₁ v g μ) 1 := by
  refine ((exists_holdsForStars_hasClusters_segment hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT
    haL hx ha hm hm1 hy').and (exists_holdsForStars_monopole hE hD hz hF ht hcl hshort hwind hv hw
      hA hx' hLT haL hx hm hm1 hy')).mono ?_
  rintro n _ _ _ _ _ _ _ Q r G₀ _ G' lab ⟨⟨hw, b, γ, η, C, h⟩, h1⟩
  intro B v ρ κ hρ hκ k hk
  obtain ⟨z, hz, hzl, hu⟩ := h1 k hk
  exact h.exists_hasTurn_self (l := (y, k)) hk hz hzl hu hρ hκ

end SeibergWitten.HeegaardPlug
