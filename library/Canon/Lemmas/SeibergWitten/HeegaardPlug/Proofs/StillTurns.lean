/-
The signs of turns between still fields.
-/
import Canon.Lemmas.MonopoleFloer.Lines.SameTurns
import Canon.Lemmas.MonopoleFloer.Signs.TurnSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillMonopoles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillSegments

/-!
# Turns between still fields

Still fields for different lifts of one generator have one monopole with each label of small action.
Normal maps lead from one still field to another one, through the field of the plug, and they have
signs. These signs multiply, and they are unique.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForStars_turns`
-/

open Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint)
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

/-- **The signs of turns** between still fields of one generator multiply, and they are unique. -/
theorem exists_holdsForStars_turns (l : E.spinGenerators s × ℕ)
    (y : Fin 3 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (hy : ∀ i k, P k (y i k) ∈ SymmetricProductSpace.points l.1.1.1) :
    HoldsForStars F w A P ν ε δ a x' m y fun {n _ _ _ _} _ _ _ Q r G₀ _ G' lab =>
      (F n).action l.1.1.1 + l.2 ≤ a → ∀ {ρ κ}, (Q.opposite.datum r).IsLimitLine ρ →
        SliceDatum.IsPathSign ρ κ →
        let T (i j : Fin 3) (c : ℤˣ) : Prop := Q.opposite.HasTurnSign r
          ((F n).reducibleValue (A n) / 4 * r ^ 2) (r • G₀.field) (r • (G' i).field)
          (r • (G' j).field) lab a ρ κ l c
        T 0 0 1 ∧ (∀ c, T 0 1 c → T 1 0 c) ∧ (∀ c d, T 0 1 c → T 1 2 d → T 0 2 (c * d)) ∧
          ∀ c d, T 0 1 c → T 0 1 d → c = d := by
  refine (HoldsForStars.finite_forall fun i : Fin 3 => ((exists_holdsForStars_hasClusters_segment hE
    hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx ha hm hm1 (hy i)).and
      (exists_holdsForStars_monopole hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx hm hm1
        (hy i))).comp (b' := y) (fun _ => i) fun _ => rfl).mono ?_
  intro n d H μ B σ η N Q r G₀ G G' lab h1 hl ρ κ hρ hκ T
  have hs (i : Fin 3) : Q.opposite.HasSegment r ((F n).reducibleValue (A n) / 4 * r ^ 2)
      (r • G₀.field) (r • (G' i).field) lab a := by
    obtain ⟨⟨hw, b, γ, η, C, h1⟩, -⟩ := h1 i
    exact ⟨hw, h1.hasWays isCompact_Icc (convex_Icc 0 1)⟩
  have ho (i : Fin 3) {r₁ : ℝ} (hr₁ : 0 < r₁) : (Q.opposite.datum r).HasOnly (r • (G' i).field) l
      fun (X : (Q.opposite.datum r).LabelledDatum lab a) g μ =>
        X.HasSign ρ κ r₁ (r • (G' i).field) g μ := by
    obtain ⟨⟨hw, b, γ, η, C, h1⟩, h2⟩ := h1 i
    obtain ⟨z, hz, hzl, hu⟩ := h2 l.2 hl
    exact DataPath.AreForms.hasOnly_hasSign h1 (p := 1) ⟨zero_le_one, le_rfl⟩
      (by rw [one_smul, add_sub_cancel]) (l := l) hl hz hzl hu hρ hκ hr₁
  obtain ⟨⟨hw, b, γ, η, C, h2⟩, h3⟩ := h1 0
  refine ⟨?_, fun c h => h.symm hl (hs 0) (hs 1), fun c d h h' => ?_, fun c d h h' => ?_⟩
  · obtain ⟨z, hz, hzl, hu⟩ := h3 l.2 hl
    exact h2.exists_hasTurn_self (l := l) hl hz hzl hu hρ hκ
  · simpa only [T, Units.val_mul] using h.trans h' hl (hs 0) (hs 1) (hs 2) (ho 1)
  · exact Units.ext (h.eq h' (hs 0) (hs 1) (DataPath.AreForms.exists_labelledDatum h2 (p := 0)
      ⟨le_rfl, zero_le_one⟩ (by rw [zero_smul, add_zero])) (ho 0) (ho 1))

end SeibergWitten.HeegaardPlug
