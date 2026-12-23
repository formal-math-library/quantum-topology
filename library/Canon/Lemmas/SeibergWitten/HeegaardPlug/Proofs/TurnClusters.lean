/-
The clusters of the monopoles for both ways of a turn about a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FamilyClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnStars

/-!
# The monopoles for the ways of a turn

Two ways of fields belong to a turn about a handle: one through copies and slides, and one through
the field of the plug. They are the sides of squares of fields. For large multiples of these fields
the monopoles have the same labels over both squares.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForTurns_hasClusters`
-/

open ContinuousLog Filter HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot
open Set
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
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T)
  {a : ℝ} (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {I : Type*} [Finite I] (y : I → E.spinGenerators s)
  (x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
  (k : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx ha hm hm1

/-- **The data of both ways of a turn** have clusters with the same labels. -/
theorem exists_holdsForTurns_hasClusters :
    HoldsForTurns F w A P ν ε δ a x' m y x k fun {n _ _ _ _} _ _ _ _ r _ _ _ _ _ X X' lab =>
      ∀ i, ∃ κ γ η C : ℝ, ∃ b b',
        (X i).HasClusters (Icc 0 6 ×ˢ Icc 0 1) lab a κ b γ η C
          ((F n).reducibleValue (A n) / 4 * r ^ 2) ∧
        (X' i).HasClusters (Icc 0 7 ×ˢ Icc 0 1) lab a κ b' γ η C
          ((F n).reducibleValue (A n) / 4 * r ^ 2) := by
  refine HoldsForTurns.of_forall (Ψ := fun _ {n _ _ _ _} _ _ _ _ r _ _ _ _ _ X X' lab =>
    ∃ κ γ η C : ℝ, ∃ b b', X.HasClusters (Icc 0 6 ×ˢ Icc 0 1) lab a κ b γ η C
      ((F n).reducibleValue (A n) / 4 * r ^ 2) ∧ X'.HasClusters (Icc 0 7 ×ˢ Icc 0 1) lab a κ b' γ η
        C ((F n).reducibleValue (A n) / 4 * r ^ 2)) fun i => ?_
  have : Nonempty (E.spinGenerators s) := ⟨y i⟩
  obtain ⟨γ, η, C, hη, ε₀, hε₀, h⟩ := exists_holds_hasClusters (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx ha hm hm1
  refine ⟨η / (2 * (E.genus + 1 - 1 : ℕ) + 1), by positivity, ε₀, hε₀,
    fun μ hμ ε₁ hε₁ hf C₀ hC hC1 hC2 hC3 => (h ε₁ hε₁ hf C₀ hC hC1 hC2 hC3 μ ?_).holdsWithScale.mono
      fun {n _ _ _ _} σ ξ N h G G₀ Q hG hQ hG₀ hs Z₀ Z₁ K K' hZ => ?_⟩
  · have h1 := (le_div_iff₀ (by positivity)).1 hμ.2
    nlinarith [hμ.1]
  obtain ⟨-, -, Θ, hK⟩ := hZ ()
  have hm' {Z : ℝ × ℝ → ExactField (-o)} (hZ : (F n).IsVariantFamily (A n) L μ Z) :
      ∃ b : ℝ × ℝ → ℝ, ∀ p, (Z p).IsZeroEnergy m (b p) :=
    (IsMildPath.exists_continuous_isZeroEnergy (fun hγ => hZ.isMildPath hγ) hm hm1).imp
      fun _ h => h.2
  obtain ⟨b, hb⟩ := hm' hK.isVariantFamily
  obtain ⟨b', hb'⟩ := hm' hK.isVariantFamily_straight
  filter_upwards [h G G₀ Q hG hQ hG₀ hs hK.isVariantFamily (isCompact_Icc.prod isCompact_Icc)
    fun p _ => hb p, h G G₀ Q hG hQ hG₀ hs hK.isVariantFamily_straight
      (isCompact_Icc.prod isCompact_Icc) fun p _ => hb' p] with r h h' D hD X X' hX
  obtain ⟨hX1, hX2⟩ := hX ()
  exact ⟨_, _, _, _, b, b', h D hD _ hX1.direction_eq fun p _ => hX1.eq p,
    h' D hD _ hX2.direction_eq fun p _ => hX2.eq p⟩

end SeibergWitten.HeegaardPlug
