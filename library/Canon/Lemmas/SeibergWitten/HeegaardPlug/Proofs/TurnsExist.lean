/-
Properties of the turns of fine fields are properties of their still fields.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ClosedWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnStars
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantData

/-!
# Fine fields have turns

If the lifts of two still fields of a fine field differ by one turn about a handle, then the ways
between them exist, and so do their data. So a property of turns is a property of the still fields.

## Main result

* `SeibergWitten.HeegaardPlug.HoldsForTurns.holdsForStars`
-/

open FloerAnalysis Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **Properties of turns** are properties of the still fields: the ways between them exist. -/
theorem HoldsForTurns.holdsForStars (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hD : IsPlugDiagram E.upper E.lower c T) (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w) {a : ℝ}
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {I : Type*} [Finite I] {y : I → E.spinGenerators s}
    {x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hx : ∀ i j, P j (x i j) ∈ points (y i).1.1)
    {k : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)}
    {Φ : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, FineScale w d → ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → DataPath Y → ℝ → ExactField (-o) →
      (I → ExactField (-o)) → (I → ExactField (-o)) → (I → ℝ × ℝ → ExactField (-o)) →
      (I → ℝ × ℝ → ExactField (-o)) → (I → DataPath Y (ℝ × ℝ)) → (I → DataPath Y (ℝ × ℝ)) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop}
    (h : HoldsForTurns F w A P ν ε δ a x' m y x k Φ) :
    HoldsForStars F w A P ν ε δ a x' m
      (Sum.elim x fun i => Function.update (x i) (k i) (x i (k i) + w))
      fun σ η N Q r G₀ _ Z lab => ∃ K K' X X',
        Φ σ η N Q r G₀ (fun i => Z (.inl i)) (fun i => Z (.inr i)) K K' X X' lab := by
  have : Nonempty E.Surface := ⟨E.basepoint⟩
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  obtain ⟨ζ, hζ, ε₀, hε₀, h⟩ := h
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hf C hC hC1 hC2 hC3 => ((h ζ ⟨hζ, le_rfl⟩ ε₁ hε₁ hf C hC hC1 hC2
    hC3).and (HoldsForFineFields.finite_forall fun i => hA.holds_exists_isCopyWay hF hD ht hv hw
      ⟨(y i).1.2.2, (y i).1.2.1⟩ (hx i) (k i) hζ).holdsWithScale).mono ?_⟩
  rintro n _ _ _ _ σ η N ⟨h, hex⟩ G G₀ Q hG hQ hG₀ hs Z hZ
  choose Θ K K' hK using fun i => hex i G₀ (Z (.inl i)) (Z (.inr i)) hG.frame_eq hG.form_eq
    (hZ (.inl i)) (hZ (.inr i))
  have hm0 (y : Y) (h : m y = 0) : False := by simpa [h] using hm1 y
  filter_upwards [h G G₀ Q hG hQ hG₀ hs _ _ K K' fun i => ⟨hZ (.inl i), hZ (.inr i), Θ i, hK i⟩]
    with r h D hD
  choose X hX using fun i => (hK i).isVariantFamily.exists_dataPath hm hm0 r
  choose X' hX' using fun i => (hK i).isVariantFamily_straight.exists_dataPath hm hm0 r
  exact ⟨K, K', X, X', h D hD X X' fun i =>
    ⟨⟨(hX i).2.1, fun p => ⟨(hX i).1 p, (hX i).2.2 p⟩⟩, (hX' i).2.1, fun p =>
      ⟨(hX' i).1 p, (hX' i).2.2 p⟩⟩⟩

end SeibergWitten.HeegaardPlug
