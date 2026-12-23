/-
The bounds of curves between static ends, in the exchange with a static end.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelledCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillPartners

/-!
# Curves between static ends in the exchange

A curve in a plug leads from one static end to another. At both ends its equations on the strip are
those of the static ends, so they are invertible. Where the curve is exchanged with a third static
end, the explicit pairs of both are equal.

## Main result

* `SeibergWitten.HeegaardPlug.holdsWithScale_hasMildChange`: what the bounds of the equations along
  the curve read of both copies.
-/

open HeegaardFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L w : ℝ}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {δ₀ : ℝ} {n₀ : ℕ}
  {m : Y → Fin 3 → ℝ}

/-- The pairs of a curve between static ends and of a static end `Q` are equal where both copies are
exchanged. -/
private theorem AlignedField.IsEndPartner.hasMildChange {d : ℝ} {thin : Set (E.Surface × ℝ)}
    {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
    {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀}
    {s : FineScale w d} {Z : StripSize (E.genus + 1 - 1)}
    {C₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ} {K K' : ExactField (-o)}
    {A' φ : ℝ → ℝ → Y → ℍ[ℝ]} {l₀ : N.StripLabel Ω s n₀ m} {Q : Partner Y (E.genus + 1 - 1)}
    (hQ : N.IsEndPartner Ω s Z C₀ K K' A' φ l₀ Q) (hm : ∀ y, m y ⬝ᵥ m y = 1)
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {l : N.StripLabel Ω s n₀ m} (hl : l.1.1.1.frame = e)
    (hu : ∀ y, u y = l.1.1.1.vector (m y) y) {Λ : N.PlugLine s Z vortexProfile he u}
    (hA : Λ.start.A = A') (hφ : Λ.start.φ = φ) (v : ℝ → Y → Fin 3 → ℝ) (θ : ℝ → Y → ℝ)
    (X : WideCurve Y (E.genus + 1 - 1)) :
    (Q.firstCopy he u v θ A' φ X).HasMildChange ∧ Q.toCurveCopy.HasMildChange := by
  subst hA hφ
  obtain ⟨Λ', -, -, hA, hφ, -⟩ := hQ.exists_line
  have h1 {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
      {u' : (y : Y) → TangentSpace (𝓡 3) y} {l : N.StripLabel Ω s n₀ m} (hl : l.1.1.1.frame = e')
      (hu : ∀ y, u' y = l.1.1.1.vector (m y) y) : direction he' u' = m := by
    subst hl
    funext y
    have h2 : ∑ j, m y j ^ 2 = 1 := by simpa only [dotProduct, ← sq] using hm y
    rw [funext hu, l.1.1.1.direction_vector, h2, Real.sqrt_one, inv_one, one_smul]
  have h2 : Λ.AgreesWith Λ' 1 := Λ.agreesWith Λ' hQ.isExchangeScale.right_add_le fun i j h => by
    obtain rfl : i = j := by
      by_contra h3
      exact h (Matrix.one_apply_ne h3)
    exact ⟨rfl, fun p _ => by rw [h1 he hl hu, h1 _ hQ.frame_eq.symm hQ.field_eq]⟩
  have h3 := h2.pair_eq_self hQ.isExchangeScale.right_add_le
  constructor
  · rw [Partner.firstCopy, hQ.first_eq, ← hA, ← hφ]
    exact Λ.hasMildChange (Λ' := Λ') (m := C₀) (τ := -1) h3
  · unfold CurveCopy.HasMildChange CurveCopy.change
    rw [hQ.second_eq, ← hA, ← hφ]
    exact Λ'.hasMildChange (m := C₀ᵀ) (τ := 1) fun ρ t y hy => (h3 ρ t y hy).imp Eq.symm Eq.symm

/-- **What the bounds of the equations along a curve between static ends read of the strip and of
both copies**, if the curve is exchanged with the static end `l₀`. -/
theorem holdsWithScale_hasMildChange {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
    {ε δ : ℕ → ℝ} (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (n₀ : ℕ)
    (hm : ∀ y, m y ⬝ᵥ m y = 1) :
    HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N => ∀ {Z}, N.IsStripSize s Z →
      ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {i k : ℕ} {θ : ℝ → Y → ℝ}
        {G : Fin i → ℝ → ℝ → Y → SpinorPair} {W : Fin k → ℝ → Y → SpinorPair}
        {A' φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y}
        {l l' l₀ : N.StripLabel Ω s n₀ m} {X₀ X₁ X : WideCurve Y (E.genus + 1 - 1)} {C₀ K K' Q},
      (∀ y, u y = l.1.1.1.vector (m y) y) →
      N.IsLabelledCurve Ω s Z he u v θ G W A' φ z l l' X₀ X₁ X →
      N.IsEndPartner Ω s Z C₀ K K' A' φ l₀ Q →
        (greenOperator Z.green (.const ℝ (X₀.stripTerm Z 0))).IsInvertible ∧
        (greenOperator Z.green (.const ℝ (X₁.stripTerm Z 0))).IsInvertible ∧
        (Q.firstCopy he u v θ A' φ X).HasMildChange ∧ Q.toCurveCopy.HasMildChange := by
  refine (holdsWithScale_exists_areStripSigns hA Ω n₀).mono ?_
  intro n d H μ B s _ N h Z hZ e he u v i k θ G W A' φ z l l' l₀ X₀ X₁ X C₀ K K' Q hu hX hQ
  obtain ⟨σ, hσ⟩ := h hZ
  obtain ⟨Λ, -, hA', hφ⟩ := hX.exists_line
  rw [hX.hasSameEnd_start.stripTerm_eq, hX.hasSameEnd_end.stripTerm_eq]
  exact ⟨hσ.isGreenLine.isInvertible l, hσ.isGreenLine.isInvertible l',
    hQ.hasMildChange hm hX.frame_eq.1 hu hA' hφ v θ X⟩

end SeibergWitten.HeegaardPlug
