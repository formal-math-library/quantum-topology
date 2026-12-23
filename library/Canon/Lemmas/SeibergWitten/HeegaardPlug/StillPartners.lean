/-
Two lines at rest in a plug: the bounds of their operators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugPartners
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingBounds

/-!
# Two lines at rest in a plug

Two lines in a plug whose curves are at rest are partners. So one number bounds the inverses of
their coupled static operators at all large scales.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.hasMildChange`: the pairs of two lines are the
  same where the fields are exchanged.
* `SeibergWitten.HeegaardPlug.holdsWithScale_hasBoundedEnds`: **one number bounds the operators** of
  two lines at rest.
-/

open Filter FloerAnalysis Manifold FurtherProofs.InstantonKnot Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

namespace AlignedField.PlugLine

variable {w d : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
  {H : Handle w d} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}
  {Z : StripSize g} {f : ℂ → ℝ} {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : M) → TangentSpace (𝓡 3) y} {Λ : N.PlugLine s Z f he u}
  {Λ' : N.PlugLine s Z f he' u'} {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}

/-- **Two lines at rest are partners**, without further columns. -/
theorem IsStill.hasPartner (hΛ : Λ.IsStill) (hN : N.IsExchangeScale s Z) (hH : H.core < B)
    (hs : s.handle.IsRaised H s.left s.right) (hA : Disjoint A (F.short.image F.short.radius))
    (hf : IsProfile (1 / 2) f) (h : Λ.AgreesWith Λ' 1) (hm : Λ.AgreesWith Λ' m) (hΛ' : Λ'.IsStill) :
    Λ.curve.HasPartner he u Λ.turn Z f (fun _ => Λ.weight) (m := 0) nofun Λ.start.A Λ.start.φ
      (Λ.partner Λ' m) :=
  have h1 := PlugLine.hasPartner hN hH hs hA hf h hm hΛ'
  { h1 with isExchangeable := hΛ.isExchangeable h1.isExchangeable }

/-- **Where two lines are exchanged**, their pairs are the same. -/
theorem hasMildChange {τ : ℝ} (h : ∀ ρ t y, Real.cos (N.exchangeAngle s y) ≠ 0 →
      Λ'.start.A ρ t y = Λ.start.A ρ t y ∧ Λ'.start.φ ρ t y = Λ.start.φ ρ t y) :
    (Λ.copy Λ' m τ).HasMildChange := by
  refine ⟨0, .of_forall fun ρ s' _ V _ => ?_⟩
  have h1 : (Λ.copy Λ' m τ).change s' ρ V = fun _ _ => 0 := funext₂ fun t y => by
    by_cases hy : Real.cos (N.exchangeAngle s y) = 0
    · simp [CurveCopy.change, copy, exchangeSide, hy]
    · have h2 := h ρ t y hy
      change (_ : ℝ) • fieldTerm _ _ (Λ'.start.A ρ t y - Λ.start.A ρ t y)
        (Λ'.start.φ ρ t y - Λ.start.φ ρ t y) _ = 0
      rw [h2.1, h2.2, sub_self, sub_self]
      simp [fieldTerm]
  rw [h1]
  simp [pathMean]

end AlignedField.PlugLine

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {w : ℝ}
  {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **One number bounds the operators of two lines at rest** at all large scales. -/
theorem holdsWithScale_hasBoundedEnds (hA : IsAligning F w A P ν ε δ δ₀) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) (B : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds)
    (hB : ∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), B n { s with bound := K } = B n s) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s _ N => ∀ {Z : StripSize g},
      Z.toStripBounds = B n s → N.IsExchangeScale s Z → ∀ {η}, IsEdgeCutoff Z.p₁ Z.q η →
      ∀ {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
        {u u' : (y : M) → TangentSpace (𝓡 3) y} {Λ : N.PlugLine s Z f he u}
        {Λ' : N.PlugLine s Z f he' u'} {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ},
      Λ.IsStill → Λ.AgreesWith Λ' 1 → Λ.curve.HasPartner he u Λ.turn Z f (fun _ => Λ.weight)
        (m := 0) nofun Λ.start.A Λ.start.φ (Λ.partner Λ' m) →
      (greenOperator Z.green (.const ℝ (Λ.curve.stripTerm Z 0))).IsInvertible →
      (greenOperator Z.green (.const ℝ (Λ'.curve.stripTerm Z 0))).IsInvertible →
      ∃ K₀, ∀ K ≥ K₀, ∀ᶠ ρ in atTop, Λ.curve.HasBoundedEnds he u Z f η Λ.turn (Λ.start.A ρ 0)
        (Λ.start.φ ρ 0) (Λ.partner Λ' m) K ρ := by
  refine (holdsWithScale_of_holdsForStrips hA
    (fun B => exists_hasBoundedEnds.{0} (g := g) B hf) B hB).mono ?_
  intro n d H μ B' s _ N h Z hZB hZ η hη e e' he he' u u' Λ Λ' m hΛ hp hQ hS hS'
  obtain ⟨δ, hδ, h⟩ := h Z hZB hZ.isStripSize ∅ finite_empty (fun _ h => h.elim) η hη
  obtain ⟨t, ht, h⟩ := h 1
    ⟨contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, fun h => h.elim, fun _ => rfl⟩
  have h1 := hp.pair_eq_self hZ.right_add_le
  exact h ∅ (empty_subset _) hΛ.region_eq hΛ.hasLine hQ
    (AlignedField.PlugLine.hasMildChange (τ := -1) h1)
    (AlignedField.PlugLine.hasMildChange (τ := 1) fun ρ t y hy => by simp [h1 ρ t y hy]) hS hS'
    hΛ.pair_eq

end SeibergWitten.HeegaardPlug
