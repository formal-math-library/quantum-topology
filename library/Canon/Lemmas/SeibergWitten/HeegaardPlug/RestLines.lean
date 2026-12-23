/-
Lines without clocks between static ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndPartners
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.EndTerms

/-!
# Lines without clocks

The curve of a line in a plug leads from one static end to another, if it comes to rest at their
reference curves. If the line has no clocks and no columns, and its equation on the wide strip has
the sign one, then this is all that common signs read of it.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.isRestCurve`
-/

open Filter FloerAnalysis.Orientation HeegaardFloer Manifold Metric MonopoleFloer
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set
open Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Lines without columns and clocks. -/
private theorem hasLine_of_eq_zero {f : ℂ → ℝ} {Θ : ℝ → Y → ℝ} {k k' : ℕ}
    {X : WideCurve Y (E.genus + 1 - 1)} {G : Fin k → ℝ → ℝ → Y → SpinorPair}
    {W : ℝ → Fin k' → ℝ → Y → SpinorPair} {A' φ : ℝ → ℝ → Y → ℍ[ℝ]}
    {z : ℝ → ℝ → MonopoleFloer.Field Y} (h : X.HasLine he u Z f Θ G W A' φ z) (hk : k = 0)
    (hk' : k' = 0) : X.HasLine he u Z f Θ (m := 0) (n := 0) nofun (fun _ => nofun) A' φ z := by
  subst hk hk'
  convert h

/-- Partners of lines without columns. -/
private theorem hasPartner_of_eq_zero {f : ℂ → ℝ} {k : ℕ} {v : ℝ → Y → Fin 3 → ℝ} {Θ : ℝ → Y → ℝ}
    {X : WideCurve Y (E.genus + 1 - 1)} {G : Fin k → ℝ → ℝ → Y → SpinorPair}
    {A' φ : ℝ → ℝ → Y → ℍ[ℝ]} {Q : Partner Y _} (h : X.HasPartner he u v Z f Θ G A' φ Q)
    (hk : k = 0) : X.HasPartner he u v Z f Θ (m := 0) nofun A' φ Q := by
  subst hk
  convert h

/-- **The curve of a line without columns and clocks** from the static end `l` to `l'`, beside the
static end `l₀`. -/
theorem AlignedField.PlugLine.isRestCurve (Λ : N.PlugLine s Z vortexProfile he u)
    (hN : N.IsExchangeScale s Z) (hH : H.core < B) (hs : s.handle.IsRaised H s.left s.right)
    (hA : Disjoint A (F.short.image F.short.radius)) (hm : ∀ y, m y ⬝ᵥ m y = 1)
    {C₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
      (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ}
    (hC : ∀ i j, C₀ i j ≠ 0 → i.isLeft = j.isLeft ∧ ∀ p ∈ ball 0 (s.right + s.room),
      m (N.handle j p) = m (N.handle i p))
    (hn : Λ.n = 0) (hl : Λ.l = 0) (hX : Λ.curve.Z = ∅) {l l' l₀ : N.StripLabel Ω s n₀ m}
    (hl₀ : l₀.1.2 = 0) (hlZ : l.IsOver Z ∧ l'.IsOver Z ∧ l₀.IsOver Z)
    (hle : l.1.1.1.frame = e ∧ l'.1.1.1.frame = e) (hu : ∀ y, u y = l.1.1.1.vector (m y) y)
    (hend : ∀ p ∈ ({(-1, l), (1, l')} : Set (ℝ × N.StripLabel Ω s n₀ m)), ∃ X₀,
      Λ.curve.IsEnd he u Z p.1 X₀ ∧
        X₀.HasSameEnd he u Z (p.2.curve.curve.turned (N.wholeTurn p.2.1.2)))
    (hdir : (∀ᶠ t in atBot, (Λ.surface.field t).field = l.1.1.1.field) ∧
      ∀ᶠ t in atTop, (Λ.surface.field t).field = l'.1.1.1.field)
    (ht : ∀ᶠ r in atTop, ∃ γ ∈ gaugeGroup Y, ∃ γ' ∈ gaugeGroup Y,
      TendsToField e atBot (Λ.monopole r) (gaugeField he u γ (l.curve.monopole r)) ∧
        TendsToField e atTop (Λ.monopole r) (gaugeField he u γ' (l'.curve.monopole r)))
    (hsign : ∀ {σ₁}, N.AreStripSigns Ω s n₀ m Z σ₁ →
      Tendsto (Λ.curve.stripTerm Z) atBot (𝓝 (l.term Z)) →
      Tendsto (Λ.curve.stripTerm Z) atTop (𝓝 (l'.term Z)) →
      let S := greenOperator Z.green (Λ.curve.stripTerm Z)
      S.IsInvertible ∧ σ₁ l l' (withoutBorder S) = 1) :
    N.IsRestCurve Ω s Z he u C₀ Λ.monopole l l' l₀ Λ.curve := by
  obtain ⟨X₀, h1, h2⟩ := hend _ (.inl rfl)
  obtain ⟨X₁, h3, h4⟩ := hend _ (.inr rfl)
  have hd : direction he u = m := by
    obtain ⟨h5, -⟩ := hle
    subst h5
    obtain rfl : u = fun y => l.1.1.1.vector (m y) y := funext hu
    exact ExactField.direction_eq hm
  obtain ⟨Q, h5, h6⟩ := Λ.exists_isEndPartner hN hH hs hA hd hm hC hl₀ hlZ.2.2
    (K := N.inFrame l.1.1.1) (K' := N.inFrame l₀.1.1.1) ⟨hle.1, rfl⟩ ⟨rfl, rfl⟩
  have hform {l : N.StripLabel Ω s n₀ m} (h : l.IsOver Z) : l.curve.form = l.1.1.1.field :=
    h.elim fun _ h => h.2.form_eq
  refine ⟨hX, ⟨Λ.turn, fun _ => Λ.weight, Λ.start.A, Λ.start.φ, X₀, X₁, Q, {
    frame_eq := hle
    isOver := ⟨hlZ.1, hlZ.2.1⟩
    exists_line := ⟨Λ, rfl, rfl, rfl⟩
    hasLine := hasLine_of_eq_zero Λ.hasLine hl hn
    isEnd_start := h1
    isEnd_end := h3
    hasSameEnd_start := h2
    hasSameEnd_end := h4
    tendsto_direction := fun y => ⟨?_, ?_⟩
    tendsToField := ht }, h5, hasPartner_of_eq_zero h6 hl⟩, fun {σ₁} hσ => hsign hσ ?_ ?_⟩
  · rw [hform hlZ.1]
    exact tendsto_const_nhds.congr' (hdir.1.mono fun t h =>
      congrFun (congrArg N.exchangeUnit h.symm) y)
  · rw [hform hlZ.2.1]
    exact tendsto_const_nhds.congr' (hdir.2.mono fun t h =>
      congrFun (congrArg N.exchangeUnit h.symm) y)
  · rw [AlignedField.StripLabel.term, ← h2.stripTerm_eq]
    exact h1.tendsto_stripTerm_atBot
  · rw [AlignedField.StripLabel.term, ← h4.stripTerm_eq]
    exact h3.tendsto_stripTerm_atTop

end SeibergWitten.HeegaardPlug
