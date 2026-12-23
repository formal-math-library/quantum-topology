/-
The ratio of the ends of a line in the second copy of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FramedExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OppositeMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwappedStops
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PairRatios

/-!
# The ratio of the ends of a line in the second copy

The labels of the static ends have signs, if two copies of the plug stand beside each other. A line
in the second copy comes to rest near the static curves of two labels. Beside each static partner in
the first copy its sign is the product of those of the labels.

## Main result

* `SeibergWitten.HeegaardPlug.holdsWithScale_isRatioBeside_stop_snd`: **the ratio of the ends of a
  line** in the second copy.
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  {m : Y → Fin 3 → ℝ}

/-- Late monopoles of a label are nondegenerate. -/
private theorem AlignedField.StripLabel.eventually_isNondegenerate {thin : Set (E.Surface × ℝ)}
    {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {d ε δ μ B : ℝ}
    {H : Handle w d} {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀}
    {s : FineScale w d} {n₀ : ℕ} {l : N.StripLabel Ω s n₀ m} {Z : StripSize (E.genus + 1 - 1)}
    (hl : l.IsOver Z) : ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {Q : DataPath Y V} {v : V}, Q.direction = m → (Q.frame v = fun k y => -l.1.1.1.frame k y) →
        ∃ h, ((Q.datum v).perturb (q := fun _ => (r • l.curve.form, 0)) h).IsNondegenerate
          (reverseField (fun _ => l.curve.monopole r) 0) := by
  obtain ⟨k, -, hX⟩ := hl
  filter_upwards [hX.isStationary, hX.isNondegenerate] with r h2 h3 V _ _ Q v hQ hQv
  subst hQ
  rw [hX.form_eq]
  exact (ExactField.exists_isNondegenerate_iff hQv).2 ⟨h2, h3⟩

/-- **The ratio of the ends of a line in the second copy**, beside a static partner in the first
one: the product of the signs of their labels. The labels have no turns, and the equation on the
strip is invertible. -/
theorem holdsWithScale_isRatioBeside_stop_snd (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (hw : 0 < w)
    (Ω : StripSigns E or P ν δ₀) (hm : ∀ y, m y ⬝ᵥ m y = 1) (n₀ : ℕ)
    (b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds)
    (hb : ∀ (n : ℕ) {d : ℝ} (sc : FineScale w d) (K : ℝ), b n { sc with bound := K } = b n sc)
    (m' k' : ℕ) :
    HoldsWithScale F w A P ν ε δ fun {n _ H _ B} sc _ N => ∀ {Z}, N.IsStripSize sc Z →
      Z.toStripBounds = b n sc → ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {C₀ : Matrix _ _ ℝ} {v : ℝ → Y → Fin 3 → ℝ}
        {θ : ℝ → Y → ℝ} {G : Fin m' → ℝ → ℝ → Y → SpinorPair} {w' : Fin k' → ℝ → Y → SpinorPair}
        {A' φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y}
        {l l' l₀ : N.StripLabel Ω sc n₀ m} {X₀ X₁ X : WideCurve Y (E.genus + 1 - 1)}
        {K K' : ExactField (-o)} {Q : Partner Y _} {χ : ℂ → ℝ},
      (∀ y, u y = l.1.1.1.vector (m y) y) →
      N.IsLabelledCurve Ω sc Z he u v θ G w' A' φ z l l' X₀ X₁ X →
      N.IsEndPartner Ω sc Z C₀ K K' A' φ l₀ Q → K.form = N.form → K'.form = N.form → K.frame = e →
      K'.frame = Q.frame → X.HasPartner he u v Z vortexProfile θ G A' φ Q →
      C₀ ∈ Matrix.orthogonalGroup _ ℝ → (∀ i j, C₀ i j ≠ 0 → i.isLeft = j.isLeft ∧
        IsFrameIdentification e Q.frame (N.exchange i j (H.radius 0)) ∧
          ∀ p ∈ ball 0 B, m (N.handle j p) = m (N.handle i p)) →
      l.1.2 = 0 → l'.1.2 = 0 → (greenOperator Z.green (X.stripTerm Z)).IsInvertible →
    ∀ K₀ : ℝ, ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {Q₁ Q₂ : DataPath Y V} {v₁ : V}, Q₁.direction = m → Q₂.direction = m →
      (Q₁.frame v₁ = fun k y => -e k y) → (Q₂.frame v₁ = fun k y => -Q.frame k y) →
      let D := Q₁.datum v₁
      let D' := Q₂.datum v₁
      let R : PathOperator (Completion (SmoothSection D.pairs)) :=
        oppositeOperator (D.green D.massTerm)
      let R' : PathOperator (Completion (SmoothSection D'.pairs)) :=
        oppositeOperator (D'.green D'.massTerm)
      let κ := Z.M / Z.r
      -- the signs
      ∀ {ρ ρ' S}, D.IsLimitLine ρ → N.AreStopSigns Ω n₀ sc r Q₂ Q₁ v₁ ρ' ρ C₀ᵀ S →
      -- the ends of the line
      ∀ {s₀ t₀ : D.Limit} {γ : Y → ℂ} {τ ε₁ : ℝ}
        {s t : MovedEnd (IntervalFunctions _ Z.α Z.β) (Completion (SmoothSection D.pairs))}
        {b' : unitInterval → ℝ →ᵇ D.ZeroTerm}
        {W : unitInterval → Fin k' → SquarePaths (Completion (SmoothSection D.pairs))}
        {N₁ N₂ : SquarePaths (IntervalFunctions _ Z.α Z.β) →L[ℝ]
          SquarePaths (Completion (SmoothSection D.pairs))},
        γ ∈ gaugeGroup Y → (∀ y, Q.first.cosine y ≠ 0 → γ y = 1) → τ ∈ Ioc 0 (1 / 64) →
        s.start = D.massTerm - t₀.term → t.start = D.massTerm - s₀.term →
        (∀ t₁, D.IsLimitAt (r • l.curve.form) (reverseField (fun _ => l.curve.monopole r) 0) t₁ →
          ∃ k : D.turns, t₀ = k • t₁) →
        (∀ t₁, D.IsLimitAt (r • l'.curve.form) (reverseField (fun _ => l'.curve.monopole r) 0) t₁ →
          ∃ k : D.turns, s₀ = k • t₁) →
        WideCurve.HasOperators (D := D) he u Z vortexProfile Z.cutoff τ √r χ ε₁ w' (A' √r) (φ √r)
          D.massTerm γ v (N.exchangeUnit l.curve.form) (N.exchangeUnit l'.curve.form) Q.first.v s t
            b' W N₁ N₂ X X₀ X₁ →
      s.β₁ = l.term Z ∧ t.β₁ = l'.term Z ∧ ∃ (s' : CoupledEnd _ _) (B J C : _),
        Q.IsCopy v he u Z vortexProfile Z.cutoff √r
          (fun V => D.oppositePath γ (turnBack v Q.first.v 1 V)) R
          (fun V => D'.oppositePath 1 (turnBack Q.turn Q.v 1 V)) R' s' B J C ∧
        ((∀ x, x = s.toCoupledEnd ∨ x = t.toCoupledEnd →
            IsBoundedEnd K₀ Z.green R (D'.besideStrip Z D'.massTerm) J C κ x (s'.path κ 1)) →
          IsRatioBeside 1 (D.besideStrip Z D.massTerm) (D'.besideStrip Z D'.massTerm) J C (s.path κ)
            (t.path κ) (s'.path κ 1) (N.endSigns Ω sc n₀ m Z D ρ (l, t₀) (l', s₀))
            (S (l₀.1.1, 0) l.1.1 * S (l₀.1.1, 0) l'.1.1 : ℤˣ)) := by
  refine ((hA.holds_exists_isExchange_of_frames hw).and
    (holdsWithScale_pairSign_eq hA hF hwind hw Ω hm n₀ b hb m' k')).mono ?_
  intro n d H μ B sc η N h Z hZ hbZ e he u C₀ v θ G w' A' φ z l l' l₀ X₀ X₁ X K K' Q χ hu hX hQ hK
    hK' hKe hKQ hP hC hC' hl hl' hi K₀
  refine (((h.2 (χ := χ) hZ hbZ hu hX hQ hK hK' hKe hKQ hP hC hC' K₀).and
    (AlignedField.StripLabel.eventually_isNondegenerate hX.isOver.1)).and
      (AlignedField.StripLabel.eventually_isNondegenerate hX.isOver.2)).mono fun r h' => ?_
  intro V _ _ Q₁ Q₂ v₁ hd₁ hd₂ hf₁ hf₂ D D' R R' κ ρ ρ' S hρ hS s₀ t₀ γ τ ε₁ s t b' W N₁ N₂ hγ hγ1
    hτ hs ht' ht₀ hs₀ hO
  subst hd₂ hKe
  have h2 : Q₂.frame v₁ = fun k y => -K'.frame k y := hKQ ▸ hf₂
  refine (h.1 hZ hC hK hK' (hKQ ▸ hC') hd₁ rfl hf₁ h2).elim fun J h3 => h3.elim fun C hJ => ?_
  refine (hS.exists_arePairSigns_swap hZ hK hK' hf₁ h2 hJ).elim fun _ h3 => h3.elim fun E' h3 => ?_
  have h4 := h'.1.1 hd₁ rfl hf₁ hf₂ hJ hρ (hS Z hZ).2.2.1 h3.1 hγ hγ1 hτ hs ht' ht₀ hs₀ hO
  refine ⟨h4.1, h4.2.1, h4.2.2.elim fun s' h5 => h5.elim fun B' h5 => h5.elim fun t₁ h5 =>
    h5.elim fun t₂ h5 => h5.elim fun t' h5 => h5.elim fun a h5 => h5.elim fun a₁ h5 =>
      h5.elim fun a' h5 => ⟨s', B', J, C, h5.1, fun hK₀ => ?_⟩⟩
  refine (h5.2.2.2.2 hK₀).elim fun p h6 => h6.elim fun p' h6 => h6.elim fun q h6 => ?_
  have h7 : greenOperator Z.green (X.stripTerm Z) ∈ greenHull 1 Z.green (l.term Z) (l'.term Z) := by
    rw [← h4.1, ← h4.2.1]
    have h7 (t : ℝ) : X.stripTerm Z t = X.stripTerm Z (1 * t) := by rw [one_mul]
    exact subset_hull _ ⟨_, hO.tendsto_stripTerm.1.congr h7, hO.tendsto_stripTerm.2.congr h7, rfl⟩
  have h8 := h3.2 hl hl' (h'.1.2 hd₁ h5.2.1.1) (h'.2 hd₁ h5.2.2.1.1) ⟨_, h7, hi⟩ h5.2.1 h5.2.2.1
    h5.2.2.2.1 h6.1 h6.2.1 h6.2.2.1 h6.2.2.2.1 h6.2.2.2.2.1
  rw [show l₀.1 = (l₀.1.1, 0) from Prod.ext rfl hQ.turns_eq] at h8
  exact (congrArg _ h8).mp h6.2.2.2.2.2

end SeibergWitten.HeegaardPlug
