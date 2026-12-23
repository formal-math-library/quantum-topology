/-
The sign of a line in a plug beside its partner.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndRatios
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EqualPairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReferencePairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RotatedSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerEnds

/-!
# The sign of a line beside its partner

A line in a plug comes to rest near the static curves of two labels. Its operators have a sign
beside a static partner. We compare both ends of the line with the reference paths of their labels,
and so the signs of these paths give that of the line.

## Main result

* `SeibergWitten.HeegaardPlug.holdsWithScale_pairSign_eq`: **the sign of a line beside its
  partner.**
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion
open private areOpposite_datum from Canon.Lemmas.SeibergWitten.HeegaardPlug.ReferencePairs

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  {m : Y → Fin 3 → ℝ}

set_option maxHeartbeats 1000000 in -- the statement is long
/-- **The sign of a line beside its partner.** The ends of the line have the signs of the reference
paths of their labels. -/
theorem holdsWithScale_pairSign_eq (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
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
      ∀ {J C}, N.IsExchange sc Z K K' C₀ D.massTerm D'.massTerm J C →
      -- the signs
      ∀ {ρ : D.Limit → D.Limit → BorderFunction D.spinc.pairs.jets
          (Lp PairSpace 2 D.metric.cylinder.volume)} {σ₁ τ₀ τ₀' τ' E'}, D.IsLimitLine ρ →
        D.AreEndSigns D.massTerm ρ Z.green (fun l : N.StripLabel Ω sc n₀ m => l.term Z) σ₁ τ₀ →
        FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ)) (D.besideStrip Z D.massTerm)
          (D'.besideStrip Z D'.massTerm) J C
          (D.besideLimit Z D.massTerm fun l : N.StripLabel Ω sc n₀ m => l.term Z)
          (D'.besideLimit Z D'.massTerm fun l : N.StripLabel Ω sc n₀ m => l.term Z) τ₀ τ₀' τ' E' →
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
      s.β₁ = l.term Z ∧ t.β₁ = l'.term Z ∧ ∃ (s' : CoupledEnd _ _) (B : _)
        (t₁ t₂ : D.Limit) (t' : D'.Limit) (a a₁ : MovedEnd _ _) (a' : MovedEnd _ _),
        Q.IsCopy v he u Z vortexProfile Z.cutoff √r
          (fun V => D.oppositePath γ (turnBack v Q.first.v 1 V)) R
          (fun V => D'.oppositePath 1 (turnBack Q.turn Q.v 1 V)) R' s' B J C ∧
        l.IsPath Q₁ v₁ Z r D.massTerm t₁ a ∧ l'.IsPath Q₁ v₁ Z r D.massTerm t₂ a₁ ∧
        l₀.IsPath Q₂ v₁ Z r D'.massTerm t' a' ∧
        ((∀ x, x = s.toCoupledEnd ∨ x = t.toCoupledEnd →
            IsBoundedEnd K₀ Z.green R (D'.besideStrip Z D'.massTerm) J C κ x (s'.path κ 1)) →
          ∃ p p' q, p.1 = ((l, t₁), ⇑(a.path κ)) ∧ p'.1 = ((l', t₂), ⇑(a₁.path κ)) ∧
            q.1 = ((l₀, t'), ⇑(a'.path κ)) ∧
            ArePartnerPaths (D.besideStrip Z D.massTerm) (D'.besideStrip Z D'.massTerm) J C p.1.2
              q.1.2 ∧
            ArePartnerPaths (D.besideStrip Z D.massTerm) (D'.besideStrip Z D'.massTerm) J C p'.1.2
              q.1.2 ∧
            IsRatioBeside 1 (D.besideStrip Z D.massTerm) (D'.besideStrip Z D'.massTerm) J C
              (s.path κ) (t.path κ) (s'.path κ 1) (τ₀ (l, t₀) (l', s₀)) (E' p q * E' p' q)) := by
  refine (((holdsWithScale_exists_areReferenceLines hA hF hwind hw Ω hm n₀ b hb).and
    (hA.holdsWithScale_isRaised hF hwind)).and (holdsWithScale_exists_isEdgeCutoff hA hw)).mono ?_
  intro n d H μ B sc η N h Z hZ hZb e he u C₀ v θ G w' A' φ z l l' l₀ X₀ X₁ X K K' Q χ hu hX hQ hK
    hK' hKe hKe' hXQ hC hC' K₀
  -- the operators on the strip at the limits of the labels have inverses, or nothing is claimed
  by_cases hi : ∀ i : N.StripLabel Ω sc n₀ m,
    (greenOperator Z.green (.const ℝ (i.term Z))).IsInvertible
  swap
  · refine .of_forall fun r V _ _ Q₁ Q₂ v₁ _ _ _ _ J C _ ρ σ₁ τ₀ τ₀' τ' E' _ hτ₀ _ s₀ => ?_
    exact absurd (fun i => hτ₀.2.elim fun _ h => h.2.isGreenLine_left.isInvertible (i, s₀)) hi
  have hN := hQ.isExchangeScale
  have h₁ := h.1.2.2
  have hu' (y : Y) : u y = l'.1.1.1.vector (m y) y := by
    rw [hu, ExactField.vector, ExactField.vector, hX.frame_eq.1, hX.frame_eq.2]
  have hC₁ (i j) (hij : C₀ i j ≠ 0) : i.isLeft = j.isLeft ∧
      ∀ p ∈ ball 0 B, m (N.handle j p) = m (N.handle i p) := ⟨(hC' i j hij).1, (hC' i j hij).2.2⟩
  -- the reference lines of both labels
  refine (h.1.1 hZb hN hQ hK hK' hKe hKe' hC₁ hX.isOver.1 hX.frame_eq.1 hu hX.hasLine (.inl rfl)
    hX.isEnd_start hX.hasSameEnd_start (hi l) (hi l₀)).elim fun Λ hΛ => hΛ.elim fun Λ₀ hΛ => ?_
  refine (h.1.1 hZb hN hQ hK hK' hKe hKe' hC₁ hX.isOver.2 hX.frame_eq.2 hu' hX.hasLine (.inr rfl)
    hX.isEnd_end hX.hasSameEnd_end (hi l') (hi l₀)).elim fun Λ' hΛ' => hΛ'.elim fun Λ₀' hΛ' => ?_
  refine hX.exists_line.elim fun Λ₁ hΛ₁ => ?_
  have hA' (Λ : N.PlugLine sc Z vortexProfile he u) (ρ t t' : ℝ) (y : Y)
      (hy : y ∈ N.exchangeRoom sc) :
      A' ρ t y = Λ.start.A ρ t' y ∧ φ ρ t y = Λ.start.φ ρ t' y := by
    rw [← hΛ₁.2.1, ← hΛ₁.2.2]
    exact Λ₁.eq_of_mem_exchangeRoom Λ (fun _ => rfl) hy ρ t t'
  -- both ends of the line, the end of the partner, and the paths of the labels
  have hO := N.tsupport_subset_exchangeRoom sc hN.right_add_le
  have hO' : IsOpen (N.exchangeRoom sc) := isOpen_interior
  have hx := hΛ.eventually_apply_eq (h.2 hZ) ⟨hK, hK'⟩ ⟨hKe, hKe'⟩ hX.frame_eq.1 hu hQ
    (ς := -1) (by simp) hX.hasLine hX.isEnd_start hX.hasSameEnd_start hO' hO (hA' Λ) K₀
  have hy := hΛ'.eventually_apply_eq (h.2 hZ) ⟨hK, hK'⟩ ⟨hKe, hKe'⟩ hX.frame_eq.2 hu' hQ
    (ς := 1) (by simp) hX.hasLine hX.isEnd_end hX.hasSameEnd_end hO' hO (hA' Λ') K₀
  have hS : ∀ t, Q.curve.stripTerm Z t = Q.curve.stripTerm Z 0 :=
    hQ.exists_line.elim fun Λ h => h.2.1 ▸ h.1.stripTerm_eq
  have hs := hXQ.eventually_exists_isStaticEnd hS
    (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
    (StripSize.isEdgeCutoff_cutoff (h.2 hZ))
  have hB : 1 / 10 < B := by linarith [hN.right_add_le, sc.right_pos, sc.nine_le_room]
  have hp {i : N.StripLabel Ω sc n₀ m} (h' : i.IsOver Z) := h'.elim fun k hk =>
    AlignedField.StripLabel.exists_isPath hk.2 hB h₁.1 h₁.2.1 h₁.2.2.1.2 hZ hk.1 (h.2 hZ) hm
  refine (((hx.and hy).and (Real.tendsto_sqrt_atTop.eventually hs)).and ((hp hX.isOver.1).and
    ((hp hX.isOver.2).and (hp hQ.isOver)))).mono fun r h' => ?_
  intro V _ _ Q₁ Q₂ v₁ hd₁ hd₂ hf₁ hf₂ D D' R R' κ J C hJ ρ σ₁ τ₀ τ₀' τ' E' hρ hτ₀ hE' s₀ t₀ γ τ
    ε₁ s t b' W N₁ N₂ hγ hγ1 hτ hs₁ ht₁ ht₀ hs₀ hO
  have hD : AreOpposite e D.frame u D.field 0 0 := areOpposite_datum hX.frame_eq.1 hu hd₁ hf₁
  have hD' : AreOpposite Q.frame D'.frame Q.field D'.field 0 0 :=
    areOpposite_datum hQ.frame_eq.symm hQ.field_eq hd₂ hf₂
  have iD := Q₁.isInvertible_massTerm v₁
  have iD' := Q₂.isInvertible_massTerm v₁
  have hx := h'.1.1.1 hd₁ hd₂ hf₁ hf₂ hJ hρ hτ₀ hE' hγ hγ1 hτ hs₁ ht₀
    (hO.eventually_isLineEnd.mono fun T h => by rw [neg_one_mul]; exact h.1)
  have hy := h'.1.1.2 hd₁ hd₂ hf₁ hf₂ hJ hρ hτ₀ hE' hγ hγ1 hτ ht₁ hs₀
    (hO.eventually_isLineEnd.mono fun T h => by rw [one_mul]; exact h.2)
  refine ⟨hx.1, hy.1, ?_⟩
  refine (h'.1.2 Q₂ v₁ iD' hD' (const_mem_gaugeGroup norm_one)).elim fun s' hs' => ?_
  refine (h'.2.1 hd₁ (hX.frame_eq.1 ▸ hf₁) iD).elim fun t₁ h2 => h2.elim fun a h2 => ?_
  refine (h'.2.2.1 hd₁ (hX.frame_eq.2 ▸ hf₁) iD).elim fun t₂ h3 => h3.elim fun a₁ h3 => ?_
  refine (h'.2.2.2 hd₂ (hQ.frame_eq ▸ hf₂) iD').elim fun t' h4 => h4.elim fun a' h4 => ?_
  have hc := hJ.isCopy hN hXQ hQ.first_eq hQ.second_eq (fun _ _ => id) hD hD' hγ
    (const_mem_gaugeGroup norm_one) hγ1 (fun _ _ => rfl) (Q₁.isSymmetric_massTerm v₁)
      (Q₂.isSymmetric_massTerm v₁) iD iD' hs'
  refine ⟨s', _, t₁, t₂, t', a, a₁, a', hc, h2.1, h3.1, h4.1, fun hb => ?_⟩
  have ex := hx.2 hs' h2.1 h2.2 h4.1 h4.2 (hb _ (.inl rfl))
  have ey := hy.2 hs' h3.1 h3.2 h4.1 h4.2 (hb _ (.inr rfl))
  have hlQ : Q.curve.stripTerm Z 0 = l₀.term Z := by
    have h1 : N.wholeTurn l₀.1.2 = 1 := funext fun _ => by
      rw [hQ.turns_eq]
      exact congrFun FloerAnalysis.Orientation.middleTurn_zero _
    rw [AlignedField.StripLabel.term, h1, WideCurve.turned_one, hQ.curve_eq]
  exact hE'.exists_isRatioBeside
    ((s.path _).source.trans (congrArg₂ (fun β γ => termSum β (adjoint γ)) hx.1 hs₁)) h2.1.path_zero
    ((t.path _).source.trans (congrArg₂ (fun β γ => termSum β (adjoint γ)) hy.1 ht₁)) h3.1.path_zero
    h4.1.path_zero (((a'.joined s').path _).source.trans (congrArg₂
      (fun β γ => termSum β (adjoint γ)) ((hs'.stripTerm_eq 0).symm.trans hlQ) h4.1.2.start_eq))
    (((a'.joined s').path _).target.trans CoupledEnd.path_one.symm) ex ey

end SeibergWitten.HeegaardPlug
