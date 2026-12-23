/-
The end of a line and the reference line of its label.
-/
import Canon.Lemmas.MonopoleFloer.Signs.MassTerm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeGauge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugCopies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReferenceLines
import Canon.Lemmas.SeibergWitten.VortexSurface.EndPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.OwnEndSigns

/-!
# The signs of the end of a line and of its label

A line in a plug comes to rest near the static curve of a label. Its linearised equations have
static limits there, which are moved to an official limit. The path of limits of the label begins
at the same limit, up to a gauge transformation. We exchange the plug with a second copy, where
there is a static end, and show that both paths have the same sign beside it.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.AreReferenceLines.eventually_apply_eq`: **the end of a
  line has the sign of its label.**
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

universe u v

/-- Limits with larger bounds. -/
theorem FurtherProofs.InstantonKnot.IsBoundedEnd.mono {H₁ H₂ : Type u} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {H' : Type v} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {R' : PathOperator H'}
    {κ K K' : ℝ} {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
    {s : CoupledEnd H₁ H₂} {β' : H' →L[ℝ] H'} (h : IsBoundedEnd K R₁ R₂ R' J C κ s β')
    (hK : K ≤ K') : IsBoundedEnd K' R₁ R₂ R' J C κ s β' where
  isInvertible_fst := h.isInvertible_fst
  isInvertible_snd := h.isInvertible_snd
  norm_coupling_le := h.norm_coupling_le.trans hK
  norm_le z f := (h.norm_le z f).trans (by gcongr)
  isNearlyLinear := h.isNearlyLinear.mono hK
  norm_le_linearTerm z f := (h.norm_le_linearTerm z f).trans (by gcongr)

/-- The exchange does not see the pairs of the other copy, the weight and the exact solutions. -/
theorem SeibergWitten.VortexSurface.Partner.IsCopy.congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {g : ℕ} {v : ℝ → Y → Fin 3 → ℝ} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {ρ : ℝ}
    {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
    {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
    {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C} {Q Q' : Partner Y g}
    (h : Q.IsCopy v he u Z f η ρ ι R ι' R' s B J C) {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ}
    {x : ℝ → MonopoleFloer.Field Y}
    (hQ : Q' = { Q with
      toExchangeSide := { Q.toExchangeSide with form' := A, spinor' := φ }
      weight := θ
      monopole := x }) : Q'.IsCopy v he u Z f η ρ ι R ι' R' s B J C := by
  subst hQ
  exact ⟨h.mixes, h.cutoff_eq, h.inner_eq, h.isStaticEnd, h.isComplexFor, h.adjoint_eq, h.apply_eq⟩

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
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
  {C₀ : Matrix (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
    (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) ℝ} {K K' : ExactField (-o)}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Data with the opposite frame, and a field with their direction. -/
private theorem areOpposite_datum {G : ExactField (-o)} (he : G.frame = e)
    (hu : ∀ y, u y = G.vector (m y) y) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : DataPath Y V} {v : V} (hd : Q.direction = m) (hf : Q.frame v = fun k y => -e k y) :
    AreOpposite e (Q.datum v).frame u (Q.datum v).field 0 0 := by
  subst he hd
  obtain rfl : u = fun y => G.vector (Q.direction y) y := funext hu
  exact ⟨hf, (ExactField.areOpposite_smul hf Q.direction 0).symm.field, fun _ =>
    Prod.ext (neg_neg _).symm neg_zero.symm⟩

/-- The path of the limits of a label is that of its exact solution. -/
private theorem StripLabel.IsPath.isExactEnd {l : N.StripLabel Ω s n₀ m} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V} {r : ℝ}
    {β : (Q.datum v).ZeroTerm} {t : (Q.datum v).Limit}
    {a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (Q.datum v).pairs))} (h : l.IsPath Q v Z r β t a) (hr : 0 ≤ r)
    (hl : l.1.1.1.frame = e) (hu : ∀ y, u y = l.1.1.1.vector (m y) y) {G : ExactField (-o)}
    (hG : G.form = N.form) (hGe : G.frame = e) {w' : Y → Fin 3 → ℝ}
    (hw : w' = N.exchangeUnit G.field) {X : WideCurve Y (E.genus + 1 - 1)}
    (hX : X = l.curve.curve.turned (N.wholeTurn l.1.2)) {x : MonopoleFloer.Field Y}
    (hx : x = l.curve.monopole (√r ^ 2)) :
    IsExactEnd (D := Q.datum v) he u Z vortexProfile Z.cutoff √r 1 x β
      (N.exchangeUnit l.curve.form) w' a X := by
  subst hl hw hX hx
  obtain rfl : u = fun y => l.1.1.1.vector (m y) y := funext hu
  obtain rfl : G = N.inFrame l.1.1.1 := ExactField.eq_of_form_eq hGe hG
  rw [Real.sq_sqrt hr]
  exact ⟨h.2.isPairOperator, h.2.isStaticEnd⟩

/-- The path of the limits of the static end which is the partner. -/
private theorem IsEndPartner.isExactEnd {A' φ : ℝ → ℝ → Y → ℍ[ℝ]} {l : N.StripLabel Ω s n₀ m}
    {Q : Partner Y (E.genus + 1 - 1)} (hQ : N.IsEndPartner Ω s Z C₀ K K' A' φ l Q)
    (hK : K'.form = N.form) (hKe : K'.frame = Q.frame) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {D : DataPath Y V} {v : V} {r : ℝ} {β : (D.datum v).ZeroTerm}
    {t : (D.datum v).Limit} {a : MovedEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
      (Completion (SmoothSection (D.datum v).pairs))} (h : l.IsPath D v Z r β t a) (hr : 0 ≤ r) :
    IsExactEnd (D := D.datum v) Q.isFrame Q.field Z vortexProfile Z.cutoff √r 1 (Q.monopole √r) β
      (N.exchangeUnit l.curve.form) Q.v a Q.curve := by
  refine h.isExactEnd hr hQ.frame_eq.symm hQ.field_eq hK hKe (by rw [hQ.second_eq]; rfl) ?_
    (hQ.monopole_eq _)
  have h1 : N.wholeTurn 0 = 1 := funext fun s => congrFun Orientation.middleTurn_zero _
  rw [hQ.turns_eq, h1, WideCurve.turned_one, hQ.curve_eq]

omit [ConnectedSpace Y] in
/-- The partner of the reference line is `Q`, up to what the exchange does not see. -/
private theorem AreReferenceLines.partner_eq_with {l l₀ : N.StripLabel Ω s n₀ m}
    {Q : Partner Y (E.genus + 1 - 1)} {Λ : N.PlugLine s Z vortexProfile he u}
    {Λ₀ : N.PlugLine s Z vortexProfile Q.isFrame Q.field} (h : N.AreReferenceLines C₀ K K' l Q Λ Λ₀)
    {A' φ : ℝ → ℝ → Y → ℍ[ℝ]} (hQ : N.IsEndPartner Ω s Z C₀ K K' A' φ l₀ Q) :
    Λ.partner Λ₀ C₀ = { Q with
      toExchangeSide := { Q.toExchangeSide with form' := Λ.start.A, spinor' := Λ.start.φ }
      weight := fun _ => Λ₀.weight
      monopole := fun ρ => Λ₀.monopole (ρ ^ 2) 0 } := by
  obtain ⟨h1, h2, h3, h4⟩ := h.partner_eq
  obtain ⟨h5, h6⟩ := h.base_eq
  rw [PlugLine.partner, PlugLine.copy, h1, h2, h3, h4, h5, h6, hQ.first_eq, hQ.second_eq]
  rfl

/-- **The partner beside the reference line.** -/
private theorem AreReferenceLines.isCopy {l l₀ : N.StripLabel Ω s n₀ m}
    {Q : Partner Y (E.genus + 1 - 1)} {Λ : N.PlugLine s Z vortexProfile he u}
    {Λ₀ : N.PlugLine s Z vortexProfile Q.isFrame Q.field} (h : N.AreReferenceLines C₀ K K' l Q Λ Λ₀)
    {A' φ : ℝ → ℝ → Y → ℍ[ℝ]} (hQ : N.IsEndPartner Ω s Z C₀ K K' A' φ l₀ Q) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {D D' : DataPath Y V} {v : V} {J C}
    (hJ : N.IsExchange s Z K K' C₀ (D.datum v).massTerm (D'.datum v).massTerm J C)
    (hD : AreOpposite e (D.datum v).frame u (D.datum v).field 0 0)
    (hD' : AreOpposite Q.frame (D'.datum v).frame Q.field (D'.datum v).field 0 0) {ρ : ℝ}
    {s' : CoupledEnd (IntervalFunctions _ Z.α Z.β) (Completion (SmoothSection (D'.datum v).pairs))}
    (hs : Q.curve.IsStaticEnd Q.isFrame Q.field Z vortexProfile Z.cutoff ρ (Q.form ρ 0)
      (Q.spinor ρ 0) (fun V => (D'.datum v).oppositePath 1 (turnBack Q.turn Q.v 1 V))
      (oppositeOperator ((D'.datum v).green (D'.datum v).massTerm)) s') :
    Q.IsCopy (fun _ => N.exchangeUnit l.curve.form) he u Z vortexProfile Z.cutoff ρ
      (fun V => (D.datum v).oppositePath 1
        (turnBack (fun _ => N.exchangeUnit l.curve.form) Q.first.v 1 V))
      (oppositeOperator ((D.datum v).green (D.datum v).massTerm))
      (fun V => (D'.datum v).oppositePath 1 (turnBack Q.turn Q.v 1 V))
      (oppositeOperator ((D'.datum v).green (D'.datum v).massTerm)) s'
      (fun e i j => C₀ (edgeHandle i e) (edgeHandle j e)) J C := by
  have h1 := h.hasPartner
  rw [funext h.turn_eq, h.partner_eq_with hQ] at h1
  exact (hJ.isCopy hQ.isExchangeScale h1 hQ.first_eq (congrArg (fun q : ExchangeSide _ _ =>
    { q with form' := Λ.start.A, spinor' := Λ.start.φ }) hQ.second_eq) (fun _ _ => id) hD hD'
    (const_mem_gaugeGroup norm_one) (const_mem_gaugeGroup norm_one) (fun _ _ => rfl)
    (fun _ _ => rfl) (D.isSymmetric_massTerm v) (D'.isSymmetric_massTerm v)
    (D.isInvertible_massTerm v) (D'.isInvertible_massTerm v) hs).congr (A := Q.form')
      (φ := Q.spinor') (θ := Q.weight) (x := Q.monopole) rfl

omit [ConnectedSpace Y] in
/-- The directions and the bounds of the reference line beside the partner. -/
private theorem AreReferenceLines.exists_hasBoundedEnds {l l₀ : N.StripLabel Ω s n₀ m}
    {Q : Partner Y (E.genus + 1 - 1)} {Λ : N.PlugLine s Z vortexProfile he u}
    {Λ₀ : N.PlugLine s Z vortexProfile Q.isFrame Q.field} (h : N.AreReferenceLines C₀ K K' l Q Λ Λ₀)
    {A' φ : ℝ → ℝ → Y → ℍ[ℝ]} (hQ : N.IsEndPartner Ω s Z C₀ K K' A' φ l₀ Q) (K₀ : ℝ) :
    (ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit l.curve.form) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ Q.first.v ∧
      ∃ c > 0, ∀ y, c ≤ 1 + Q.first.v y ⬝ᵥ N.exchangeUnit l.curve.form y) ∧
    ∃ K₁, 1 ≤ K₁ ∧ K₀ ≤ K₁ ∧ ∀ᶠ ρ in atTop, Λ.curve.HasBoundedEnds he u Z vortexProfile Z.cutoff
      (fun _ => N.exchangeUnit l.curve.form) (Λ.start.A ρ 0) (Λ.start.φ ρ 0) Q K₁ ρ := by
  have h1 := h.partner_eq_with hQ
  have h2 : (Λ.partner Λ₀ C₀).first = Q.first := by rw [h1]
  have h3 := h.hasPartner.isExchangeable
  have h4 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have h5 := h3.isSteady_turn.contMDiff.comp h4
  have h6 := h3.contMDiff_unitField
  obtain ⟨c, hc, h7⟩ := h3.exists_le_dotProduct
  rw [← h.turn_eq 0, ← h2]
  refine ⟨⟨h5, h6, c, hc, h7 0⟩, ?_⟩
  obtain ⟨K₁, h5⟩ := h.exists_bound
  refine ⟨max 1 (max K₀ K₁), le_max_left .., (le_max_left ..).trans (le_max_right ..), ?_⟩
  filter_upwards [h5 _ ((le_max_right K₀ K₁).trans (le_max_right 1 _))] with ρ hρ
  rw [funext fun t => (h.turn_eq t).trans (h.turn_eq 0).symm] at hρ
  exact fun h6 h7 h8 => hρ h6 h7 (h8.congr h1)

set_option maxHeartbeats 600000 in -- the statement is long
/-- **The end of a line has the sign of its label.** The line comes to rest at the static curve `X₀`
with the label `l`. Beside the explicit end `s'` of the partner, its limits `a₀` have the sign of
the path `a` of the label beside the path `a'` of the partner. -/
theorem AreReferenceLines.eventually_apply_eq {l l₀ : N.StripLabel Ω s n₀ m}
    {Q : Partner Y (E.genus + 1 - 1)} {Λ : N.PlugLine s Z vortexProfile he u}
    {Λ₀ : N.PlugLine s Z vortexProfile Q.isFrame Q.field} (h : N.AreReferenceLines C₀ K K' l Q Λ Λ₀)
    (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) (hK : K.form = N.form ∧ K'.form = N.form)
    (hKe : K.frame = e ∧ K'.frame = Q.frame) (hl : l.1.1.1.frame = e)
    (hu : ∀ y, u y = l.1.1.1.vector (m y) y) {A' φ : ℝ → ℝ → Y → ℍ[ℝ]}
    (hQ : N.IsEndPartner Ω s Z C₀ K K' A' φ l₀ Q)
    -- the line
    {ς : ℝ} (hς : ς ∈ ({-1, 1} : Set ℝ)) {i k : ℕ} {θ : ℝ → Y → ℝ}
    {G : Fin i → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin k → ℝ → Y → SpinorPair}
    {z : ℝ → ℝ → MonopoleFloer.Field Y} {X X₀ : WideCurve Y (E.genus + 1 - 1)}
    (hX : X.HasLine he u Z vortexProfile θ G W A' φ z) (hX₀ : X.IsEnd he u Z ς X₀)
    (hXl : X₀.HasSameEnd he u Z (l.curve.curve.turned (N.wholeTurn l.1.2)))
    -- its pairs near the handles
    {O : Set Y} (hO : IsOpen O) (hO' : tsupport (fun y => Real.cos (N.exchangeAngle s y)) ⊆ O)
    (hA : ∀ ρ t t', ∀ y ∈ O, A' ρ t y = Λ.start.A ρ t' y ∧ φ ρ t y = Λ.start.φ ρ t' y) (K₀ : ℝ) :
    ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q₁ Q₂ : DataPath Y V}
      {v₁ : V}, Q₁.direction = m → Q₂.direction = m → (Q₁.frame v₁ = fun k y => -e k y) →
      (Q₂.frame v₁ = fun k y => -Q.frame k y) →
      let D := Q₁.datum v₁
      let D' := Q₂.datum v₁
      let R : PathOperator (Completion (SmoothSection D.pairs)) :=
        oppositeOperator (D.green D.massTerm)
      let R' : PathOperator (Completion (SmoothSection D'.pairs)) :=
        oppositeOperator (D'.green D'.massTerm)
      let κ := Z.M / Z.r
      ∀ {J C}, N.IsExchange s Z K K' C₀ D.massTerm D'.massTerm J C →
      -- the signs
      ∀ {ρ : D.Limit → D.Limit → BorderFunction D.spinc.pairs.jets
          (Lp PairSpace 2 D.metric.cylinder.volume)} {σ₁ τ₀ τ₀' τ' E'}, D.IsLimitLine ρ →
        D.AreEndSigns D.massTerm ρ Z.green (fun l : N.StripLabel Ω s n₀ m => l.term Z) σ₁ τ₀ →
        FurtherProofs.InstantonKnot.ArePairSigns (one_mul (1 : ℝ)) (D.besideStrip Z D.massTerm)
          (D'.besideStrip Z D'.massTerm) J C
          (D.besideLimit Z D.massTerm fun l : N.StripLabel Ω s n₀ m => l.term Z)
          (D'.besideLimit Z D'.massTerm fun l : N.StripLabel Ω s n₀ m => l.term Z) τ₀ τ₀' τ' E' →
      -- the limits of the line
      ∀ {t₀ : D.Limit} {γ : Y → ℂ} {τ : ℝ}
        {a₀ : MovedEnd (IntervalFunctions _ Z.α Z.β) (Completion (SmoothSection D.pairs))},
        γ ∈ gaugeGroup Y → (∀ y, Q.first.cosine y ≠ 0 → γ y = 1) → τ ∈ Ioc 0 (1 / 64) →
        a₀.start = D.massTerm - t₀.term →
        (∀ t₁, D.IsLimitAt (r • l.curve.form) (reverseField (fun _ => l.curve.monopole r) 0) t₁ →
          ∃ k : D.turns, t₀ = k • t₁) →
        (∀ᶠ T in atTop, IsLineEnd he u Z vortexProfile Z.cutoff τ √r (A' √r (ς * T)) (φ √r (ς * T))
          D.massTerm γ (N.exchangeUnit l.curve.form) Q.first.v a₀ X₀) →
      a₀.β₁ = l.term Z ∧
      -- the explicit end of the partner, and both paths
      ∀ {s' : CoupledEnd (IntervalFunctions _ Z.α Z.β) (Completion (SmoothSection D'.pairs))}
        {t : D.Limit} {t' : D'.Limit} {a a' : MovedEnd _ _},
        Q.curve.IsStaticEnd Q.isFrame Q.field Z vortexProfile Z.cutoff √r (Q.form √r 0)
          (Q.spinor √r 0) (fun V => D'.oppositePath 1 (turnBack Q.turn Q.v 1 V)) R' s' →
        l.IsPath Q₁ v₁ Z r D.massTerm t a →
        (∀ z, (greenOperator R (.const ℝ (a.terms z))).IsInvertible) →
        l₀.IsPath Q₂ v₁ Z r D'.massTerm t' a' →
        (∀ z, (greenOperator R' (.const ℝ (a'.terms z))).IsInvertible) →
        IsBoundedEnd K₀ Z.green R (D'.besideStrip Z D'.massTerm) J C κ a₀.toCoupledEnd
          (s'.path κ 1) →
        ∀ p p₀ q q₀, p.1 = ((l, t₀), ⇑(a₀.path κ)) → q.1 = ((l₀, t'), ⇑((a'.joined s').path κ)) →
          p₀.1 = ((l, t), ⇑(a.path κ)) → q₀.1 = ((l₀, t'), ⇑(a'.path κ)) →
          ArePartnerPaths (D.besideStrip Z D.massTerm) (D'.besideStrip Z D'.massTerm) J C p.1.2
            q.1.2 ∧
          ArePartnerPaths (D.besideStrip Z D.massTerm) (D'.besideStrip Z D'.massTerm) J C p₀.1.2
            q₀.1.2 ∧ E' p q = E' p₀ q₀ := by
  have hN := hQ.isExchangeScale
  have hΛ := h.isStill.1
  have hf := (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
  have hα : Z.α ≤ 0 := by
    rw [hN.isStripSize.α_eq]
    have : 0 ≤ ∑ j, |N.rayPlace s s.strip j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [hN.μ_pos]
  have hcos : tsupport Q.first.cosine ⊆ O := by
    rw [hQ.first_eq]
    exact (closure_mono (Function.support_mul_subset_right (fun _ => -1) _)).trans hO'
  have h1 := h.exists_hasBoundedEnds hQ K₀
  refine h1.1.2.2.elim fun c₁ h2 => h1.2.elim fun K₁ h3 => ?_
  refine Exists.elim (WideCurve.HasSameEnd.exists_apply_eq
    Λ.start.isCurveSetting.contMDiff_field Λ.start.isCurveSetting.field_ne_zero
    (h.curve_eq ▸ hXl) hf (StripSize.isEdgeCutoff_cutoff hη) hα (by linarith [hN.isStripSize.β_eq])
    Λ.hasLine.isWide hΛ.isStatic hΛ.region_eq hΛ.stripTerm_eq h.isNearExplicit
    (fun δ hδ => (Λ.hasLine.eventually_isNear hδ).mono fun ρ hρ => by
      rwa [funext fun t => (hΛ.pair_eq ρ t).1, funext fun t => (hΛ.pair_eq ρ t).2] at hρ)
    hQ.isNearExplicit Λ₀.start.isCurveSetting.contMDiff_field Λ₀.start.isCurveSetting.field_ne_zero
    hO hcos h3.1 h3.2.2 h1.1.1 h1.1.2.1 h2.1 h2.2) fun δ' h4 => ?_
  refine ((Real.tendsto_sqrt_atTop.eventually h4.2).and ((Real.tendsto_sqrt_atTop.eventually
    (hX.eventually_isNear_end h4.1 hf hς hX₀)).and (eventually_ge_atTop 0))).mono fun r hr => ?_
  intro V _ _ Q₁ Q₂ v₁ hd1 hd2 hf1 hf2 D D' R R' κ J C hJ ρ σ₁ τ₀ τ₀' τ' E' hρ hσ hE t₀ γ τ a₀ hγ
    hγ1 hτ ha₀ ht₀ hT
  have hD : AreOpposite e D.frame u D.field 0 0 := areOpposite_datum hl hu hd1 hf1
  have hD' : AreOpposite Q.frame D'.frame Q.field D'.field 0 0 :=
    areOpposite_datum hQ.frame_eq.symm hQ.field_eq hd2 hf2
  refine (hT.and hr.2.1).exists.elim fun T' hT => ?_
  have h5 : a₀.β₁ = l.term Z := (hT.1.isStaticEnd.stripTerm_eq 0).symm.trans hXl.stripTerm_eq
  refine ⟨h5, ?_⟩
  intro s' t t' a a' hs' ha hai ha' hai' hb
  have h6 := ha.isExactEnd (he := he) hr.2.2 hl hu hK.1 hKe.1 (w' := Q.first.v)
    (by rw [hQ.first_eq]; rfl) h.curve_eq rfl
  have h7 := (hQ.isExactEnd hK.2 hKe.2 ha' hr.2.2).isStaticEnd_datum
  rw [← funext hQ.turn_eq] at h7
  exact hr.1 hD hρ hσ hE (fun k hk => hJ.actsAs fun y hy => hk y (by rwa [hQ.first_eq])) hγ hγ1 hτ
    h5 ha₀ hT.1 hT.2.1 hT.2.2.1 hT.2.2.2 (fun y hy => hA √r (ς * T') 0 y hy) ha.2.start_eq h6 hai
    (ht₀ t ha.2.isLimitAt) hai' h7 (h.isCopy hQ hJ hD hD' hs') (hb.mono h3.2.1)

end SeibergWitten.HeegaardPlug.AlignedField
