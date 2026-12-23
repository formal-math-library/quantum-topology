/-
Gauge transformations turn both ends of a pair.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SurfaceLogarithm
import Canon.Lemmas.MonopoleFloer.Signs.LimitDegrees
import Canon.Lemmas.MonopoleFloer.Signs.NearTurns
import Canon.Lemmas.MonopoleFloer.Signs.SecondTurns
import Canon.Lemmas.MonopoleFloer.Signs.TurnedEnds
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurningPairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns

/-!
# Both ends of a pair turn

Two static ends stand beside each other, and gauge transformations carry both of them to other ends.
First they turn near static limits with bounded inverses, and then they move only values on which
the exchange of copies is the complex structure of the monopole equations. Then the new ends are
partners, and they have the sign of the old ones, up to signs of the degrees.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.TurnsEnd`: gauge transformations which carry an end to
  another one.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_eq_of_turnsEnd`: **both ends turn.**
-/

open ContinuousLinearMap (adjoint)
open Manifold MeasureTheory MonopoleFloer Set UniformSpace
open FloerAnalysis FurtherProofs.InstantonKnot SeibergWitten.VortexSurface
open scoped ContDiff
open FarTopology.InstantonClosed.Cylinder (completionCongr)
open private injective_adjoint_of_denseRange denseRange_adjoint_of_injective from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointStatics
open private isSmallTermWith_mono from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurningPairs
open private injective_opposite denseRange_opposite norm_turnValues from
  Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns

noncomputable section

set_option maxSynthPendingDepth 3

/-- The beginning of the path of an end. -/
private theorem FurtherProofs.InstantonKnot.MovedEnd.path_eq {H S : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [CompleteSpace S] {s : MovedEnd H S} {b : H →L[ℝ] H} {b' : S →L[ℝ] S} (κ : ℝ) (h : s.β₁ = b)
    (h' : s.start = b') : s.path κ 0 = termSum b (adjoint b') := by
  rw [Path.source, h, h']

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The gauge transformation `k` carries the end `a` to the end `s`.** First gauge transformations
with a logarithm turn it near the static limits `a₀`, and the last one is the identity on `U`. The
number `K` bounds the couplings with the factor `κ`. -/
structure TurnsEnd {D : SliceDatum} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ε M K κ : ℝ) (R : PathOperator H) (β : D.ZeroTerm) (U : Set D.Slice)
    (t : D.Limit) (k : D.turns) (a s : MovedEnd H (Completion (SmoothSection D.pairs)))
    (a₀ : CoupledEnd H (Completion (SmoothSection D.pairs))) : Prop where
  start_eq : a.start = β - t.term
  isInvertible (z : unitInterval) :
    (greenOperator (oppositeOperator (D.green β)) (.const ℝ (a.terms z))).IsInvertible
  isInvertible' : (greenOperator (oppositeOperator (D.green β)) (.const ℝ a₀.β₂)).IsInvertible
  norm_le : κ * (‖a₀.n‖ + ‖a₀.n'‖) ≤ K
  norm_le' : κ * (‖s.n‖ + ‖s.n'‖) ≤ K
  exists_isNearTurn : ∃ (ξ : D.Slice → ℝ) (u : unitInterval → D.turns) (k₀ : D.turns)
    (s₀ : MovedEnd H (Completion (SmoothSection D.pairs))), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ ∧
      (∀ y, ((u 1).1 y : ℂ) = Complex.exp (ξ y * Complex.I)) ∧ k₀ * u 1 = k ∧
      (∀ y ∈ U, k₀.1 y = 1) ∧ IsNearTurn ε M R β t u a s₀ a₀ ∧
      IsTurnedEnd (turnValues k₀) ((turnTerm k₀ β - β) ∘L turnValues k₀) s₀ s

variable {D : SliceDatum} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {β : D.ZeroTerm}
  {t : D.Limit} {k : D.turns} {a s : MovedEnd H (Completion (SmoothSection D.pairs))}

/-- Gauge transformations which carry an end to another one, with a larger number `ε`. -/
theorem TurnsEnd.mono [CompleteSpace H] {ε ε' M K κ : ℝ} {R : PathOperator H} {U : Set D.Slice}
    {a₀ : CoupledEnd H (Completion (SmoothSection D.pairs))}
    (h : TurnsEnd ε M K κ R β U t k a s a₀) (hε : ε ≤ ε') : TurnsEnd ε' M K κ R β U t k a s a₀ where
  start_eq := h.start_eq
  isInvertible := h.isInvertible
  isInvertible' := h.isInvertible'
  norm_le := h.norm_le
  norm_le' := h.norm_le'
  exists_isNearTurn := h.exists_isNearTurn.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp
    fun _ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, { h₅ with
      isSmallTermWith := fun h => isSmallTermWith_mono (h₅.isSmallTermWith h) hε
      areNearCouplings := h₅.areNearCouplings.mono hε }, h₆⟩

/-- The beginning of a turned end. -/
private theorem start_eq_of_isTurnedEnd
    (h : IsTurnedEnd (turnValues k) ((turnTerm k β - β) ∘L turnValues k) a s)
    (ha : a.start = β - t.term) : s.start = β - Limit.term (k • t) := by
  have h1 := h.comp_terms 0
  rw [a.terms.source, s.terms.source, ha, turnValues_comp_opposite, add_right_inj] at h1
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (completionCongr (D.turnSection k)).surjective x
  exact congr($h1 x).symm

/-- The first half of the way. -/
private theorem TurnsEnd.exists_isTurningEnd [CompleteSpace H] {ε M K κ : ℝ} {R : PathOperator H}
    {U : Set D.Slice} {a₀ : CoupledEnd H (Completion (SmoothSection D.pairs))} {𝓛 : Type}
    {b : 𝓛 → H →L[ℝ] H} {ρ σ τ₀} {l : 𝓛} (h : TurnsEnd ε M K κ R β U t k a s a₀)
    (hρ : D.IsLimitLine ρ) (hτ : D.AreEndSigns β ρ R b σ τ₀) (ha : a.β₁ = b l) :
    ∃ (ξ : D.Slice → ℝ) (u k₀ : D.turns) (s₀ : MovedEnd H (Completion (SmoothSection D.pairs)))
      (g c r : unitInterval → Completion (SmoothSection D.pairs) →L[ℝ]
        Completion (SmoothSection D.pairs)), (ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ ∧
      (∀ y, (u.1 y : ℂ) = Complex.exp (ξ y * Complex.I)) ∧ k₀ * u = k ∧ (∀ y ∈ U, k₀.1 y = 1) ∧
      IsTurnedEnd (turnValues k₀) ((turnTerm k₀ β - β) ∘L turnValues k₀) s₀ s) ∧
      (s₀.path κ 0 = termSum (b l) (adjoint (β - Limit.term (u • t))) ∧
        s.path κ 0 = termSum (b l) (adjoint (β - Limit.term (k • t)))) ∧
      IsTurningEnd ε M R (oppositeOperator (D.green β)) a₀ a s₀ g c r ∧
      IsStaticSign 1 (greenSum R (adjoint (oppositeOperator (D.green β))))
        (fun z => termSum a₀.β₁ (adjoint (r z))) (τ₀ (l, t) (l, u • t)) ∧
      (greenOperator R (.const ℝ a₀.β₁)).IsInvertible ∧ κ * (‖s₀.n‖ + ‖s₀.n'‖) ≤ K := by
  refine h.exists_isNearTurn.elim fun ξ e => e.elim fun u e => e.elim fun k₀ e => e.elim
    fun s₀ ⟨hξ, hu, hk, hkU, hn, hT⟩ => ?_
  have hβ : (D.line (.const ℝ β)).IsInvertible := hτ.elim fun hβ _ => hβ
  have h1 : a₀.β₁ = b l := hn.fst_eq'.trans ha
  have h3 {B} (hB : B = b l) : IsStaticSign 1 (greenSum R (adjoint (oppositeOperator (D.green β))))
      (fun z => termSum B (adjoint (β - Limit.term (u z • t)))) (τ₀ (l, t) (l, u 1 • t)) := by
    subst hB
    exact hτ.isStaticSign hρ hn.turn_zero hn.continuous_turn l hn.continuous_limit
  have h4 := hn.isTurningEnd hβ h.start_eq h.isInvertible
  have h5 : s₀.start = β - Limit.term (u 1 • t) := (h4.exists_family κ).1
  refine ⟨ξ, u 1, k₀, s₀, _, _, _, ⟨hξ, hu, hk, hkU, hT⟩, ⟨?_, ?_⟩, h4, h3 h1, ?_, ?_⟩
  · exact s₀.path_eq κ (hn.fst_eq.trans ha) h5
  · refine s.path_eq κ (hT.β₁_eq.trans (hn.fst_eq.trans ha)) ?_
    rw [← hk, mul_smul]
    exact start_eq_of_isTurnedEnd hT h5
  · rw [h1]
    exact hτ.elim fun _ h => h.elim fun _ h => h.2.isGreenLine_left.isInvertible (l, t)
  · have h2 (n : H →L[ℝ] Completion (SmoothSection D.pairs)) : ‖turnValues k₀ ∘L n‖ = ‖n‖ :=
      ContinuousLinearMap.opNorm_ext _ _ fun x => norm_turnValues k₀ (n x)
    rw [← h2 s₀.n, ← h2 s₀.n', ← hT.n_eq, ← hT.n'_eq]
    exact h.norm_le'

/-- The index between two gauge transforms of a limit. -/
private theorem IsLimitAt.exists_index_smul {c} (hD : D.perturbation = fun _ => c)
    (hβ : (D.line (.const ℝ β)).IsInvertible) {w x}
    {hw : IsTame D.isLocalFrameOn D.field fun _ => (w, 0)} (ht : D.IsLimitAt w x t)
    (hx : (D.perturb hw).IsNondegenerate x) {i j : ℤ} (hi : D.HasDegree x i) {u k₀ : D.turns}
    {ξ : D.Slice → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ)
    (hu : ∀ y, (u.1 y : ℂ) = Complex.exp (ξ y * Complex.I)) (hk : k₀ * u = k)
    (hj : D.HasDegree (gaugeField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) x) j) :
    ∃ T ∈ greenHull 1 (adjoint (oppositeOperator (D.green β))) (adjoint (β - Limit.term (u • t)))
      (adjoint (β - Limit.term (k₀ • u • t))), T.toLinearMap.index = i - j := by
  have h1 (g : D.turns) := IsNondegenerate.gaugeField (D := D.perturb hw) hx (coe_mem_gaugeGroup g)
  have h2 : D.HasDegree (gaugeField D.isLocalFrameOn D.field (fun y => (u.1 y : ℂ)) x) i := by
    rw [funext hu]
    exact hi.gaugeField_exp hx.1.smooth hξ
  have h3 : D.IsLimitAt w (gaugeField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) x)
      (k₀ • u • t) := by
    rw [← mul_smul, hk]
    exact ht.smul k
  exact (ht.smul u).exists_index_eq hD hβ hw hw h3 (h1 u) (h1 k) h2 hj

/-- The operators beside the strip are injective with dense range. -/
private theorem AreEndSigns.injective_besideStrip {g : ℕ} {Z : StripSize g} {𝓛 : Type}
    {b : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β} {ρ σ τ₀}
    (h : D.AreEndSigns β ρ Z.green b σ τ₀) (iZ : Function.Injective Z.green)
    (dZ : DenseRange Z.green) :
    Function.Injective (D.besideStrip Z β) ∧ DenseRange (D.besideStrip Z β) := by
  have hβ : (D.line (.const ℝ β)).IsInvertible := h.elim fun hβ _ => hβ
  exact ⟨injective_greenSum iZ (injective_adjoint_of_denseRange
    (denseRange_opposite (denseRange_green hβ))), denseRange_greenSum dZ
      (denseRange_adjoint_of_injective (injective_opposite (injective_green hβ)))⟩

/-- **Both ends turn.** The number `K` bounds the inverses at the static limits `a₀` and `a₀'`. Near
them gauge transformations carry the ends `a` and `a'` to `s` and `s'`. Then `s` and `s'` are
partners, and they have the same sign `e` as the old ends, up to signs of the degrees `j` and `i` of
the second monopole. -/
theorem exists_eq_of_turnsEnd {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {g : ℕ} {Z : StripSize g}
    {D D' : SliceDatum} {β : D.ZeroTerm} {β' : D'.ZeroTerm} {ρ ρ'} {𝓛 𝓜 : Type}
    {b : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
    {b' : 𝓜 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
    {σ σ' τ₀ τ₀' J C τ E} {M κ : ℝ} {l : 𝓛} {l' : 𝓜} {t : D.Limit} {t' : D'.Limit} {k : D.turns}
    {k' : D'.turns} {U U' a s a' s'} {a₀ : CoupledEnd _ _} {a₀' : CoupledEnd _ _},
    Function.Injective Z.green → DenseRange Z.green →
    D.IsLimitLine ρ → D.AreEndSigns β ρ Z.green b σ τ₀ →
    D'.IsLimitLine ρ' → D'.AreEndSigns β' ρ' Z.green b' σ' τ₀' →
    ArePairSigns (one_mul (1 : ℝ)) (D.besideStrip Z β) (D'.besideStrip Z β') J C
      (D.besideLimit Z β b) (D'.besideLimit Z β' b') τ₀ τ₀' τ E → ‖J‖ ≤ K → κ ∈ Icc 0 K →
    -- the static limits have bounded inverses
    IsNearlyLinear K (greenSum (D.besideStrip Z β) (D'.besideStrip Z β')) J C
      (termSum (a₀.path κ 1) (a₀'.path κ 1)) →
    AreBoundedEnds K Z.green (adjoint (oppositeOperator (D.green β))) Z.green
      (adjoint (oppositeOperator (D'.green β'))) J C κ a₀ a₀' →
    -- the exchange of copies
    (∀ g : D.turns, (∀ y ∈ U, g.1 y = 1) → ActsAs J D.isComplexField.term (turnValues g)) →
    (∀ g : D'.turns, (∀ y ∈ U', g.1 y = 1) →
      ActsAs (-(swapCopies _ _).arrowCongr (swapCopies _ _) J) D'.isComplexField.term
        (turnValues g)) →
    -- the ends
    a.β₁ = b l → TurnsEnd ε M K κ Z.green β U t k a s a₀ →
    a'.β₁ = b' l' → TurnsEnd ε M K κ Z.green β' U' t' k' a' s' a₀' →
      ArePartnerPaths (D.besideStrip Z β) (D'.besideStrip Z β') J C (s.path κ) (s'.path κ) ∧
      ∀ q₀ q q₀' q', q₀.1 = ((l, t), ⇑(a.path κ)) → q.1 = ((l, k • t), ⇑(s.path κ)) →
        q₀'.1 = ((l', t'), ⇑(a'.path κ)) → q'.1 = ((l', k' • t'), ⇑(s'.path κ)) →
        ∀ {c w x i j} {e : ℤˣ} (hw : IsTame D'.isLocalFrameOn D'.field fun _ => (w, 0)),
          D'.perturbation = (fun _ => c) → D'.IsLimitAt w x t' →
          (D'.perturb hw).IsNondegenerate x → D'.HasDegree x i →
          D'.HasDegree (gaugeField D'.isLocalFrameOn D'.field (fun y => (k'.1 y : ℂ)) x) j →
          E q₀ q₀' = ((i / 2).negOnePow * e : ℤˣ) → E q q' = ((j / 2).negOnePow * e : ℤˣ) := by
  refine (ArePairSigns.exists_eq_of_isTurningEnd.{0, 0, 0} hK).imp fun ε h =>
    h.imp_right fun h1 => ?_
  intro g Z D D' β β' ρ ρ' 𝓛 𝓜 b b' σ σ' τ₀ τ₀' J C τ E M κ l l' t t' k k' U U' a s a' s' a₀ a₀' iZ
    dZ hρ h hρ' h' hE hJ hκ hC hb hU hU' ha hs ha' hs'
  refine (hs.exists_isTurningEnd hρ h ha).elim fun ξ e => e.elim fun u e => e.elim fun k₀ e =>
    e.elim fun s₀ e => e.elim fun f e => e.elim fun c e => e.elim fun r e => ?_
  refine (hs'.exists_isTurningEnd hρ' h' ha').elim fun ξ' e' => e'.elim fun u' e' => e'.elim
    fun k₀' e' => e'.elim fun s₀' e' => e'.elim fun f' e' => e'.elim fun c' e' => e'.elim
      fun r' e' => ?_
  -- both ends turn near the static limits
  have h2 := h1 (S := Completion (SmoothSection D.pairs)) (x := (l, t)) (x' := (l, u • t))
    (S' := Completion (SmoothSection D'.pairs)) (y := (l', t')) (y' := (l', u' • t'))
    (R₂ := oppositeOperator (D.green β)) (R₂' := oppositeOperator (D'.green β')) hE hJ hκ
    e.2.2.2.2.1 hs.isInvertible' e'.2.2.2.2.1 hs'.isInvertible' hs.norm_le hs'.norm_le hC hb e.2.2.1
    e.2.2.2.2.2 e.2.2.2.1 e'.2.2.1 e'.2.2.2.2.2 e'.2.2.2.1
  -- the first end, and then the second one
  let p : InstantonKnot.LimitPath (D.besideLimit Z β b) := ⟨((l, k • t), s.path κ), e.2.1.2⟩
  let p₀ : InstantonKnot.LimitPath (D.besideLimit Z β b) := ⟨((l, u • t), s₀.path κ), e.2.1.1⟩
  let p' : InstantonKnot.LimitPath (D'.besideLimit Z β' b') :=
    ⟨((l', u' • t'), s₀'.path κ), e'.2.1.1⟩
  have h3 := h.partner_and_eq_of_isTurnedEnd hρ hE ⟨iZ, dZ⟩ (h'.injective_besideStrip iZ dZ)
    (hU k₀ e.1.2.2.2.1) e.1.2.2.2.2 (l := l) (t := u • t) (q := p') h2.1
  have h4 := h'.partner_and_eq_of_isTurnedEnd_snd hρ' hE ⟨iZ, dZ⟩ (h.injective_besideStrip iZ dZ)
    (hU' k₀' e'.1.2.2.2.1) e'.1.2.2.2.2 (l := l') (t := u' • t') (q := p) h3.1
  refine ⟨h4.1, fun q₀ q q₀' q' hq₀ hq hq₀' hq' => ?_⟩
  intro c w x i j e₀ hw hD ht hx hi hj he
  have hβ : (D'.line (.const ℝ β')).IsInvertible := h'.elim fun hβ _ => hβ
  refine (ht.exists_index_smul hD hβ hx hi e'.1.1 e'.1.2.1 e'.1.2.2.1 hj).elim fun T hT => ?_
  have h5 : k • t = k₀ • u • t := by rw [← mul_smul, e.1.2.2.1]
  have h5' : k' • t' = k₀' • u' • t' := by rw [← mul_smul, e'.1.2.2.1]
  have h6 := h2.2.2 (p := p₀) (p₀ := q₀) (q := p') (q₀ := q₀') rfl hq₀ rfl hq₀'
  have h7 := h3.2 p₀ p rfl (congrArg (fun t => ((l, t), ⇑(s.path κ))) h5)
  have h8 := h4.2 p' q' rfl (hq'.trans (congrArg (fun t => ((l', t), ⇑(s'.path κ))) h5')) hT.1 hT.2
    (h7.trans (h6.trans he))
  rwa [← Subtype.ext (a1 := q) (a2 := p) hq] at h8

end FurtherProofs.MonopoleKnot.SliceDatum
