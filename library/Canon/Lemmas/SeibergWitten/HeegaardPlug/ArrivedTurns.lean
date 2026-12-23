/-
Gauge transformations which carry reference ends to the ends that arrive at a stop.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BothTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExplicitBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReversedUnique
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedReadings
import Canon.Lemmas.SeibergWitten.VortexSurface.EndPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.SolutionEnds

/-!
# Reference ends turn to arrived ends

A monopole that comes from another stop arrives near a static curve, which has the limits of the
reference curve of the stop. It is a gauge transform of the reference monopole. We show that the
gauge transformation carries the static end of the reference monopole to that of the other one: a
part with a logarithm turns it near the explicit pair, and then only values away from the exchange
of two copies move.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.HasSameEnd.exists_turnsEnd`: ends near a static curve.
* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.IsLine.exists_turnsEnd`: **the reference end
  of a label is carried to the ends that arrive.**
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold MonopoleFloer
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot.SliceDatum SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {g : ℕ} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} (hu : ContMDiff (𝓡 3) ((𝓡 3).prod
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0) {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}

include hu hu0

omit hu hu0 in
/-- The couplings of exact ends are bounded. -/
private theorem exists_norm_le {X : WideCurve Y g}
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hXZ : X.Z = ∅)
    (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η) : ∃ C ρ₀ : ℝ, ∀ {ρ : ℝ}, ρ₀ ≤ ρ →
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) (v₁ : V),
      let D := P.datum v₁
      AreOpposite e D.frame u D.field 0 0 → ∀ {β : D.ZeroTerm} {γ : Y → ℂ}
        {x : MonopoleFloer.Field Y} {v w : Y → Fin 3 → ℝ} {c₁ : ℝ} {s}, γ ∈ gaugeGroup Y →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w → 0 < c₁ →
      (∀ y, c₁ ≤ 1 + w y ⬝ᵥ v y) → IsExactEnd he u Z f η ρ γ x β v w s X →
        ‖s.n‖ ≤ C ∧ ‖s.n'‖ ≤ C := by
  borelize Y
  refine (hX.exists_norm_le_of_isNearCoupling_const hf hη contDiff_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) (by rw [hXZ]; exact disjoint_empty _)).imp fun C h => h.imp
      fun ρ₀ h => ?_
  intro ρ hρ V _ _ P v₁ D ho β γ x v w c₁ s hγ hv hw hc₁ hvw hs
  exact h hρ (fun V W hV hW => (SliceDatum.IsTurned.mk (s := 0) hγ contMDiff_const
    (hv.comp contMDiff_snd) hw (fun _ y => hc₁.trans_le (hvw y))
      fun h => (h rfl).elim).inner_oppositePath he ho hV hW) hs.isStaticEnd.isNearCoupling

/-- **Ends near a static curve** are turned to the reference end. -/
theorem WideCurve.HasSameEnd.exists_turnsEnd {X X₀ : WideCurve Y g}
    (hX : X.HasSameEnd he u Z X₀) (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η)
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {w₀ : Y → Fin 3 → ℝ} {A₀ φ₀ : ℝ → Y → ℍ[ℝ]}
    {x₀ : ℝ → MonopoleFloer.Field Y} (h₀ : IsNearExplicit he u w₀ A₀ φ₀ x₀)
    (hX₀ : ∀ δ > 0, ∀ᶠ ρ in atTop, X₀.IsNear he u (1 / 2) f δ ρ (fun _ => A₀ ρ) fun _ => φ₀ ρ)
    {c : Y → ℝ} {N : Set Y} (hN : IsOpen N) (hc : tsupport c ⊆ N) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ Λ ≥ 1, ∃ K₀, ∀ Λ₁ ≥ Λ, ∀ K ≥ K₀, ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ δ > 0, ∀ᶠ ρ in atTop,
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) (v₁ : V),
      let D := P.datum v₁
      AreOpposite e D.frame u D.field 0 0 →
      ∀ {β : D.ZeroTerm} {k : D.turns} {γ w₁ : Y → ℂ} {A φ : Y → ℍ[ℝ]} {V : Y → SpinorPair}
        {v w : Y → Fin 3 → ℝ} {c₁ : ℝ} {t : D.Limit}
        {s a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
        {n n' : IntervalFunctions g Z.α Z.β →L[ℝ] Completion (SmoothSection D.pairs)}
        {a₀ : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))},
      (D.line (.const ℝ β)).IsInvertible →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w →
      0 < c₁ → (∀ y, c₁ ≤ 1 + w y ⬝ᵥ v y) →
      γ ∈ gaugeGroup Y → (∀ y, c y ≠ 0 → γ y = 1) → w₁ ∈ gaugeGroup Y →
      (∀ y, γ y * w₁ y = (k.1 y : ℂ)) →
      IsExactEnd he u Z f η ρ γ (gaugeField (Y := Y) he u w₁ (x₀ ρ)) β v w s X →
      ‖n - s.n‖ ≤ δ → ‖n' - s.n'‖ ≤ δ →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      IsNearbyMean e (1 / 64) δ ρ A φ V (gaugeField he u w₁ (x₀ ρ)) →
      X.IsNear he u (1 / 2) f δ ρ (fun _ => A) (fun _ => φ) →
      (∀ y ∈ N, A y = A₀ ρ y ∧ φ y = φ₀ ρ y) →
      IsExactEnd he u Z f η ρ 1 (x₀ ρ) β v w a X₀ → a.start = β - t.term →
      (∀ z, (greenOperator (oppositeOperator (D.green β)) (.const ℝ (a.terms z))).IsInvertible) →
      X₀.IsStaticEnd he u Z f η ρ (A₀ ρ) (φ₀ ρ)
        (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V)) (oppositeOperator (D.green β))
          a₀ →
      (greenOperator (oppositeOperator (D.green β)) (.const ℝ a₀.β₂)).IsInvertible →
      κ * (‖a₀.n‖ + ‖a₀.n'‖) ≤ K →
      TurnsEnd ε (Λ₁ * (ρ ^ (1 / 64 : ℝ)) ^ 3 / ε) K κ Z.green β {y | c y ≠ 0} t k a
        { s with n := n, n' := n' } a₀ := by
  refine (exists_norm_le hX.isWide hX.eq_empty hf hη).elim fun C₁ h2 => h2.elim fun ρ₁ h2 => ?_
  refine (hX.exists_isNearTurn hu hu0 hf hη hα hβ h₀ hX₀ hN hc).elim fun Λ h1 => ?_
  refine ⟨Λ, h1.1, κ * (2 * (C₁ + 1)), fun Λ₁ hΛ₁ K hK ε hε => ?_⟩
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le h1.1
  have hΛ1 : 0 < Λ₁ := hΛ0.trans_le hΛ₁
  have hε₁ : ε * (Λ / Λ₁) ≤ ε :=
    mul_le_of_le_one_right hε.1.le (div_le_one_of_le₀ hΛ₁ hΛ1.le)
  have hε₀ : 0 < ε * (Λ / Λ₁) := mul_pos hε.1 (div_pos hΛ0 hΛ1)
  refine (h1.2 (ε * (Λ / Λ₁)) ⟨hε₀, hε₁.trans hε.2⟩).elim fun δ h3 => ?_
  refine ⟨min δ 1, lt_min h3.1 one_pos, ?_⟩
  refine ((h3.2.and (eventually_ge_atTop ρ₁)).and (eventually_ge_atTop 0)).mono fun ρ h4 => ?_
  intro V _ _ P v₁ D ho β k γ w₁ A φ V' v w c₁ t s a n n' a₀ hβ' hv hw hc₁ hvw hγ hγc hw₁ hk hs hn
    hn' hA hφ hV hXA hAN ha hat hai ha₀ ha₀i ha₀n
  have h5 := h4.1.1 P v₁ ho hβ' hv hw hc₁ hvw hγ hγc hw₁ hk hs (hn.trans (min_le_left _ _))
    (hn'.trans (min_le_left _ _)) hA hφ
    ⟨hV.contMDiff, hV.form_eq, hV.spinor_eq, hV.windowFour_le, fun y => (hV.norm_snd_le y).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) h4.2)⟩ ⟨hXA.contMDiff_form,
      hXA.contMDiff_spinor, fun p hp => ⟨(hXA.norm_sub_le p hp).1.trans (min_le_left _ _),
        (hXA.norm_sub_le p hp).2.trans (min_le_left _ _)⟩⟩ hAN ha ha₀
  obtain ⟨k₀, z, ξ, s₂, hk₀, hkz, hξ, hz, hs₂, h5⟩ := h5
  have h6 := h2 h4.1.2 P v₁ ho hγ hv hw hc₁ hvw hs
  have h7 : κ * (‖n‖ + ‖n'‖) ≤ K := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ) hK
    have h8 := norm_le_norm_add_norm_sub' n s.n
    have h9 := norm_le_norm_add_norm_sub' n' s.n'
    linarith [h6.1, h6.2, hn.trans (min_le_right _ _), hn'.trans (min_le_right _ _)]
  have h8 : Λ * (ρ ^ (1 / 64 : ℝ)) ^ 3 / (ε * (Λ / Λ₁)) = Λ₁ * (ρ ^ (1 / 64 : ℝ)) ^ 3 / ε := by
    have := hε.1.ne'
    field_simp
  have h9 := h5 t
  rw [h8] at h9
  exact TurnsEnd.mono ⟨hat, hai, ha₀i, ha₀n, h7, ξ, z, k₀, s₂, hξ, fun y => by simpa using hz 1 y,
    hkz, hk₀, h9, hs₂⟩ hε₁

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)} {l : N.StripLabel Ω s n₀ m}
  {Λ : N.PlugLine s Z vortexProfile l.1.1.1.isFrame fun y => l.1.1.1.vector (m y) y}

omit [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] in
/-- The explicit pair near a smooth pair is smooth. -/
private theorem _root_.SeibergWitten.VortexSurface.IsNearbyMean.contMDiff_pair
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {τ δ ρ : ℝ} {A φ : Y → ℍ[ℝ]}
    {V : Y → SpinorPair} {x : MonopoleFloer.Field Y} (h : IsNearbyMean e τ δ ρ A φ V x)
    (hx : IsSmoothField x) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := by
  have h1 := contMDiff_star_quaternion ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h.contMDiff)
  refine ⟨((imQCLM.contMDiff.comp hx.1).add (h1.add h1)).congr fun y => ?_,
    (hx.2.sub ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h.contMDiff)).congr fun y => ?_⟩
  · refine eq_add_of_sub_eq (Eq.trans ?_ (h.form_eq y))
    exact congrArg (A y - ·) (two_mul _).symm
  · exact eq_sub_of_add_eq (h.spinor_eq y)

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The linearised equations at a gauge transform are those of the original in another gauge. -/
private theorem isPairOperator_of_gaugeField {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : DataPath Y V} {q : V} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} (hu : ContMDiff (𝓡 3) ((𝓡 3).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0) (ho : AreOpposite e (Q.datum q).frame u (Q.datum q).field 0 0) {γ : Y → ℂ}
    (hγ : γ ∈ gaugeGroup Y) {v : ℝ → Y → Fin 3 → ℝ} {w : Y → Fin 3 → ℝ} {θ : ℝ}
    {R : PathOperator (Completion (SmoothSection (Q.datum q).pairs))} {b}
    {x : MonopoleFloer.Field Y}
    (h : IsPairOperator he u (fun V => (Q.datum q).oppositePath 1 (turnBack v w θ V)) R b
      (fun _ y => imQ ((gaugeField he u γ x).1 y)) fun _ => (gaugeField he u γ x).2) :
    IsPairOperator he u (fun V => (Q.datum q).oppositePath γ (turnBack v w θ V)) R b
      (fun _ y => imQ (x.1 y)) fun _ => x.2 := by
  have h0 (y : Y) : (γ y)⁻¹ * γ y = 1 :=
    inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hγ.2 y]))
  have h1 := h.gauged (Y := Y) (ι' := fun V => (Q.datum q).oppositePath γ (turnBack v w θ V)) hu hu0
    (inv_mem_gaugeGroup hγ) fun V => ?_
  · rwa [gaugeField_inv_gaugeField hu0 hγ] at h1
  · refine ((oppositePath_turnBack_gauge (D := Q.datum q) (he := he) ho γ v w θ _).trans ?_).symm
    refine congrArg (fun V => (Q.datum q).oppositePath 1 (turnBack v w θ V)) (funext₂ fun t y => ?_)
    refine (gaugePair_gaugePair (he := he) hu0 y _ _ _).trans ?_
    refine (congrArg (fun z => gaugePair (direction he u y) z (V t y)) (h0 y)).trans ?_
    exact WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [gaugePair, spinorSMul]))

/-- **The reference end of a label is carried to the ends that arrive.** -/
theorem AlignedField.StripLabel.IsLine.exists_turnsEnd (hΛ : l.IsLine Λ)
    (hN : N.IsExchangeScale s Z) (hB : 1 / 10 < B) (hH : H.core < B)
    (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) (hm : ∀ y, m y ⬝ᵥ m y = 1) {k₁ : ℕ}
    (hl : N.IsEndCurve Ω s k₁ m l.1.1 l.curve) (h0 : l.1.2 = 0)
    {X : WideCurve Y (E.genus + 1 - 1)} (hX : X.HasSameEnd l.1.1.1.isFrame
      (fun y => l.1.1.1.vector (m y) y) Z l.curve.curve) (C : ℝ) :
    ∃ Λ₀ ≥ 1, ∃ K₀, ∀ Λ₁ ≥ Λ₀, ∀ K ≥ K₀, ∀ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ δ₁ > 0, ∀ᶠ r in atTop,
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V} {β t a a₀},
      Q.direction = m → ((Q.datum v).line (.const ℝ β)).IsInvertible → l.IsPath Q v Z r β t a →
      (∀ z, (greenOperator (oppositeOperator ((Q.datum v).green β))
        (.const ℝ (a.terms z))).IsInvertible) → l.IsExplicitEnd Λ K r β a₀ →
      ∀ {y x a'}, N.IsArrivedEnd s m r C δ₁ l.1.1.1 Z β X y x a' →
      (∃ g ∈ gaugeGroup Y, gaugeField l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) g
        (l.curve.monopole r) = y) →
      ∃ k : (Q.datum v).turns, x = k • t ∧
        reverseField (fun _ => y) 0 = gaugeField (Q.datum v).isLocalFrameOn (Q.datum v).field
          (fun y => (k.1 y : ℂ)) (reverseField (fun _ => l.curve.monopole r) 0) ∧
        TurnsEnd ε₁ (Λ₁ * (√r ^ (1 / 64 : ℝ)) ^ 3 / ε₁) K (Z.M / Z.r) Z.green β
          {y | Real.cos (N.exchangeAngle s y) ≠ 0} t k a a' a₀ := by
  borelize Y
  have hf : VortexLine.IsProfile (1 / 2) vortexProfile :=
    (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
  have hu := hX.isWide.isCurveSetting.contMDiff_field
  have hu0 := hX.isWide.isCurveSetting.field_ne_zero
  have hα : Z.α ≤ 0 := by
    rw [hN.isStripSize.α_eq]
    have : 0 ≤ ∑ j, |N.rayPlace s s.strip j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [hN.μ_pos]
  have hβ : 1 ≤ Z.β := by linarith [hN.isStripSize.β_eq, hN.μ_pos]
  have hκ : 0 ≤ Z.M / Z.r := (div_pos Z.M_pos Z.r_pos).le
  have hdir : direction l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) = m :=
    funext fun y => direction_sum_smul l.1.1.1.isFrame (x := y) (n := m)
      ((Finset.sum_congr rfl fun j _ => sq _).trans (hm y))
  have hX₀ (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ ρ in atTop, l.curve.curve.IsNear l.1.1.1.isFrame
      (fun y => l.1.1.1.vector (m y) y) (1 / 2) vortexProfile δ ρ (fun _ => Λ.start.A ρ 0)
        fun _ => Λ.start.φ ρ 0 := by
    have h1 := hΛ.isStill.pair_eq
    filter_upwards [hΛ.isStill.hasLine.eventually_isNear hδ] with ρ hρ
    rwa [hΛ.curve_eq, show Λ.start.A ρ = fun _ => Λ.start.A ρ 0 from funext fun t => (h1 ρ t).1,
      show Λ.start.φ ρ = fun _ => Λ.start.φ ρ 0 from funext fun t => (h1 ρ t).2] at hρ
  obtain ⟨c₁, hc₁, hvw⟩ : ∃ c > 0, ∀ y, c ≤ 1 + N.exchangeUnit (N.inFrame l.1.1.1).field y ⬝ᵥ
      N.exchangeUnit l.curve.form y := by
    rw [hl.form_eq, ← hΛ.field_eq, ← ExactField.eq_of_form_eq (F := N.inFrame Λ.G₁)
      (G := N.inFrame l.1.1.1) Λ.surface.frame_first rfl]
    exact Λ.exists_le_dotProduct.imp fun c hc => ⟨hc.1, hc.2 0⟩
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit l.curve.form) := by
    rw [hl.form_eq]
    exact AlignedField.contMDiff_exchangeUnit hB hH l.1.1.1.contMDiff fun y hy =>
      Λ.surface.eq_zero (fun y => by rw [hdir, hm]) (t := 0) (by rw [hΛ.field_eq, hy])
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit (N.inFrame l.1.1.1).field) :=
    AlignedField.contMDiff_exchangeUnit (N := N) hB hH (N.inFrame l.1.1.1).contMDiff fun _ =>
      (ExactField.field_eq_zero_iff (F := N.toExactField) (G := N.inFrame l.1.1.1) rfl).1
  refine (hX.exists_turnsEnd hu hu0 hf (StripSize.isEdgeCutoff_cutoff hη) hα hβ hΛ.isNearExplicit
    hX₀ isOpen_interior (N.tsupport_subset_exchangeRoom s hN.right_add_le) hκ).imp fun Λ₀ h1 =>
      ⟨h1.1, h1.2.imp fun K₀ h1 Λ₁ hΛ₁ K hK ε₁ hε₁ => (h1 Λ₁ hΛ₁ K hK ε₁ hε₁).imp fun δ₁ h1 =>
        ⟨h1.1, ?_⟩⟩
  have hN0 : N.wholeTurn 0 = 1 := funext fun _ => congrFun middleTurn_zero _
  have h2 : ∀ᶠ r : ℝ in atTop, C / √r ≤ δ₁ := by
    filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (C / δ₁),
      eventually_gt_atTop 0] with r hr hr0
    rw [div_le_iff₀ (Real.sqrt_pos.2 hr0)]
    exact (div_le_iff₀' h1.1).1 hr
  filter_upwards [Real.tendsto_sqrt_atTop.eventually h1.2, h2, hl.isStationary,
    eventually_ge_atTop 0] with r h3 h2 hS hr
  intro V _ _ Q v β t a a₀ hQ hβ' hat hai ha₀ y x a' ha' hg
  obtain ⟨g, hg, rfl⟩ := hg
  obtain ⟨γ, hγ, hγ1, y₁, hy₁, ⟨A', φ', V', hV', hXn, hAE⟩, s₁, hs₁, hs₂, hs, hn, hn'⟩ :=
    ha'.exists_gauge
  have ho := ha'.areOpposite hQ
  have hγ0 (y : Y) : γ y ≠ 0 := norm_ne_zero_iff.1 (by simp [hγ.2 y])
  let k : (Q.datum v).turns := ⟨fun y => ⟨g y, mem_sphere_zero_iff_norm.2 (hg.2 y)⟩, hg.1⟩
  have hy₂ : y₁ = gaugeField l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y)
      (fun y => g y * (γ y)⁻¹) (l.curve.monopole (√r ^ 2)) := by
    rw [Real.sq_sqrt hr, ← gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hγ) hg, ← hy₁,
      gaugeField_inv_gaugeField hu0 hγ]
  replace hS : IsSmoothField y₁ := by
    rw [hy₂, Real.sq_sqrt hr]
    exact isSmoothField_gaugeField (contMDiff_direction l.1.1.1.isFrame _ hu hu0)
      (mul_mem_gaugeGroup hg (inv_mem_gaugeGroup hγ)) hS.smooth
  have hkx : reverseField (fun _ => gaugeField l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) g
      (l.curve.monopole r)) 0 = gaugeField (Q.datum v).isLocalFrameOn (Q.datum v).field
        (fun y => (k.1 y : ℂ)) (reverseField (fun _ => l.curve.monopole r) 0) :=
    congrFun (reverseField_eq_gaugeField (he := l.1.1.1.isFrame) ho rfl fun t =>
      (congrArg _ (oppositeField_oppositeField (l.curve.monopole r))).symm) 0
  have hp := hat.2
  rw [h0, hN0] at hp
  refine ⟨k, ?_, hkx, ?_⟩
  · have h4 : (Q.datum v).IsLimitAt (r • l.curve.form) (gaugeField (Q.datum v).isLocalFrameOn
        (Q.datum v).field (fun y => (k.1 y : ℂ)) (reverseField (fun _ => l.curve.monopole r) 0))
          x := by
      rw [← hkx, hl.form_eq]
      exact ha'.isLimitAt
    exact h4.eq (hp.isLimitAt.smul k)
  · have hV₁ := hy₂ ▸ hV'
    have h5 := @h3 V _ _ Q v ho β k γ (fun y => g y * (γ y)⁻¹) A' φ' V' _ _ c₁ t
      { a' with n := s₁.n, n' := s₁.n' } a a'.n a'.n' a₀ hβ' hv hw hc₁ hvw hγ
    refine h5 ?_ (mul_mem_gaugeGroup hg (inv_mem_gaugeGroup hγ)) ?_ ?_ (hn.trans h2) (hn'.trans h2)
      ?_ ?_ hV₁ hXn ?_ ?_ hp.start_eq hai ha₀.isStaticEnd ha₀.isInvertible ha₀.norm_le
    · exact fun y hy => hγ1 y (N.tsupport_subset_exchangeRoom s hN.right_add_le
        (subset_tsupport _ hy))
    · exact fun y => (mul_left_comm _ _ _).trans (by rw [mul_inv_cancel₀ (hγ0 y), mul_one])
    · rw [← hy₂, hl.form_eq]
      refine ⟨fun θ => isPairOperator_of_gaugeField hu hu0 ho hγ ?_, ?_⟩
      · rw [hy₁]
        exact ha'.isPairOperator θ
      · obtain ⟨b₁, b₂, b, b'⟩ := s₁
        obtain rfl := hs₁
        obtain rfl := hs₂
        exact hs
    · exact (hV'.contMDiff_pair hS).1
    · exact (hV'.contMDiff_pair hS).2
    · intro y hy
      have h1 : N.roomCutoff s y = 1 := interior_subset (s := {y | N.roomCutoff s y = 1}) hy
      obtain ⟨j, p, hp, -, rfl⟩ := N.exists_of_roomCutoff_ne_zero s (h1 ▸ one_ne_zero)
      rw [N.roomCutoff_handle s j hp] at h1
      have h2 := Λ.agreesInExchange j p h1 √r 0
      rw [hdir] at h2
      exact Prod.ext_iff.1 ((hAE j p h1).trans h2.symm)
    · rw [Real.sq_sqrt hr]
      exact ⟨hp.isPairOperator, l.curve.curve.turned_one ▸ hp.isStaticEnd⟩

end SeibergWitten.HeegaardPlug
