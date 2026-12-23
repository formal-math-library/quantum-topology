import Canon.Lemmas.MonopoleFloer.Signs.ExponentialTurns
import Canon.Lemmas.MonopoleFloer.Signs.ReferenceEnds
import Canon.Lemmas.MonopoleFloer.Signs.TurnedPartnerEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.EndPhases
import Canon.Lemmas.SeibergWitten.VortexSurface.ExactLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallPhases
import Canon.Lemmas.SeibergWitten.VortexSurface.StraightLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedCouplings

/-!
# Exact static ends over one solution

A static solution of the Seiberg-Witten equations near an explicit pair can be the end of two
cylinders, in different gauges, over curves with the same end. Its exact static end is then given
twice. A gauge transformation leads from one to the other. It is a small turn, followed by one which
is trivial near a partner. Both keep the signs, so both exact ends have the same sign beside each
path of the partner.

## Main result

- `SeibergWitten.VortexSurface.WideCurve.HasSameEnd.exists_eventually_eq_of_exact`
-/

open ContinuousLinearMap (adjoint)
open Complex (I exp)
open Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer Set UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot.SliceDatum
open FarTopology.InstantonClosed.Cylinder (completionCongr)
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace
open private isTestField_turnBack from Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations
open private oppositePath_mul from Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitPath
open private turnValues_inv_comp from Canon.Lemmas.SeibergWitten.VortexSurface.GaugedEnds
open private WideCurve.IsStaticEnd.coupling_eq from
  Canon.Lemmas.SeibergWitten.VortexSurface.StraightLimits

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Curves

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
  {ρ : ℝ} {X : WideCurve Y g} {A φ A' φ' : Y → ℍ[ℝ]} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  {R : PathOperator H} {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H} {b : H →L[ℝ] H}

omit [CompleteSpace H] in
/-- Exact couplings do not depend on the pair. -/
private theorem isNearCoupling_congr {τ : ℂ → ℝ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]}
    {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
    (h : X.IsNearCoupling he u Z f η τ 0 ρ A φ ι N N') :
    X.IsNearCoupling he u Z f η τ 0 ρ A' φ' ι N N' where
  norm_sub_le := h.norm_sub_le
  abs_inner_sub_le hx hb hbc hV hχ hχI hχ1 := by
    simpa only [zero_mul] using h.abs_inner_sub_le hx hb hbc hV hχ hχI hχ1
  norm_le := h.norm_le

/-- Static ends at other pairs. -/
private theorem isStaticEnd_congr (h : X.IsStaticEnd he u Z f η ρ A φ ι R s)
    (hb : IsPairOperator he u ι R (.const ℝ b) (fun _ => A') fun _ => φ') :
    X.IsStaticEnd he u Z f η ρ A' φ' ι R { s with β₂ := b } where
  isStatic := h.isStatic
  stripTerm_eq := h.stripTerm_eq
  isPairOperator := hb
  isNearCoupling := isNearCoupling_congr h.isNearCoupling

end Curves

section Datum

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
  {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible) {v w : D.Slice → Fin 3 → ℝ}
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ}
  (hc : 0 < c) (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y) {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
  {η : Fin g → ℝ → ℝ} {ρ : ℝ} {γ : D.Slice → ℂ}
include ho hβ hv hw hc hvw

/-- Gauge transformations carry the limits at exact solutions to each other. -/
private theorem carriesOpposite_terms {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    {X X₀ : WideCurve D.Slice g}
    {s a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    (ha : IsExactEnd he u Z f η ρ 1 x β v w a X₀) {w₁ : D.Slice → ℂ} (hw₁ : w₁ ∈ gaugeGroup D.Slice)
    (hs : IsExactEnd he u Z f η ρ γ (gaugeField he u w₁ x) β v w s X)
    {k : D.turns} (hk : ∀ y, γ y * w₁ y = (k.1 y : ℂ)) (z : unitInterval) :
    CarriesOpposite β k (a.terms z) (s.terms z) := by
  refine (exists_isTurnedEnd k β a).elim fun a' h => ?_
  have h1 := (ha.isPairOperator z).carried ho hβ (h.1.comp_terms z) hw₁ hk hv hw hc hvw hx
  have h2 := h1.unique (hs.isPairOperator z) (denseRange_oppositeOperator (denseRange_green hβ))
  exact h2 ▸ h.1.comp_terms z

/-- The couplings of an exact end after a gauge transformation `k`, at another pair. -/
private theorem exists_isStaticEnd_turned {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
    {η : Fin g → ℝ → ℝ} {ρ : ℝ} {X : WideCurve D.Slice g} {γ : D.Slice → ℂ}
    (hγ : γ ∈ gaugeGroup D.Slice) {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    {s s' : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    (hs : IsExactEnd he u Z f η ρ γ x β v w s X)
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 a))) {k : D.turns}
    (hs' : IsTurnedEnd (turnValues k) ((SliceDatum.turnTerm k β - β) ∘L turnValues k) s s')
    {A φ : D.Slice → ℍ[ℝ]} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) : ∃ b, X.IsStaticEnd he u Z f η ρ A φ
      (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 fun t y =>
        gaugePair (direction he u y) (k.1 y * γ y) (V t y))) (oppositeOperator (D.green β))
      { s'.toCoupledEnd with β₂ := b } := by
  obtain ⟨hu, hu0⟩ := SliceDatum.contMDiff_of_areOpposite ho
  have hk : (fun y => (k.1 y : ℂ) * γ y) ∈ gaugeGroup D.Slice :=
    mul_mem_gaugeGroup (coe_mem_gaugeGroup k) hγ
  have h1 (r : unitInterval) (V : ℝ → D.Slice → SpinorPair) :
      D.oppositePath (fun y => (k.1 y : ℂ) * γ y) (turnBack (fun _ => v) w r V) =
        D.oppositePath 1 (turnBack (fun _ => v) w r fun t y =>
          gaugePair (direction he u y) (k.1 y * γ y) (V t y)) := by
    refine Eq.trans ?_ (oppositePath_mul (he := he) ho 1 (fun y => (k.1 y : ℂ) * γ y)
      (turnBack (fun _ => v) w r V))
    exact congrArg (D.oppositePath · _) (funext fun y => (mul_one _).symm)
  have h2 (r : unitInterval) (V : ℝ → D.Slice → SpinorPair) (hV : IsTestField univ V) :
      D.oppositePath (fun y => (k.1 y : ℂ) * γ y) (turnBack (fun _ => v) w r V) =
        (turnValues k).compLpL 2 volume (D.oppositePath γ (turnBack (fun _ => v) w r V)) :=
    (turnValues_oppositePath k hγ (isTestField_turnBack hw hc (.const D.isLocalFrameOn hv)
      (fun _ => hvw) r hV).1).symm
  have hx1 := imQCLM.contMDiff.comp hx.1
  have h3 := hs.isStaticEnd.of_carriesOpposite hβ hu hu0 hx1 hx.2 (h2 1) hM hs'.β₁_eq
    (s' := s'.toCoupledEnd) (by
      have h3 := hs'.comp_terms 1
      rwa [s.terms.target, s'.terms.target] at h3) hs'.n_eq hs'.n'_eq
  have h4 := (hs.isPairOperator 0).of_carriesOpposite hβ hu hu0 hx1 hx.2 (h2 0) (hs'.comp_terms 0)
  have h5 (V : ℝ → D.Slice → SpinorPair) : turnBack (fun _ => v) w (0 : unitInterval) V = V :=
    funext₂ fun t y => by
      change formMul (star (turnPath (v y) (w y) 0)) (V t y) = V t y
      rw [turnPath_zero, star_one]
      exact pair_ext (mul_one _) rfl
  simp only [h5] at h4
  refine (h4.exists_turnBack ho hk hx1 hx.2 hA hφ hβ hv hw hc hvw 1).imp fun b hb => ?_
  simp only [h1] at h3 hb
  exact isStaticEnd_congr h3 hb

/-- **The small turn between two exact ends.** -/
private theorem exists_turns {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    {X X₀ : WideCurve D.Slice g}
    {s a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    (ha : IsExactEnd he u Z f η ρ 1 x β v w a X₀) {w₁ : D.Slice → ℂ} (hw₁ : w₁ ∈ gaugeGroup D.Slice)
    (hs : IsExactEnd he u Z f η ρ γ (gaugeField he u w₁ x) β v w s X)
    {k : D.turns} (hk : ∀ y, γ y * w₁ y = (k.1 y : ℂ)) {t : D.Limit}
    (hs₀ : s.start = β - Limit.term (k • t)) {k₁ : D.Slice → ℂ} {ξ : D.Slice → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ) (hk₁ : ∀ y, γ y * w₁ y = exp (ξ y * I) * k₁ y) :
    ∃ (r : unitInterval → D.turns) (k₀ : D.turns)
      (s₂ : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))),
      r 0 = 1 ∧ (∀ z y, ((r z).1 y : ℂ) = exp ((z * ξ y : ℝ) * I)) ∧
      Continuous (fun p : unitInterval × D.Slice => ((r p.1).1 p.2 : ℂ)) ∧
      Continuous (fun z => Limit.term (r z • t)) ∧ (∀ y, (k₀.1 y : ℂ) = k₁ y) ∧ k₀ * r 1 = k ∧
      IsTurnedEnd (turnValues k₀⁻¹) ((SliceDatum.turnTerm k₀⁻¹ β - β) ∘L turnValues k₀⁻¹) s s₂ ∧
      IsTurnedEnd (turnValues k₀) ((SliceDatum.turnTerm k₀ β - β) ∘L turnValues k₀) s₂ s ∧
      s₂.start = β - Limit.term (r 1 • t) ∧
      ∀ z, CarriesOpposite β (r 1) (a.terms z) (s₂.terms z) := by
  obtain ⟨r, hr0, hr, hrc, hrt⟩ := exists_turns_exp (D := D) hξ
  have h0 (y : D.Slice) : (((r 1)⁻¹ * k).1 y : ℂ) = k₁ y := by
    have h1 : (((r 1)⁻¹ * k).1 y : ℂ) = ((r 1).1 y : ℂ)⁻¹ * (k.1 y : ℂ) :=
      (Circle.coe_mul ((r 1)⁻¹.1 y) (k.1 y)).trans
        (congrArg (· * (k.1 y : ℂ)) (Circle.coe_inv ((r 1).1 y)))
    rw [h1, hr, ← hk, hk₁]
    simp
  have h1 : ((r 1)⁻¹ * k)⁻¹ * k = r 1 := by
    rw [mul_comm (r 1)⁻¹ k, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  refine (exists_isTurnedEnd ((r 1)⁻¹ * k)⁻¹ β s).elim fun s₂ h2 => ?_
  have h3 (z : unitInterval) : CarriesOpposite β (r 1) (a.terms z) (s₂.terms z) :=
    h1 ▸ (carriesOpposite_terms ho hβ hv hw hc hvw hx ha hw₁ hs hk z).comp (h2.1.comp_terms z)
  have h4 : turnValues ((r 1)⁻¹ * k) ∘L turnValues ((r 1)⁻¹ * k)⁻¹ = .id ℝ _ := by
    simpa only [inv_inv] using turnValues_inv_comp ((r 1)⁻¹ * k)⁻¹
  have h5 (n : IntervalFunctions g Z.α Z.β →L[ℝ] Completion (SmoothSection D.pairs)) :
      n = turnValues ((r 1)⁻¹ * k) ∘L turnValues ((r 1)⁻¹ * k)⁻¹ ∘L n :=
    (congrArg (· ∘L n) h4).symm
  refine ⟨r, (r 1)⁻¹ * k, s₂, hr0, hr, hrc, hrt t, h0, ?_, h2.1, ⟨h2.1.β₁_eq.symm, fun z => ?_,
    h2.1.n_eq ▸ h5 s.n, h2.1.n'_eq ▸ h5 s.n'⟩, ?_, h3⟩
  · rw [mul_comm (r 1)⁻¹ k, inv_mul_cancel_right]
  · have h6 := CarriesOpposite.inv (h2.1.comp_terms z)
    rwa [inv_inv] at h6
  · rw [h2.2 _ hs₀, ← mul_smul, h1]

/-- The equations at an exact end after a small turn. -/
private theorem isPairOperator_phase {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    {X₀ : WideCurve D.Slice g}
    {a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    (ha : IsExactEnd he u Z f η ρ 1 x β v w a X₀) {ξ : D.Slice → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ) {r : D.turns} {z : ℝ}
    (hr : ∀ y, (r.1 y : ℂ) = exp ((z * ξ y : ℝ) * I)) {b : D.ZeroTerm}
    (hb : CarriesOpposite β r a.β₂ b) :
    IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V))
      (oppositeOperator (D.green β)) (.const ℝ b)
      (fun _ y => imQ ((gaugeField he u (fun y => exp ((z * ξ y : ℝ) * I)) x).1 y))
      fun _ => (gaugeField he u (fun y => exp ((z * ξ y : ℝ) * I)) x).2 := by
  have h1 := ha.isPairOperator 1
  rw [a.terms.target] at h1
  have h2 := h1.carried (γ := 1) ho hβ hb (exp_mem_gaugeGroup hξ z)
    (fun y => (one_mul _).trans (hr y).symm) hv hw hc hvw hx
  exact h2

end Datum

/-- Ends which a small turn and another gauge transformation lead to each other. -/
private theorem exists_eq_of_turns {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {D : SliceDatum}
    {β : D.ZeroTerm} {σ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] {𝓛 𝓜 : Type}
    {R₁ : PathOperator H₁} {b₁ : 𝓛 → H₁ →L[ℝ] H₁}
    {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
    {τ₀ : 𝓛 × D.Limit → 𝓛 × D.Limit →
      BorderFunction (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))
        (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))}
    {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {R' : PathOperator H'} {β' : 𝓜 → H' →L[ℝ] H'}
    {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')} {J C τ E} {κ : ℝ} {l : 𝓛}
    {t : D.Limit} {s s₂ a : MovedEnd H₁ (Completion (SmoothSection D.pairs))}
    {a₀ : CoupledEnd H₁ (Completion (SmoothSection D.pairs))} {u : unitInterval → D.turns}
    {k₀ k : D.turns} {q : LimitPath β'},
    Function.Injective R₁ ∧ DenseRange R₁ → Function.Injective R' ∧ DenseRange R' →
    D.IsLimitLine σ → D.AreEndSigns β σ R₁ b₁ σ₁ τ₀ →
    ArePairSigns (one_mul (1 : ℝ)) (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C
      (fun m : 𝓛 × D.Limit => termSum (b₁ m.1) (adjoint (β - m.2.term))) β' τ₀ τ' τ E →
    ‖J‖ ≤ K → κ ∈ Ioc 0 K → Continuous q.1.2 →
    (∀ z, (greenOperator R' (.const ℝ (q.1.2 z))).IsInvertible) →
    -- the ends `a` and `a₀`
    a.β₁ = b₁ l → a.start = β - t.term →
    (∀ z, (greenOperator (oppositeOperator (D.green β)) (.const ℝ (a.terms z))).IsInvertible) →
    a₀.β₁ = a.β₁ → a₀.n = a.n → a₀.n' = a.n' →
    IsBoundedEnd K R₁ (oppositeOperator (D.green β)) R' J C κ a₀ (q.1.2 1) →
    -- the turned end `s₂`
    u 0 = 1 → Continuous (fun z : unitInterval × D.Slice => ((u z.1).1 z.2 : ℂ)) →
    Continuous (fun z => Limit.term (u z • t)) →
    (∀ z b, CarriesOpposite β (u z) a.β₂ b → IsSmallTerm ε (oppositeOperator (D.green β))
      (a₀.β₂.compLpL 2 volume) ((b - a₀.β₂).compLpL 2 volume)) →
    s₂.β₁ = a.β₁ → (∀ z, CarriesOpposite β (u 1) (a.terms z) (s₂.terms z)) →
    κ * (‖s₂.n‖ + ‖s₂.n'‖) ≤ K → a₀.AreNearCouplings ε R₁ s₂.n s₂.n' →
    -- the end `s`
    ActsAs J D.isComplexField.term (turnValues k₀) → k₀ * u 1 = k →
    IsTurnedEnd (turnValues k₀) ((SliceDatum.turnTerm k₀ β - β) ∘L turnValues k₀) s₂ s →
    ArePartnerPaths (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C (s.path κ)
        q.1.2 ∧
      ArePartnerPaths (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C (a.path κ)
        q.1.2 ∧
      ∀ p p₀ : LimitPath fun m : 𝓛 × D.Limit =>
        termSum (b₁ m.1) (adjoint (β - m.2.term)), p.1 = ((l, k • t), ⇑(s.path κ)) →
          p₀.1 = ((l, t), ⇑(a.path κ)) → E p q = E p₀ q := by
  refine (AreEndSigns.exists_eq_of_turned hK).elim fun ε h => h.elim fun hε h1 => ⟨ε, hε, ?_⟩
  intro D β σ H₁ _ _ _ 𝓛 𝓜 R₁ b₁ σ₁ τ₀ H' _ _ _ R' β' τ' J C τ E κ l t s s₂ a a₀ u k₀ k q i₁ i' hσ
    h hE hJ hκ hq hqi ha₁ ha hai h₁ hn hn' ha₀ hu0 hu ht hsmall hs₁ hs hsκ hsn hJk hk hs₂
  have h2 := h1 hσ h hE hJ hκ hq hqi ha₁ ha hai h₁ hn hn' ha₀ hu0 hu ht hsmall hs₁ hs hsκ hsn
  have h3 := h.partner_and_eq_of_isTurnedEnd hσ hE i₁ i' hJk hs₂ (l := l) (t := u 1 • t) h2.2.1
  refine ⟨h3.1, h2.2.2.1, fun p p₀ hp hp₀ => ?_⟩
  have h4 : s₂.path κ 0 = termSum (b₁ l) (adjoint (β - Limit.term (u 1 • t))) :=
    (s₂.path κ).source.trans
      (congrArg₂ (fun b c => termSum b (adjoint c)) (hs₁.trans ha₁) h2.1)
  have h5 : k₀ • u 1 • t = k • t := (mul_smul k₀ (u 1) t).symm.trans (congrArg (· • t) hk)
  exact (h3.2 ⟨((l, u 1 • t), ⇑(s₂.path κ)), h4⟩ p rfl
    (hp.trans (congrArg (fun t => ((l, t), ⇑(s.path κ))) h5.symm))).trans (h2.2.2.2 _ p₀ rfl hp₀)

/-- The Green operator on a wide strip. -/
private theorem injective_green_and_denseRange {g : ℕ} {Z : StripSize g} (h : Z.α < Z.β) :
    Function.Injective Z.green ∧ DenseRange Z.green := by
  have h1 := isSymmetric_intervalInverse (d := g) h subset_rfl
  have h2 := injective_intervalInverse (d := g) h
  exact ⟨(dilatedPath Z.c_pos).injective.comp ((injective_timeGreen h1 h2).comp
    (dilatedPath Z.c_pos).symm.injective), (dilatedPath Z.c_pos).surjective.denseRange.comp
      ((denseRange_timeGreen h1 h2).comp (dilatedPath Z.c_pos).symm.surjective.denseRange
        (timeGreen _).continuous) (dilatedPath Z.c_pos).continuous⟩


/-- Gauge transformations keep the size of couplings. -/
private theorem norm_turned_le {D : SliceDatum} {H₁ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] {k : D.turns} {c : D.ZeroTerm}
    {s s' : MovedEnd H₁ (Completion (SmoothSection D.pairs))}
    (h : IsTurnedEnd (turnValues k) c s s') : ‖s'.n‖ ≤ ‖s.n‖ ∧ ‖s'.n'‖ ≤ ‖s.n'‖ := by
  have h1 (n : H₁ →L[ℝ] Completion (SmoothSection D.pairs)) : ‖turnValues k ∘L n‖ ≤ ‖n‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
      ((completionCongr (D.turnSection k)).norm_map (n x)).trans_le (n.le_opNorm x)
  rw [h.n_eq, h.n'_eq]
  exact ⟨h1 _, h1 _⟩


variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {g : ℕ} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- Static ends do not depend on the name of the measurable sets. -/
private theorem isStaticEnd_of_borel {ρ : ℝ} {A φ : Y → ℍ[ℝ]} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    {R : PathOperator H} {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H} {X : WideCurve Y g}
    (h : letI : MeasurableSpace Y := borel Y; haveI : BorelSpace Y := ⟨rfl⟩
      X.IsStaticEnd he u Z f η ρ A φ ι R s) : X.IsStaticEnd he u Z f η ρ A φ ι R s := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  exact h

include he in
/-- The products of variations with turned one-forms. -/
private theorem inner_turnBack {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : DataPath Y V} {v₁ : V} (ho : AreOpposite e (P.datum v₁).frame u (P.datum v₁).field 0 0)
    {v w : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c)
    (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y) {U W : ℝ → Y → SpinorPair} (hU : IsTestField univ U)
    (hW : IsTestField univ W) :
    ⟪(P.datum v₁).oppositePath 1 (turnBack (fun _ => v) w 1 U),
      (P.datum v₁).oppositePath 1 (turnBack (fun _ => v) w 1 W)⟫ =
        ∫ p : ℝ × Y, ⟪U p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  have h1 : IsTurned (P.datum v₁) 1 0 (fun _ => v) w := ⟨⟨contMDiff_const, fun _ => norm_one⟩,
    contMDiff_const, hv.comp contMDiff_snd, hw, fun _ y => hc.trans_le (hvw y),
      fun h => absurd rfl h⟩
  exact h1.inner_oppositePath he ho hU hW

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The distance of a spinor from an explicit one, after a gauge transformation. -/
private theorem norm_gaugeField_sub_le (hu0 : ∀ x, u x ≠ 0) {x : MonopoleFloer.Field Y}
    {k w₁ p : Y → ℂ} (hk : k ∈ gaugeGroup Y) (hw₁ : w₁ ∈ gaugeGroup Y) (hp : ∀ y, w₁ y * k y = p y)
    {φ φ₀ : Y → ℍ[ℝ]} {V V₀ W : Y → SpinorPair}
    (hV : ∀ y, φ y + (V y).snd = (gaugeField he u w₁ x).2 y)
    (hW : ∀ y, φ₀ y + (V₀ y + W y).snd = (gaugeField he u p x).2 y) (y : Y) :
    ‖(gaugeField he u k (0, φ)).2 y - φ₀ y‖ ≤ ‖V y‖ + ‖V₀ y‖ + ‖W y‖ := by
  have h1 := congrFun (congrArg Prod.snd (gaugeField_gaugeField (he := he) hu0 hk hw₁ x)) y
  rw [show (fun y => w₁ y * k y) = p from funext hp, ← hW] at h1
  have h2 : spinorSMul (direction he u y) (k y) ((gaugeField he u w₁ x).2 y) =
      φ₀ y + (V₀ y + W y).snd := h1
  have h3 : (gaugeField he u k (0, φ)).2 y - φ₀ y =
      (V₀ y + W y).snd - spinorSMul (direction he u y) (k y) (V y).snd := by
    have h4 : spinorSMul (direction he u y) (k y) (φ y + (V y).snd) =
        spinorSMul (direction he u y) (k y) (φ y) +
          spinorSMul (direction he u y) (k y) (V y).snd := by simp [spinorSMul, add_mul]
    rw [← hV, h4] at h2
    change spinorSMul (direction he u y) (k y) (φ y) - φ₀ y = _
    rw [eq_sub_iff_add_eq.2 h2]
    abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hk.2 y)]
  linarith [WithLp.norm_snd_le _ (V₀ y + W y), norm_add_le (V₀ y) (W y), WithLp.norm_snd_le _ (V y)]


/-- **Small turns of exact ends are small terms.** -/
private theorem exists_isSmallTerm_turned (hu : ContMDiff (𝓡 3) ((𝓡 3).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0) (M : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ρ₀ : ℝ,
    ∀ {ρ : ℝ} {v' m : Y → Fin 3 → ℝ} {A φ : Y → ℍ[ℝ]} {V V₀ W : Y → SpinorPair}
      {x : MonopoleFloer.Field Y} {ξ : Y → ℝ} {z : ℝ}, ρ₀ ≤ ρ → Continuous v' →
      (∀ y, v' y ⬝ᵥ v' y = 1) → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      IsUniformlyOnto he u (fun _ => v') (fun _ => m) (1 / 64) ρ (fun _ _ => 1) (fun _ => A)
        (fun _ => φ) → IsNearbyEnd e (1 / 64) ρ A φ V₀ x →
      IsSlowlySmall he u (fun _ => v') (fun _ => m) (1 / 64) ρ (fun _ _ => 1) (fun _ => V₀) →
      Continuous V → (∀ s, windowFour e (fun _ => V) s ≤ ρ ^ (1 / 64 - 1 / 2 : ℝ)) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ → (∀ y, |ξ y| ≤ ρ ^ (-1 / 4 : ℝ)) → z ∈ Icc (0 : ℝ) 1 →
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ W → (∀ y, ‖W y‖ ≤ M * (1 + ‖V y‖ + ‖V₀ y‖)) →
      (let x' := gaugeField he u (fun y => exp ((z * ξ y : ℝ) * I)) x;
        (∀ y, A y - 2 * star (V₀ y + W y).fst = imQ (x'.1 y)) ∧
          ∀ y, φ y + (V₀ y + W y).snd = x'.2 y) →
      ∀ {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] (P : DataPath Y V₁) (v₁ : V₁),
        let D := P.datum v₁
        AreOpposite e D.frame u D.field 0 0 → ∀ {β b b' : D.ZeroTerm} {v w : Y → Fin 3 → ℝ} {c : ℝ},
          ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w → 0 < c →
          (∀ y, c ≤ 1 + w y ⬝ᵥ v y) →
          IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V))
            (oppositeOperator (D.green β)) (.const ℝ b) (fun _ => A) (fun _ => φ) →
          IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V))
            (oppositeOperator (D.green β)) (.const ℝ b')
            (fun _ y => imQ ((gaugeField he u (fun y => exp ((z * ξ y : ℝ) * I)) x).1 y))
            (fun _ => (gaugeField he u (fun y => exp ((z * ξ y : ℝ) * I)) x).2) →
          IsSmallTerm ε (oppositeOperator (D.green β)) (b.compLpL 2 volume)
            ((b' - b).compLpL 2 volume) := by
  refine (exists_isSmallTerm_phase.{0, 0} (he := he) hu hu0 M hε).elim fun ρ₀ h => ⟨ρ₀, ?_⟩
  intro ρ v' m A φ V V₀ W x ξ z r0 hv' hv'1 hA hφ hS hx hV₀ hV hVs hξ hξρ hz hW hWs hx' V₁ _ _ P v₁
    D ho β b b' v w c hv hw hc hvw hb hb'
  refine h (H := Completion (SmoothSection (P.datum v₁).pairs))
    (ι := fun V => (P.datum v₁).oppositePath 1 (turnBack (fun _ => v) w 1 V))
    (ξ := fun y => z * ξ y) r0 hv' hv'1 hA hφ hS hx hV₀ hV hVs (contMDiff_const.mul hξ)
    (fun y => ?_) hW hWs hx'.1 hx'.2
    (fun _ _ hU hU' => inner_turnBack (he := he) ho hv hw hc hvw hU hU') hb hb'
  rw [abs_mul, abs_of_nonneg hz.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans (hξρ y)


variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0) {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
include hu hu0

/-- **Two exact ends over one solution.** The end `s` over the curve `X` is in the gauge `γ`, and
its static pair is that of the end `a` over `X₀`, after the gauge transformation `w₁`. Beside each
path `q` of a partner both have the same sign. The function `c` is zero where the partner is not,
and over the open set `N` around its support both pairs are near the same explicit pair. -/
theorem WideCurve.HasSameEnd.exists_eventually_eq_of_exact {X X₀ : WideCurve Y g}
    (hX : X.HasSameEnd he u Z X₀) (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η)
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {w₀ : Y → Fin 3 → ℝ} {A₀ φ₀ : ℝ → Y → ℍ[ℝ]}
    {x₀ : ℝ → MonopoleFloer.Field Y} (h₀ : IsNearExplicit he u w₀ A₀ φ₀ x₀)
    (hX₀ : ∀ δ > 0, ∀ᶠ ρ in atTop, X₀.IsNear he u (1 / 2) f δ ρ (fun _ => A₀ ρ) fun _ => φ₀ ρ)
    {c : Y → ℝ} {N : Set Y} (hN : IsOpen N) (hc : tsupport c ⊆ N) {K : ℝ} (hK : 1 ≤ K) :
    ∃ δ > 0, ∀ᶠ ρ in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)
      (v₁ : V), let D := P.datum v₁
      AreOpposite e D.frame u D.field 0 0 →
      -- the signs
      ∀ {β : D.ZeroTerm} {σ : D.Limit → D.Limit →
          BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)} {𝓛 𝓜 : Type}
        {b₁ : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
        {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions g Z.α Z.β))
          (SquarePaths (IntervalFunctions g Z.α Z.β))}
        {τ₀ : 𝓛 × D.Limit → 𝓛 × D.Limit → BorderFunction
          (SquarePaths (WithLp 2
            (IntervalFunctions g Z.α Z.β × Completion (SmoothSection D.pairs))))
          (SquarePaths (WithLp 2
            (IntervalFunctions g Z.α Z.β × Completion (SmoothSection D.pairs))))}
        {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
        {R' : PathOperator H'} {β' : 𝓜 → H' →L[ℝ] H'}
        {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')} {J C τ E},
      Function.Injective R' ∧ DenseRange R' → D.IsLimitLine σ → D.AreEndSigns β σ Z.green b₁ σ₁ τ₀ →
      ArePairSigns (one_mul (1 : ℝ)) (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) R'
        J C (fun m : 𝓛 × D.Limit => termSum (b₁ m.1) (adjoint (β - m.2.term))) β' τ₀ τ' τ E →
      ‖J‖ ≤ K →
      (∀ k : D.turns, (∀ y, c y ≠ 0 → k.1 y = 1) →
        ActsAs J D.isComplexField.term (SliceDatum.turnValues k)) →
      ∀ {l : 𝓛} {t : D.Limit} {k : D.turns} {γ w₁ : Y → ℂ} {A φ : Y → ℍ[ℝ]} {V : Y → SpinorPair}
        {v w : Y → Fin 3 → ℝ} {c₁ κ : ℝ}
        {s a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
        {a₀ : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
        {q : LimitPath β'},
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w →
      0 < c₁ → (∀ y, c₁ ≤ 1 + w y ⬝ᵥ v y) →
      -- the end `s`
      γ ∈ gaugeGroup Y → (∀ y, c y ≠ 0 → γ y = 1) → w₁ ∈ gaugeGroup Y →
      (∀ y, γ y * w₁ y = (k.1 y : ℂ)) → s.β₁ = b₁ l →
      s.start = β - SliceDatum.Limit.term (k • t) →
      IsExactEnd he u Z f η ρ γ (gaugeField (Y := Y) he u w₁ (x₀ ρ)) β v w s X →
      κ * (‖s.n‖ + ‖s.n'‖) ≤ K → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      IsNearbyEnd e (1 / 64) ρ A φ V (gaugeField he u w₁ (x₀ ρ)) →
      (∀ s, windowFour e (fun _ => V) s ≤ ρ ^ (1 / 64 - 1 / 2 : ℝ)) →
      X.IsNear he u (1 / 2) f δ ρ (fun _ => A) (fun _ => φ) →
      (∀ y ∈ N, A y = A₀ ρ y ∧ φ y = φ₀ ρ y) →
      -- the end `a`
      a.start = β - t.term → IsExactEnd he u Z f η ρ 1 (x₀ ρ) β v w a X₀ →
      (∀ z, (greenOperator (oppositeOperator (D.green β)) (.const ℝ (a.terms z))).IsInvertible) →
      X₀.IsStaticEnd he u Z f η ρ (A₀ ρ) (φ₀ ρ)
        (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V)) (oppositeOperator (D.green β))
        a₀ →
      -- the partner
      κ ∈ Ioc 0 K → Continuous q.1.2 → (∀ z, (greenOperator R' (.const ℝ (q.1.2 z))).IsInvertible) →
      IsBoundedEnd K Z.green (oppositeOperator (D.green β)) R' J C κ a₀ (q.1.2 1) →
      ArePartnerPaths (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) R' J C
          (s.path κ) q.1.2 ∧
        ArePartnerPaths (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) R' J C
          (a.path κ) q.1.2 ∧
        ∀ p p₀ : LimitPath fun m : 𝓛 × D.Limit =>
          termSum (b₁ m.1) (adjoint (β - m.2.term)), p.1 = ((l, k • t), ⇑(s.path κ)) →
            p₀.1 = ((l, t), ⇑(a.path κ)) → E p q = E p₀ q := by
  refine (exists_eq_of_turns hK).elim fun ε h1 => h1.elim fun hε h1 => ?_
  refine (h₀.exists_phase hu hu0 hN hc).elim fun M h2 => ?_
  refine (exists_isSmallTerm_turned (he := he) hu hu0 M hε).elim fun ρ₀ h3 => ?_
  refine (hX.exists_areNearCouplings hf hη hα hβ hε).elim fun δ h4 => h4.elim fun hδ h4 => ?_
  obtain ⟨K₀, τ₀, τ, -, hτ₀, hτ, h6⟩ := h₀
  have hpow : ∀ᶠ ρ : ℝ in atTop, (2 + |M|) * (1 + 2 * ρ ^ (33 / 64 : ℝ)) ≤ δ * ρ := by
    have e1 := (tendsto_rpow_atTop (y := 31 / 64) (by norm_num)).eventually_ge_atTop
      (3 * (2 + |M|) / δ)
    filter_upwards [e1, eventually_ge_atTop 1] with ρ e1 e2
    rw [div_le_iff₀ hδ] at e1
    have e3 : 1 ≤ ρ ^ (33 / 64 : ℝ) := Real.one_le_rpow e2 (by norm_num)
    have e4 : ρ ^ (33 / 64 : ℝ) * ρ ^ (31 / 64 : ℝ) = ρ := by
      rw [← Real.rpow_add (by linarith), show (33 / 64 : ℝ) + 31 / 64 = 1 by norm_num,
        Real.rpow_one]
    have e5 := abs_nonneg M
    calc (2 + |M|) * (1 + 2 * ρ ^ (33 / 64 : ℝ))
        ≤ (2 + |M|) * (3 * ρ ^ (33 / 64 : ℝ)) := by gcongr; linarith
      _ = ρ ^ (33 / 64 : ℝ) * (3 * (2 + |M|)) := by ring
      _ ≤ ρ ^ (33 / 64 : ℝ) * (ρ ^ (31 / 64 : ℝ) * δ) := by gcongr
      _ = δ * ρ := by rw [← mul_assoc, e4, mul_comm]
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h2, h4, hX₀ δ hδ, h6, hpow, eventually_ge_atTop ρ₀, eventually_ge_atTop 1] with ρ
    h2 h4 hX₀ h6 hpow r0 r2
  obtain ⟨v', m', V₀, hS', hV₀, hx₀⟩ := h6
  -- the explicit pair
  have e0 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have hA₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A₀ ρ) := hS'.contMDiff_form.comp e0
  have hφ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ₀ ρ) := hS'.contMDiff_spinor.comp e0
  have hv' : Continuous v' := hS'.contMDiff_unit.continuous.comp e0.continuous
  have hx : IsSmoothField (x₀ ρ) := hx₀.isSmoothField hA₀ hφ₀
  have hτ' : τ ≤ 1 / 64 := hτ.trans (by norm_num)
  have hV₀' := hV₀.mono hτ' r2
  have hx₀' : IsNearbyEnd e (1 / 64) ρ (A₀ ρ) (φ₀ ρ) V₀ (x₀ ρ) := { hx₀ with
    norm_le := fun y => (hx₀.norm_le y).trans
      (Real.rpow_le_rpow_of_exponent_le r2 (by linarith))
    windowMean_le := hx₀.windowMean_le.trans (Real.rpow_le_rpow_of_exponent_le r2 (by linarith)) }
  have hS₁ := hS'.isUniformlyOnto.mono (hτ₀.trans hτ') r2
  intro V _ _ P v₁ D ho β σ 𝓛 𝓜 b₁ σ₁ τ₀ H' _ _ _ R' β' τ' J C τ E i' hσ h hE hJ hJk l t k γ w₁ A φ
    V v w c₁ κ s a a₀ q hv hw hc₁ hvw hγ hγ1 hw₁ hk hs₁ hs₀ hs hκs hA hφ hV hVs hXn hAφ ha₀ ha hai
    ha₀' hκ hq hqi hbe
  have hβ' : (D.line (.const ℝ β)).IsInvertible := h.elim fun hβ _ => hβ
  -- the small phase
  refine (h2 hw₁ hγ hγ1 hAφ hV (hVs 0) hx₀' (hV₀' 0).1).elim fun k₁ h5 => h5.elim fun ξ h2 => ?_
  obtain ⟨-, hξ, hγw, hk₁1, hξρ, hW⟩ := h2
  refine (exists_turns ho hβ' hv hw hc₁ hvw hx ha hw₁ hs hk hs₀ hξ hγw).elim fun r h5 => h5.elim
    fun k₀ h5 => h5.elim fun s₂ h6 => ?_
  obtain ⟨hr0, hr, hrc, hrt, hk₀, hk₀k, hs₂, hs₂', -, hterms⟩ := h6
  -- the couplings
  have hι {U W : ℝ → Y → SpinorPair} (hU : IsTestField univ U) (hW : IsTestField univ W) :=
    inner_turnBack (he := he) ho hv hw hc₁ hvw hU hW
  have hM (a) (h : IsStripTest Z.α Z.β a) :
      IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 a)) :=
    hX.isWide.isTestField_mode_cutStrip Z.r_pos hf one_half_pos hη contDiff_const
      (hX.eq_empty ▸ disjoint_empty _) r2 h
  have h7 := WideCurve.IsStaticEnd.coupling_eq ha₀' (isStaticEnd_of_borel ha.isStaticEnd) hα hβ
    (fun j => (hη.contDiff j).continuous) fun _ _ => hι
  have hβ₁ : a.β₁ = b₁ l := (ha.isStaticEnd.stripTerm_eq 0).symm.trans
    (hX.stripTerm_eq.symm.trans ((hs.isStaticEnd.stripTerm_eq 0).trans hs₁))
  have hk₂ : (fun y => ((k₀⁻¹.1 y : Circle) : ℂ) * γ y) ∈ gaugeGroup Y :=
    mul_mem_gaugeGroup (coe_mem_gaugeGroup k₀⁻¹) hγ
  have hp (y : Y) : w₁ y * (((k₀⁻¹.1 y : Circle) : ℂ) * γ y) = exp ((1 * ξ y : ℝ) * I) := by
    have e1 : ((k₀⁻¹.1 y : Circle) : ℂ) = (k₁ y)⁻¹ :=
      (Circle.coe_inv (k₀.1 y)).trans (congrArg _ (hk₀ y))
    have e2 : k₁ y ≠ 0 := hk₀ y ▸ (k₀.1 y).coe_ne_zero
    rw [e1, mul_left_comm, mul_comm (w₁ y), hγw, one_mul, mul_left_comm, inv_mul_cancel₀ e2,
      mul_one]
  have hnear : a₀.AreNearCouplings ε Z.green s₂.n s₂.n' := by
    refine (exists_isStaticEnd_turned ho hβ' hv hw hc₁ hvw hγ (isSmoothField_gaugeField
      (contMDiff_direction he u hu hu0) hw₁ hx) hs hM hs₂ hA hφ).elim fun b hb => ?_
    refine h4 (ι := fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V))
      (s := { s₂.toCoupledEnd with β₂ := b }) hk₂ (fun _ _ => hι) hXn hX₀ (fun y => ?_)
      (isStaticEnd_of_borel hb) ha₀'
    refine (hW 1 ⟨zero_le_one, le_rfl⟩).elim fun W h8 => ?_
    refine (norm_gaugeField_sub_le hu0 hk₂ hw₁ hp hV.spinor_eq h8.2.2.2 y).trans (le_trans ?_ hpow)
    have e1 := hV.norm_le y
    have e2 := hx₀'.norm_le y
    rw [show (1 / 2 + 1 / 64 : ℝ) = 33 / 64 by norm_num] at e1 e2
    have e3 : M * (1 + ‖V y‖ + ‖V₀ y‖) ≤ |M| * (1 + 2 * ρ ^ (33 / 64 : ℝ)) :=
      mul_le_mul (le_abs_self M) (by linarith) (by positivity) (abs_nonneg M)
    have e4 : 0 ≤ ρ ^ (33 / 64 : ℝ) := by positivity
    linarith [h8.2.1 y]
  have hsmall (z : unitInterval) (b : D.ZeroTerm) (hb : CarriesOpposite β (r z) a.β₂ b) :
      IsSmallTerm ε (oppositeOperator (D.green β)) (a₀.β₂.compLpL 2 volume)
        ((b - a₀.β₂).compLpL 2 volume) := by
    have h10 := isPairOperator_phase ho hβ' hv hw hc₁ hvw hx ha hξ (hr z) hb
    refine (hW z z.2).elim fun W h8 => ?_
    exact h3 r0 hv' (fun y => hS'.dotProduct_unit 0 y) hA₀ hφ₀ hS₁ hx₀' hV₀'
      hV.contMDiff.continuous hVs hξ hξρ z.2 h8.1 h8.2.1 h8.2.2 P v₁ ho hv hw hc₁ hvw
      ha₀'.isPairOperator h10
  have h9 := norm_turned_le hs₂
  exact h1 (injective_green_and_denseRange (by linarith)) i' hσ h hE hJ hκ hq hqi hβ₁ ha₀ hai h7.1
    h7.2.1 h7.2.2 hbe hr0 hrc hrt hsmall (hs₂.β₁_eq.trans (hs₁.trans hβ₁.symm)) hterms
    ((mul_le_mul_of_nonneg_left (add_le_add h9.1 h9.2) hκ.1.le).trans hκs) hnear
    (hJk k₀ fun y hy => Circle.ext ((hk₀ y).trans (hk₁1 y hy))) hk₀k hs₂'

end SeibergWitten.VortexSurface
