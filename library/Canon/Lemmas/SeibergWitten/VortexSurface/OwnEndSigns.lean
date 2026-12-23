/-
The signs of the own end of a line and of its reference end.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.OwnLineEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerSigns

/-!
# The signs of a line beside its partner

The end of a line of static curves is the same as that of a reference line, which does not move. The
reference line is exchanged with a partner. We show that the own end of the line, beside the
explicit pair of the partner, has the sign of the reference end beside the exact solution of the
partner.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.HasSameEnd.exists_apply_eq`: **both signs** are the same.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer Set UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Quaternion
open private injective_adjoint_of_denseRange from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointStatics

noncomputable section

set_option maxSynthPendingDepth 3

section Paths

variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {𝓛 𝓜 : Type}

namespace FurtherProofs.InstantonKnot

private theorem ArePartnerPaths.of_eq {R : PathOperator H} {R' : PathOperator H'} {J C}
    {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'} {p : LimitPath β} {q : LimitPath β'} {l : 𝓛} {m : 𝓜}
    {a b} (h : ArePartnerPaths R R' J C a b) (hp : p.1 = (l, a)) (hq : q.1 = (m, b)) :
    ArePartnerPaths R R' J C p.1.2 q.1.2 := by
  rwa [hp, hq]

/-- The path of limits of an end begins at the limit of the end. -/
private theorem MovedEnd.termSum_start [CompleteSpace H] [CompleteSpace H']
    {β : 𝓛 → WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
    (a : MovedEnd H H') {κ : ℝ} {p : LimitPath β} {l : 𝓛} (hp : p.1 = (l, ⇑(a.path κ))) :
    termSum a.β₁ (adjoint a.start) = β l := by
  have h := p.2
  rw [hp] at h
  exact (a.path κ).source.symm.trans h

end FurtherProofs.InstantonKnot

end Paths

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}

/-- The operators of the partner are injective and have dense range. -/
private theorem Partner.IsCopy.injective_and_denseRange {Q : Partner Y g} {v : ℝ → Y → Fin 3 → ℝ}
    {ρ : ℝ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
    {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
    {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C}
    (h : Q.IsCopy v he u Z f η ρ ι R ι' R' s B J C) (hZ : Z.α < Z.β) :
    Function.Injective (greenSum Z.green (adjoint R')) ∧
      DenseRange (greenSum Z.green (adjoint R')) := by
  have h1 : IsStatic 1 (timeGreen (intervalInverse (d := g) Z.α Z.β)) :=
    ⟨_, isSymmetric_intervalInverse hZ subset_rfl, isCompactOperator_intervalInverse ..,
      injective_intervalInverse hZ, (one_smul ℝ _).symm⟩
  have h2 := h1.dilatedOperator Z.c_pos
  have h3 : 1 / Z.c ≠ 0 := (one_div_pos.2 Z.c_pos).ne'
  have h4 (V V' : ℝ → Y → SpinorPair) (hV : IsTestField univ V) (hV' : IsTestField univ V') :=
    h.inner_eq hV hV'
  have h5 := h.isStaticEnd.isPairOperator
  exact ⟨injective_greenSum (h2.injective h3) (injective_adjoint_of_denseRange (h5.denseRange h4)),
    denseRange_greenSum (h2.denseRange h3) (h5.denseRange_adjoint h4)⟩

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- The couplings at an exact solution, over a datum. -/
theorem IsExactEnd.isStaticEnd_datum {ρ : ℝ} {γ : Y → ℂ} {x : MonopoleFloer.Field Y} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {b : V} {β : (P.datum b).ZeroTerm}
    {v w : Y → Fin 3 → ℝ} {a : MovedEnd (IntervalFunctions g Z.α Z.β)
      (Completion (SmoothSection (P.datum b).pairs))} {X : WideCurve Y g}
    (h : IsExactEnd (D := P.datum b) he u Z f η ρ γ x β v w a X) :
    X.IsStaticEnd he u Z f η ρ (fun y => imQ (x.1 y)) x.2
      (fun V => (P.datum b).oppositePath γ (turnBack (fun _ => v) w 1 V))
      (oppositeOperator ((P.datum b).green β)) a.toCoupledEnd := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  exact h.isStaticEnd

set_option maxHeartbeats 400000 in -- the statement is long
/-- **One end of a line beside its partner.** The own end `s` of the line has, beside the explicit
end `s'` of the partner, the sign of the reference end `a` beside the exact end `a'`. -/
theorem WideCurve.HasSameEnd.exists_apply_eq (hu : ContMDiff (𝓡 3) ((𝓡 3).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0) {X X₀ : WideCurve Y g} (hX : X.HasSameEnd he u Z X₀)
    (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    -- the reference line
    (hX₀ : X₀.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs : X₀.IsStatic Z.c)
    (hZ : X₀.Z = ∅) (hS : ∀ t, X₀.stripTerm Z t = X₀.stripTerm Z 0) {w₀ w₁ v : Y → Fin 3 → ℝ}
    {A₀ φ₀ : ℝ → Y → ℍ[ℝ]} {x₀ : ℝ → MonopoleFloer.Field Y} (h₀ : IsNearExplicit he u w₀ A₀ φ₀ x₀)
    (hn : ∀ δ > 0, ∀ᶠ ρ in atTop, X₀.IsNear he u (1 / 2) f δ ρ (fun _ => A₀ ρ) fun _ => φ₀ ρ)
    -- the partner
    {Q : Partner Y g}
    (h₁ : IsNearExplicit Q.isFrame Q.field w₁ (Q.form · 0) (Q.spinor · 0) Q.monopole)
    (hQ : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, Q.field x⟩ : TangentBundle (𝓡 3) Y))) (hQ0 : ∀ x, Q.field x ≠ 0) {N : Set Y}
    (hN : IsOpen N) (hc : tsupport Q.first.cosine ⊆ N) {K : ℝ} (hK : 1 ≤ K)
    (hB : ∀ᶠ ρ in atTop, X₀.HasBoundedEnds he u Z f η (fun _ => v) (A₀ ρ) (φ₀ ρ) Q K ρ)
    -- the directions
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ Q.first.v)
    {c : ℝ} (hc₀ : 0 < c) (hvv' : ∀ y, c ≤ 1 + Q.first.v y ⬝ᵥ v y) :
    ∃ δ > 0, ∀ᶠ ρ in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V}
      {v₁ : V}, let D := P.datum v₁
      AreOpposite e D.frame u D.field 0 0 →
      -- the signs
      ∀ {β : D.ZeroTerm} {σ : D.Limit → D.Limit →
          BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)} {𝓛 𝓜 : Type}
        {b : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
        {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions g Z.α Z.β))
          (SquarePaths (IntervalFunctions g Z.α Z.β))} {H' : Type} [NormedAddCommGroup H']
        [InnerProductSpace ℝ H'] [CompleteSpace H'] {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'}
        {R' : PathOperator H'} {b' : 𝓜 → WithLp 2 (IntervalFunctions g Z.α Z.β × H') →L[ℝ]
          WithLp 2 (IntervalFunctions g Z.α Z.β × H')} {τ₀ τ' J C τ E},
      let S : PathOperator (WithLp 2 (IntervalFunctions g Z.α Z.β × H')) :=
        greenSum Z.green (adjoint R')
      D.IsLimitLine σ → D.AreEndSigns β σ Z.green b σ₁ τ₀ →
      ArePairSigns (one_mul (1 : ℝ)) (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) S J
        C (fun l : 𝓛 × D.Limit => termSum (b l.1) (adjoint (β - l.2.term))) b' τ₀ τ' τ E →
      (∀ k : D.turns, (∀ y, Q.first.cosine y ≠ 0 → k.1 y = 1) →
        ActsAs J D.isComplexField.term (SliceDatum.turnValues k)) →
      -- the own end
      ∀ {l : 𝓛} {m : 𝓜} {t₀ t : D.Limit} {γ : Y → ℂ} {A φ : Y → ℍ[ℝ]} {τ₁ : ℝ}
        {s a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
        {a' : MovedEnd (IntervalFunctions g Z.α Z.β) H'}
        {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B},
      γ ∈ gaugeGroup Y → (∀ y, Q.first.cosine y ≠ 0 → γ y = 1) → τ₁ ∈ Ioc 0 (1 / 64) →
      s.β₁ = b l → s.start = β - t₀.term → IsLineEnd he u Z f η τ₁ ρ A φ β γ v Q.first.v s X →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      X.IsNear he u (1 / 2) f δ ρ (fun _ => A) (fun _ => φ) →
      (∀ y ∈ N, A y = A₀ ρ y ∧ φ y = φ₀ ρ y) →
      -- the reference ends
      a.start = β - t.term → IsExactEnd he u Z f η ρ 1 (x₀ ρ) β v Q.first.v a X₀ →
      (∀ z, (greenOperator (oppositeOperator (D.green β)) (.const ℝ (a.terms z))).IsInvertible) →
      (∃ k : D.turns, t₀ = k • t) → (∀ z, (greenOperator R' (.const ℝ (a'.terms z))).IsInvertible) →
      Q.curve.IsStaticEnd Q.isFrame Q.field Z f η ρ (fun y => imQ ((Q.monopole ρ).1 y))
        (Q.monopole ρ).2 ι' R' a'.toCoupledEnd →
      -- the explicit end of the partner
      Q.IsCopy (fun _ => v) he u Z f η ρ
        (fun V => D.oppositePath 1 (turnBack (fun _ => v) Q.first.v 1 V))
        (oppositeOperator (D.green β)) ι' R' s' B J C →
      let κ := Z.M / Z.r
      IsBoundedEnd K Z.green (oppositeOperator (D.green β)) S J C κ s.toCoupledEnd (s'.path κ 1) →
      ∀ (p p₀ : LimitPath fun l : 𝓛 × D.Limit => termSum (b l.1) (adjoint (β - l.2.term)))
        (q q₀ : LimitPath b'), p.1 = ((l, t₀), ⇑(s.path κ)) →
        q.1 = (m, ⇑((a'.joined s').path κ)) → p₀.1 = ((l, t), ⇑(a.path κ)) →
        q₀.1 = (m, ⇑(a'.path κ)) →
        ArePartnerPaths (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) S J C p.1.2
          q.1.2 ∧
        ArePartnerPaths (greenSum Z.green (adjoint (oppositeOperator (D.green β)))) S J C p₀.1.2
          q₀.1.2 ∧ E p q = E p₀ q₀ := by
  refine (hX.exists_eventually_eq hu hu0 hf hη hα hβ h₀ hn hN hc hK).imp fun δ h => ⟨h.1, ?_⟩
  refine (((h.2.and (h₀.eventually_exists_isStaticEnd hX₀ hs hZ hS hf hη hv hv' hc₀ hvv')).and
    (h₀.eventually_eq_of_isCopy hu hu0 h₁ hQ hQ0 hα hβ (fun j => (hη.contDiff j).continuous) hK
      hB)).and hB).mono fun ρ h V _ _ P v₁ ho => ?_
  intro β σ 𝓛 𝓜 b σ₁ H' _ _ _ ι' R' b' τ₀ τ' J C τ E S hσ hE hP hJ l m t₀ t γ A φ τ₁ s a a' s' B hγ
    hγ1 hτ₁ hs₁ hs₂ hs₃ hA hφ hA' hN' ha ha₁ ha₂ hk ha' ha₁' hC κ hb p p₀ q q₀ hp hq hp₀ hq₀
  have h1 := h.1.1.2 ho hE.1
  refine h1.2.elim fun a₀ ha₀ => ?_
  have h2 := h.2 h1.1 ha₀ hC
  have h3 := a.termSum_start hp₀
  have h4 := h.1.2 (l := (l, t)) h1.1 hP h3 ha₂ ha₁.isStaticEnd_datum ha₀ (a'.termSum_start hq₀) ha'
    ha₁' hC
  have h5 : q.1.2 = ⇑((a'.joined s').path κ) := congrArg Prod.snd hq
  have h6 : q.1.2 1 = s'.path κ 1 :=
    (congrFun h5 1).trans (((a'.joined s').path κ).target.trans CoupledEnd.path_one.symm)
  have h7 := h.1.1.1 P v₁ ho (hC.injective_and_denseRange (by linarith)) hσ hE hP
    ((J.opNorm_le_bound zero_le_one fun x => by rw [hC.norm_apply, one_mul]).trans hK) hJ hv hv' hc₀
    hvv' hγ hγ1 hτ₁ hs₁ hs₂ hs₃ hA hφ hA' hN' ha ha₁ ha₂ hk ha₀ h2.1 (q := q)
      (by rw [h5]; exact h4.2.2.1.continuous_snd) (by rw [h5]; exact h4.2.2.1.isInvertible_snd)
        (by rwa [h6]) (by rw [h6]; exact h2.2.2.2.1)
  exact ⟨h7.1.of_eq hp rfl, h4.2.1.of_eq hp₀ hq₀, (h7.2.2 p p₀ hp hp₀).trans (h4.2.2.2 hp₀ hq hq₀)⟩

end SeibergWitten.VortexSurface
