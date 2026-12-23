/-
Signs of operators over a cylinder near an operator, after gauge transformations.
-/
import Canon.Lemmas.MonopoleFloer.Push.PhaseSigns
import Canon.Lemmas.MonopoleFloer.Signs.JoinedLimits
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns

/-!
# Signs of operators near an operator

An operator over the cylinder leads from a generator of one changed datum to a generator of another.
Slow gauge transformations carry it near a given operator.  Then it is invertible if the given one
is, with the same conditions, and its sign is that of the given one, times the signs of the two
generators.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitLine.exists_forall_hasEndSign`
-/

open Filter Manifold MeasureTheory Module MonopoleFloer Set UniformSpace
open scoped BoundedContinuousFunction Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

section Carried

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'}

private theorem carried_withForms' {L : E →L[ℝ] F} {L' : E' →L[ℝ] F'}
    (h : ∀ v, L' (a v) = b (L v)) {k : ℕ} {ℓ : E →L[ℝ] Fin k → ℝ} {ℓ' : E' →L[ℝ] Fin k → ℝ}
    (hℓ : ∀ v, ℓ' (a v) = ℓ v) : carried a b (withForms L ℓ) = withForms L' ℓ' :=
  ContinuousLinearMap.ext fun ⟨v, _⟩ =>
    Prod.ext ((h _).symm.trans (congrArg L' (a.apply_symm_apply v)))
      ((hℓ _).symm.trans (congrArg ℓ' (a.apply_symm_apply v)))

private theorem isInvertible_of_carried {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    (h : (carried a b S).IsInvertible) : S.IsInvertible := by
  have h1 := isInvertible_carried (a := a.symm) (b := b.symm) h
  have h2 : carried a.symm b.symm (carried a b S) = S := by
    ext x <;> simp [carried]
  rwa [h2] at h1

private theorem eq_zero_of_isInvertible_withForms {L : E →L[ℝ] F} {k : ℕ} {ℓ : E →L[ℝ] Fin k → ℝ}
    (h : (withForms L ℓ).IsInvertible) {v : E} (hv : L v = 0) (hℓ : ℓ v = 0) : v = 0 :=
  congrArg Prod.fst (h.injective (a₁ := (v, 0)) (a₂ := 0)
    ((Prod.ext hv hℓ).trans (map_zero _).symm))

end Carried

variable {D : SliceDatum} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}

section Turned

variable (hρ : D.IsLimitLine ρ) {s t : D.Limit} {c : ℝ →ᵇ D.ZeroTerm}
  (h₀ : Tendsto c atBot (𝓝 t.term)) (h₁ : Tendsto c atTop (𝓝 s.term))
include hρ h₀ h₁

/-- Gauge transformations carry operators over the cylinder along, with their signs. -/
private theorem IsLimitLine.exists_turned (g : D.turns) : ∃ c' : ℝ →ᵇ D.ZeroTerm,
    (∀ τ, c' τ = turnTerm g (c τ)) ∧ Tendsto c' atBot (𝓝 (g • t).term) ∧
      Tendsto c' atTop (𝓝 (g • s).term) ∧ ∀ {k : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ},
        (∀ g J, ℓ (turnJets D.spinc g J) = ℓ J) → (withForms (D.line c') ℓ).IsInvertible →
          (withForms (D.line c) ℓ).IsInvertible ∧
            ρ (g • s) (g • t) (withForms (D.line c') ℓ) = ρ s t (withForms (D.line c) ℓ) := by
  obtain ⟨C, hC⟩ := c.map_bounded'
  let c' : ℝ →ᵇ D.ZeroTerm :=
    ⟨⟨fun t => turnTerm g (c t), (continuous_turnTerm g).comp c.continuous⟩, C, fun s t => by
      rw [dist_eq_norm]
      exact ((carriesTerm_turnTerm g (c s)).norm_sub_le (carriesTerm_turnTerm g (c t))).trans
        ((dist_eq_norm _ _).ge.trans (hC s t))⟩
  refine ⟨c', fun _ => rfl, ?_, ?_, fun {k ℓ} hℓ hi => ?_⟩
  · rw [Limit.term_smul]
    exact ((continuous_turnTerm g).tendsto _).comp h₀
  · rw [Limit.term_smul]
    exact ((continuous_turnTerm g).tendsto _).comp h₁
  have h2 := carried_withForms' (a := D.jetTurns g) (b := D.lpTurns g) (L := D.line c)
    (line_jetTurns g (c' := c') fun t => carriesTerm_turnTerm g (c t)) (hℓ (D.constantTurn g))
  rw [← h2] at hi ⊢
  have h3 := isInvertible_of_carried hi
  exact ⟨h3, (hρ.isKept g s t (withForms (D.line c) ℓ) (line_mem_lines_of_tendsto h₀ h₁) h3).trans
    (one_mul _)⟩

/-- Slow gauge transformations carry operators over the cylinder along, with their signs. -/
private theorem IsLimitLine.exists_turned_phase (η : D.Phase) : ∃ c' : ℝ →ᵇ D.ZeroTerm,
    (∀ τ C, (∀ y, |deriv (fun s => η.toFun s y) τ| ≤ C) →
      ‖c' τ - turnTerm (η.turn τ) (c τ)‖ ≤ C) ∧ Tendsto c' atBot (𝓝 (η.earlyTurn • t).term) ∧
      Tendsto c' atTop (𝓝 (η.lateTurn • s).term) ∧
      ∀ {k : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ},
        (∀ g J, ℓ (turnJets D.spinc g J) = ℓ J) → (withForms (D.line c') ℓ).IsInvertible →
          (withForms (D.line c) ℓ).IsInvertible ∧
            ρ (η.lateTurn • s) (η.earlyTurn • t) (withForms (D.line c') ℓ) =
              ρ s t (withForms (D.line c) ℓ) := by
  obtain ⟨c', h1, h2⟩ := η.exists_line_turnJets c
  refine ⟨c', h2, ?_, ?_, fun {k ℓ} hℓ hi => ?_⟩
  · rw [Limit.term_smul]
    exact (((continuous_turnTerm η.earlyTurn).tendsto _).comp h₀).congr' (η.eventually_eq_early h2)
  · rw [Limit.term_smul]
    exact (((continuous_turnTerm η.lateTurn).tendsto _).comp h₁).congr' (η.eventually_eq_late h2)
  have h3 := carried_withForms' (a := turnJets D.spinc η.gauge)
    (b := (turnLp η.gauge).toContinuousLinearEquiv) h1 (hℓ η.gauge)
  rw [← h3] at hi ⊢
  have h4 := isInvertible_of_carried hi
  exact ⟨h4, hρ.eq_carried η (s := s) (t := t) (S := withForms (D.line c) ℓ)
    (line_mem_lines_of_tendsto h₀ h₁) h4⟩

/-- Operators that slow gauge transformations carry near a path. -/
private theorem IsLimitLine.exists_norm_sub_le (g : D.turns) (η : D.Phase) {b : ℝ → D.ZeroTerm}
    {δ : ℝ} (h : ∀ τ, (∀ p, |deriv (fun s => η.toFun s p) τ| ≤ δ) ∧
      ‖turnTerm (η.turn τ) (turnTerm g (c τ)) - b τ‖ ≤ δ) :
    ∃ (c' : ℝ →ᵇ D.ZeroTerm) (t' s' : D.Limit) (g₀ g₁ : D.turns), g₀ • t = t' ∧ g₁ • s = s' ∧
      (∀ τ, ‖c' τ - b τ‖ ≤ 2 * δ) ∧ Tendsto c' atBot (𝓝 t'.term) ∧
      Tendsto c' atTop (𝓝 s'.term) ∧ ∀ {k : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ},
        (∀ g J, ℓ (turnJets D.spinc g J) = ℓ J) → (withForms (D.line c') ℓ).IsInvertible →
          (withForms (D.line c) ℓ).IsInvertible ∧
            ρ s' t' (withForms (D.line c') ℓ) = ρ s t (withForms (D.line c) ℓ) := by
  obtain ⟨c₁, h1, h2, h3, h4⟩ := hρ.exists_turned h₀ h₁ g
  obtain ⟨c', h5, h6, h7, h8⟩ := hρ.exists_turned_phase h2 h3 η
  refine ⟨c', _, _, η.earlyTurn * g, η.lateTurn * g, mul_smul _ g t, mul_smul _ g s, fun τ => ?_,
    h6, h7, fun hℓ hi => ?_⟩
  · rw [two_mul, ← sub_add_sub_cancel _ (turnTerm (η.turn τ) (c₁ τ)) (b τ)]
    exact norm_add_le_of_le (h5 τ δ (h τ).1) ((h1 τ).symm ▸ (h τ).2)
  · obtain ⟨h9, h10⟩ := h8 hℓ hi
    obtain ⟨h11, h12⟩ := h4 hℓ h9
    exact ⟨h11, h10.trans h12⟩

end Turned

private theorem Change.toLimit_smul' (c : D.Change) (hc : c.datum.HasRegularLines) (g : D.turns)
    (x : c.datum.Monopole) :
    c.toLimit hc (.inl (SMul.smul (M := c.datum.turns) g x)) = g • c.toLimit hc (.inl x) :=
  congrArg Sum.inl (Subtype.ext (Prod.ext
    (blowUp_gaugeField D.field_ne_zero (coe_mem_gaugeGroup g) _)
    ((carriesTerm_smul (N := c.datum) g (.inl x)).eq (carriesTerm_turnTerm g _))))

private theorem norm_segment_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (b b' : X)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : ‖(1 - z) • b + z • b' - b‖ ≤ ‖b' - b‖ := by
  rw [show (1 - z) • b + z • b' - b = z • (b' - b) by rw [sub_smul, one_smul, smul_sub]; abel,
    norm_smul, Real.norm_of_nonneg hz.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hz.2

/-- Generators near a limit have a sign. -/
private theorem IsPathSign.exists_hasEndSign {σ : D.LimitPath → ℤ} (hσ : IsPathSign ρ σ)
    {T : D.PlacedTerm} {r : ℝ}
    (hT : ∀ β : D.ZeroTerm, ‖β - T.1.2‖ ≤ r → (D.line (.const ℝ β)).IsInvertible) {c : D.Change}
    (hc : c.datum.HasRegularLines) {x : c.datum.Monopole} {g : D.turns} {t : D.Limit}
    (ht : g • c.toLimit hc (.inl x) = t) (h : ‖t.term - T.1.2‖ ≤ r) : ∃ T' ε,
      t = .inl T' ∧ AreJoined σ T T' ε ∧
        c.HasEndSign hc σ (fun _ => 1) r (.inl T) x.toClass ε := by
  obtain ⟨T', hT'⟩ : ∃ T', t = .inl T' := ⟨_, ht.symm⟩
  rw [hT'] at h ht
  obtain ⟨ε, -, hε⟩ := hσ.exists_areJoined (S := T) (T := T') fun z hz =>
    hT _ ((norm_segment_sub_le _ _ hz).trans h)
  refine ⟨T', ε, hT', hε, SMul.smul (M := c.datum.turns) g x, T, T', ε, rfl, ?_,
    (c.toLimit_smul' hc g x).trans ht, h, hε, (one_mul ε).symm⟩
  exact (Monopole.toClass_smul (N := c.datum) g x) ▸ Monopole.isRepresentedBy _

/-- Near an invertible operator in a continuous family all operators are invertible. -/
private theorem exists_forall_isInvertible {X E F : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : X → E →L[ℝ] F} (hL : Continuous L) {b : X} (hi : (L b).IsInvertible) :
    ∃ r > 0, ∀ b', ‖b' - b‖ ≤ r → (L b').IsInvertible := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((ContinuousLinearEquiv.isOpen.preimage hL).mem_nhds hi)
  exact ⟨r, hr, fun b' hb => h (mem_closedBall_iff_norm.2 hb)⟩

/-- Terms near an invertible one are invertible. -/
private theorem exists_isInvertible_const (T : D.PlacedTerm) : ∃ r > 0, ∀ β : D.ZeroTerm,
    ‖β - T.1.2‖ ≤ r → (D.line (.const ℝ β)).IsInvertible := by
  have h : LipschitzWith 1 fun β : D.ZeroTerm => BoundedContinuousFunction.const ℝ β :=
    .mk_one fun _ _ => (BoundedContinuousFunction.dist_le dist_nonneg).2 fun _ => le_rfl
  exact exists_forall_isInvertible (continuous_line.comp h.continuous) T.2.2

/-- **The signs of operators near an operator.** -/
theorem IsLimitLine.exists_forall_hasEndSign (hρ : D.IsLimitLine ρ) {σ : D.LimitPath → ℤ}
    (hσ : IsPathSign ρ σ) {S T : D.PlacedTerm} {b : ℝ →ᵇ D.ZeroTerm}
    (h₁ : Tendsto b atTop (𝓝 S.1.2)) (h₀ : Tendsto b atBot (𝓝 T.1.2)) {k : ℕ}
    {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ} (hℓ : ∀ g J, ℓ (turnJets D.spinc g J) = ℓ J)
    (hi : (withForms (D.line b) ℓ).IsInvertible) {r : ℝ} (hr : 0 < r) : ∃ δ > 0,
    ∀ {c c' : D.Change} (hc : c.datum.HasRegularLines) (hc' : c'.datum.HasRegularLines)
      {x : c.datum.Monopole} {y : c'.datum.Monopole} {a : ℝ →ᵇ D.ZeroTerm},
      Tendsto a atBot (𝓝 (c.toLimit hc (.inl x)).term) →
      Tendsto a atTop (𝓝 (c'.toLimit hc' (.inl y)).term) → ∀ (g : D.turns) (η : D.Phase),
      (∀ t, (∀ p, |deriv (fun s => η.toFun s p) t| ≤ δ) ∧
        ‖turnTerm (η.turn t) (turnTerm g (a t)) - b t‖ ≤ δ) →
      (withForms (D.line a) ℓ).IsInvertible ∧ ∃ E₀ E₁,
        c.HasEndSign hc σ (fun _ => 1) r (.inl T) x.toClass E₀ ∧
        c'.HasEndSign hc' σ (fun _ => 1) r (.inl S) y.toClass E₁ ∧
        ρ (c'.toLimit hc' (.inl y)) (c.toLimit hc (.inl x)) (withForms (D.line a) ℓ) =
          E₀ * E₁ * ρ (.inl S) (.inl T) (withForms (D.line b) ℓ) := by
  obtain ⟨r₀, hr₀, h2⟩ := exists_isInvertible_const T
  obtain ⟨r₁, hr₁, h3⟩ := exists_isInvertible_const S
  obtain ⟨r₂, hr₂, h4⟩ := exists_forall_isInvertible
    (continuous_withForms continuous_line (continuous_const (y := ℓ))) hi
  obtain ⟨δ, hδ, ⟨hδr, hδ0⟩, hδ1, hδ2⟩ : ∃ δ > 0, (2 * δ ≤ r ∧ 2 * δ ≤ r₀) ∧ 2 * δ ≤ r₁ ∧
      2 * δ ≤ r₂ := by
    refine ⟨min (min r r₀) (min r₁ r₂) / 2, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ two_ne_zero]
    simp
  refine ⟨δ, hδ, fun {c c'} hc hc' {x y a} h5 h6 g η h7 => ?_⟩
  obtain ⟨a', t', s', g₀, g₁, hx, hy, h8, h9, h10, h11⟩ := hρ.exists_norm_sub_le h5 h6 g η h7
  obtain ⟨T', ε₀, rfl, h12, h13⟩ := hσ.exists_hasEndSign (fun β hβ => h2 β (hβ.trans hδ0)) hc hx
    (le_of_tendsto (h9.sub h₀).norm (.of_forall h8))
  obtain ⟨S', ε₁, rfl, h14, h15⟩ := hσ.exists_hasEndSign (fun β hβ => h3 β (hβ.trans hδ1)) hc' hy
    (le_of_tendsto (h10.sub h₁).norm (.of_forall h8))
  obtain ⟨h16, h17⟩ := hσ.eq_of_areJoined h14 h12 h₁ h10 h₀ h9 hi fun z hz v hv hℓv => by
    exact eq_zero_of_isInvertible_withForms (h4 _ ((norm_segment_sub_le b a' hz).trans
      (((BoundedContinuousFunction.norm_le (by positivity)).2 h8).trans hδ2))) hv hℓv
  obtain ⟨h18, h19⟩ := h11 hℓ h16
  exact ⟨h18, ε₀, ε₁, h13.mono hδr, h15.mono hδr, by rw [← h19, h17, mul_comm ε₁]⟩

end FurtherProofs.MonopoleKnot.SliceDatum
