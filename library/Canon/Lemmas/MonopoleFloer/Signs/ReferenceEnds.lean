/-
Ends beside the linearised monopole equations which gauge transformations turn.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.Signs.CarriedTerms
import Canon.Lemmas.MonopoleFloer.Signs.StaticEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ChangedCouplings
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PositiveBounds

/-!
# Gauge transformations near the identity and the signs of ends

Static limits of a line stand beside the adjoints of the linearised monopole equations, which are
read backwards.  A path of gauge transformations begins at the identity and turns the terms of these
equations.  If the turned terms stay near static limits with bounded inverses, then the signs do not
change, and the couplings may change as well.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.exists_eq_of_turned`: **turned ends have the
  same signs.**
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory Set UniformSpace
open FurtherProofs.InstantonKnot
open private continuous_turnValues turnValues_one from
  Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **Turned ends have the same signs.** Gauge transformations near the identity turn the end `a`,
and `s` is the turned end with other couplings. Both are near the end `a₀`, whose inverses are
bounded. -/
theorem AreEndSigns.exists_eq_of_turned {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {D : SliceDatum}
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
    {t : D.Limit} {s a : MovedEnd H₁ (Completion (SmoothSection D.pairs))}
    {a₀ : CoupledEnd H₁ (Completion (SmoothSection D.pairs))} {u : unitInterval → D.turns}
    {q : InstantonKnot.LimitPath β'},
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
    -- the turned end `s`
    u 0 = 1 → Continuous (fun z : unitInterval × D.Slice => ((u z.1).1 z.2 : ℂ)) →
    Continuous (fun z => Limit.term (u z • t)) →
    (∀ z b, CarriesOpposite β (u z) a.β₂ b → IsSmallTerm ε (oppositeOperator (D.green β))
      (a₀.β₂.compLpL 2 volume) ((b - a₀.β₂).compLpL 2 volume)) →
    s.β₁ = a.β₁ → (∀ z, CarriesOpposite β (u 1) (a.terms z) (s.terms z)) →
    κ * (‖s.n‖ + ‖s.n'‖) ≤ K → a₀.AreNearCouplings ε R₁ s.n s.n' →
    s.start = β - Limit.term (u 1 • t) ∧
      ArePartnerPaths (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C (s.path κ)
        q.1.2 ∧
      ArePartnerPaths (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C (a.path κ)
        q.1.2 ∧
      ∀ x x₀ : InstantonKnot.LimitPath fun m : 𝓛 × D.Limit =>
        termSum (b₁ m.1) (adjoint (β - m.2.term)), x.1 = ((l, u 1 • t), ⇑(s.path κ)) →
          x₀.1 = ((l, t), ⇑(a.path κ)) → E x q = E x₀ q := by
  have hK' : K ≤ 7 * K ^ 3 := by linarith [le_self_pow₀ hK (n := 3) (by norm_num)]
  refine exists_pos_imp₂ (exists_isBoundedEnd_of_areNearCouplings hK)
    (ArePairSigns.exists_eq_of_turned (hK.trans hK')) fun ε₁ ε₂ h1 h2 => ?_
  intro D β σ H₁ _ _ _ 𝓛 𝓜 R₁ b₁ σ₁ τ₀ H' _ _ _ R' β' τ' J C τ E κ l t s a a₀ u q hσ h hE hJ hκ
    hq hqi ha₁ ha hai h₁ hn hn' ha₀ hu0 hu ht hsmall hs₁ hs hsκ hsn
  have hβ : (D.line (.const ℝ β)).IsInvertible := h.elim fun hβ _ => hβ
  obtain ⟨_, β₂, _, _⟩ := a₀
  subst h₁ hn hn'
  have h3 := h1 hE.isComplexFor hJ ⟨hκ.1.le, hκ.2⟩ (hqi 1) ha₀ hsκ
    ⟨fun f => (hsn.norm_sub_le f).trans (by gcongr; exact min_le_left _ _),
      fun f => (hsn.norm_sub_le' f).trans (by gcongr; exact min_le_left _ _)⟩
  exact h2 (x' := (l, u 1 • t)) (g := fun z => turnValues (u z))
    (b := fun z => β - Limit.term (u z • t)) hE (hJ.trans hK') hκ.1 hq hqi h3 hai
    (continuous_turnValues hu) (continuous_const.sub ht) (by rw [hu0]; exact turnValues_one)
    (by rw [hu0, one_smul, ha]) (fun z => isTurn_opposite hβ (u z))
    (fun z => ha ▸ turnValues_comp_opposite (u z) t)
    (fun z b hb => (hsmall z b hb).mono (min_le_right _ _)) hs₁ hs
    (by simpa only [ha₁] using h.isStaticSign hσ hu0 hu l ht)

end FurtherProofs.MonopoleKnot.SliceDatum
