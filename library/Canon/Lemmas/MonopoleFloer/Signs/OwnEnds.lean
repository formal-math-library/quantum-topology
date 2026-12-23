/-
Official signs of ends whose limits turn at first and then move straight on.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.Signs.StaticEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PositiveBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StraightEnds

/-!
# Official signs of ends whose limits turn and move straight on

The limits of the linearised monopole equations at an end are turned by gauge transformations at
first, and then they move straight on. Beside a partner such an end has the sign of an end whose
limits begin at the turned one, if the last limits of both ends are near each other.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.exists_eq_of_straight`
-/

open AffineMap (lineMap lineMap_apply_zero)
open ContinuousLinearMap (adjoint)
open MeasureTheory Set UniformSpace
open FurtherProofs.InstantonKnot

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

private theorem eq_of_lineMap {E : Type} [AddCommGroup E] [Module ℝ E] {a b c : E} {z : ℝ}
    (hz : z = 1 / 2) (h : c = lineMap a b (2 * z - 1)) : c = a := by
  rw [h, hz, mul_one_div_cancel two_ne_zero, sub_self, lineMap_apply_zero]

/-- **Ends whose limits turn and then move straight on.** The terms of the end `s` are turned by the
gauge transformations `u` at first, then they move straight on to `b`, and then they follow `p'`.
The terms of the end `s₁` begin behind the turn. If the last terms of both ends differ by a small
term, then both ends have the same sign beside each path `q` of the partner. -/
theorem AreEndSigns.exists_eq_of_straight {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ {D : SliceDatum}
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
    {t : D.Limit} {s s₁ : MovedEnd H₁ (Completion (SmoothSection D.pairs))} {b : D.ZeroTerm}
    {p : Path s.start b} {p' : Path b s.β₂} {u : unitInterval → D.turns}
    {q : InstantonKnot.LimitPath β'},
    D.IsLimitLine σ → D.AreEndSigns β σ R₁ b₁ σ₁ τ₀ →
    ArePairSigns (one_mul (1 : ℝ)) (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C
      (fun m : 𝓛 × D.Limit => termSum (b₁ m.1) (adjoint (β - m.2.term))) β' τ₀ τ' τ E →
    ‖J‖ ≤ K → 0 < κ → Continuous q.1.2 →
    (∀ z, (greenOperator R' (.const ℝ (q.1.2 z))).IsInvertible) →
    -- the end `s`
    s.β₁ = b₁ l → s.terms = p.trans p' → u 0 = 1 →
    Continuous (fun z : unitInterval × D.Slice => ((u z.1).1 z.2 : ℂ)) →
    (∀ z : unitInterval, (z : ℝ) ≤ 1 / 2 → p z = β - Limit.term (u z • t)) →
    (∀ z : unitInterval, 1 / 2 ≤ (z : ℝ) → p z = lineMap s₁.start b (2 * z - 1 : ℝ)) →
    (∀ z, (greenOperator (oppositeOperator (D.green β)) (.const ℝ (s.terms z))).IsInvertible) →
    IsBoundedEnd K R₁ (oppositeOperator (D.green β)) R' J C κ s.toCoupledEnd (q.1.2 1) →
    -- the end `s₁`
    s₁.β₁ = s.β₁ → s₁.n = s.n → s₁.n' = s.n' →
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ z, (greenOperator (oppositeOperator (D.green β))
      (.const ℝ (lineMap (p' z) (s₁.terms z) r))).IsInvertible) →
    IsSmallTerm ε (oppositeOperator (D.green β)) (s.β₂.compLpL 2 volume)
      ((s₁.β₂ - s.β₂).compLpL 2 volume) →
    ∀ {z : unitInterval}, (z : ℝ) = 1 / 2 → s₁.start = β - Limit.term (u z • t) ∧
      ArePartnerPaths (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C (s.path κ)
        q.1.2 ∧
      ArePartnerPaths (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C (s₁.path κ)
        q.1.2 ∧
      ∀ x x₁ : InstantonKnot.LimitPath fun m : 𝓛 × D.Limit =>
        termSum (b₁ m.1) (adjoint (β - m.2.term)), x.1 = ((l, t), ⇑(s.path κ)) →
          x₁.1 = ((l, u z • t), ⇑(s₁.path κ)) → E x q = E x₁ q := by
  refine exists_pos_imp (ArePairSigns.exists_eq_of_straight hK) fun ε h => ?_
  intro D β σ H₁ _ _ _ 𝓛 𝓜 R₁ b₁ σ₁ τ₀ H' _ _ _ R' β' τ' J C τ E κ l t s s₁ b p p' u q
    hσ hτ₀ hE hJ hκ hq hqi hβ hp hu0 hu hp₁ hp₂ hi hB hβ₁ hn hn' hi' hsmall z hz
  have h1 (w : unitInterval) : p (min w z) = β - Limit.term (u (min w z) • t) :=
    hp₁ _ ((Subtype.coe_le_coe.2 (min_le_right w z)).trans hz.le)
  have h2 : Continuous fun w => Limit.term (u (min w z) • t) := by
    have h2 : Continuous fun w => β - p (min w z) := by fun_prop
    exact h2.congr fun w => by rw [h1, sub_sub_cancel]
  have h3 := hτ₀.isStaticSign hσ (u := fun w => u (min w z))
    ((congrArg u (min_eq_left unitInterval.nonneg')).trans hu0)
    (hu.comp ((continuous_fst.min continuous_const).prodMk continuous_snd)) l h2
  have h4 : IsStaticSign 1 (greenSum R₁ (adjoint (oppositeOperator (D.green β))))
      (fun w => termSum s.β₁ (adjoint (p (min w z)))) (τ₀ (l, t) (l, u z • t)) :=
    (congrArg₂ (IsStaticSign 1 _)
      (funext fun w => congrArg₂ (fun a b => termSum a (adjoint b)) hβ (h1 w)) (congrArg
        (fun w => τ₀ (l, t) (l, u w • t)) (min_eq_right unitInterval.le_one').symm)).mpr h3
  exact (And.intro ((eq_of_lineMap hz (hp₂ z hz.ge)).symm.trans (hp₁ z hz.le))
    (h (H₂ := Completion (SmoothSection D.pairs)) hE hJ hκ hq hqi hB hp hi hz
      (fun w hw => hp₂ w (hz ▸ hw)) hβ₁ hn hn' hi' hsmall h4) :)

end FurtherProofs.MonopoleKnot.SliceDatum
