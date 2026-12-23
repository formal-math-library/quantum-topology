/-
The official signs of ends while both limits move.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSums
import Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticSegments

/-!
# The signs of ends while both limits move

Operators over a line stand beside the adjoints of the linearised monopole equations, which are read
backwards. If gauge transformations carry a limit of the equations along, and the limit of the first
operators moves as well, then the official signs of these direct sums do not jump. So two labels of
one limit have the same signs beside each partner.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.isStaticSign_of_path`: **these signs do not
  jump.**
* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.eq_of_isStaticSign`: two labels of one limit.
-/

open ContinuousLinearMap (adjoint)
open MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {β : D.ZeroTerm} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  {𝓛 : Type*} {R₁ : PathOperator H₁} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {τ₀ : 𝓛 × D.Limit → 𝓛 × D.Limit →
    BorderFunction (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))
      (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))}

/-- **The official signs of ends do not jump** if gauge transformations carry a limit along, while
the other limit moves from `β₁ l` to `β₁ l'`. -/
theorem AreEndSigns.isStaticSign_of_path (h : D.AreEndSigns β ρ R₁ β₁ σ₁ τ₀)
    (hρ : D.IsLimitLine ρ) {l l' : 𝓛} {γ : Path (β₁ l) (β₁ l')}
    (hi : ∀ z, (greenOperator R₁ (.const ℝ (γ z))).IsInvertible)
    (hγ : IsStaticSign 1 R₁ γ (σ₁ l l')) {u : unitInterval → D.turns} (hu0 : u 0 = 1)
    (hu : Continuous fun p : unitInterval × D.Slice => ((u p.1).1 p.2 : ℂ)) {s : D.Limit}
    (hs : Continuous fun z => Limit.term (u z • s)) :
    IsStaticSign 1 (greenSum R₁ (adjoint (oppositeOperator (D.green β))))
      (fun z => termSum (γ z) (adjoint (β - Limit.term (u z • s)))) (τ₀ (l, s) (l', u 1 • s)) := by
  refine h.elim fun hβ h => h.elim fun σ h => h.elim fun hσ h => ?_
  let γ₂ : Path (β - Limit.term s) (β - Limit.term (u 1 • s)) :=
    ⟨⟨fun z => β - Limit.term (u z • s), continuous_const.sub hs⟩, by simp [hu0], rfl⟩
  refine h.isStaticSign_of_path (H₂ := Completion (SmoothSection D.pairs)) (x := (l, s))
    (x' := (l', u 1 • s)) hi hγ (γ₂ := γ₂) (fun z => ?_) fun {d υ} hυ => ?_
  · exact h.isGreenLine_right.isInvertible (l, u z • s)
  · let b : D.ComplexTerm := Classical.arbitrary _
    let y : 𝓛 × D.Limit := (l, .inr b)
    let y' : 𝓛 × D.Limit := (l', u 1 • .inr b)
    exact hσ.isStaticSign_adjoint hβ (𝓛 := 𝓛 × D.Limit) (ℓ := Prod.snd) (x := (l, s))
      (x' := (l', u 1 • s)) (y := y) (y' := y') (b := b) hρ hυ hu0 hu hs rfl rfl rfl

/-- **Two labels `l` and `l'` of one limit** have the same signs beside each partner. -/
theorem AreEndSigns.eq_of_isStaticSign {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] {R' : PathOperator H'} {𝓜 : Type*} {β' : 𝓜 → H' →L[ℝ] H'} {J C τ' τ E}
    (h : D.AreEndSigns β ρ R₁ β₁ σ₁ τ₀) (hρ : D.IsLimitLine ρ)
    (hE : ArePairSigns (one_mul (1 : ℝ)) (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R'
      J C (fun l : 𝓛 × D.Limit => termSum (β₁ l.1) (adjoint (β - l.2.term))) β' τ₀ τ' τ E)
    {l l' : 𝓛} (hl : β₁ l' = β₁ l) (hσ : IsStaticSign 1 R₁ (fun _ => β₁ l) (σ₁ l l')) {t : D.Limit}
    {p p' : InstantonKnot.LimitPath fun l : 𝓛 × D.Limit =>
      termSum (β₁ l.1) (adjoint (β - l.2.term))}
    {q : InstantonKnot.LimitPath β'} (hp : p.1.1 = (l, t)) (hp' : p'.1.1 = (l', t))
    (hpp' : p'.1.2 = p.1.2) (hpq : ArePartnerPaths
      (greenSum R₁ (adjoint (oppositeOperator (D.green β)))) R' J C p.1.2 q.1.2) :
    E p q = E p' q := by
  obtain ⟨⟨x, p⟩, h0⟩ := p
  obtain ⟨⟨x', p'⟩, h0'⟩ := p'
  obtain rfl : x = (l, t) := hp
  obtain rfl : x' = (l', t) := hp'
  obtain rfl : p' = p := hpp'
  refine hE.eq_of_arePartnerPaths (p := fun _ => p') (hpq.continuous_fst.comp continuous_snd) h0 h0'
    (fun _ => hpq) ?_
  let γ : Path (β₁ l) (β₁ l') := ⟨⟨fun _ => β₁ l, continuous_const⟩, rfl, hl.symm⟩
  have h1 := h.isStaticSign_of_path hρ (γ := γ) (fun _ => ?_) hσ (u := 1) rfl
    (by simpa using continuous_const) (s := t) (by simpa using continuous_const)
  · simp only [Pi.one_apply, one_smul] at h1
    have h2 : p' 0 = termSum (β₁ l) (adjoint (β - t.term)) := h0
    simp only [h2]
    exact h1
  · obtain ⟨-, _, -, h⟩ := h
    exact h.isGreenLine_left.isInvertible (l, t)

end FurtherProofs.MonopoleKnot.SliceDatum
