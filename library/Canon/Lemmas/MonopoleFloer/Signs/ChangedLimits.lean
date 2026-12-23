/-
Signs of operators over a cylinder for other perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.MonopoleFloer.Signs.PathSigns

/-!
# Signs for other perturbations

Signs over a cylinder which are in normal form for all limits are so, too, for the monopoles of each
perturbation.  So the signs in normal form for one perturbation are these signs, up to one sign for
each orbit of monopoles.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.Change.toLimit`: the limits for another perturbation.
* `FurtherProofs.MonopoleKnot.SliceDatum.Change.IsLimitSign`: the signs of these limits.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Change.exists_isLimitSign`: **the signs of the limits**
  exist.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitLine.multiplies_cuts`: signs for all limits
  multiply wherever the cylinder is cut.
-/

open Set Filter MeasureTheory MonopoleFloer

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {ρ : D.Limit → D.Limit →
  BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}

/-- Translations keep the signs of the operators over the cylinder. -/
private theorem areKept_lines {ε : ℝ} (hε : ε * ε = 1) {β₀ β₁ : D.ZeroTerm}
    {σ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (h : IsOperatorClass (D.lines ε hε β₀ β₁)) (hσ : Orients (D.lines ε hε β₀ β₁) σ) :
    AreKept (MetricFrame.translations D.isIdentification_pairs PairSpace) (D.lines ε hε β₀ β₁)
      σ := by
  rintro _ ⟨c, rfl⟩
  exact MetricBundle.keepsSigns_lineOperators (Ψ := D.metric.cylinderEnd ε hε) (F := D.pairs)
    (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) D.isIdentification_pairs h hσ c

/-- **Signs for all limits multiply** wherever the cylinder is cut. -/
theorem IsLimitLine.multiplies_cuts (hρ : D.IsLimitLine ρ) (a : ℝ) (r s t : D.Limit) :
    Multiplies atTop (D.cuts (-1) (by norm_num) a) 1 (D.lines (-1) (by norm_num) r.term t.term)
      (ρ r t) (D.lines (-1) (by norm_num) r.term s.term) (ρ r s)
      (D.lines (-1) (by norm_num) s.term t.term) (ρ s t) := by
  obtain ⟨b, hb⟩ := (hρ.multiplies r s t).exists
  have hG := isGlueing_limits b.1 r s t
  exact hb.of_areMoved hG.isExhausting (MetricFrame.areMoved_linePieces _ _ (by norm_num) b.1 a)
    (areKept_lines _ hG.whole (hρ.orients r t)) (areKept_lines _ hG.first (hρ.orients r s))
    (areKept_lines _ hG.second (hρ.orients s t))

namespace Change

variable (c : D.Change) (hc : c.datum.HasRegularLines)

private theorem spinor_blowUp_ne_zero (x : c.datum.Monopole) : (blowUp D.frame x.1).spinor ≠ 0 :=
  fun h => by
    simpa [h] using (isConfiguration_blowUp D.isLocalFrameOn x.2.smooth x.2.spinor_ne_zero).1.2.2

/-- A limit for another perturbation. -/
def toLimit : c.datum.Label → D.Limit
  | .inl x => .inl ⟨(blowUp D.frame x.1, c.datum.limitTerm x.2.smooth), c.spinor_blowUp_ne_zero x,
      isInvertible_line hc (.inl x)⟩
  | .inr β => .inr β

theorem term_toLimit (s : c.datum.Label) : (c.toLimit hc s).term = s.term := by
  obtain x | β := s <;> rfl

/-- Gauge transformations act on these limits. -/
theorem toLimit_smul (g : D.turns) (s : c.datum.Label) :
    c.toLimit hc (SMul.smul (M := c.datum.turns) g s) = g • c.toLimit hc s := by
  obtain x | β := s
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext
      (blowUp_gaugeField D.field_ne_zero (coe_mem_gaugeGroup g) _)
      ((carriesTerm_smul (N := c.datum) g (.inl x)).eq (carriesTerm_turnTerm g _))))
  · rfl

/-- The signs `σ` for another perturbation are the signs `ρ` for all limits, changed by the signs
`e` of the limits.  Those of complex linear limits are one. -/
structure IsLimitSign (ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume))
    (σ : c.datum.LineSigns) (e : c.datum.Label → ℤ) : Prop where
  mul_self (s : c.datum.Label) : e s * e s = 1
  smul (g : c.datum.turns) (s : c.datum.Label) : e (g • s) = e s
  eq_one (β : c.datum.ComplexTerm) : e (.inr β) = 1
  isMultiple (s t : c.datum.Label) : IsMultiple (e s * e t)
    (D.lines (-1) (by norm_num) s.term t.term) (ρ (c.toLimit hc s) (c.toLimit hc t)) (σ s t)

/-- **The signs of the limits** exist. -/
theorem exists_isLimitSign (hρ : D.IsLimitLine ρ) {h : (-1 : ℝ) * -1 = 1} {σ : c.datum.LineSigns}
    (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => c.datum.cuts (-1) h a)
      (fun s t : c.datum.Label => c.datum.lines (-1) h s.term t.term) c.datum.jetTurns
      c.datum.lpTurns (range .inr) (fun _ _ => complexSigns c.datum.jetsI c.datum.lpI) σ) :
    ∃ e, c.IsLimitSign hc ρ σ e := by
  let : MulAction D.turns c.datum.Label :=
    inferInstanceAs (MulAction c.datum.turns c.datum.Label)
  have h1 := hρ.comap (m := c.toLimit hc) (C' := range .inr) (fun g s => c.toLimit_smul hc g s) (by
    rintro _ ⟨β, rfl⟩
    exact ⟨β, rfl⟩)
  simp only [term_toLimit] at h1
  obtain ⟨β₀⟩ : Nonempty c.datum.ComplexTerm := inferInstance
  obtain ⟨e, he, he', h2⟩ := IsNormalLine.exists_isMultiple h1 hσ
    (isLineAction (N := c.datum) (-1) h carriesTerm_smul)
    (fun r s t => .of_forall fun a => isGlueing_lines hc (-1) h a.1 r s t) (s₀ := .inr β₀)
    fun g => ⟨SMul.smul (M := c.datum.turns) g β₀, rfl⟩
  have h3 (β : c.datum.ComplexTerm) : e (.inr β) * e (.inr β₀) = 1 := by
    obtain ⟨p, q, S, hS, i⟩ :=
      (isGlueing_lines hc (-1) h 0 (.inr β) (.inr β) (.inr β₀)).second.exists_isInvertible
    have h3 := left_ne_zero_of_mul_eq_one ((h1.orients (.inr β) (.inr β₀)).mul_self hS i)
    have h4 := h1.eq_given ⟨β, rfl⟩ ⟨β₀, rfl⟩ S hS i
    have h5 := hσ.eq_given ⟨β, rfl⟩ ⟨β₀, rfl⟩ S hS i
    exact (mul_right_cancel₀ h3 (h4.symm.trans
      (h5.trans ((one_mul _).trans (h2 (.inr β) (.inr β₀) S hS i))))).symm
  refine ⟨fun s => e s * e (.inr β₀), fun s => ?_, fun g s => ?_, h3, fun s t => ?_⟩
  · rw [mul_mul_mul_comm, he, he, one_mul]
  · exact congrArg (· * _) (he' g s)
  · rw [mul_mul_mul_comm, he, mul_one]
    exact h2 s t

end Change

end FurtherProofs.MonopoleKnot.SliceDatum
