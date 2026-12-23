/-
Signs of generators for data which differ by their allowed pairs.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GeneratorSigns

/-!
# Signs of generators for other allowed pairs

Data near a one-form may differ by their allowed pairs only.  A common generator has the same sign
for them.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.HasSign.of_isVariant`
-/

open MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum

open InstantonKnot

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} {X Z : D.LabelledDatum lab a}
  {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}

/-- The sign of a limit is that of the operators which lead to a complex linear limit. -/
private theorem officialSigns_apply_eq {c : D.Change} {hc : c.datum.IsRegular}
    {d : c.datum.OrientationData} {e : c.datum.Label → ℤ}
    (he : c.IsLimitSign hc.hasRegularLines ρ (hc.counted d).normalSigns.line e)
    (y : c.datum.Monopole) (β : c.datum.ComplexTerm) {p q : ℕ}
    {K : D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ)}
    (hK : corner K ∈ D.lines (-1) (by norm_num) (Label.term (N := c.datum) (.inl y))
      (Label.term (N := c.datum) (.inr β))) (i : K.IsInvertible) :
    c.datum.officialSigns d (hc.officialLine d) (.inl y) (.inr β) K =
      e (.inl y) * ρ (c.toLimit hc.hasRegularLines (.inl y))
        (c.toLimit hc.hasRegularLines (.inr β)) K := by
  have h1 := he.isMultiple (.inl y) (.inr β) K hK i
  rw [he.eq_one, mul_one, CountedDatum.line_normalSigns] at h1
  exact h1

/-- The signs of the limits do not depend on the allowed pairs. -/
private theorem IsVariant.sign_eq (h : X.IsVariant Z) (hρ : D.IsLimitLine ρ)
    {e : X.toChange.datum.Label → ℤ} {e' : Z.toChange.datum.Label → ℤ}
    (he : X.toChange.IsLimitSign X.isRegular.hasRegularLines ρ X.counted.normalSigns.line e)
    (he' : Z.toChange.IsLimitSign Z.isRegular.hasRegularLines ρ Z.counted.normalSigns.line e')
    {y : X.toChange.datum.Monopole} {y' : Z.toChange.datum.Monopole} (hy : y'.1 = y.1) :
    e' (.inl y') = e (.inl y) := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
  obtain ⟨y', hy'⟩ := y'
  obtain rfl : y' = y.1 := hy
  obtain ⟨β⟩ : Nonempty X.toChange.datum.ComplexTerm := inferInstance
  obtain ⟨p, q, K, hK, i⟩ := (isGlueing_lines X.isRegular.hasRegularLines (-1) (by norm_num) 0
    (.inl y) (.inl y) (.inr β)).second.exists_isInvertible
  have h1 := hρ.orients (X.toChange.toLimit X.isRegular.hasRegularLines (.inl y))
    (X.toChange.toLimit X.isRegular.hasRegularLines (.inr β))
  rw [Change.term_toLimit, Change.term_toLimit] at h1
  exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (h1.mul_self hK i))
    ((officialSigns_apply_eq he' ⟨y.1, hy'⟩ β hK i).symm.trans
      (officialSigns_apply_eq he y β hK i))

/-- **The sign of a generator** does not depend on the allowed pairs. -/
theorem HasSign.of_isVariant {κ : D.LimitPath → ℤ} {r : ℝ} {v : D.Slice → Fin 3 → ℝ}
    {g : X.toChange.datum.CriticalClass} {μ : ℤ} (h : X.HasSign ρ κ r v g μ) (hρ : D.IsLimitLine ρ)
    (hXZ : X.IsVariant Z) {g' : Z.toChange.datum.CriticalClass} (hl : Z.label g' = X.label g)
    {x : MonopoleFloer.Field D.Slice} (hx : g.IsRepresentedBy x) (hx' : g'.IsRepresentedBy x) :
    Z.HasSign ρ κ r v g' μ := by
  obtain ⟨z, s, e, h1, h2, h3, he, y, T, T', ε, h4, hy, hT, h5, h6, rfl⟩ := h
  obtain ⟨e', he'⟩ := Z.toChange.exists_isLimitSign Z.isRegular.hasRegularLines hρ
    (Z.counted.normalSigns.isNormalLine (by norm_num))
  obtain ⟨γ, hγ, hy₁⟩ := hx.iff.1 hy
  have hy' : g'.IsRepresentedBy y.1 := hy₁ ▸ hx'.gaugeField hγ
  have h7 := hXZ.sign_eq hρ he he' (y := y) (y' := ⟨y.1, hy'.isGenerator⟩) rfl
  refine ⟨z, s, e', hl ▸ h1, h2, h3, he', ⟨y.1, hy'.isGenerator⟩, T, T', ε, h4, hy', ?_, h5, h6,
    congrArg (· * ε) h7.symm⟩
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := hXZ
  exact hT

end FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum
