/-
Signs of the generators of data near one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Lines.OneGenerator
import Canon.Lemmas.MonopoleFloer.Signs.EndSigns

/-!
# Signs of generators

Let a monopole for a one-form be nondegenerate, and alone with its label.  For data near the
one-form one generator has this label, and it has a sign, seen from the monopole.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.HasSign`: the sign of a generator.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.exists_isLimitAt`: limits of operators.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_exists_hasSign`: **the
  signs of generators** exist.
-/

open Filter MeasureTheory MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ}

/-- The generator `g` of the datum `X` near the one-form `v` has the sign `μ`, seen from the exact
monopole within `r` of it. -/
def LabelledDatum.HasSign (X : D.LabelledDatum lab a)
    (ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume))
    (κ : D.LimitPath → ℤ) (r : ℝ) (v : D.Slice → Fin 3 → ℝ) (g : X.toChange.datum.CriticalClass)
    (μ : ℤ) : Prop :=
  ∃ x s e, (∃ d, x ∈ lab ⟨X.label g, d⟩) ∧
    IsStationary D.isLocalFrameOn D.field (fun _ => (v, 0)) x ∧ D.IsLimitAt v x s ∧
    X.toChange.IsLimitSign X.isRegular.hasRegularLines ρ X.counted.normalSigns.line e ∧
    X.toChange.HasEndSign X.isRegular.hasRegularLines κ e r s g μ

/-- **The operator over the cylinder** is invertible at a nondegenerate monopole. -/
private theorem IsNondegenerate.isInvertible_line {x : MonopoleFloer.Field D.Slice}
    (hx : D.IsNondegenerate x) :
    (D.line (.const ℝ (D.limitTerm hx.1.smooth))).IsInvertible := by
  obtain ⟨c, hc, h⟩ := exists_isSliceOperator_hessian hx.1 hx.2
  have h1 : IsHyperbolic D.isParallelSymbol_slicePairSymbol.operator (D.limitTerm hx.1.smooth)
      c := by
    refine isHyperbolic_of_isSymmetric
      (Q := D.hessian hx.1.smooth - D.isParallelSymbol_slicePairSymbol.operator)
      (D.limitTerm_coe hx.1.smooth) ((isSymmetric_hessian hx.1.smooth).sub
        (D.isParallelSymbol_slicePairSymbol.isSymmetric_operator inner_slicePairSymbol)) ?_
    rw [add_sub_cancel]
    exact h.toIsPathBounded
  exact (isInvertible_line_iff _).2 (D.isParallelSymbol_slicePairSymbol.isInvertible_evolution
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol hc h1)

/-- **A nondegenerate monopole for a one-form** has a limit of operators. -/
theorem IsNondegenerate.exists_isLimitAt {v : D.Slice → Fin 3 → ℝ}
    {h : IsTame D.isLocalFrameOn D.field fun _ => (v, 0)} {x : MonopoleFloer.Field D.Slice}
    (hx : (D.perturb h).IsNondegenerate x) : ∃ s, D.IsLimitAt v x s :=
  ⟨_, h, hx.1.smooth, ⟨(blowUp D.frame x, (D.perturb h).limitTerm hx.1.smooth),
    fun h0 : (blowUp D.frame x).spinor = 0 => by
      simpa [h0] using (isConfiguration_blowUp D.isLocalFrameOn hx.1.smooth
        hx.1.spinor_ne_zero).1.2.2, hx.isInvertible_line⟩, rfl, rfl⟩

/-- **The signs of generators** exist: a generator with the label of a nondegenerate monopole that
is alone with it has a sign, for data near the one-form. -/
theorem IsClusterLabelling.eventually_exists_hasSign {w : ℝ → D.Slice → Fin 3 → ℝ} {h ε E t : ℝ}
    {b : ℝ → ℝ} (hw : D.IsClusterLabelling lab w h b a ε E) (ht : t ∈ Icc 0 1)
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq : D.TendsToForm q (w t))
    {x : MonopoleFloer.Field D.Slice} (hx : (D.perturb (hw.isTame t)).IsNondegenerate x)
    {m : GradedLabel A} (hm : x ∈ lab m) (hma : A m.label ≤ a)
    (hu : ∀ {y l}, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) y → y ∈ lab l →
      l.label = m.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x)
    {ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    {κ : D.LimitPath → ℤ} (hρ : D.IsLimitLine ρ) (hκ : IsPathSign ρ κ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q n → ∀ g,
      X.label g = m.label → ∃ μ : ℤˣ, X.HasSign ρ κ r (w t) g μ := by
  obtain ⟨s, hs⟩ := hx.exists_isLimitAt
  by_contra hc
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hc)
  push Not at h1
  choose X hX g hg hμ using h1
  obtain ⟨F, _, _, _, Q, δ, hδ, hQ⟩ := id hq
  have h2 := hs.eventually_exists_hasEndSign hκ hr Q (hδ.comp hφ.tendsto_atTop)
    (c := fun n => (X n).toChange) (fun n y => (congrFun (hX n) y).trans (hQ _ y)) (a := g)
    fun r' hr' => by
      filter_upwards [hφ.tendsto_atTop.eventually
        (hw.eventually_exists_isRepresentedBy ht hq hx hm hma hu hr')] with n h2
      obtain ⟨σ, -, h3, -, x', h4, h5⟩ := h2 (X n) (hX n)
      exact ⟨x', h3 _ (hg n) ▸ h4, h5⟩
  obtain ⟨n, h2⟩ := h2.exists
  obtain ⟨e, he⟩ := (X n).toChange.exists_isLimitSign (X n).isRegular.hasRegularLines hρ
    ((X n).counted.normalSigns.isNormalLine (by norm_num))
  obtain ⟨μ, h3⟩ := h2 (X n).isRegular.hasRegularLines e he.mul_self
  exact hμ n μ ⟨x, s, e, ⟨m.degree, by rwa [hg n]⟩, hx.1.toIsStationary, hs, he, h3⟩

end FurtherProofs.MonopoleKnot.SliceDatum
