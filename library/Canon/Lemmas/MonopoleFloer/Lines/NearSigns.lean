/-
The signs of monopoles near a nondegenerate one at near times.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Nearby
import Canon.Lemmas.MonopoleFloer.Levels.NearComplexTerms
import Canon.Lemmas.MonopoleFloer.Levels.NearLimitTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.NearLimits

/-!
# Signs of near monopoles

Let an invertible operator over a slice at the time `t` lead from a complex linear limit to a
nondegenerate monopole.  For near times and perturbations near one-forms there are operators near it
which lead from complex linear limits to monopoles near the given one.  Their official signs are the
signs of these monopoles.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.HasNearSign`: the sign of a monopole.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_hasNearSign`: near monopoles have signs.
-/

open Filter MeasureTheory MonopoleFloer UniformSpace
open scoped ContDiff Manifold Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

private theorem exists_forall_of_eventually {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {p : E × F × G → Prop} {a : E} {b : F} {c : G}
    (h : ∀ᶠ z in 𝓝 (a, b, c), p z) :
    ∃ r > 0, ∀ x y, ‖x - a‖ ≤ r → ‖y - b‖ ≤ r → p (x, y, c) := by
  obtain ⟨r, hr, h1⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨r, hr, fun x y hx hy => h1 (Metric.mem_closedBall.2 ?_)⟩
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_eq_norm, dist_eq_norm]
  exact max_le hx (max_le hy hr.le)

private theorem norm_map_sub_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E ≃L[ℝ] F) {a b : E} {y z : F} {r : ℝ}
    (h : ‖A a - y‖ ≤ r / 2) (h' : ‖A b - z‖ ≤ r / 2) : ‖A (a - b) - (y - z)‖ ≤ r := by
  have h1 := norm_sub_le_of_le h h'
  rwa [add_halves, sub_sub_sub_comm, ← map_sub] at h1

private theorem mem_carriedClass {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (C : H ≃L[ℝ] H') {σ : ℝ}
    {R : SquarePaths H →L[ℝ] SquarePaths H} {β₀ β₁ : H →L[ℝ] H} (h : β₁ = 0)
    {T : SquarePaths H' →L[ℝ] SquarePaths H'}
    (hT : T ∈ greenOperators σ (operatorEquiv C R) (C.arrowCongr C β₀) 0) :
    T ∈ carriedClass (pathEquiv C) (pathEquiv C) (greenOperators σ R β₀ β₁) :=
  greenOperators_subset_carriedClass C (by rwa [h, map_zero])

/-- Operators over the slice with given limits come from operators over the cylinder. -/
private theorem exists_carried_eq {N : SliceDatum} {β : N.ZeroTerm}
    (hβ : (N.line (.const ℝ β)).IsInvertible) {H U W : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (C : Completion (SmoothSection N.pairs) ≃L[ℝ] H) {ε : ℝ} (hε : ε * ε = 1)
    {β₀ : N.ZeroTerm} {S : SquarePaths H × U →L[ℝ] SquarePaths H × W}
    (hS : corner S ∈ greenOperators ε (operatorEquiv C (N.green β)) (C.arrowCongr C (β₀ - β)) 0)
    (iS : S.IsInvertible) :
    ∃ T : N.spinc.pairs.jets × U →L[ℝ] Lp PairSpace 2 N.metric.cylinder.volume × W,
      corner T ∈ N.lines ε hε β₀ β ∧ T.IsInvertible ∧
        carried ((SliceDatum.jetPaths hβ).trans (pathEquiv C))
          (N.valuePaths.trans (pathEquiv C)) T = S := by
  have h1 := mem_carriedClass C (sub_self β) hS
  rw [← SliceDatum.carriedClass_lines hβ hε] at h1
  exact ⟨carried ((SliceDatum.jetPaths hβ).trans (pathEquiv C)).symm
      (N.valuePaths.trans (pathEquiv C)).symm S,
    corner_carried_symm_mem (a := (SliceDatum.jetPaths hβ).trans (pathEquiv C))
      (b := N.valuePaths.trans (pathEquiv C)) h1, isInvertible_carried iS,
    carried_symm_carried (a := ((SliceDatum.jetPaths hβ).trans (pathEquiv C)).symm)
      (b := (N.valuePaths.trans (pathEquiv C)).symm) S⟩

/-- A near operator gives the sign of a monopole. -/
private theorem exists_near_sign {D : SliceDatum} {c : D.Change} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : SquarePaths H →L[ℝ] SquarePaths H} {y β : H →L[ℝ] H} {p q : ℕ}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)} {r ε : ℝ}
    (hS : ∀ R b, ‖R - G‖ ≤ r → ‖b - (y - β)‖ ≤ r → ∃ T : SquarePaths H × (Fin p → ℝ) →L[ℝ]
      SquarePaths H × (Fin q → ℝ), corner T ∈ greenOperators (-1) R b 0 ∧ T.IsInvertible ∧
        ‖T - S‖ ≤ ε) (C : Completion (SmoothSection D.pairs) ≃L[ℝ] H) (b : D.ComplexTerm)
    (hb : ‖C.arrowCongr C b.1 - y‖ ≤ min ε (r / 2)) {ρ : ℝ}
    (hG : ∀ {γ : D.ZeroTerm}, (D.line (.const ℝ γ)).IsInvertible → ‖C.arrowCongr C γ - β‖ ≤ ρ →
      ‖operatorEquiv C (D.green γ) - G‖ ≤ r) (hr : c.datum.IsRegular) (d : c.datum.OrientationData)
    (A : c.datum.Monopole)
    (hA : ‖C.arrowCongr C (c.datum.limitTerm A.2.smooth) - β‖ ≤ min ρ (r / 2)) :
    let C : Completion (SmoothSection c.datum.pairs) ≃L[ℝ] H := C
    ∃ (e : ℤ) (b : c.datum.ComplexTerm)
      (h : (c.datum.line (.const ℝ (c.datum.limitTerm A.2.smooth))).IsInvertible)
      (T : c.datum.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
        Lp PairSpace 2 c.datum.metric.cylinder.volume × (Fin q → ℝ)),
      ‖C.arrowCongr C b.1 - y‖ ≤ ε ∧
      corner T ∈ c.datum.lines (-1) (by norm_num) b.1 (c.datum.limitTerm A.2.smooth) ∧
      T.IsInvertible ∧ ‖carried ((SliceDatum.jetPaths h).trans (pathEquiv C))
        (c.datum.valuePaths.trans (pathEquiv C)) T - S‖ ≤ ε ∧
      (hr.counted d).normalSigns.line (.inr b) (.inl A) T = e := by
  have h := SliceDatum.isInvertible_line hr.hasRegularLines (.inl A)
  have h2 := hS _ _ (hG h (hA.trans (min_le_left _ _))) (norm_map_sub_sub_le (C.arrowCongr C)
    (hb.trans (min_le_right _ _)) (hA.trans (min_le_right _ _)))
  obtain ⟨S', hS', iS', hS''⟩ := h2
  have h3 := exists_carried_eq (N := c.datum) (β := c.datum.limitTerm A.2.smooth) h C
    (ε := -1) (by norm_num) (β₀ := b.1) (S := S') hS' iS'
  obtain ⟨T, hT, iT, hTS⟩ := h3
  exact ⟨_, b, h, T, hb.trans (min_le_left _ _), hT, iT,
    le_of_eq_of_le (congrArg (‖· - S‖) hTS) hS'', rfl⟩

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

variable {P} in
/-- Let `S` be an operator on paths over the slice at the time `t` which leads from the complex
linear limit `y` to a monopole.  The monopole `A` of the changed datum `c` has the sign `e` of an
operator near `S` which leads from a complex linear limit near `y` to `A`. -/
def HasNearSign {t : ℝ} (y : (P.datum t).ZeroTerm) {p q : ℕ}
    (S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)) (δ : ℝ) {s : ℝ}
    {c : (P.datum s).Change} (hr : c.datum.IsRegular) (d : c.datum.OrientationData)
    (A : c.datum.Monopole) (e : ℤ) : Prop :=
  let C : Completion (SmoothSection c.datum.pairs) ≃L[ℝ]
    Completion (SmoothSection (P.datum t).pairs) := P.sliceChange s t
  ∃ (b : c.datum.ComplexTerm)
    (h : (c.datum.line (.const ℝ (c.datum.limitTerm A.2.smooth))).IsInvertible)
    (T : c.datum.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 c.datum.metric.cylinder.volume × (Fin q → ℝ)),
    ‖C.arrowCongr C b.1 - y‖ ≤ δ ∧
    corner T ∈ c.datum.lines (-1) (by norm_num) b.1 (c.datum.limitTerm A.2.smooth) ∧
    T.IsInvertible ∧ ‖carried ((SliceDatum.jetPaths h).trans (pathEquiv C))
      (c.datum.valuePaths.trans (pathEquiv C)) T - S‖ ≤ δ ∧
    (hr.counted d).normalSigns.line (.inr b) (.inl A) T = e

private theorem fieldNorm_datum [MeasurableSpace Y] [BorelSpace Y] (t : ℝ) (k : ℕ)
    (x : MonopoleFloer.Field Y) : fieldNorm (P.datum t).frame k x = fieldNorm (P.frame t) k x := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  rfl

/-- **Near signs exist** for monopoles near `x`. -/
theorem exists_hasNearSign [MeasurableSpace Y] [BorelSpace Y] (t : ℝ) {x : MonopoleFloer.Field Y}
    (hx : (P.datum t).IsNondegenerate x) (y : (P.datum t).ComplexTerm) {p q : ℕ}
    {S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenOperators (-1) ((P.datum t).green ((P.datum t).limitTerm hx.1.smooth))
      (y.1 - (P.datum t).limitTerm hx.1.smooth) 0) (iS : S.IsInvertible) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {s}, |s - t| ≤ δ → ∀ {q}, (P.datum s).TendsToForm q (P.form s) → ∀ᶠ n in atTop,
      ∀ {c : (P.datum s).Change}, c.perturbation = q n → ∀ (hr : c.datum.IsRegular) d
        (A : c.datum.Monopole), fieldNorm (P.frame t) 7 (P.transfer s t A.1 - x) ≤ δ →
          ∃ e, HasNearSign y.1 S ε hr d A e := by
  have h0 := exists_forall_of_eventually
    (eventually_exists_corner_mem_greenOperators (by norm_num) hS iS hε)
  obtain ⟨r, hr, h0⟩ := h0
  have h1 := P.exists_norm_green_sub_le hx.isInvertible_line hr
  obtain ⟨ρ, hρ, h1⟩ := h1
  have h2 := P.exists_norm_arrowCongr_limitTerm_sub_le t hx.1.smooth (lt_min hρ (half_pos hr))
  obtain ⟨δ, hδ, h2⟩ := h2
  have h3 := Metric.nhds_basis_closedBall.eventually_iff.1
    (h1.and (P.exists_complexTerm_near t y (lt_min hε (half_pos hr))))
  obtain ⟨δ', hδ', h3⟩ := h3
  refine ⟨min δ δ', lt_min hδ hδ', fun {s} hs {q} hq =>
    (h2 (hs.trans (min_le_left _ _)) hq).mono fun n hn c hc hr d A hA => ?_⟩
  have h4 := h3 (x := s) (hs.trans (min_le_right _ _))
  obtain ⟨h4, b, hb⟩ := h4
  exact exists_near_sign h0 (P.sliceChange s t) b hb h4 hr d A (hn hc A.2.smooth
    (le_of_eq_of_le (P.fieldNorm_datum t 7 _) (hA.trans (min_le_left _ _))))

end DataPath

end FurtherProofs.MonopoleKnot
