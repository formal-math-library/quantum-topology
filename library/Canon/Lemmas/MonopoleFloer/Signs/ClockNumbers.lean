/-
The sign of the only monopole with a clock on a four-manifold that is a cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Levels.IdentifiedOperators
import Canon.Lemmas.MonopoleFloer.Signs.FixedMetric
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.OneSolution

/-!
# The number of monopoles with a clock

A four-manifold leads from one change of a datum to another one, and is identified with the cylinder
of this datum.  If there is only one monopole with a given clock, then the number of monopoles is
the sign of the linearised equations on the cylinder.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsComplexSign.clockEntries_eq`
-/

open MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {D : SliceDatum}
  {j : OpenPartialHomeomorph (ℝ × D.Slice) M} (hj : D.spinc.plus.IsIdentification S.plus j)
  (hs : j.source = univ) (ht : j.target = univ)
  {c c' : D.Change} {hc : c.datum.IsRegular} {hc' : c'.datum.IsRegular}
  {d : c.datum.OrientationData} {d' : c'.datum.OrientationData}
  {W : S.Continuation (hc.counted d) (hc'.counted d')} {r r' : ℝ}
  (hl : ∀ p, 0 < -1 * p.1 → W.toEnds.map (.inl ()) p = j (p.1 + -1 * r, p.2))
  (hr : ∀ p, 0 < 1 * p.1 → W.toEnds.map (.inr ()) p = j (p.1 + 1 * r', p.2))
  {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hρ : D.IsLimitLine ρ) {e : c.datum.Label → ℤ} {e' : c'.datum.Label → ℤ}
  (he : c.IsLimitSign hc.hasRegularLines ρ (hc.counted d).normalSigns.line e)
  (he' : c'.IsLimitSign hc'.hasRegularLines ρ (hc'.counted d').normalSigns.line e') {η : ℤˣ}
  (hη : W.IsComplexSign η)

include hl hr hρ he he' hη in
/-- **The number of monopoles with a clock**, if there is only one. -/
theorem IsComplexSign.clockEntries_eq {Φ Φ' : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [FiniteDimensional ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ']
    {Λ : Φ ≃L[ℝ] Φ'} {P : S.Family Unit} (hP : P.IsCylindrical W) (hP1 : P.metric () = 1)
    {x : c.datum.Monopole} {y : c'.datum.Monopole} {g : c.datum.CriticalClass}
    (hx : g.IsRepresentedBy x.1) {g' : c'.datum.CriticalClass} (hy : g'.IsRepresentedBy y.1)
    {h : (M → PairSpace) → Φ} (hh : S.theory.IsCondition fun _ : Unit => h)
    {b : (M → PairSpace) → ℝ} {u : M → PairSpace}
    (hu : P.IsOnlySolution (withLimits (Ends.toEnd W) (limits (N := hc.counted d)
      (N' := hc'.counted d') g g')) (fun v => Λ (h v)) b u)
    (hu' : u ∈ W.near (monopoles (N := hc.counted d) (N' := hc'.counted d') x y))
    {K : Unit × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hK : (P.problem fun _ => h).IsLinearization ((), u) K)
    (hK' : corner (bordered (identifiedOperator hj hs ht K)) ∈ D.lines (-1) (by norm_num)
      (SliceDatum.Label.term (N := c'.datum) (.inl y))
      (SliceDatum.Label.term (N := c.datum) (.inl x))) :
    W.clockEntries hP (fun v => Λ (h v)) b g g' = basisSign Λ *
      (η * (e (.inl x) * e' (.inl y)) * ρ (c'.toLimit hc'.hasRegularLines (.inl y))
        (c.toLimit hc.hasRegularLines (.inl x)) (bordered (identifiedOperator hj hs ht K))) := by
  obtain rfl := x.isRepresentedBy.eq hx
  obtain rfl := y.isRepresentedBy.eq hy
  have h1 : limits (N := hc.counted d) (N' := hc'.counted d') x.toClass y.toClass = fun k =>
      (monopoles (N := hc.counted d) (N' := hc'.counted d') x y k).toClass :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have h2 : (P.problem fun _ => h).IsRegular ((), u) :=
    (Problem.isRegular_change_iff (P := P.problem fun _ => h) (z := ((), u)) (.refl ℝ Unit) Λ).1
      hu.isRegular
  have h3 := hη.sgn_clock_eq (isIdentification_pairs hj) hs ht hl hr hρ he he' hP hP1
    ⟨⟨hu.isSolution.isField, hu.isSolution.equation_eq_zero, rfl⟩, hu'⟩ h2 hK' fun J => by
      rw [hK.linearization_eq, identifiedOperator_jetEquiv, LinearIsometryEquiv.symm_apply_apply]
      rfl
  rw [← h1] at h3
  exact (clockEntries_eq_sgn (hh.comp (f := fun y => Λ y.2) (by fun_prop)) hu).trans
    (hu.sgn_comp.trans (congrArg _ h3))

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
