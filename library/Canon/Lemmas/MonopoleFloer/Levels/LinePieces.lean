/-
The ends of a moving cylinder are cut like paths of pairs over one slice.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineFamily
import Canon.Lemmas.MonopoleFloer.Levels.SliceChange
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GreenSigns

/-!
# Pairs over a moving cylinder as paths

Let the metric of a cylinder move near one time.  Then pairs over the cylinder are paths of pairs
over the slice at this time.  If an end is cut off, they are cut like paths.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.linePaths`: pairs over the moving cylinder as paths.
* `FurtherProofs.MonopoleKnot.DataPath.endChange`: pairs over the slices of the two ends.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.isCarried_linePaths`: **the ends are cut like paths.**
-/

open scoped ContDiff Manifold NNReal
open Filter MeasureTheory Set UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {n : ℕ} {T T' : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {δ : ℝ≥0}

/-- Sections of near bundles are the same functions. -/
private theorem IsNear.isCarriedAlong (h : IsNear F F' δ) : IsCarriedAlong h.jetEquiv.symm
    (h.lpEquiv W).symm id (fun _ => .id ℝ V) fun _ => .id ℝ W := by
  have h0 : T.volume ≪ T'.volume := Measure.absolutelyContinuous_of_le_smul h.volume_ge
  refine ⟨tendsto_id'.2 h0.ae_le, fun u => ?_, h.coeFn_lpEquiv_symm⟩
  have h1 := h.coeFn_jetEquiv (h.jetEquiv.symm u)
  rw [h.jetEquiv.apply_symm_apply] at h1
  exact h0.ae_le h1.symm

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s s' t : ℝ}

/-- Pairs over the cylinders at all times. -/
private theorem exists_isNear_datum (s t : ℝ) :
    ∃ δ, (P.datum s).spinc.pairs.IsNear (P.datum t).spinc.pairs δ := by
  refine isPreconnected_univ.induction₂
    (fun s t => ∃ δ, (P.datum s).spinc.pairs.IsNear (P.datum t).spinc.pairs δ) (fun s _ => ?_)
      (fun r s t _ _ _ h h' => ?_) (fun s t _ _ h => ?_) (mem_univ s) (mem_univ t)
  · rw [nhdsWithin_univ]
    exact (P.eventually_isNear s one_pos).mono fun t h => ⟨1, h⟩
  · obtain ⟨δ, h⟩ := h
    obtain ⟨δ', h'⟩ := h'
    exact ⟨_, h.trans h'⟩
  · obtain ⟨δ, h⟩ := h
    exact ⟨δ, h.symm⟩

/-- **Pairs over the cylinders** at two times are the same paths. -/
private theorem valuePaths_symm_lpEquiv {c : (P.datum s).Change} {δ : ℝ≥0}
    (h : (P.datum t).spinc.pairs.IsNear (P.datum s).spinc.pairs δ)
    {A : Completion (SmoothSection c.datum.pairs) ≃L[ℝ]
      Completion (SmoothSection (P.datum t).pairs)} (hA : A = P.sliceChange s t)
    (f : Lp PairSpace 2 c.datum.metric.cylinder.volume) :
    (P.datum t).valuePaths ((h.lpEquiv PairSpace).symm f) =
      (c.datum.valuePaths.trans (pathEquiv A)) f := by
  subst hA
  have hc := P.isNear_cylinder h.symm
  have h1 : h.symm.lpEquiv PairSpace f = (h.lpEquiv PairSpace).symm f :=
    Lp.ext ((h.symm.coeFn_lpEquiv f).trans (h.coeFn_lpEquiv_symm f).symm)
  have h2 := MetricBundle.IsNear.compLpL_lpEquiv h.symm hc
    slicePair.toContinuousLinearEquiv.toContinuousLinearMap f
  rw [h1] at h2
  exact (congrArg (P.datum t).pairs.sliceEquiv h2).trans
    ((P.exists_isNear_pairs s t).choose_spec.sliceEquiv_lpEquiv hc _)

variable {L : TimeLine s s'} {δ : ℝ≥0}

/-- Pairs over the moving cylinder as paths of pairs over the slice at the time `t`. -/
def linePaths (h : (P.datum t).spinc.pairs.IsNear (P.line L).pairs δ) :
    Lp PairSpace 2 (P.lineFrame L).volume ≃L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) :=
  let b : Lp PairSpace 2 (P.lineFrame L).volume ≃L[ℝ]
    Lp PairSpace 2 (P.datum t).metric.cylinder.volume := (h.lpEquiv PairSpace).symm
  b.trans (P.datum t).valuePaths

/-- Pairs over the slices of the two ends as pairs over the slice at the time `t`. -/
def endChange (c : (P.datum s).Change) (c' : (P.datum s').Change) (t : ℝ) :
    ∀ k, Completion (SmoothSection
      ((Sum.elim (fun _ : Unit => c.datum) fun _ : Unit => c'.datum) k).pairs) ≃L[ℝ]
        Completion (SmoothSection (P.datum t).pairs)
  | .inl _ => P.sliceChange s t
  | .inr _ => P.sliceChange s' t

/-- The end after the moving cylinder is cut like paths. -/
private theorem isCarried_after {c : (P.datum s).Change} {c' : (P.datum s').Change}
    (W : (P.line L).Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum) {R : ℝ}
    (hr : ∀ p : ℝ × Y, 0 < p.1 → W.map (.inr ()) p = (p.1 + R, p.2))
    (h : (P.datum t).spinc.pairs.IsNear (P.line L).pairs δ) (r : Ioi (0 : ℝ)) :
    (W.pieces (.inr ()) r).values.IsCarried
      (timePieces (W.sign_mul_self (.inr ())) (-(3 + R) / 2) r) (linePaths h) (linePaths h)
      ((linePaths h).prodCongr (c'.datum.valuePaths.trans (pathEquiv (P.sliceChange s' t))))
      ((linePaths h).prodCongr (c'.datum.valuePaths.trans (pathEquiv (P.sliceChange s' t)))) := by
  let b : Lp PairSpace 2 (P.lineFrame L).volume ≃L[ℝ]
    Lp PairSpace 2 (P.datum t).metric.cylinder.volume := (h.lpEquiv PairSpace).symm
  let a : (P.line L).pairs.jets ≃L[ℝ] (P.datum t).spinc.pairs.jets := h.jetEquiv.symm
  have ha : IsCarriedAlong a b (OpenPartialHomeomorph.refl (ℝ × Y)) (fun _ => .id ℝ PairSpace)
    fun _ => .id ℝ PairSpace := h.isCarriedAlong
  obtain ⟨δ₁, h₁⟩ := exists_isNear_datum (P := P) t s'
  exact W.isCarried_values (k := .inr ()) (D := P.datum t) (j := .refl _) rfl rfl (s := id)
    Function.surjective_id (c := R) (fun p hp => (hr p ((one_mul p.1).symm ▸ hp)).trans
      (Prod.ext (congrArg (p.1 + ·) (one_mul R).symm) rfl)) ha h₁.isCarriedAlong
    (e := c'.datum.valuePaths.trans (pathEquiv (P.sliceChange s' t)))
      (valuePaths_symm_lpEquiv h₁ rfl) r

/-- **The ends of the moving cylinder** are cut like paths. -/
theorem isCarried_linePaths {c : (P.datum s).Change} {c' : (P.datum s').Change}
    (W : (P.line L).Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum) {R : ℝ}
    (hl : ∀ p : ℝ × Y, p.1 < 0 → W.map (.inl ()) p = (p.1 - R, p.2))
    (hr : ∀ p : ℝ × Y, 0 < p.1 → W.map (.inr ()) p = (p.1 + R, p.2))
    (h : (P.datum t).spinc.pairs.IsNear (P.line L).pairs δ) (k : Unit ⊕ Unit) (r : Ioi (0 : ℝ)) :
    (W.pieces k r).values.IsCarried
      (timePieces (W.sign_mul_self k) (-(3 + R) / 2) r) (linePaths h) (linePaths h)
      ((linePaths h).prodCongr (((Sum.elim (fun _ : Unit => c.datum) fun _ : Unit =>
        c'.datum) k).valuePaths.trans (pathEquiv (endChange c c' t k))))
      ((linePaths h).prodCongr (((Sum.elim (fun _ : Unit => c.datum) fun _ : Unit =>
        c'.datum) k).valuePaths.trans (pathEquiv (endChange c c' t k)))) := by
  let b : Lp PairSpace 2 (P.lineFrame L).volume ≃L[ℝ]
    Lp PairSpace 2 (P.datum t).metric.cylinder.volume := (h.lpEquiv PairSpace).symm
  let a : (P.line L).pairs.jets ≃L[ℝ] (P.datum t).spinc.pairs.jets := h.jetEquiv.symm
  have ha : IsCarriedAlong a b (OpenPartialHomeomorph.refl (ℝ × Y)) (fun _ => .id ℝ PairSpace)
    fun _ => .id ℝ PairSpace := h.isCarriedAlong
  rcases k with ⟨⟩ | ⟨⟩
  · obtain ⟨δ₀, h₀⟩ := exists_isNear_datum (P := P) t s
    refine W.isCarried_values (k := .inl ()) (D := P.datum t) (j := .refl _) rfl rfl (s := id)
      Function.surjective_id (c := R) (fun p hp => (hl p ?_).trans (Prod.ext ?_ rfl)) ha
        h₀.isCarriedAlong (e := c.datum.valuePaths.trans (pathEquiv (endChange c c' t (.inl ()))))
          (valuePaths_symm_lpEquiv h₀ rfl) r
    · exact neg_pos.1 ((neg_one_mul p.1).symm ▸ hp)
    · show p.1 - R = p.1 + -1 * R
      ring
  · exact isCarried_after W hr h r

end FurtherProofs.MonopoleKnot.DataPath
