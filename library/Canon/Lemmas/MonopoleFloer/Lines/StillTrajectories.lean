/-
Solutions of monopole equations on still cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ConstantFrames
import Canon.Lemmas.MonopoleFloer.Lines.StillCylinders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.AddForm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Persistence

/-!
# Monopoles on still cylinders as trajectories

The ends of a still cylinder may begin at any times.  Solutions of the equations for a path of
perturbations of the slice are trajectories, in some gauge.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasTimes.isShift`: the ends begin at other times.
* `FurtherProofs.MonopoleKnot.DataPath.hasRegularSlices_still`: families with regular slices.
* `FurtherProofs.MonopoleKnot.DataPath.HasTimes.exists_isFlowOn`,
  `FurtherProofs.MonopoleKnot.DataPath.HasTimes.exists_isFlowOn_of_mem_solutions`: the
  trajectories.
* `FurtherProofs.MonopoleKnot.DataPath.IsEquationOf.addForm`: one more self-dual form.
-/

open Filter Manifold Module MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {X X' : (P.datum s).LabelledDatum lab a} {W W' : (P.still s).Continuation X.counted X'.counted}
  {r r' t t' : ℝ}

/-- **The ends of a still cylinder** are shifts of each other. -/
theorem HasTimes.isShift (hW : HasTimes W r r') (hW' : HasTimes W' t t') :
    SpincBundle.Ends.IsShift W W' := by
  refine ⟨Sum.elim (fun _ => t - r) fun _ => t' - r', |t - r| + |t' - r'|, ?_⟩
  have h1 := abs_le.1 (le_refl |t - r|)
  have h2 := abs_le.1 (le_refl |t' - r'|)
  rintro (⟨⟩ | ⟨⟩) p hp
  · change _ < -1 * p.1 at hp
    refine (hW'.map_inl (by linarith)).trans (Eq.trans ?_ (hW.map_inl (p := (p.1 + -1 * (t - r),
      p.2)) (show p.1 + -1 * (t - r) < 0 by linarith)).symm)
    exact Prod.ext (show p.1 - t = p.1 + -1 * (t - r) - r by ring) rfl
  · change _ < 1 * p.1 at hp
    refine (hW'.map_inr (by linarith)).trans (Eq.trans ?_ (hW.map_inr (p := (p.1 + 1 * (t' - r'),
      p.2)) (show 0 < p.1 + 1 * (t' - r') by linarith)).symm)
    exact Prod.ext (show p.1 + t' = p.1 + 1 * (t' - r') + r' by ring) rfl

/-- **Cylindrical families on a still cylinder** have regular slices. -/
theorem hasRegularSlices_still {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {F : (P.still s).Family L} (hF : F.IsCylindrical W) : F.HasRegularSlices W fun _ _ => () where
  toIsCylindrical := hF
  isRegular := SpincBundle.Continuation.isRegular_slices
  exists_lt_time t U hU hU' := by
    obtain rfl := hU.eq_univ hU'
    have h : ((|t| + 1, Classical.arbitrary Y) : ℝ × Y) ∈ (W.toEnds.map (.inr ())).source :=
      (W.toEnds.mem_source_map (.inr ()) _).2 (by
        show 0 < 1 * (|t| + 1)
        positivity)
    refine ⟨_, mem_univ _, lt_of_lt_of_eq ?_ (W.toEnds.isEndSystem.apply_map (.inr ()) _ h).symm⟩
    show t < 1 * (|t| + 1)
    linarith [le_abs_self t]
  isCondition := (P.still s).theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const

/-- **Solutions on a still cylinder** with given limits are trajectories, in some gauge.  The
degree falls by the dimension. -/
theorem HasTimes.exists_isFlowOn (hW : HasTimes W r r') {F : (P.still s).Family Unit}
    (hFW : F.IsCylindrical W) {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hF : IsEquationOf F () p) {g : X.toChange.datum.CriticalClass}
    {g' : X'.toChange.datum.CriticalClass} {v : ℝ × Y → PairSpace}
    (hv : v ∈ withLimits (SpincBundle.Ends.toEnd W) (SpincBundle.Continuation.limits g g'))
    (hv' : (F.problem fun _ _ => ()).IsSolution ((), v)) {x : MonopoleFloer.Field Y}
    (hx : g.IsRepresentedBy x) :
    ∃ z y, IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field p univ z ∧
      TendsToField (P.datum s).frame atBot z x ∧ TendsToField (P.datum s).frame atTop z y ∧
      g'.IsRepresentedBy y ∧
      (P.still s).theory.IsGaugeEquivalent v ((P.datum s).pathEquiv (0, z)) ∧
      ∀ {j k : ℤ}, (F.problem fun _ _ => ()).HasDimension ((), v) (-j) →
        X.toChange.datum.HasDegree x k → X'.toChange.datum.HasDegree y (k + j) := by
  have h1 : HasTimes (((P.restPath s).toLine (.rest le_rfl)).change (P.onPath _ _ X.toChange)
      (P.onPath _ _ X'.toChange)).cylinders 1 1 :=
    ⟨fun {p} _ => Prod.ext (show p.1 + -1 * 1 = p.1 - 1 by ring) rfl,
      fun {p} _ => Prod.ext (show p.1 + 1 * 1 = p.1 + 1 by ring) rfl⟩
  exact exists_isFlowOn_of_isShift (P := P.restPath s) (L := .rest le_rfl)
    (c := P.onPath _ _ X.toChange) (c' := P.onPath _ _ X'.toChange) (W := W) (fun _ => rfl)
    (h1.isShift hW) hF.metric_eq_one hFW (p := p) (fun v _ => hF.term_eq v) hv hv' hx

/-- Solutions for one parameter of a family with given limits are trajectories, in some gauge. -/
theorem HasTimes.exists_isFlowOn_of_mem_solutions (hW : HasTimes W r r') {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {F : (P.still s).Family L}
    (hF : F.HasRegularSlices W fun _ _ => ()) {l : L}
    {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsEquationOf F l p)
    {g : X.toChange.datum.CriticalClass} {g' : X'.toChange.datum.CriticalClass} {d : ℤ}
    {v : ℝ × Y → PairSpace} (hv : (l, v) ∈ (F.problem fun _ _ => ()).solutions
      (SpincBundle.Ends.ofDimension W (F.problem fun _ _ => ())
        (SpincBundle.Continuation.limits g g') d))
    {x : MonopoleFloer.Field Y} (hx : g.IsRepresentedBy x) :
    ∃ z y, IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field p univ z ∧
      TendsToField (P.datum s).frame atBot z x ∧ TendsToField (P.datum s).frame atTop z y ∧
      g'.IsRepresentedBy y ∧
      (P.still s).theory.IsGaugeEquivalent v ((P.datum s).pathEquiv (0, z)) ∧
      ∀ k, X.toChange.datum.HasDegree x k →
        X'.toChange.datum.HasDegree y (k + (finrank ℝ L - d)) := by
  have hC := (P.still s).theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have h1 := hF.comp (f := fun _ : Unit => l) contDiff_const hC
  have h2 := SpincBundle.Ends.mem_solutions_of_agreesAt (d' := d - finrank ℝ L) hF h1
    (F.agreesAt_comp contDiff_const ()).symm hv (by simp [finrank_zero_of_subsingleton])
  obtain ⟨z, y, h3, h4, h5, h6, h7, h8⟩ := hW.exists_isFlowOn h1.toIsCylindrical
    ⟨hp.metric_eq_one, hp.term_eq⟩ h2.2.1 h2.1 hx
  exact ⟨z, y, h3, h4, h5, h6, h7, fun k => h8 (by rw [neg_sub]; exact h2.2.2)⟩

/-- One more self-dual form is one more one-form on the slices. -/
theorem IsEquationOf.addForm {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {F : (P.still s).Family L} {l : L} {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hF : IsEquationOf F l p) {c : L → ℝ} (hc : ContDiff ℝ ∞ c) {w : ℝ → Y → Fin 3 → ℝ}
    (hw : (P.still s).IsForm ((P.datum s).pathEquiv (0, fun t => (w t, 0)))) :
    IsEquationOf (F.addForm hc hw) l fun t x => p t x + (c l • w t, 0) where
  metric_eq_one := hF.metric_eq_one
  term_eq v := by
    let f : (ℝ → MonopoleFloer.Field Y) →ₗ[ℝ] ℝ × Y → PairSpace :=
      (P.datum s).pathLinear.toLinearMap ∘ₗ .inr ℝ _ _
    funext x
    let ζ (t : ℝ) : MonopoleFloer.Field Y := (w t, 0)
    refine (F.addForm_term hc hw l v x).trans ((congrArg₂ (· + ·) (congrFun (hF.term_eq v) x)
      (congrFun (map_smul f (c l) ζ) x).symm).trans ((congrFun (map_add f _ (c l • ζ)) x).symm.trans
        (congrArg (f · x) (funext fun t => ?_))))
    exact congrArg (p t _ + ·) (Prod.ext rfl (smul_zero _))

end FurtherProofs.MonopoleKnot.DataPath
