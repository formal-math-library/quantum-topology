/-
Short steps over one metric.
-/
import Canon.Lemmas.MonopoleFloer.Lines.EquivalentSteps
import Canon.Lemmas.MonopoleFloer.Lines.NormalTurns
import Canon.Lemmas.MonopoleFloer.Lines.RegionMaps

/-!
# Short steps over one metric

If the metric does not move, a short step between late data is a line on the still cylinder.  So
its continuation map counts the solutions of one equation there, in the region of all fields.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.map_eq_clockEntries`: continuation maps
  count in the region of all fields.
* `FurtherProofs.MonopoleKnot.DataPath.IsStepCount.exists_isRegionMap`: the equation of a step.
* `FurtherProofs.MonopoleKnot.DataPath.AreForms.exists_forall_isLabelledStep`: **late data over
  near one-forms** are joined by a labelled step that counts the solutions of one equation.
-/

open Filter MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The continuation map counts the monopoles in the region of all fields. -/
theorem SpincBundle.Continuation.map_eq_clockEntries {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [SigmaCompactSpace M] {T : InstantonKnot.MetricFrame I M 4} {S : SpincBundle T}
    {N N' : CountedDatum} (V : S.Continuation N N') {P : S.Family Unit} (hP : P.IsCylindrical V) :
    V.map hP = AdmissibleFloer.mapOfMatrix (V.clockEntries hP (fun _ => ()) fun _ => -1) := by
  refine congrArg AdmissibleFloer.mapOfMatrix (funext₂ fun g g' => ?_)
  have h (z : Unit × (M → PairSpace)) : z.1 ∈ univ ↔ (-1 : ℝ) < 0 := by simp
  simp only [entries, clockEntries, Ends.SignSystem.number, h]

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {w : ℝ → Y → Fin 3 → ℝ} {hw : P.AreForms s w} {u u' : ℝ}

/-- **Short steps over one metric** count the solutions of one equation on the still cylinder. -/
theorem IsStepCount.exists_isRegionMap [MeasurableSpace Y] [BorelSpace Y] {t ε : ℝ}
    {X X' : (P.datum s).LabelledDatum lab a} {F}
    (h : hw.toPath.IsStepCount t ε (X.on hw u).isRegular (X.on hw u).orientation
      (X'.on hw u').isRegular (X'.on hw u').orientation F) :
    ∃ ζ, IsSmallForm (P.frame s) ε ![-1, 0] ζ ∧
      IsRegionMap X X' (linePerturbation (fun t => w ((TimeLine.step u u').toFun t)) ζ 22
        X.perturbation X'.perturbation) (fun _ => -1) F := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  obtain ⟨η, ζ, Q, hQ, hη, hζ, hQ1, hQt, rfl⟩ := h
  let W : (P.still s).Continuation X.counted X'.counted :=
    ((hw.toPath.toLine (.step u u')).change (X.on hw u).toChange (X'.on hw u').toChange).ends
  refine ⟨ζ, hζ, 21, 21, W, Q, ⟨hQ.of_withLimits (by norm_num) hQ.hasRegularEnds fun x => ⟨x, rfl⟩,
    (P.still s).theory.isCondition_of_contDiff (f := fun _ => (-1 : ℝ)) contDiff_const,
    ⟨-2, fun _ => by norm_num⟩, fun x z hz => ?_⟩, η,
    ⟨fun {p} _ => Prod.ext (show p.1 + -1 * 20 + -1 * 1 = p.1 - 21 by ring) rfl,
      fun {p} _ => Prod.ext (show p.1 + 1 * 20 + 1 * 1 = p.1 + 21 by ring) rfl⟩,
    hη, ⟨hQ1, fun v => (hQt v).trans ?_⟩, ?_⟩
  · have h1 : (-1 : ℝ) = 0 := hz.1.3
    norm_num at h1
  · have h1 : (TimeLine.step u u').toFun (-22) = u := (TimeLine.step u u').eq_left _ (by
      norm_num [TimeLine.step])
    have h2 : (TimeLine.step u u').toFun 22 = u' := (TimeLine.step u u').eq_right _ (by
      norm_num [TimeLine.step])
    have h3 (x y z : MonopoleFloer.Field Y) : x + y + z = x + z + y := add_right_comm x y z
    refine congrArg (P.datum s).pathEquiv (Prod.ext rfl (funext fun t => ?_))
    simp only [stepPerturbation, linePerturbation, h1, h2, show -22 - t = -t - 22 by ring]
    exact (h3 _ _ _).trans (congrArg (fun x : MonopoleFloer.Field Y => x + _)
      (Prod.ext rfl (add_zero 0)))
  · exact congrArg (η • ·) (W.map_eq_clockEntries (P := Q) hQ.hasRegularEnds.toIsCylindrical)

/-- One of the data with other one-forms as a datum at the time `s`. -/
private def off (X : (hw.toPath.datum u).LabelledDatum lab a) :
    (P.datum s).LabelledDatum lab a where
  perturbation := X.perturbation
  isTame := X.isTame
  allowed := X.allowed
  gaugeField_mem := X.gaugeField_mem
  isAdmissible := X.isAdmissible
  isRegular := X.isRegular
  orientation := X.orientation
  point := X.point
  cut := X.cut
  label := X.label
  degree := X.degree
  hasClusters := X.hasClusters
  mem_allowed := X.mem_allowed

private theorem isRestriction_off {Z : (hw.toPath.datum u).LabelledDatum lab a}
    {X : (P.datum s).LabelledDatum lab a} {E} (hE : Z.IsRestriction (X.on hw u) E) :
    (off Z).IsRestriction X E := by
  obtain ⟨⟨S, hS, hr, l, deg, hc, hm, hX⟩, hE⟩ := hE
  exact ⟨⟨S, hS, hr, l, deg, hc, hm, congrArg off hX⟩, hE⟩

private theorem toChange_on {X : (P.datum s).LabelledDatum lab a} {α : ℝ}
    (hX : X.toChange = (P.datum s).lowChange X.isTame α) :
    (X.on hw u).toChange = (hw.toPath.datum u).lowChange (X.on hw u).isTame α :=
  congrArg (fun c : (P.datum s).Change => (⟨c.perturbation, c.isTame, c.allowed, c.gaugeField_mem⟩ :
    (hw.toPath.datum u).Change)) hX

private theorem toChange_off {Z : (hw.toPath.datum u).LabelledDatum lab a} {α : ℝ}
    (hZ : Z.toChange = (hw.toPath.datum u).lowChange Z.isTame α) :
    (off Z).toChange = (P.datum s).lowChange (off Z).isTame α :=
  congrArg (fun c : (hw.toPath.datum u).Change => (⟨c.perturbation, c.isTame, c.allowed,
    c.gaugeField_mem⟩ : (P.datum s).Change)) hZ

/-- **Late data over near one-forms** are joined by a labelled step.  Its map counts the solutions
of one equation on the still cylinder. -/
theorem AreForms.exists_forall_isLabelledStep [MeasurableSpace Y] [BorelSpace Y]
    (hw : P.AreForms s w) {κ γ η E i : ℝ} {b : ℝ → ℝ}
    (h : hw.toPath.HasClusters (Icc 0 1) lab a κ b γ η E i) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ →
      |u' - u₀| ≤ δ → ∀ {X X' : ℕ → (P.datum s).LabelledDatum lab a},
      (P.datum s).TendsToForm (fun n => (X n).perturbation) (w u) →
      (P.datum s).TendsToForm (fun n => (X' n).perturbation) (w u') →
      (∀ n, (X n).toChange = (P.datum s).lowChange (X n).isTame i) → ∀ᶠ n in atTop,
        ∀ {ε : ℝ}, 0 < ε → ∃ (Z : (P.datum s).LabelledDatum lab a) (E : _) (G : _) (ζ : _),
          Z.IsRestriction (X' n) E ∧ Z.toChange = (P.datum s).lowChange Z.isTame (2 * i) ∧
          IsSmallForm (P.frame s) ε ![-1, 0] ζ ∧
          IsRegionMap (X n) Z (linePerturbation (fun t => w ((TimeLine.step u u').toFun t)) ζ 22
            (X n).perturbation Z.perturbation) (fun _ => -1) G ∧
          hw.toPath.IsLabelledStep ρ i (2 * i) ((X n).on hw u) ((X' n).on hw u') (E ∘ₗ G) ∧
          (X n).IsEquiv (X' n) (E ∘ₗ G) := by
  have hi := h.pos
  obtain ⟨δ, hδ, h1⟩ := h.exists_forall_isEquiv hu₀ hρ
  refine ⟨δ, hδ, fun u hu u' hu' huδ hu'δ {X X'} hX hX' hX₀ => ?_⟩
  filter_upwards [h1 u hu u' hu' huδ hu'δ hX hX',
    h.eventually_exists_isRestriction (α := 2 * i) hu' hX' ⟨by linarith, by linarith⟩]
    with n h1 h2 ε hε
  obtain ⟨Z, E, hE, hZ, hZ'⟩ := h2 ((X' n).on hw u') rfl
  obtain ⟨G, hG, hGc, hGe⟩ := h1 ((X n).on hw u) Z rfl
    (congrArg SliceDatum.Change.perturbation hZ) (toChange_on (hX₀ n)) hZ' hε
  obtain ⟨ζ, hζ, hGζ⟩ := IsStepCount.exists_isRegionMap (hw := hw) (X := X n) (X' := off Z) hGc
  exact ⟨off Z, E, G, ζ, isRestriction_off hE, toChange_off hZ', hζ, hGζ, ⟨(X n).on hw u, Z, .id, G,
    E, SliceDatum.LabelledDatum.isRestriction_id _, hE, toChange_on (hX₀ n), hZ, hG, rfl⟩,
      hE.isEquiv.comp hGe⟩

end DataPath

end FurtherProofs.MonopoleKnot
