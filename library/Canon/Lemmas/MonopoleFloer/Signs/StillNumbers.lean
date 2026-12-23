/-
The numbers of monopoles on a still cylinder.
-/
import Canon.Lemmas.MonopoleFloer.Lines.StillCylinders
import Canon.Lemmas.MonopoleFloer.Signs.FewerPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Multiple
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ClockEntries
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.FieldTerms

/-!
# Numbers of monopoles on a still cylinder

The ends of a cylinder may begin at any times.  The numbers of monopoles between two data do not
depend on these times, if they are counted with the complex orientations at complex linear limits.
They depend on the equations for fields only, and not on the allowed pairs of the data.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsComplexSign.smul_clockEntries_eq`: two
  choices of the ends.
* `FurtherProofs.MonopoleKnot.DataPath.HasTimes.smul_clockEntries_eq`: **the numbers of monopoles
  on a still cylinder**.
* `FurtherProofs.MonopoleKnot.DataPath.HasTimes.smul_clockEntries_eq_of_isVariant`: the same for
  data which differ by their allowed pairs.
-/

open Filter Finsupp Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

private theorem smul_eq_smul {η η' : ℤˣ} {s s' a a' b k : ℤ} (h : s * a = s' * a') (ha : a * a = 1)
    (ha' : a' * a' = 1) (hb : a = η * b * k) (hb' : a' = η' * b * k) : η * s = η' * s' := by
  have h1 := Int.units_coe_mul_self η
  have h2 := Int.units_coe_mul_self η'
  linear_combination (-η * s) * ha + η * a * h + η * a' * s' * hb + a' * s' * b * k * h1 -
    a' * s' * b * k * h2 - η' * s' * a' * hb' + η' * s' * ha'

namespace SpincBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T}

section Equations

variable {P P' : S.Family Unit} (hm : P'.metric () = P.metric ())
  (h : ∀ v, S.theory.IsField v → P.term () v = P'.term () v)

include hm h

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
private theorem equation_eq {v : M → PairSpace} (hv : S.theory.IsField v) :
    (P'.problem fun _ _ => ()).equation ((), v) = (P.problem fun _ _ => ()).equation ((), v) :=
  funext fun x => congrArg₂ (· + ·) (congrArg (fun G => S.theory.equation G v x) hm)
    (congrFun (h v hv).symm x)

/-- The linearised equations at a field depend on the equations for fields only. -/
private theorem linearization_eq {v : M → PairSpace} (hv : S.theory.IsField v)
    {L L' : Unit × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((), v) L)
    (hL' : (P'.problem fun _ _ => ()).IsLinearization ((), v) L') : L' = L :=
  (isLinearization_unique (P := P'.problem fun _ _ => ()) (P' := P.problem fun _ _ => ())
    (z := ((), v)) (funext fun _ => hm.symm) rfl (fun _ => h) hv hL' hL :)

end Equations

namespace Continuation

section Sign

variable {N N' : CountedDatum} {W : S.Continuation N N'}
  {φ : ∀ k, (slices N N' k).metric.FormTerm} {o : FormSigns T}
  {σ : W.NormalSigns (fun _ => 0) parity (endSigns N N') φ o}
  (hσ : W.signs = (σ.areClassSigns isRegular_slices (orientations N N') parity_eq).signSystem
    isRegular_slices) {P : S.Family Unit} (hP : P.IsCylindrical W) (hP1 : P.metric () = 1)
  {x : N.Monopole} {y : N'.Monopole} {u : M → PairSpace}
  (hu : ((), u) ∈ P.solutions (W.near (monopoles x y)))
include hσ hP hP1 hu

/-- The linearised equation of a monopole is an operator with limits, and its sign is that of the
monopole. -/
private theorem sgn_eq_sign {L : Unit × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((), u) L) (hi : L.IsInvertible) :
    corner (bordered L) ∈ W.operators (labels (.inl x) (.inl y)) 1 ∧
      (W.signs.signs hP fun k => (monopoles x y k).toClass).sgn ((), u) L =
        σ.sign (labels (.inl x) (.inl y)) 1 (bordered L) := by
  have h1 := (σ.areClassSigns isRegular_slices (orientations N N') parity_eq).isGivenBy
    isRegular_slices hP univ (monopoles x y)
  have h2 : ((), u) ∈ P.solutions (withLimits W.toEnd fun k => (monopoles x y k).toClass) :=
    ⟨hu.1, W.near_subset _ hu.2⟩
  have h3 := (corner_bordered L).trans (Family.fst_comp_eq_fieldOperator hL hu.1.isField)
  have h4 := h1.sign_eq (y := ⟨((), u), hu.1, mem_univ _, hu.2⟩) (S := bordered L) h3
    (isInvertible_bordered hi)
  have h5 : hP.metricAt () = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hP1
  have h6 : (fun k => .inl (monopoles x y k) : ∀ k, (slices N N' k).Label) =
    labels (.inl x) (.inl y) := funext fun | .inl _ => rfl | .inr _ => rfl
  have h7 := W.fieldOperator_mem_operators isRegular_slices hP (monopoles x y) hu
  rw [h5, h6] at h7
  refine ⟨h3 ▸ h7, ?_⟩
  rw [hσ]
  refine (dif_pos h2).trans (h4.trans ?_)
  exact (congrArg (fun G => σ.sign (fun k => .inl (monopoles x y k)) G (bordered L)) h5).trans
    (congrArg (fun z => σ.sign z 1 (bordered L)) h6)

end Sign

private theorem sgn_eq_of_isLinearization {N N' : CountedDatum} {W : S.Continuation N N'}
    {P : S.Family Unit} (hP : P.IsCylindrical W) {x : ∀ k, (slices N N' k).CriticalClass}
    {v w : M → PairSpace} (hv : ((), v) ∈ P.solutions (withLimits W.toEnd x))
    (hw : ((), w) ∈ P.solutions (withLimits W.toEnd x)) (hvw : IsGaugeEquivalent T v w)
    {L : Unit × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((), w) L) :
    ((P.problem fun _ _ => ()).IsRegular ((), v) ↔ L.IsInvertible) ∧ (L.IsInvertible →
      (W.signs.signs hP x).sgn ((), v) ((P.problem fun _ _ => ()).linearization ((), v)) =
        (W.signs.signs hP x).sgn ((), w) L) := by
  have hC := S.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have h1 (hi : L.IsInvertible) := ((W.signs.isCoherent hP).isInvariant x).sgn_eq hC hw hv rfl
    ((equivalence_isGaugeEquivalent T).symm hvw) ⟨L, hL, hi⟩
  refine ⟨⟨fun h2 => ?_, fun hi => (h1 hi).1⟩, fun hi => hL.linearization_eq ▸ (h1 hi).2.symm⟩
  obtain ⟨⟨L', hL', hi⟩, -⟩ := ((W.signs.isCoherent hP).isInvariant x).sgn_eq hC hv hw rfl hvw h2
  exact hL.eq hL' ▸ hi


variable {D : SliceDatum} {c c' : D.Change} {hc : c.datum.IsRegular} {hc' : c'.datum.IsRegular}
  {A A' : Set (MonopoleFloer.Field D.Slice)}
  {hA : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ A → gaugeField D.isLocalFrameOn D.field g x ∈ A}
  {hA' : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ A' → gaugeField D.isLocalFrameOn D.field g x ∈ A'}
  {hk : (c.allow A hA).datum.IsRegular} {hk' : (c'.allow A' hA').datum.IsRegular}
  {d : c.datum.OrientationData} {d' : c'.datum.OrientationData}
  {W : S.Continuation (hc.counted d) (hc'.counted d')}
  {W' : S.Continuation (hk.counted d) (hk'.counted d')}
  {j : OpenPartialHomeomorph (ℝ × D.Slice) M} (hj : D.spinc.pairs.IsIdentification S.pairs j)
  (hs : j.source = univ) (ht : j.target = univ) {r r' t t' : ℝ}
  (hl : ∀ p, 0 < -1 * p.1 → W.toEnds.map (.inl ()) p = j (p.1 + -1 * r, p.2))
  (hr : ∀ p, 0 < 1 * p.1 → W.toEnds.map (.inr ()) p = j (p.1 + 1 * r', p.2))
  (hl' : ∀ p, 0 < -1 * p.1 → W'.toEnds.map (.inl ()) p = j (p.1 + -1 * t, p.2))
  (hr' : ∀ p, 0 < 1 * p.1 → W'.toEnds.map (.inr ()) p = j (p.1 + 1 * t', p.2))

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [T2Space M] in
include hl hr hl' hr' in
private theorem isShift : Ends.IsShift W (W'.restrict (hc := hc) (hc' := hc')) := by
  refine ⟨fun | .inl _ => t - r | .inr _ => t' - r', |t - r| + |t' - r'|, ?_⟩
  rintro (⟨⟩ | ⟨⟩) p hp
  · replace hp : |t - r| + |t' - r'| < -1 * p.1 := hp
    refine (hl' p ?_).trans (Eq.trans ?_ (hl (p.1 + -1 * (t - r), p.2) ?_).symm)
    · linarith [abs_nonneg (t - r), abs_nonneg (t' - r')]
    · exact congrArg (fun s => j (s, p.2)) (by ring)
    · show 0 < -1 * (p.1 + -1 * (t - r))
      linarith [neg_le_abs (t - r), abs_nonneg (t' - r')]
  · replace hp : |t - r| + |t' - r'| < 1 * p.1 := hp
    refine (hr' p ?_).trans (Eq.trans ?_ (hr (p.1 + 1 * (t' - r'), p.2) ?_).symm)
    · linarith [abs_nonneg (t - r), abs_nonneg (t' - r')]
    · exact congrArg (fun s => j (s, p.2)) (by ring)
    · show 0 < 1 * (p.1 + 1 * (t' - r'))
      linarith [neg_le_abs (t' - r'), abs_nonneg (t - r)]

variable {η η' : ℤˣ} (hη : W.IsComplexSign η) (hη' : W'.IsComplexSign η') (h : c.allowed ⊆ A)
  (h' : c'.allowed ⊆ A')
include hj hs ht hl hr hl' hr' hη hη' h h'

/-- The signs of operators for two choices of the ends. -/
private theorem exists_sign_eq :
    ∃ (φ : ∀ k, (slices (hc.counted d) (hc'.counted d') k).metric.FormTerm) (o : FormSigns T)
      (σ : W.NormalSigns (fun _ => 0) parity (endSigns (hc.counted d) (hc'.counted d')) φ o)
      (φ' : ∀ k, (slices (hk.counted d) (hk'.counted d') k).metric.FormTerm) (o' : FormSigns T)
      (σ' : W'.NormalSigns (fun _ => 0) parity (endSigns (hk.counted d) (hk'.counted d')) φ' o'),
      W.signs = (σ.areClassSigns isRegular_slices (orientations (hc.counted d) (hc'.counted d'))
        parity_eq).signSystem isRegular_slices ∧
      W'.signs = (σ'.areClassSigns isRegular_slices (orientations (hk.counted d) (hk'.counted d'))
        parity_eq).signSystem isRegular_slices ∧
      ∀ (a : c.datum.Label) (b : c'.datum.Label) ⦃p q : ℕ⦄
        (K : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)),
        corner K ∈ W.operators (labels (N := hc.counted d) (N' := hc'.counted d') a b) 1 →
        corner K ∈ W'.operators
          (labels (N := hk.counted d) (N' := hk'.counted d') (a.allow h) (b.allow h')) 1 →
        K.IsInvertible →
          η * σ.sign (labels (N := hc.counted d) (N' := hc'.counted d') a b) 1 K = η' * σ'.sign
            (labels (N := hk.counted d) (N' := hk'.counted d') (a.allow h) (b.allow h')) 1 K := by
  obtain ⟨ρ, hρ⟩ := D.exists_isLimitLine
  obtain ⟨e, he⟩ := (c.allow A hA).exists_isLimitSign (hc := hk.hasRegularLines) hρ
    ((hk.counted d).normalSigns.isNormalLine (by norm_num))
  obtain ⟨e', he'⟩ := (c'.allow A' hA').exists_isLimitSign (hc := hk'.hasRegularLines) hρ
    ((hk'.counted d').normalSigns.isNormalLine (by norm_num))
  obtain ⟨φ, o, σ, hσ, h1⟩ := hη.exists_isMultiple_limits hj hs ht hl hr hρ (he.of_subset h)
    (he'.of_subset h')
  obtain ⟨φ', o', σ', hσ', h1'⟩ := hη'.exists_isMultiple_limits hj hs ht hl' hr' hρ he he'
  refine ⟨φ, o, σ, φ', o', σ', hσ, hσ', fun a b p q K hK hK' hi => ?_⟩
  have h2 := (SliceDatum.isGlueing_limits 0 (c'.toLimit hc'.hasRegularLines b)
    (c'.toLimit hc'.hasRegularLines b) (c.toLimit hc.hasRegularLines a)).whole
  rw [SliceDatum.Change.term_toLimit, SliceDatum.Change.term_toLimit] at h2
  obtain ⟨p₀, q₀, L, hL, i⟩ := h2.exists_isInvertible
  let L' := carried (hj.jetEquiv hs ht).toContinuousLinearEquiv.symm
    (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv.symm L
  have i' : L'.IsInvertible := isInvertible_carried i
  have h4 : corner L' ∈ W.operators (labels (N := hc.counted d) (N' := hc'.counted d') a b) 1 :=
    corner_carried_symm_mem (a := (hj.jetEquiv hs ht).toContinuousLinearEquiv)
      (b := (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv)
      (carriedOperator_mem_labels hj hs ht hl hr hL)
  have h5 := (σ.areCoherent.orientsMoving (labels (N := hc.counted d) (N' := hc'.counted d')
    a b)).orients 1
  have h7 := h1 a b L hL i
  rw [← SliceDatum.Label.term_allow (D := c.datum) (hA := hA) h a,
    ← SliceDatum.Label.term_allow (D := c'.datum) (hA := hA') h' b] at hL
  have h7' := h1' _ _ L hL i
  have h4' : corner L' ∈ W'.operators (labels (N := hk.counted d) (N' := hk'.counted d')
      (a.allow h) (b.allow h')) 1 :=
    corner_carried_symm_mem (a := (hj.jetEquiv hs ht).toContinuousLinearEquiv)
      (b := (hj.toIsIdentification.lpEquiv PairSpace hs ht).toContinuousLinearEquiv)
      (carriedOperator_mem_labels hj hs ht hl' hr' hL)
  have h5' := (σ'.areCoherent.orientsMoving (labels (N := hk.counted d) (N' := hk'.counted d')
    (a.allow h) (b.allow h'))).orients 1
  rw [SliceDatum.Change.toLimit_allow h hc hk, SliceDatum.Change.toLimit_allow h' hc' hk'] at h7'
  exact smul_eq_smul ((h5.mul_eq_sign hK h4 hi i').trans (h5'.mul_eq_sign hK' h4' hi i').symm)
    (h5.mul_self h4 i') (h5'.mul_self h4' i') h7 h7'

variable {P P' : S.Family Unit} (hP : P.IsCylindrical W) (hP' : P'.IsCylindrical W')
  (hP1 : P.metric () = 1) (hP1' : P'.metric () = 1)
  (hPP : ∀ v, S.theory.IsField v → P.term () v = P'.term () v)
include hP1 hP1' hPP

/-- The signs of a monopole for two choices of the ends. -/
private theorem sgn_eq_sgn {g : c.datum.CriticalClass} {g' : c'.datum.CriticalClass}
    {v : M → PairSpace} (hv : ((), v) ∈ P.solutions (withLimits W.toEnd
      (limits (N := hc.counted d) (N' := hc'.counted d') g g'))) :
    ((P.problem fun _ _ => ()).IsRegular ((), v) ↔ (P'.problem fun _ _ => ()).IsRegular ((), v)) ∧
    ((P.problem fun _ _ => ()).IsRegular ((), v) →
      η' * (W'.signs.signs hP' (limits (N := hk.counted d) (N' := hk'.counted d')
        (g.allow h) (g'.allow h'))).sgn ((), v)
          ((P'.problem fun _ _ => ()).linearization ((), v)) =
      η * (W.signs.signs hP (limits (N := hc.counted d) (N' := hc'.counted d') g g')).sgn ((), v)
        ((P.problem fun _ _ => ()).linearization ((), v))) := by
  have hC := S.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  obtain ⟨φ, o, σ, φ', o', σ', hσ, hσ', h1⟩ := exists_sign_eq hj hs ht hl hr hl' hr' hη hη' h h'
  obtain ⟨w, hw, hvw, z, hz, hwz⟩ := W.exists_isAsymptotic_of_mem_withLimits isRegular_slices
    hP.hasEnds hv.1 hv.2
  obtain ⟨x, hx⟩ : ∃ x : c.datum.Monopole, x.1 = z (.inl ()) :=
    ⟨⟨_, (hz (.inl ())).isGenerator⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : c'.datum.Monopole, y.1 = z (.inr ()) :=
    ⟨⟨_, (hz (.inr ())).isGenerator⟩, rfl⟩
  obtain rfl : x.toClass = g := x.isRepresentedBy.eq (hx ▸ hz (.inl ()))
  obtain rfl : y.toClass = g' := y.isRepresentedBy.eq (hy ▸ hz (.inr ()))
  have h2 : (fun k => (monopoles x y k).toClass) =
    limits (N := hc.counted d) (N' := hc'.counted d') x.toClass y.toClass :=
      funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have h2' : (fun k => (monopoles (N := hk.counted d) (N' := hk'.counted d')
      (x.allow h) (y.allow h') k).toClass) = limits (N := hk.counted d) (N' := hk'.counted d')
        (x.toClass.allow h) (y.toClass.allow h') := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hW := isShift (hc := hc) (hc' := hc') hl hr hl' hr'
  have h3 : ((), w) ∈ P.solutions (W.near (monopoles x y)) :=
    ⟨⟨hw, (P.isGaugeInvariant_problem hC).equation_eq_zero hv.1 hvw, rfl⟩, IsAsymptotic.mem_near <|
      (funext (Sum.rec (fun _ => hx) fun _ => hy) : (fun k => (monopoles x y k).1) = z) ▸ hwz⟩
  have hm : P'.metric () = P.metric () := hP1'.trans hP1.symm
  have h4 : ((), w) ∈ P'.solutions (W'.near (monopoles (N := hk.counted d) (N' := hk'.counted d')
      (x.allow h) (y.allow h'))) :=
    ⟨⟨hw, (equation_eq hm hPP hw).trans h3.1.2, rfl⟩,
      ((near_restrict h h' x y).symm.trans (hW.near_eq _)).superset h3.2⟩
  have h5 : ((), v) ∈ P'.solutions (withLimits W'.toEnd (limits (N := hk.counted d)
      (N' := hk'.counted d') (x.toClass.allow h) (y.toClass.allow h'))) :=
    ⟨⟨hv.1.1, (equation_eq hm hPP hv.1.1).trans hv.1.2, rfl⟩,
      ((withLimits_restrict h h' _ _).symm.trans (hW.withLimits_eq _)).superset hv.2⟩
  obtain ⟨L, hL⟩ := W.exists_isLinearization isRegular_slices hP.hasEnds h3.1 hC
  obtain ⟨L', hL'⟩ := W'.exists_isLinearization isRegular_slices hP'.hasEnds h4.1 hC
  obtain rfl := linearization_eq hm hPP hw hL hL'
  obtain ⟨h6, h7⟩ := sgn_eq_of_isLinearization hP hv ⟨h3.1, h2 ▸ W.near_subset _ h3.2⟩ hvw hL
  obtain ⟨h6', h7'⟩ := sgn_eq_of_isLinearization hP' h5 ⟨h4.1, h2' ▸ W'.near_subset _ h4.2⟩ hvw hL'
  refine ⟨h6.trans h6'.symm, fun h8 => ?_⟩
  have hi := h6.1 h8
  rw [h7 hi, h7' hi, ← h2, ← h2']
  obtain ⟨h9, h10⟩ := sgn_eq_sign hσ hP hP1 h3 hL hi
  obtain ⟨h9', h10'⟩ := sgn_eq_sign hσ' hP' hP1' h4 hL' hi
  rw [h10, h10']
  exact (h1 _ _ _ h9 h9' (isInvertible_bordered hi)).symm

/-- **The numbers of monopoles** for two choices of the ends.  The second data may have more allowed
pairs. -/
theorem IsComplexSign.smul_clockEntries_eq {b b' : (M → PairSpace) → ℝ}
    (hb : ∀ v, S.theory.IsField v → b v = b' v) (g : c.datum.CriticalClass)
    (g' : c'.datum.CriticalClass) :
    η * W.clockEntries hP (fun _ => ()) b g g' =
      η' * W'.clockEntries hP' (fun _ => ()) b' (g.allow h) (g'.allow h') := by
  have hC := S.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have hm : P'.metric () = P.metric () := hP1'.trans hP1.symm
  have hW := (withLimits_restrict h h' g g').symm.trans
    ((isShift (hc := hc) (hc' := hc') hl hr hl' hr').withLimits_eq _)
  let x := limits (N := hc.counted d) (N' := hc'.counted d') g g'
  let x' := limits (N := hk.counted d) (N' := hk'.counted d') (g.allow h) (g'.allow h')
  let K : Set (Unit × (M → PairSpace)) := {z | z.2 ∈ withLimits W.toEnd x ∧ b z.2 < 0}
  let K' : Set (Unit × (M → PairSpace)) := {z | z.2 ∈ withLimits W'.toEnd x' ∧ b' z.2 < 0}
  have h1 := Problem.number_smul (K' := K) (W.signs.signs hP x) η (P.problem fun _ _ => ())
  have h2 := Problem.number_smul (K' := K') (W'.signs.signs hP' x') η' (P'.problem fun _ _ => ())
  refine h1.symm.trans (Eq.trans ?_ h2)
  have h3 {z : Unit × (M → PairSpace)} (hz : z ∈ (P.problem fun _ _ => ()).solutions K) :=
    sgn_eq_sgn hj hs ht hl hr hl' hr' hη hη' h h' hP hP' hP1 hP1' hPP (g := g) (g' := g')
      (v := z.2) ⟨hz.1, hz.2.1⟩
  have h4 {z : Unit × (M → PairSpace)} : z ∈ (P.problem fun _ _ => ()).solutions K ↔
      z ∈ (P'.problem fun _ _ => ()).solutions K' :=
    ⟨fun hz => ⟨⟨hz.1.1, (equation_eq hm hPP hz.1.1).trans hz.1.2, rfl⟩, hW.superset hz.2.1,
      (hb _ hz.1.1).symm.trans_lt hz.2.2⟩,
    fun hz => ⟨⟨hz.1.1, (equation_eq hm hPP hz.1.1).symm.trans hz.1.2, rfl⟩, hW.subset hz.2.1,
      (hb _ hz.1.1).trans_lt hz.2.2⟩⟩
  refine Problem.count_congr (P := P.problem fun _ _ => ()) (P' := P'.problem fun _ _ => ())
    (fun z hz w hw h1 h2 h3 => ?_) (fun z hz w hw h1 h2 h3 => ?_)
    (fun z hz h1 => ⟨z, h4.1 hz, rfl, S.theory.equivalence.refl _, (h3 hz).1.1 h1, ?_⟩)
    fun z hz h1 => ⟨z, h4.2 hz, rfl, S.theory.equivalence.refl _, (h3 (h4.2 hz)).1.2 h1⟩
  · obtain ⟨h4, h5⟩ := ((W.signs.isCoherent hP).isInvariant x).sgn_eq hC ⟨hz.1, hz.2.1⟩
      ⟨hw.1, hw.2.1⟩ h1 h2 h3
    exact ⟨h4, by rw [Problem.Signs.smul_sgn, Problem.Signs.smul_sgn, h5]⟩
  · obtain ⟨h4, h5⟩ := ((W'.signs.isCoherent hP').isInvariant x').sgn_eq hC ⟨hz.1, hz.2.1⟩
      ⟨hw.1, hw.2.1⟩ h1 h2 h3
    exact ⟨h4, by rw [Problem.Signs.smul_sgn, Problem.Signs.smul_sgn, h5]⟩
  · rw [Problem.Signs.smul_sgn, Problem.Signs.smul_sgn]
    exact (h3 hz).2 h1

end Continuation

end SpincBundle

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {X X' Z Z' : (P.datum s).LabelledDatum lab a}

private theorem isIdentification_still : (P.datum s).spinc.pairs.IsIdentification (P.still s).pairs
    (.ofSet univ isOpen_univ) := by
  let Q : DataPath Y := (P.restPath s).comp (TimeLine.rest le_rfl).contDiff
  have h1 : (P.datum s).spinc.plus.IsIdentification Q.lineSpinors.plus (.ofSet univ isOpen_univ) :=
    (Q.isIdentification_lineSpinors (Q := P) (s := s) rfl isOpen_univ fun _ _ => rfl).1
  exact SpincBundle.isIdentification_pairs h1

section

variable {W : (P.still s).Continuation X.counted X'.counted} {r r' : ℝ} (hW : HasTimes W r r')
  (p : ℝ × Y)
include hW

private theorem HasTimes.map_inl_eq (hp : 0 < -1 * p.1) :
    W.toEnds.map (.inl ()) p = (p.1 + -1 * r, p.2) :=
  (hW.map_inl (by linarith)).trans (Prod.ext (by ring) rfl)

private theorem HasTimes.map_inr_eq (hp : 0 < 1 * p.1) :
    W.toEnds.map (.inr ()) p = (p.1 + 1 * r', p.2) :=
  (hW.map_inr (by linarith)).trans (Prod.ext (by ring) rfl)

end

/-- **The numbers of monopoles on a still cylinder** do not depend on the allowed pairs. -/
theorem HasTimes.smul_clockEntries_eq_of_isVariant [MeasurableSpace Y] [BorelSpace Y]
    (h : X.IsVariant Z) (h' : X'.IsVariant Z') (hZ : X.allowed ⊆ Z.allowed)
    (hZ' : X'.allowed ⊆ Z'.allowed) {W : (P.still s).Continuation X.counted X'.counted}
    {W' : (P.still s).Continuation Z.counted Z'.counted} {r r' t t' : ℝ} (hW : HasTimes W r r')
    (hW' : HasTimes W' t t') {η η' : ℤˣ} (hη : W.IsComplexSign η) (hη' : W'.IsComplexSign η')
    {F F' : (P.still s).Family Unit} (hF : F.IsCylindrical W) (hF' : F'.IsCylindrical W')
    (hF1 : F.metric () = 1) (hF1' : F'.metric () = 1)
    (hFF : ∀ v, (P.still s).theory.IsField v → F.term () v = F'.term () v)
    {b b' : (ℝ × Y → PairSpace) → ℝ} (hb : ∀ v, (P.still s).theory.IsField v → b v = b' v)
    {g k g' k'} (hg : ∃ x, g.IsRepresentedBy x ∧ k.IsRepresentedBy x)
    (hg' : ∃ x, g'.IsRepresentedBy x ∧ k'.IsRepresentedBy x) :
    η * W.clockEntries hF (fun _ => ()) b g g' =
      η' * W'.clockEntries hF' (fun _ => ()) b' k k' := by
  obtain ⟨A, hA, hr, l, deg, hc, hm, rfl⟩ := h
  obtain ⟨A', hA', hr', l', deg', hc', hm', rfl⟩ := h'
  obtain ⟨x, hx, hk⟩ := hg
  obtain ⟨x', hx', hk'⟩ := hg'
  obtain rfl : g.allow (D := X.toChange.datum) (hA := hA) hZ = k :=
    Subtype.ext (hx.choose_spec.symm.trans hk.choose_spec)
  obtain rfl : g'.allow (D := X'.toChange.datum) (hA := hA') hZ' = k' :=
    Subtype.ext (hx'.choose_spec.symm.trans hk'.choose_spec)
  exact SpincBundle.Continuation.IsComplexSign.smul_clockEntries_eq isIdentification_still rfl rfl
    hW.map_inl_eq hW.map_inr_eq hW'.map_inl_eq hW'.map_inr_eq hη hη' hZ hZ' hF hF' hF1 hF1' hFF hb g
    g'

/-- **The numbers of monopoles on a still cylinder** depend on the equations only, not on the times
at which the ends begin. -/
theorem HasTimes.smul_clockEntries_eq [MeasurableSpace Y] [BorelSpace Y]
    {W W' : (P.still s).Continuation X.counted X'.counted} {r r' t t' : ℝ} (hW : HasTimes W r r')
    (hW' : HasTimes W' t t') {η η' : ℤˣ}
    (hη : W.IsComplexSign η) (hη' : W'.IsComplexSign η') {F F' : (P.still s).Family Unit}
    (hF : F.IsCylindrical W) (hF' : F'.IsCylindrical W') (hF1 : F.metric () = 1)
    (hF1' : F'.metric () = 1)
    (hFF : ∀ v, (P.still s).theory.IsField v → F.term () v = F'.term () v)
    {b b' : (ℝ × Y → PairSpace) → ℝ} (hb : ∀ v, (P.still s).theory.IsField v → b v = b' v) (g g') :
    η * W.clockEntries hF (fun _ => ()) b g g' =
      η' * W'.clockEntries hF' (fun _ => ()) b' g g' :=
  SpincBundle.Continuation.IsComplexSign.smul_clockEntries_eq (c := X.toChange) (c' := X'.toChange)
    (A := X.allowed) (A' := X'.allowed) isIdentification_still rfl rfl hW.map_inl_eq hW.map_inr_eq
    hW'.map_inl_eq hW'.map_inr_eq hη hη' subset_rfl subset_rfl hF hF' hF1 hF1' hFF hb g g'

end DataPath

end FurtherProofs.MonopoleKnot
