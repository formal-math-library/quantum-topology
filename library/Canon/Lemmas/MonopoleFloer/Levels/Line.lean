/-
Cylinders whose metrics move along a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TimeDerivative
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.TwoFrames

/-!
# Moving cylinders

A path of data has frames of a three-manifold at all times.  The product of the line and the
three-manifold has the metric whose slices are these frames, and the spin-c structure of the path is
one on it.  Where the frames do not change it is that of a cylinder.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.comp`: the data at other parameters.
* `FurtherProofs.MonopoleKnot.DataPath.stretchAt`: the moving metric.
* `FurtherProofs.MonopoleKnot.DataPath.lineSpinors`: its spin-c structure.
* `FurtherProofs.MonopoleKnot.DataPath.lineEnds`: its ends, if the frames move for a bounded time.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.pathEquiv_datum`: pairs on the cylinder as paths.
* `FurtherProofs.MonopoleKnot.DataPath.isIdentification_lineSpinors`: the parts on which the
  frames do not change.
-/

open scoped ContDiff Manifold Matrix Topology
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] in
private theorem contMDiff_map {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {σ : W → V}
    (hσ : ContDiff ℝ ∞ σ) : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) (𝓘(ℝ, V).prod (𝓡 3)) ∞
      fun p : W × Y => (σ p.1, p.2) :=
  (hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

/-- The data at the parameters `σ t`. -/
@[simps frame direction form]
def comp (P : DataPath Y V) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {σ : W → V}
    (hσ : ContDiff ℝ ∞ σ) : DataPath Y W where
  frame t := P.frame (σ t)
  isLocalFrameOn t := P.isLocalFrameOn (σ t)
  contMDiff_frame i j := by
    have h := (P.contMDiff_frameMatrix (σ 0) i j).comp (contMDiff_map hσ)
    exact h
  direction := P.direction
  contMDiff_direction := P.contMDiff_direction
  direction_ne_zero := P.direction_ne_zero
  form t := P.form (σ t)
  contMDiff_form := P.contMDiff_form.comp (contMDiff_map hσ)
  isTame t := P.isTame (σ t)

variable [ConnectedSpace Y]

/-- **The pairs on the cylinder** are the same paths for all frames. -/
theorem pathEquiv_datum {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (P : DataPath Y W)
    {Q : DataPath Y V} (hPQ : P.direction = Q.direction) (s : V) (t : W) :
    (Q.datum s).pathEquiv = (P.datum t).pathEquiv :=
  Equiv.ext fun _ => funext fun p => congrArg (fun q => WithLp.toLp 2 (_, q)) <| congrFun
    (toSpinor_congr _ _ _ _ _ _ (funext fun y => (direction_datum s y).trans
      (hPQ ▸ (direction_datum t y).symm)) _) p.2

variable (P : DataPath Y)

/-- The frames at all times on the slices of the cylinder, in terms of those at the time `t`. -/
def stretchAt (t : ℝ) : (P.datum t).metric.cylinder.Stretch where
  toFun p := cylinderTurn (frameMatrix (P.isLocalFrameOn t) (P.frame p.1) p.2)
  det_pos p := (det_cylinderTurn _).symm ▸ P.det_frameMatrix_pos _ _ p.2
  contMDiffOn k i j := by
    have h1 (p : ℝ × (P.datum t).Slice) : (P.datum t).metric.cylinder.turn k p = 1 := by
      refine (congrArg cylinderTurn (sliceCover_turn _ _ _ k p.2)).trans ?_
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      exacts [rfl, rfl, rfl, by simp [Matrix.one_apply]]
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × (P.datum t).Slice =>
        cylinderTurn (frameMatrix (P.isLocalFrameOn t) (P.frame p.1) p.2) i j := by
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact contMDiff_const
      · exact contMDiff_const
      · exact contMDiff_const
      · exact P.contMDiff_frameMatrix t i j
    refine h2.contMDiffOn.congr fun p _ => ?_
    rw [h1, Matrix.transpose_one, one_mul, mul_one]

/-- The metric has the frames at all times. -/
theorem frame_stretchAt (t : ℝ) (i : Fin 4) (p : ℝ × Y) :
    ((P.datum t).metric.cylinder.stretch (P.stretchAt t)).frame i p =
      cylinderFrame (P.frame p.1) i p := by
  refine (sum_smul_cylinderFrame (e := P.frame t) _ p).trans ?_
  refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl ?_) i
  · show ∑ j, (0 : ℝ) • (P.frame t j p.2 : EuclideanSpace ℝ (Fin 3)) = 0
    simp only [zero_smul, Finset.sum_const_zero]
  · exact sum_frameMatrix_smul (P.isLocalFrameOn t) (P.frame p.1) i p.2

/-- The frames at all times in terms of those at the time zero. -/
abbrev stretch : (P.datum 0).metric.cylinder.Stretch := P.stretchAt 0

/-- **The spin-c structure of the moving cylinder.** -/
def lineSpinors : SpincBundle ((P.datum 0).metric.cylinder.stretch P.stretch) :=
  (P.datum 0).spinc.stretch _

variable {Q : DataPath Y V} (hPQ : P.direction = Q.direction) {s s' : V}

include hPQ in
/-- **Where the frames do not change** the moving cylinder is the one over the datum. -/
theorem isIdentification_lineSpinors {O : Set (ℝ × Y)} (hO : IsOpen O)
    (hs : ∀ p ∈ O, P.frame p.1 = Q.frame s) :
    (Q.datum s).spinc.plus.IsIdentification P.lineSpinors.plus (.ofSet O hO) ∧
      (Q.datum s).spinc.minus.IsIdentification P.lineSpinors.minus (.ofSet O hO) := by
  refine isIdentification_cylinderSpinors_stretch _ _ _ _ _ _ ?_ hO fun p hp i =>
    (P.frame_stretchAt 0 i p).trans (congrArg (fun e => cylinderFrame e i p) (hs p hp))
  funext y
  exact (direction_datum s y).trans (hPQ ▸ (direction_datum 0 y).symm)

/-- The part of the line after the time `R` in the direction of the sign `ε`. -/
def lineMap (Y : Type) [TopologicalSpace Y] (ε R : ℝ) : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y) :=
  (translate Y (ε * R)).restrOpen {p | 0 < ε * p.1}
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] in
private theorem mem_target_lineMap {ε R : ℝ} (hε : ε * ε = 1) (p : ℝ × Y) :
    p ∈ (lineMap Y ε R).target ↔ R < ε * p.1 := by
  refine (and_iff_right (mem_univ p)).trans ?_
  show 0 < ε * (p.1 + -(ε * R)) ↔ _
  rw [mul_add, mul_neg, ← mul_assoc, hε, one_mul, ← sub_eq_add_neg, sub_pos]

include hPQ in
private theorem isIdentification_lineMap {ε R : ℝ} (hε : ε * ε = 1)
    (hs : ∀ τ, R < ε * τ → P.frame τ = Q.frame s) :
    (Q.datum s).spinc.plus.IsIdentification P.lineSpinors.plus (lineMap Y ε R) ∧
      (Q.datum s).spinc.minus.IsIdentification P.lineSpinors.minus (lineMap Y ε R) := by
  have hO : IsOpen {p : ℝ × Y | R < ε * p.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  obtain ⟨h1, h2⟩ := P.isIdentification_lineSpinors hPQ hO fun p hp => hs p.1 hp
  have h3 : lineMap Y ε R ≈ (translate Y (ε * R)).trans (.ofSet _ hO) := by
    refine ⟨Set.ext fun p => and_congr_right fun _ => ?_, fun _ _ => rfl⟩
    show 0 < ε * p.1 ↔ R < ε * (p.1 + ε * R)
    rw [mul_add, ← mul_assoc, hε, one_mul, lt_add_iff_pos_left]
  exact ⟨(((sliceSpinors _ _ _).toMetricBundle.isIdentification_translate _).trans
    h1).of_eqOnSource h3, (((sliceSpinors _ _ _).toMetricBundle.isIdentification_translate _).trans
      h2).of_eqOnSource h3⟩

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [ConnectedSpace Y] in
/-- The distance from the middle of the line, as a smooth function. -/
private theorem exists_time {R : ℝ} (hR : 1 ≤ R) : ∃ τ : ℝ × Y → ℝ,
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ τ ∧ (∀ r, IsCompact {p | τ p ≤ r}) ∧
      (∀ p, R < |p.1| → τ p = |p.1| - R) ∧ ∀ p, 0 < τ p → R < |p.1| := by
  let s (t : ℝ) : ℝ := 2 * Real.smoothTransition ((t + 1) / 2) - 1
  have hs : ContDiff ℝ ∞ s := (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const
  have h1 (t : ℝ) (ht : 1 < |t|) : t * s t = |t| := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht ⊢
      simp only [s]
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · rw [abs_of_neg h] at ht ⊢
      simp only [s]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
  have h2 (t : ℝ) : |s t| ≤ 1 :=
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg ((t + 1) / 2)],
      by linarith [Real.smoothTransition.le_one ((t + 1) / 2)]⟩
  refine ⟨fun p => p.1 * s p.1 - R, ((contDiff_id.mul hs).sub contDiff_const).comp_contMDiff
    contMDiff_fst, fun r => ?_, fun p hp => congrArg (· - R) (h1 _ (hR.trans_lt hp)),
      fun p hp => ?_⟩
  · refine ((isCompact_Icc (a := -(|r| + R)) (b := |r| + R)).prod isCompact_univ).of_isClosed_subset
      (isClosed_le (((continuous_id.mul hs.continuous).sub continuous_const).comp continuous_fst)
        continuous_const) fun p hp => ⟨abs_le.1 (le_of_not_gt fun h => ?_), mem_univ _⟩
    have hp' : p.1 * s p.1 - R ≤ r := hp
    linarith [le_abs_self r, h1 p.1 (by linarith [abs_nonneg r])]
  · have h3 := (le_abs_self _).trans_eq (abs_mul p.1 (s p.1))
    nlinarith [h2 p.1, abs_nonneg p.1]

/-- **The ends of the moving cylinder** if the frames move only between `-R` and `R`. -/
def lineEnds {R : ℝ} (hR : 1 ≤ R) (hs : ∀ τ < -R, P.frame τ = Q.frame s)
    (hs' : ∀ τ > R, P.frame τ = Q.frame s')
    {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame (Q.datum s).isLocalFrameOn (Q.datum s).field q)
    (hq' : IsTame (Q.datum s').isLocalFrameOn (Q.datum s').field q') :
    P.lineSpinors.Cobordism (fun _ : Unit => (Q.datum s).perturb hq)
      fun _ : Unit => (Q.datum s').perturb hq' where
  sign_mul_self k := by rcases k with k | k <;> norm_num
  map
    | .inl _ => lineMap Y (-1) R
    | .inr _ => lineMap Y 1 R
  mem_source_map
    | .inl _, p | .inr _, p => and_iff_right (mem_univ p)
  isIdentification
    | .inl _ => (P.isIdentification_lineMap hPQ (by norm_num)
        fun τ hτ => hs τ (by linarith)).1.toIsIdentification
    | .inr _ => (P.isIdentification_lineMap hPQ (by norm_num)
        fun τ hτ => hs' τ (by linarith)).1.toIsIdentification
  time := (exists_time hR).choose
  isEndSystem := by
    obtain ⟨h1, h2, h3, h4⟩ := (exists_time (Y := Y) hR).choose_spec
    have h5 {ε t : ℝ} (hε : |ε| = 1) (ht : 0 < ε * t) :
        R < |t + ε * R| ∧ |t + ε * R| - R = ε * t := by
      have h6 : |t + ε * R| = ε * t + R := by
        rw [← one_mul |t + ε * R|, ← hε, ← abs_mul, mul_add, ← mul_assoc, ← abs_mul_abs_self, hε,
          one_mul, one_mul, abs_of_pos (by linarith)]
      constructor <;> linarith
    refine ⟨h1, h2, ?_, Set.ext fun p => ?_, ?_⟩
    · rintro (k | k) p hp
      · exact (h3 (p.1 + -1 * R, p.2) (h5 (by norm_num) hp.2).1).trans (h5 (by norm_num) hp.2).2
      · exact (h3 (p.1 + 1 * R, p.2) (h5 (by norm_num) hp.2).1).trans (h5 (by norm_num) hp.2).2
    · rw [mem_iUnion]
      refine ⟨?_, fun hp => ?_⟩
      · rintro ⟨k | k, hk⟩
        · have h6 := (mem_target_lineMap (by norm_num) p).1 hk
          have h7 : R < |p.1| := by linarith [neg_le_abs p.1]
          exact (sub_pos.2 h7).trans_eq (h3 p h7).symm
        · have h6 := (mem_target_lineMap (by norm_num) p).1 hk
          have h7 : R < |p.1| := by linarith [le_abs_self p.1]
          exact (sub_pos.2 h7).trans_eq (h3 p h7).symm
      · rcases lt_abs.1 (h4 p hp) with h6 | h6
        · exact ⟨.inr (), (mem_target_lineMap (by norm_num) p).2 (by linarith)⟩
        · exact ⟨.inl (), (mem_target_lineMap (by norm_num) p).2 (by linarith)⟩
    · have h6 : Disjoint (lineMap Y (-1) R).target (lineMap Y 1 R).target :=
        disjoint_left.2 fun p hp hp' => by
          linarith [(mem_target_lineMap (by norm_num) p).1 hp,
            (mem_target_lineMap (by norm_num) p).1 hp']
      rintro (k | k) (l | l) hkl
      exacts [absurd rfl hkl, h6, h6.symm, absurd rfl hkl]
  isIdentification_plus
    | .inl _ => (P.isIdentification_lineMap hPQ (by norm_num) fun τ hτ => hs τ (by linarith)).1
    | .inr _ => (P.isIdentification_lineMap hPQ (by norm_num) fun τ hτ => hs' τ (by linarith)).1
  isIdentification_minus
    | .inl _ => (P.isIdentification_lineMap hPQ (by norm_num) fun τ hτ => hs τ (by linarith)).2
    | .inr _ => (P.isIdentification_lineMap hPQ (by norm_num) fun τ hτ => hs' τ (by linarith)).2

end FurtherProofs.MonopoleKnot.DataPath
