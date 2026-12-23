import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The smooth annulus

The circle times the unit interval, with charts that read the height or the depth first and a
lift of the angle second, is an oriented surface with two boundary circles.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Module

namespace Canon

/-- The circle times the unit interval. -/
def SmoothAnnulus : Type := UnitAddCircle × Icc (0 : ℝ) 1

namespace SmoothAnnulus

open SmoothDisc

instance : TopologicalSpace SmoothAnnulus :=
  inferInstanceAs (TopologicalSpace (UnitAddCircle × Icc (0 : ℝ) 1))

instance : T2Space SmoothAnnulus := inferInstanceAs (T2Space (UnitAddCircle × Icc (0 : ℝ) 1))

instance : CompactSpace SmoothAnnulus :=
  inferInstanceAs (CompactSpace (UnitAddCircle × Icc (0 : ℝ) 1))

instance : ConnectedSpace SmoothAnnulus :=
  have : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  inferInstanceAs (ConnectedSpace (UnitAddCircle × Icc (0 : ℝ) 1))

/-- The point with angle `x` at height `t`. -/
def point (x : ℝ) (t : Icc (0 : ℝ) 1) : SmoothAnnulus := ((x : UnitAddCircle), t)

/-- The angle of a point. -/
def angle (z : SmoothAnnulus) : UnitAddCircle := Prod.fst z

/-- The height of a point. -/
def height (z : SmoothAnnulus) : ℝ := (Prod.snd z : Icc (0 : ℝ) 1)

lemma continuous_angle : Continuous angle := continuous_fst

lemma continuous_height : Continuous height := continuous_subtype_val.comp continuous_snd

lemma height_mem (z : SmoothAnnulus) : height z ∈ Icc (0 : ℝ) 1 := (Prod.snd z).2

/-- The sign `1` for the charts at the bottom and `-1` for those at the top. -/
def sign (b : Bool) : ℝ := bif b then -1 else 1

/-- The distance to the bottom or to the top. -/
def fromEnd (b : Bool) (t : ℝ) : ℝ := bif b then 1 - t else t

lemma sign_mul_self (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

lemma fromEnd_fromEnd (b : Bool) (t : ℝ) : fromEnd b (fromEnd b t) = t := by
  cases b <;> simp [fromEnd]

lemma continuous_fromEnd (b : Bool) : Continuous (fromEnd b) := by
  cases b <;> unfold fromEnd <;> simp only [Bool.cond_false, Bool.cond_true] <;> fun_prop

lemma fromEnd_mem {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : fromEnd b t ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [fromEnd] <;> constructor <;> linarith [ht.1, ht.2]

/-- The local lift of the angle with values in `(a, a + 1)`. -/
def lift (a : ℝ) : OpenPartialHomeomorph ℝ UnitAddCircle :=
  AddCircle.openPartialHomeomorphCoe (1 : ℝ) a

/-- The chart at one end over the interval `(a, a + 1)` of angles. -/
def chart (i : Bool × ℝ) : OpenPartialHomeomorph SmoothAnnulus (EuclideanHalfSpace 2) where
  toFun z := halfPoint (planePoint (fromEnd i.1 (height z))
    (sign i.1 * (lift i.2).symm (angle z)))
  invFun w := (((sign i.1 * w.1 1 : ℝ) : UnitAddCircle),
    Set.projIcc 0 1 zero_le_one (fromEnd i.1 (w.1 0)))
  source := {z | angle z ∈ (lift i.2).target ∧ fromEnd i.1 (height z) < 1}
  target := {w | sign i.1 * w.1 1 ∈ (lift i.2).source ∧ w.1 0 < 1}
  map_source' z hz := by
    show sign i.1 * (halfPoint _).1 1 ∈ _ ∧ (halfPoint _).1 0 < 1
    rw [val_halfPoint (by simpa using (fromEnd_mem (height_mem z)).1)]
    simp only [planePoint_zero, planePoint_one, ← mul_assoc, sign_mul_self, one_mul]
    exact ⟨(lift i.2).map_target hz.1, hz.2⟩
  map_target' w hw := by
    refine ⟨(lift i.2).map_source hw.1, ?_⟩
    show fromEnd i.1 (Set.projIcc 0 1 zero_le_one (fromEnd i.1 (w.1 0))) < 1
    rw [Set.projIcc_of_mem _ (fromEnd_mem ⟨w.2, hw.2.le⟩), fromEnd_fromEnd]
    exact hw.2
  left_inv' z hz := by
    refine Prod.ext ?_ ?_
    · show ((sign i.1 * (halfPoint _).1 1 : ℝ) : UnitAddCircle) = angle z
      rw [val_halfPoint (by simpa using (fromEnd_mem (height_mem z)).1), planePoint_one,
        ← mul_assoc, sign_mul_self, one_mul]
      exact (lift i.2).right_inv hz.1
    · show Set.projIcc 0 1 zero_le_one (fromEnd i.1 ((halfPoint _).1 0)) = Prod.snd z
      rw [val_halfPoint (by simpa using (fromEnd_mem (height_mem z)).1), planePoint_zero,
        fromEnd_fromEnd]
      exact Set.projIcc_val zero_le_one _
  right_inv' w hw := by
    refine Subtype.ext ?_
    show (halfPoint (planePoint (fromEnd i.1 (Set.projIcc 0 1 zero_le_one (fromEnd i.1 (w.1 0))))
      (sign i.1 * (lift i.2).symm ((lift i.2) (sign i.1 * w.1 1))))).1 = w.1
    rw [Set.projIcc_of_mem _ (fromEnd_mem ⟨w.2, hw.2.le⟩), fromEnd_fromEnd,
      (lift i.2).left_inv hw.1,
      ← mul_assoc, sign_mul_self, one_mul,
      val_halfPoint (v := planePoint (w.1 0) (w.1 1)) w.2]
    exact plane_ext rfl rfl
  open_source := ((lift i.2).open_target.preimage continuous_angle).inter
    (isOpen_lt ((continuous_fromEnd _).comp continuous_height) continuous_const)
  open_target := ((lift i.2).open_source.preimage (show Continuous fun w : EuclideanHalfSpace 2 =>
      sign i.1 * w.1 1 from continuous_const.mul
        ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))).inter
    (isOpen_lt (show Continuous fun w : EuclideanHalfSpace 2 => w.1 0 from
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) continuous_const)
  continuousOn_toFun := continuous_halfPoint.comp_continuousOn <|
    (continuous_planePoint continuous_fst continuous_snd :
      Continuous fun p : ℝ × ℝ => planePoint p.1 p.2).comp_continuousOn <|
      ((continuous_fromEnd _).comp continuous_height).continuousOn.prodMk <|
        continuousOn_const.mul <|
          (lift i.2).continuousOn_symm.comp continuous_angle.continuousOn fun _ h => h.1
  continuousOn_invFun := Continuous.continuousOn <| Continuous.prodMk
    (continuous_quotient_mk'.comp <| continuous_const.mul <|
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)
    (continuous_projIcc.comp <| (continuous_fromEnd _).comp <|
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)

/-- The chart preferred at a point: its end is the nearer one, and the cut is opposite to it. -/
def chartIndex (z : SmoothAnnulus) : Bool × ℝ :=
  (decide (1 / 2 < height z), (AddCircle.equivIco (1 : ℝ) 0 (angle z) : ℝ) - 1 / 2)

lemma fromEnd_chartIndex (z : SmoothAnnulus) : fromEnd (chartIndex z).1 (height z) ≤ 1 / 2 := by
  by_cases h : 1 / 2 < height z
  · simp only [chartIndex, fromEnd, decide_eq_true h, Bool.cond_true]
    linarith
  · simp only [chartIndex, fromEnd, decide_eq_false h, Bool.cond_false]
    linarith

lemma mem_chart_source (z : SmoothAnnulus) : z ∈ (chart (chartIndex z)).source := by
  show angle z ∈ (lift _).target ∧ _
  refine ⟨?_, (fromEnd_chartIndex z).trans_lt (by norm_num)⟩
  intro h
  have h' : (((AddCircle.equivIco (1 : ℝ) 0 (angle z) : ℝ) - 1 / 2 : ℝ) : UnitAddCircle) =
      ((AddCircle.equivIco (1 : ℝ) 0 (angle z) : ℝ) : UnitAddCircle) :=
    (Set.mem_singleton_iff.1 h).symm.trans AddCircle.coe_equivIco.symm
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq_iff_sub_mem.1 h'
  simp at hn
  have : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast this
  omega

instance : ChartedSpace (EuclideanHalfSpace 2) SmoothAnnulus where
  atlas := range chart
  chartAt z := chart (chartIndex z)
  mem_chart_source := mem_chart_source
  chart_mem_atlas _ := mem_range_self _

/-- A change of charts as a map of the plane. -/
def transition (i j : Bool × ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (fromEnd j.1 (fromEnd i.1 (w 0)))
    (sign j.1 * (lift j.2).symm ((sign i.1 * w 1 : ℝ) : UnitAddCircle))

/-- A lift differs from the identity by a locally constant integer. -/
lemma lift_symm_eventuallyEq {a s : ℝ} (hs : (s : UnitAddCircle) ∈ (lift a).target) :
    ∀ᶠ r : ℝ in 𝓝 s,
      (lift a).symm (r : UnitAddCircle) = r + ((lift a).symm (s : UnitAddCircle) - s) := by
  have hc : ContinuousAt (fun r : ℝ => (lift a).symm (r : UnitAddCircle) - r) s :=
    (((lift a).continuousAt_symm hs).comp continuous_quotient_mk'.continuousAt).sub continuousAt_id
  have hev : ∀ᶠ r : ℝ in 𝓝 s, (r : UnitAddCircle) ∈ (lift a).target :=
    continuous_quotient_mk'.continuousAt.preimage_mem_nhds ((lift a).open_target.mem_nhds hs)
  have hint : ∀ r : ℝ, (r : UnitAddCircle) ∈ (lift a).target →
      ∃ n : ℤ, (lift a).symm (r : UnitAddCircle) - r = n := fun r hr => by
    obtain ⟨n, hn⟩ := QuotientAddGroup.eq_iff_sub_mem.1
      (show (((lift a).symm (r : UnitAddCircle) : ℝ) : UnitAddCircle) = r from
        (lift a).right_inv hr)
    exact ⟨n, by simpa using hn.symm⟩
  obtain ⟨m, hm⟩ := hint s hs
  filter_upwards [hev, Metric.tendsto_nhds.1 hc (1 / 2) (by norm_num)] with r hr hd
  obtain ⟨n, hn⟩ := hint r hr
  rw [hm, Real.dist_eq, hn, abs_lt] at hd
  have hnm : n = m := by
    have h1 : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < m + 1)
    have h2 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < n + 1)
    omega
  rw [hm, ← hnm, ← hn]
  ring

lemma transition_eventuallyEq {i j : Bool × ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ((sign i.1 * w 1 : ℝ) : UnitAddCircle) ∈ (lift j.2).target) :
    ∃ c, transition i j =ᶠ[𝓝 w] fun u => (sign i.1 * sign j.1) • u + c := by
  refine ⟨transition i j w - (sign i.1 * sign j.1) • w, ?_⟩
  have ht : Tendsto (fun u : EuclideanSpace ℝ (Fin 2) => sign i.1 * u 1) (𝓝 w)
      (𝓝 (sign i.1 * w 1)) := (continuous_const.mul (PiLp.continuous_apply 2 _ 1)).continuousAt
  filter_upwards [ht.eventually (lift_symm_eventuallyEq hw)] with u hu
  refine plane_ext ?_ ?_
  · obtain ⟨_ | _, _⟩ := i <;> obtain ⟨_ | _, _⟩ := j <;> simp [transition, fromEnd, sign] <;> ring
  · simp [transition, hu]
    ring

lemma hasUnitJacobian_transition {i j : Bool × ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ((sign i.1 * w 1 : ℝ) : UnitAddCircle) ∈ (lift j.2).target) :
    ContDiffAt ℝ ∞ (transition i j) w ∧ HasUnitJacobian (transition i j) w := by
  obtain ⟨c, hc⟩ := transition_eventuallyEq hw
  have hd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => (sign i.1 * sign j.1) • u + c)
      ((sign i.1 * sign j.1) • ContinuousLinearMap.id ℝ _) w :=
    ((hasFDerivAt_id w).const_smul (sign i.1 * sign j.1)).add_const c
  refine ⟨((contDiffAt_id.const_smul _).add contDiffAt_const).congr_of_eventuallyEq hc,
    (hd.congr_of_eventuallyEq hc).differentiableAt, ?_⟩
  rw [(hd.congr_of_eventuallyEq hc).fderiv]
  simp [LinearMap.det_smul, sq]
  rw [mul_mul_mul_comm, sign_mul_self, sign_mul_self, one_mul]

lemma symm_val {w : EuclideanSpace ℝ (Fin 2)} (h₀ : 0 ≤ w 0) : ((𝓡∂ 2).symm w).1 = w :=
  plane_ext (by simp [modelWithCornersEuclideanHalfSpace, max_eq_left h₀])
    (by simp [modelWithCornersEuclideanHalfSpace])

lemma chart_transition {i j : Bool × ℝ} {w : EuclideanSpace ℝ (Fin 2)} (h₀ : 0 ≤ w 0)
    (h₁ : w 0 < 1) :
    (𝓡∂ 2) (chart j ((chart i).symm ((𝓡∂ 2).symm w))) = transition i j w := by
  show (halfPoint (planePoint (fromEnd j.1 (Set.projIcc (0 : ℝ) 1 zero_le_one
      (fromEnd i.1 (((𝓡∂ 2).symm w).1 0))))
    (sign j.1 * (lift j.2).symm ((sign i.1 * ((𝓡∂ 2).symm w).1 1 : ℝ) : UnitAddCircle)))).1 = _
  rw [symm_val h₀, Set.projIcc_of_mem _ (fromEnd_mem ⟨h₀, h₁.le⟩), val_halfPoint]
  · rfl
  · exact (fromEnd_mem (fromEnd_mem ⟨h₀, h₁.le⟩)).1

instance : IsManifold (𝓡∂ 2) ∞ SmoothAnnulus :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := he'
    intro w hw
    have h0 : ∀ u ∈ range (𝓡∂ 2), 0 ≤ u 0 := fun u hu => by
      rwa [range_modelWithCornersEuclideanHalfSpace] at hu
    have h1 : ∀ u ∈ range (𝓡∂ 2), (𝓡∂ 2).symm u ∈ (chart i).target → u 0 < 1 := fun u hu h => by
      have := h.2
      rwa [symm_val (h0 u hu)] at this
    have hj : ((sign i.1 * w 1 : ℝ) : UnitAddCircle) ∈ (lift j.2).target := by
      have h : ((sign i.1 * ((𝓡∂ 2).symm w).1 1 : ℝ) : UnitAddCircle) ∈ (lift j.2).target :=
        hw.1.2.1
      rwa [symm_val (h0 w hw.2)] at h
    exact (hasUnitJacobian_transition hj).1.contDiffWithinAt.congr
      (fun u hu => chart_transition (h0 u hu.2) (h1 u hu.2 hu.1.1))
      (chart_transition (h0 w hw.2) (h1 w hw.2 hw.1.1))

lemma coe_extChartAt_self (z : SmoothAnnulus) : extChartAt (𝓡∂ 2) z z =
    planePoint (fromEnd (chartIndex z).1 (height z))
      (sign (chartIndex z).1 * (lift (chartIndex z).2).symm (angle z)) :=
  val_halfPoint (fromEnd_mem (height_mem z)).1

lemma tangentCoordChange_eq {x y : SmoothAnnulus} (hy : y ∈ (chart (chartIndex x)).source) :
    tangentCoordChange (𝓡∂ 2) y x y =
        fderiv ℝ (transition (chartIndex y) (chartIndex x)) (extChartAt (𝓡∂ 2) y y) ∧
      HasUnitJacobian (transition (chartIndex y) (chartIndex x)) (extChartAt (𝓡∂ 2) y y) := by
  set i := chartIndex y
  set j := chartIndex x
  set w := extChartAt (𝓡∂ 2) y y
  have hwv : w = planePoint (fromEnd i.1 (height y)) (sign i.1 * (lift i.2).symm (angle y)) :=
    coe_extChartAt_self y
  have hw : ((sign i.1 * w 1 : ℝ) : UnitAddCircle) = angle y := by
    rw [hwv, planePoint_one, ← mul_assoc, sign_mul_self, one_mul]
    exact (lift i.2).right_inv (mem_chart_source y).1
  have hU := (hasUnitJacobian_transition (i := i) (j := j) (hw ▸ hy.1)).2
  refine ⟨?_, hU⟩
  have hwI : w ∈ range (𝓡∂ 2) := extChartAt_target_subset_range y (mem_extChartAt_target y)
  have hlt : w 0 < 1 := by rw [hwv, planePoint_zero]; exact (mem_chart_source y).2
  rw [tangentCoordChange_def]
  have he : extChartAt (𝓡∂ 2) x ∘ (extChartAt (𝓡∂ 2) y).symm =ᶠ[𝓝[range (𝓡∂ 2)] w]
      transition i j := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds hlt)] with u hu hu1
    rw [range_modelWithCornersEuclideanHalfSpace] at hu
    exact chart_transition hu hu1
  rw [he.fderivWithin_eq_of_mem hwI]
  exact hU.1.fderivWithin ((𝓡∂ 2).uniqueDiffOn.uniqueDiffWithinAt hwI)

/-- The annulus oriented by its charts. -/
def orientation : ManifoldOrientation (𝓡∂ 2) SmoothAnnulus where
  orient _ := euclideanOrientation 2
  eventually_preserves x := by
    filter_upwards [(chart (chartIndex x)).open_source.mem_nhds (mem_chart_source x)] with y hy
    rw [preservesOrientation_self_iff_det_pos, (tangentCoordChange_eq hy).1,
      (tangentCoordChange_eq hy).2.2]
    exact one_pos

lemma mem_boundary_iff {z : SmoothAnnulus} :
    z ∈ (𝓡∂ 2).boundary SmoothAnnulus ↔ height z = 0 ∨ height z = 1 := by
  show extChartAt (𝓡∂ 2) z z ∈ frontier (range (𝓡∂ 2)) ↔ _
  rw [coe_extChartAt_self, frontier_range_modelWithCornersEuclideanHalfSpace]
  show 0 = fromEnd (chartIndex z).1 (height z) ↔ _
  by_cases h : 1 / 2 < height z
  · simp only [chartIndex, fromEnd, decide_eq_true h, Bool.cond_true]
    refine ⟨fun h' => .inr (by linarith), fun h' => ?_⟩
    rcases h' with h' | h' <;> linarith
  · simp only [chartIndex, fromEnd, decide_eq_false h, Bool.cond_false]
    refine ⟨fun h' => .inl h'.symm, fun h' => ?_⟩
    rcases h' with h' | h' <;> linarith

end SmoothAnnulus

end Canon
