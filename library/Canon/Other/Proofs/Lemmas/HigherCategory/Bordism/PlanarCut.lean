import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CutPatternModel

/-!
# Stages from a planar profile to the normal one of its pattern

The two families of intervals of a planar profile and the profile itself are deformed in five
stages, each natural in the parameter and starting where the one before ends: the second
intervals are standardised, all intervals are shrunk to points, the width is widened to the
margin, the function is moved linearly to the model of its pattern and the knots are slid to
equally spaced ones. The last stage ends at a profile which depends on the pattern alone.

## Main definitions

* `Canon.Bordism.PlanarCut`: two families of intervals with a profile.
* `Canon.Bordism.PlanarCut.standardized`, `shrunk`, `widened`, `blended`, `slid`: the stages.

## Main results

* `Canon.Bordism.PlanarCut.slid_one_reindex`: the last stage ends at a constant profile.
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {a b l : ℕ} {c d : SimplexCategory}

/-- The same profile for equal families of intervals. -/
def PlanarProfile.copy {I I' : IntervalFamily a l} {J J' : IntervalFamily b l}
    (P : PlanarProfile I J) (h : I' = I) (h' : J' = J) : PlanarProfile I' J' where
  width := P.width
  fn := P.fn
  width_pos := P.width_pos
  smooth := P.smooth
  regular := by subst h h'; exact P.regular
  side := by subst h h'; exact P.side

/-- Two families of intervals with a planar profile. -/
structure PlanarCut (a b l : ℕ) where
  /-- The intervals in the time `t`. -/
  fst : IntervalFamily a l
  /-- The intervals in the time `t'`. -/
  snd : IntervalFamily b l
  /-- The profile. -/
  profile : PlanarProfile fst snd

theorem PlanarCut.ext {P Q : PlanarCut a b l} (h₁ : P.fst = Q.fst) (h₂ : P.snd = Q.snd)
    (hw : P.profile.width = Q.profile.width) (hf : P.profile.fn = Q.profile.fn) : P = Q := by
  obtain ⟨I, J, p⟩ := P
  obtain ⟨I', J', p'⟩ := Q
  obtain rfl : I = I' := h₁
  obtain rfl : J = J' := h₂
  obtain rfl : p = p' := PlanarProfile.ext hw hf
  rfl

/-- The restriction along a map of parameters. -/
noncomputable def PlanarCut.reindex (C : PlanarCut a b d.len) (f : c ⟶ d) : PlanarCut a b c.len :=
  ⟨C.fst.reindex OrderHom.id f, C.snd.reindex OrderHom.id f, C.profile.reindex _ _ f⟩

/-- The family of a profile for standard second intervals, cut at the nodes of the first. -/
noncomputable def PlanarProfile.toPoint {I : IntervalFamily a l}
    (P : PlanarProfile I (IntervalFamily.standard b l)) : PointProfile a b l where
  ends := ⟨I.node, I.continuous_node⟩
  fn := P.fn
  smooth := P.smooth
  slice s := by
    refine ⟨I.strictMono_node s, contDiff_iff_contDiffAt.2 fun t ↦ P.smooth.1 (t, s) trivial,
      fun t ht p hp ↦ ?_, fun i ↦ ?_⟩
    · simp only [ContinuousMap.coe_mk, I.node_zero, I.node_last] at ht
      have hc := standard_eq_cutLevel b l p s
      refine P.regular s t ht p (cutLevel b p) ?_ ?_
      · rw [hc.1, hc.2]
        constructor <;> linarith [cutHalf_pos b]
      · rw [hp, sub_self, abs_zero]
        exact P.width_pos s
    · have hl := (I.node_mem_Icc s (IntervalFamily.leftNode i)).1
      have hr := (I.node_mem_Icc s (IntervalFamily.rightNode i)).2
      rw [IntervalFamily.nodeIndex_leftNode] at hl
      rw [IntervalFamily.nodeIndex_rightNode] at hr
      refine (P.side s i).imp (fun H t ht p ↦ ?_) fun H t ht p ↦ ?_
      · have h := H t ⟨hl.trans ht.1, ht.2.trans hr⟩
        rw [(standard_eq_cutLevel b l _ s).2] at h
        linarith [monotone_cutLevel b (Fin.le_last p), cutHalf_pos b, P.width_pos s]
      · have h := H t ⟨hl.trans ht.1, ht.2.trans hr⟩
        rw [(standard_eq_cutLevel b l _ s).1] at h
        linarith [monotone_cutLevel b (Fin.zero_le p), cutHalf_pos b, P.width_pos s]

/-- Equally spaced knots from `0` to `1`. -/
noncomputable def evenKnots (N : ℕ) (i : Fin (N + 2)) : ℝ := ((i : ℕ) : ℝ) / (N + 1)

theorem strictMono_evenKnots (N : ℕ) : StrictMono (evenKnots N) := fun _ _ h ↦
  div_lt_div_of_pos_right (Nat.cast_lt.2 h) (by positivity)

namespace PointProfile

variable (x : PointProfile a b l) (u : C(TopologicalSimplex l, unitInterval))

/-- The pattern of all members. -/
noncomputable def basePattern : CutPattern a b := x.pattern (Classical.arbitrary _)

theorem pattern_eq_basePattern (s : TopologicalSimplex l) : x.pattern s = x.basePattern :=
  x.pattern_eq _ s

theorem blend_congr {π π' : CutPattern a b} (hπ : ∀ s, x.pattern s = π)
    (hπ' : ∀ s, x.pattern s = π') : x.blend hπ u = x.blend hπ' u := by
  obtain rfl : π = π' := (hπ (Classical.arbitrary _)).symm.trans (hπ' _)
  rfl

/-- The knots at the stage `u` of sliding them to equally spaced ones. -/
noncomputable def slidKnots {π : CutPattern a b} (hπ : ∀ s, x.pattern s = π) :
    C(TopologicalSimplex l, Fin (π.num + 2) → ℝ) where
  toFun s i := (1 - (u s : ℝ)) * x.patternKnots hπ s i + (u s : ℝ) * evenKnots π.num i
  continuous_toFun := by
    have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
    have hz := (x.patternKnots hπ).continuous
    fun_prop

theorem strictMono_slidKnots {π : CutPattern a b} (hπ : ∀ s, x.pattern s = π)
    (s : TopologicalSimplex l) : StrictMono (x.slidKnots u hπ s) := fun i i' h ↦ by
  have h₁ := x.strictMono_patternKnots hπ s h
  have h₂ := strictMono_evenKnots π.num h
  obtain ⟨h₀, h₀'⟩ := (u s).2
  show (1 - (u s : ℝ)) * _ + _ < (1 - (u s : ℝ)) * _ + _
  rcases h₀'.lt_or_eq with hu | hu
  · nlinarith [mul_le_mul_of_nonneg_left h₂.le h₀, mul_lt_mul_of_pos_left h₁ (sub_pos.2 hu)]
  · rw [hu]; linarith

/-- The model on the knots at a stage of sliding. -/
noncomputable def slidModel {π : CutPattern a b} (hπ : ∀ s, x.pattern s = π) :
    PointProfile a b l :=
  π.slide (x.isRealised hπ) (x.slidKnots u hπ) (x.strictMono_slidKnots u hπ)

theorem slidModel_congr {π π' : CutPattern a b} (hπ : ∀ s, x.pattern s = π)
    (hπ' : ∀ s, x.pattern s = π') : x.slidModel u hπ = x.slidModel u hπ' := by
  obtain rfl : π = π' := (hπ (Classical.arbitrary _)).symm.trans (hπ' _)
  rfl

/-- The two families of intervals and the profile of a family at a width. -/
noncomputable def cut (ε : C(TopologicalSimplex l, ℝ)) (h₀ : ∀ s, 0 < ε s)
    (h₁ : ∀ s, ε s ≤ x.margin s) : PlanarCut a b l :=
  ⟨x.intervals, thinLevels b ε h₀, x.profile ε h₀ h₁⟩

/-- The profile of a family at the margin. -/
noncomputable def atMargin : PlanarCut a b l :=
  x.cut x.margin (fun s ↦ (x.margin_spec s).1) fun _ ↦ le_rfl

theorem atMargin_reindex (x : PointProfile a b d.len) (f : c ⟶ d) :
    x.atMargin.reindex f = (x.reindex f).atMargin :=
  PlanarCut.ext rfl rfl rfl rfl

end PointProfile

namespace PlanarCut

variable (C : PlanarCut a b l) (u : C(TopologicalSimplex l, unitInterval))

/-- The first stage: the second intervals standardised. -/
noncomputable def standardized : PlanarCut a b l :=
  ⟨C.fst, C.snd.standardize u, C.profile.standardizeSnd u⟩

theorem standardized_of_eq_zero (h : ∀ s, u s = 0) : C.standardized u = C :=
  PlanarCut.ext rfl (C.snd.standardize_eq_self u h)
    (ContinuousMap.ext fun s ↦ by
      show IntervalFamily.standardSlope C.snd u s * C.profile.width s = _
      simp [IntervalFamily.standardSlope, h s])
    (funext fun y ↦ by
      simp [standardized, PlanarProfile.standardizeSnd, IntervalFamily.timeMap, h y.2])

theorem standardized_reindex (C : PlanarCut a b d.len)
    (u : C(TopologicalSimplex d.len, unitInterval)) (f : c ⟶ d) :
    (C.standardized u).reindex f = (C.reindex f).standardized (u.comp (TopologicalSimplex.map f)) :=
  PlanarCut.ext rfl rfl rfl rfl

/-- The profile with standard second intervals. -/
noncomputable def levelled : PlanarProfile C.fst (IntervalFamily.standard b l) :=
  (C.profile.standardizeSnd (.const _ 1)).copy rfl
    (C.snd.standardize_eq_standard _ fun _ ↦ rfl).symm

/-- The family cut at points. -/
noncomputable def point : PointProfile a b l := C.levelled.toPoint

/-- The width to which the second stage shrinks. -/
noncomputable def pointWidth : C(TopologicalSimplex l, ℝ) :=
  ⟨fun s ↦ min (C.point.margin s) (C.levelled.width s),
    C.point.margin.continuous.min C.levelled.width.continuous⟩

theorem pointWidth_pos (s : TopologicalSimplex l) : 0 < C.pointWidth s :=
  lt_min (C.point.margin_spec s).1 (C.levelled.width_pos s)

/-- The second stage: all intervals shrunk to points. -/
noncomputable def shrunk : PlanarCut a b l where
  fst := C.fst.combine C.point.intervals u
  snd := (IntervalFamily.standard b l).combine (thinLevels b C.pointWidth C.pointWidth_pos) u
  profile := C.levelled.narrow
    ⟨fun s ↦ (1 - (u s : ℝ)) * C.levelled.width s + (u s : ℝ) * C.pointWidth s, by
      have := C.levelled.width.continuous
      have := C.pointWidth.continuous
      have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
      fun_prop⟩
    (fun s ↦ by
      have hw := C.levelled.width_pos s
      have hp := C.pointWidth_pos s
      have hle : C.pointWidth s ≤ C.levelled.width s := min_le_right _ _
      obtain ⟨h₀, h₁⟩ := (u s).2
      simp only [ContinuousMap.coe_mk]
      constructor
      · rcases h₁.lt_or_eq with h | h
        · nlinarith [mul_pos (sub_pos.2 h) hw]
        · rw [h]; linarith
      · nlinarith)
    (fun i s ↦ by
      have hl := (C.fst.node_mem_Icc s (IntervalFamily.leftNode i)).1
      have hr := (C.fst.node_mem_Icc s (IntervalFamily.rightNode i)).2
      rw [IntervalFamily.nodeIndex_leftNode] at hl
      rw [IntervalFamily.nodeIndex_rightNode] at hr
      obtain ⟨h₀, h₁⟩ := (u s).2
      simp only [IntervalFamily.combine, PointProfile.intervals, point, PlanarProfile.toPoint,
        ContinuousMap.coe_mk]
      constructor <;> nlinarith [C.fst.lo_lt_hi i s])
    (fun p s ↦ by
      have hle : C.pointWidth s ≤ cutHalf b :=
        (min_le_left _ _).trans (C.point.margin_spec s).2.1
      obtain ⟨h₀, h₁⟩ := (u s).2
      have hc := standard_eq_cutLevel b l p s
      simp only [IntervalFamily.combine, thinLevels, hc.1, hc.2]
      constructor <;> nlinarith)

theorem shrunk_of_eq_zero (h : ∀ s, u s = 0) : C.shrunk u = C.standardized (.const _ 1) :=
  PlanarCut.ext (by ext i s <;> simp [shrunk, standardized, IntervalFamily.combine, h s])
    (by
      show (C.shrunk u).snd = C.snd.standardize _
      rw [C.snd.standardize_eq_standard _ fun _ ↦ rfl]
      ext i s <;> simp [shrunk, IntervalFamily.combine, h s])
    (ContinuousMap.ext fun s ↦ by
      show (1 - (u s : ℝ)) * C.levelled.width s + (u s : ℝ) * C.pointWidth s = _
      simp [h s]
      rfl)
    rfl

theorem shrunk_reindex (C : PlanarCut a b d.len)
    (u : C(TopologicalSimplex d.len, unitInterval)) (f : c ⟶ d) :
    (C.shrunk u).reindex f = (C.reindex f).shrunk (u.comp (TopologicalSimplex.map f)) :=
  PlanarCut.ext rfl rfl rfl rfl

/-- The third stage: the width widened to the margin. -/
noncomputable def widened : PlanarCut a b l :=
  C.point.cut ⟨fun s ↦ (1 - (u s : ℝ)) * C.pointWidth s + (u s : ℝ) * C.point.margin s, by
      have := C.point.margin.continuous
      have := C.pointWidth.continuous
      have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
      fun_prop⟩
    (fun s ↦ by
      obtain ⟨h₀, h₁⟩ := (u s).2
      simp only [ContinuousMap.coe_mk]
      rcases h₁.lt_or_eq with h | h
      · nlinarith [mul_pos (sub_pos.2 h) (C.pointWidth_pos s), (C.point.margin_spec s).1]
      · rw [h]; linarith [(C.point.margin_spec s).1])
    fun s ↦ by
      have hle : C.pointWidth s ≤ C.point.margin s := min_le_left _ _
      obtain ⟨h₀, h₁⟩ := (u s).2
      simp only [ContinuousMap.coe_mk]
      nlinarith

theorem widened_of_eq_zero (h : ∀ s, u s = 0) : C.widened u = C.shrunk (.const _ 1) :=
  PlanarCut.ext
    (by ext i s <;> simp [shrunk, widened, PointProfile.cut, IntervalFamily.combine])
    (by ext i s <;> simp [shrunk, widened, PointProfile.cut, IntervalFamily.combine, thinLevels, h])
    (ContinuousMap.ext fun s ↦ by
      simp [shrunk, widened, PointProfile.cut, PointProfile.profile, PlanarProfile.narrow, h s])
    rfl

theorem widened_reindex (C : PlanarCut a b d.len)
    (u : C(TopologicalSimplex d.len, unitInterval)) (f : c ⟶ d) :
    (C.widened u).reindex f = (C.reindex f).widened (u.comp (TopologicalSimplex.map f)) :=
  PlanarCut.ext rfl rfl rfl rfl

/-- The fourth stage: the function moved linearly to the model. -/
noncomputable def blended : PlanarCut a b l :=
  (C.point.blend C.point.pattern_eq_basePattern u).atMargin

theorem blended_of_eq_zero (h : ∀ s, u s = 0) : C.blended u = C.widened (.const _ 1) := by
  have e : C.point.blend C.point.pattern_eq_basePattern u = C.point :=
    PointProfile.ext rfl (funext fun y ↦ by simp [PointProfile.blend, h y.2])
  rw [blended, e]
  exact PlanarCut.ext rfl (by ext i s <;> simp [widened, PointProfile.cut,
      PointProfile.atMargin, thinLevels])
    (ContinuousMap.ext fun s ↦ by simp [widened, PointProfile.cut, PointProfile.atMargin,
      PointProfile.profile]) rfl

theorem blended_reindex (C : PlanarCut a b d.len)
    (u : C(TopologicalSimplex d.len, unitInterval)) (f : c ⟶ d) :
    (C.blended u).reindex f = (C.reindex f).blended (u.comp (TopologicalSimplex.map f)) :=
  (PointProfile.atMargin_reindex _ f).trans (congrArg PointProfile.atMargin
    (Eq.trans (PointProfile.ext rfl rfl)
      ((C.reindex f).point.blend_congr (u.comp (TopologicalSimplex.map f))
        (fun s ↦ C.point.pattern_eq_basePattern (TopologicalSimplex.map f s))
        (C.reindex f).point.pattern_eq_basePattern)))

/-- The fifth stage: the knots slid to equally spaced ones. -/
noncomputable def slid : PlanarCut a b l :=
  (C.point.slidModel u C.point.pattern_eq_basePattern).atMargin

theorem slid_of_eq_zero (h : ∀ s, u s = 0) : C.slid u = C.blended (.const _ 1) := by
  refine congrArg PointProfile.atMargin (PointProfile.ext ?_ ?_)
  · ext s i
    simp [PointProfile.slidModel, CutPattern.slide, PointProfile.slidKnots, PointProfile.blend,
      h s, PointProfile.ends_eq_patternKnots]
  · funext y
    simp [PointProfile.slidModel, CutPattern.slide, PointProfile.slidKnots, PointProfile.blend,
      h y.2]

theorem slid_reindex (C : PlanarCut a b d.len)
    (u : C(TopologicalSimplex d.len, unitInterval)) (f : c ⟶ d) :
    (C.slid u).reindex f = (C.reindex f).slid (u.comp (TopologicalSimplex.map f)) :=
  (PointProfile.atMargin_reindex _ f).trans (congrArg PointProfile.atMargin
    (Eq.trans (PointProfile.ext rfl rfl)
      ((C.reindex f).point.slidModel_congr (u.comp (TopologicalSimplex.map f))
        (fun s ↦ C.point.pattern_eq_basePattern (TopologicalSimplex.map f s))
        (C.reindex f).point.pattern_eq_basePattern)))

/-- The last stage ends at a profile constant in the parameter. -/
theorem slid_one_reindex (C : PlanarCut a b d.len) (f : d ⟶ d) :
    (C.slid (.const _ 1)).reindex f = C.slid (.const _ 1) := by
  set π := C.point.basePattern
  have e : C.point.slidModel (.const _ 1) C.point.pattern_eq_basePattern =
      π.slide (C.point.isRealised C.point.pattern_eq_basePattern)
        (.const _ (evenKnots π.num)) fun _ ↦ strictMono_evenKnots _ := by
    refine PointProfile.ext ?_ ?_
    · ext s i
      simp [PointProfile.slidModel, CutPattern.slide, PointProfile.slidKnots, π]
    · funext y
      simp [PointProfile.slidModel, CutPattern.slide, PointProfile.slidKnots, π]
  rw [slid, e, PointProfile.atMargin_reindex]
  exact congrArg PointProfile.atMargin (PointProfile.ext rfl rfl)

end PlanarCut

end Canon.Bordism
