/-
The sides on which a part of a double sum runs.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.CrossingBox
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.DoubleSumMap

/-!
# The pieces of a part of a double sum

A part of the double sum that is open and closed in it consists of whole pieces of the two sheets
and whole arcs over the crossing.  It is read off by labels: of the lower and of the upper arc
over a crossing point and of the piece on which a point near a sheet projects.  The labels are
locally constant and agree where they overlap.

## Main definitions

* `Manifold3.JunkSwap.arcLabel`, `Manifold3.JunkSwap.sideLabel`

## Main results

* `Manifold3.JunkSwap.sideLabel_eq_arcLabel`, `Manifold3.JunkSwap.sideLabel_symm_eq_arcLabel`
* `Manifold3.JunkSwap.mem_iff_arcLabel`, `Manifold3.JunkSwap.mem_iff_sideLabel`
-/

noncomputable section

open Set Filter Topology Real Metric
open Circle (phase CrossingFlows crossingBox crossingSet)

namespace Manifold3.JunkSwap

open Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {f g : C(N, Circle)} {r w : ℝ}

/-- The abscissa at which an arc is read: left for the lower, right for the upper. -/
def arcEnd (r : ℝ) (j : Bool) : ℝ := if j then r / 2 else -(r / 2)

open scoped Classical in
/-- Whether the lower or the upper arc over a crossing point runs in the part. -/
def arcLabel (D : CrossingFlows f g r) (T : Set N) (j : Bool) (c : N) : Bool :=
  decide (D.place c (arcEnd r j, 0) ∈ T)

open scoped Classical in
/-- Whether the piece onto which a point near the second sheet projects runs in the part. -/
def sideLabel (D : CrossingFlows f g r) (T : Set N) (x : N) : Bool :=
  decide (D.side x ∈ T)

variable {D : CrossingFlows f g r} {T : Set N}

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
/-- A preconnected part of a space lies on one side of a part open and closed in it. -/
theorem mem_iff_mem_of_isPreconnected {Y T K : Set N} (hT : IsClopen (Subtype.val ⁻¹' T : Set Y))
    (hK : IsPreconnected K) (hKY : K ⊆ Y) {a b : N} (ha : a ∈ K) (hb : b ∈ K) :
    a ∈ T ↔ b ∈ T := by
  have hK' : IsPreconnected (Subtype.val ⁻¹' K : Set Y) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hKY]
  exact ⟨fun h => hK'.subset_isClopen hT ⟨⟨a, hKY ha⟩, ha, h⟩ (show (⟨b, hKY hb⟩ : Y) ∈ _ from hb),
    fun h => hK'.subset_isClopen hT ⟨⟨b, hKY hb⟩, hb, h⟩ (show (⟨a, hKY ha⟩ : Y) ∈ _ from ha)⟩

/-- The ends of the arcs have phase `r / 2` in absolute value. -/
theorem abs_arcEnd (D : CrossingFlows f g r) (j : Bool) : |arcEnd r j| = r / 2 := by
  have := D.half_pos
  cases j <;> simp [arcEnd, this.le]

/-- The projection of a point near the second sheet off the first lies in the double sum. -/
theorem side_mem_doubleSum (hw : 0 < w) (hwr : w < r / 4) {x : N} (hx : |phase g x| < r)
    (hx' : phase f x ≠ 0) : D.side x ∈ doubleSum w f g := by
  obtain ⟨h1, h2, -⟩ := D.phase_side hx hx'
  exact (mem_doubleSum_iff_of_fst_off hw (by linarith [D.le, D.pos]) (by linarith [D.pos])).2 h1

variable (hT : IsClopen (Subtype.val ⁻¹' T : Set (doubleSum w f g)))

include hT

/-- The label of a side is locally constant. -/
theorem eventually_sideLabel (hw : 0 < w) (hwr : w < r / 4) {x : N} (hx : |phase g x| < r)
    (hx' : phase f x ≠ 0) : ∀ᶠ y in 𝓝 x, sideLabel D T y = sideLabel D T x := by
  set O := {y : N | |phase g y| < r ∧ phase f y ≠ 0}
  have hO : IsOpen O := by
    rw [show O = {y : N | |phase g y| < r} ∩ {y | |phase f y| ≠ 0} by
      ext y; simp [O]]
    exact (isOpen_lt (Circle.continuous_abs_phase g.continuous) continuous_const).inter
      (isOpen_ne_fun (Circle.continuous_abs_phase f.continuous) continuous_const)
  let F : O → doubleSum w f g := fun y => ⟨D.side y, side_mem_doubleSum hw hwr y.2.1 y.2.2⟩
  have hF : Continuous F := (D.continuousOn_side.domRestrict).subtype_mk _
  have hev : ∀ᶠ y : O in 𝓝 ⟨x, hx, hx'⟩, ((F y : N) ∈ T ↔ D.side x ∈ T) := by
    by_cases hs : D.side x ∈ T
    · filter_upwards [(hT.isOpen.preimage hF).mem_nhds (show (⟨x, hx, hx'⟩ : O) ∈ _ from hs)]
        with y hy
      exact iff_of_true hy hs
    · filter_upwards [(hT.compl.isOpen.preimage hF).mem_nhds
        (show (⟨x, hx, hx'⟩ : O) ∈ _ from hs)] with y hy
      exact iff_of_false hy hs
  rw [nhds_subtype_eq_comap, eventually_comap] at hev
  filter_upwards [hev, hO.mem_nhds ⟨hx, hx'⟩] with y hy hyO
  simp only [sideLabel, decide_eq_decide]
  exact hy ⟨y, hyO⟩ rfl

/-- The label of an arc is locally constant on the crossing. -/
theorem eventually_arcLabel (hw : 0 < w) (hwr : w < r / 4) (j : Bool) {c : N}
    (hc : c ∈ crossingSet f g) :
    ∀ᶠ d in 𝓝[crossingSet f g] c, arcLabel D T j d = arcLabel D T j c := by
  have habs : |arcEnd r j| < r := by rw [abs_arcEnd D]; linarith [D.pos]
  have h0 : |((0 : ℝ))| < r := by rw [abs_zero]; exact D.pos
  have hmem : ∀ d : crossingSet f g, D.place d (arcEnd r j, 0) ∈ doubleSum w f g := fun d => by
    obtain ⟨e1, e2⟩ := D.phase_place d.2 (q := (arcEnd r j, 0)) habs h0
    refine (mem_doubleSum_iff_of_fst_off hw (by linarith [D.le, D.pos]) ?_).2
      (Circle.phase_eq_zero_iff.1 e2)
    rw [e1, abs_arcEnd D]
    linarith [D.pos]
  let F : crossingSet f g → doubleSum w f g := fun d => ⟨_, hmem d⟩
  have hF : Continuous F :=
    (D.continuous_place.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  have hev : ∀ᶠ d : crossingSet f g in 𝓝 ⟨c, hc⟩,
      ((F d : N) ∈ T ↔ D.place c (arcEnd r j, 0) ∈ T) := by
    by_cases hs : D.place c (arcEnd r j, 0) ∈ T
    · filter_upwards [(hT.isOpen.preimage hF).mem_nhds
        (show (⟨c, hc⟩ : crossingSet f g) ∈ _ from hs)] with y hy
      exact iff_of_true hy hs
    · filter_upwards [(hT.compl.isOpen.preimage hF).mem_nhds
        (show (⟨c, hc⟩ : crossingSet f g) ∈ _ from hs)] with y hy
      exact iff_of_false hy hs
  rw [nhdsWithin_eq_map_subtype_coe hc, eventually_map]
  filter_upwards [hev] with d hd
  simpa only [arcLabel, decide_eq_decide] using hd

/-- On an arc over a crossing point the part has the label of the arc. -/
theorem mem_iff_arcLabel (hw : 0 < w) (hwr : w < r / 4) {x : N} (hx : x ∈ crossingBox f g r)
    {j : Bool} (hj : (phase f x, phase g x) ∈ sumCurve w j) :
    x ∈ T ↔ arcLabel D T j (D.foot x) = true := by
  set c := D.foot x
  have hc : c ∈ crossingSet f g := D.foot_mem hx
  have hball : ∀ {q : ℝ × ℝ}, q ∈ ball (0 : ℝ × ℝ) r → |q.1| < r ∧ |q.2| < r := fun {q} hq => by
    rwa [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hq
  have hend : (arcEnd r j, (0 : ℝ)) ∈ sumCurve w j ∩ ball 0 r := by
    refine ⟨?_, ?_⟩
    · cases j
      · show riseWindow w (arcEnd r false) + riseWindow w 0 = _
        rw [riseWindow_zero, riseWindow_of_le hw (by simp [arcEnd]; linarith [D.pos])]
        simp
      · show riseWindow w (arcEnd r true) + riseWindow w 0 = _
        rw [riseWindow_zero, riseWindow_of_ge hw (by simp [arcEnd]; linarith [D.pos])]
        norm_num
    · rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_arcEnd D, norm_zero,
        max_eq_left D.half_pos.le]
      linarith [D.pos]
  have key := mem_iff_mem_of_isPreconnected hT
    ((isArc_sumCurve hw (show w < r by linarith) j).isPreconnected.image (D.place c)
      (D.continuous_place.comp (continuous_const.prodMk continuous_id)).continuousOn)
    (by
      rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
      obtain ⟨e1, e2⟩ := D.phase_place hc (hball hq').1 (hball hq').2
      refine (mem_doubleSum_iff hw (D.abs_lt_half ?_) (D.abs_lt_half ?_)).2 ⟨j, ?_⟩
      · rw [e1]; exact (hball hq').1
      · rw [e2]; exact (hball hq').2
      · rw [e1, e2]; exact hq)
    (a := x) (b := D.place c (arcEnd r j, 0))
    ⟨(phase f x, phase g x), ⟨hj, by
      rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt hx.1 hx.2⟩, D.place_foot⟩ (mem_image_of_mem _ hend)
  simpa [arcLabel] using key

/-- In the box off the middle the label of a side is that of the arc on its side. -/
theorem sideLabel_eq_arcLabel (hw : 0 < w) (hwr : w < r / 4) {x : N}
    (hx : x ∈ crossingBox f g r) (hx' : phase f x ≠ 0) :
    sideLabel D T x = arcLabel D T (decide (0 < phase f x)) (D.foot x) := by
  set c := D.foot x
  have hc : c ∈ crossingSet f g := D.foot_mem hx
  set j := decide (0 < phase f x) with hj
  set I : Set ℝ := if j then Ioo 0 r else Ioo (-r) 0 with hI
  have hIc : Convex ℝ I := by
    rw [hI]; split_ifs <;> exact convex_Ioo _ _
  have hIr : ∀ s ∈ I, |s| < r ∧ s ≠ 0 := fun s hs => by
    rw [hI] at hs
    split_ifs at hs
    · exact ⟨abs_lt.2 ⟨by linarith [hs.1, D.pos], hs.2⟩, hs.1.ne'⟩
    · exact ⟨abs_lt.2 ⟨hs.1, by linarith [hs.2, D.pos]⟩, hs.2.ne⟩
  have hxI : phase f x ∈ I := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx.1
    rw [hI, hj]
    split_ifs with h
    · exact ⟨of_decide_eq_true h, h2⟩
    · exact ⟨h1, lt_of_le_of_ne (not_lt.1 fun hh => h (decide_eq_true hh)) hx'⟩
  have heI : arcEnd r j ∈ I := by
    rw [hI]
    cases j <;> simp only [arcEnd, if_true, if_false, Bool.false_eq_true] <;> constructor <;>
      linarith [D.pos]
  have hcont : ContinuousOn (fun q => D.side (D.place c q)) (I ×ˢ Ioo (-r) r) :=
    D.continuousOn_side.comp
      (D.continuous_place.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun q hq => by
        obtain ⟨e1, e2⟩ := D.phase_place hc (hIr _ hq.1).1 (abs_lt.2 hq.2)
        exact ⟨by rw [show phase g (D.place c q) = q.2 from e2]; exact abs_lt.2 hq.2,
          by rw [show phase f (D.place c q) = q.1 from e1]; exact (hIr _ hq.1).2⟩
  have key := mem_iff_mem_of_isPreconnected hT
    ((hIc.prod (convex_Ioo (-r) r)).isPreconnected.image _ hcont)
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨e1, e2⟩ := D.phase_place hc (hIr _ hq.1).1 (abs_lt.2 hq.2)
      exact side_mem_doubleSum hw hwr (by rw [e2]; exact abs_lt.2 hq.2)
        (by rw [e1]; exact (hIr _ hq.1).2))
    (a := D.side x) (b := D.place c (arcEnd r j, 0))
    ⟨(phase f x, phase g x), ⟨hxI, abs_lt.1 hx.2⟩, congrArg D.side D.place_foot⟩
    ⟨(arcEnd r j, 0), ⟨heI, by linarith [D.pos], D.pos⟩, D.side_place hc (abs_arcEnd D j)⟩
  simpa [sideLabel, arcLabel] using key

/-- The same for the other sheet. -/
theorem sideLabel_symm_eq_arcLabel (hw : 0 < w) (hwr : w < r / 4) {x : N}
    (hx : x ∈ crossingBox f g r) (hx' : phase g x ≠ 0) :
    sideLabel D.symm T x = arcLabel D T (decide (0 < phase g x)) (D.foot x) := by
  set c := D.foot x
  have hc : c ∈ crossingSet f g := D.foot_mem hx
  set j := decide (0 < phase g x) with hj
  set I : Set ℝ := if j then Ioo 0 r else Ioo (-r) 0 with hI
  have hIc : Convex ℝ I := by
    rw [hI]; split_ifs <;> exact convex_Ioo _ _
  have hIr : ∀ s ∈ I, |s| < r ∧ s ≠ 0 := fun s hs => by
    rw [hI] at hs
    split_ifs at hs
    · exact ⟨abs_lt.2 ⟨by linarith [hs.1, D.pos], hs.2⟩, hs.1.ne'⟩
    · exact ⟨abs_lt.2 ⟨hs.1, by linarith [hs.2, D.pos]⟩, hs.2.ne⟩
  have hxI : phase g x ∈ I := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx.2
    rw [hI, hj]
    split_ifs with h
    · exact ⟨of_decide_eq_true h, h2⟩
    · exact ⟨h1, lt_of_le_of_ne (not_lt.1 fun hh => h (decide_eq_true hh)) hx'⟩
  have heI : arcEnd r j ∈ I := by
    rw [hI]
    cases j <;> simp only [arcEnd, if_true, if_false, Bool.false_eq_true] <;> constructor <;>
      linarith [D.pos]
  have hsym : |phase g (D.place c (0, arcEnd r j))| = r / 2 ∧
      f (D.place c (0, arcEnd r j)) = 1 := by
    obtain ⟨e1, e2⟩ := D.phase_place hc (q := (0, arcEnd r j)) (by simpa using D.pos)
      (hIr _ heI).1
    exact ⟨by rw [e2, abs_arcEnd D], Circle.phase_eq_zero_iff.1 e1⟩
  have hmemd : ∀ {y : N}, |phase f y| < r → phase g y ≠ 0 → D.symm.side y ∈ doubleSum w f g :=
    fun {y} h1 h2 => by
      rw [show doubleSum w f g = doubleSum w g f by simp only [doubleSum, sumMap_comm]]
      exact side_mem_doubleSum hw hwr h1 h2
  have hcont : ContinuousOn (fun q => D.symm.side (D.place c q)) (Ioo (-r) r ×ˢ I) :=
    D.symm.continuousOn_side.comp
      (D.continuous_place.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun q hq => by
        obtain ⟨e1, e2⟩ := D.phase_place hc (abs_lt.2 hq.1) (hIr _ hq.2).1
        exact ⟨by rw [show phase f (D.place c q) = q.1 from e1]; exact abs_lt.2 hq.1,
          by rw [show phase g (D.place c q) = q.2 from e2]; exact (hIr _ hq.2).2⟩
  have key := mem_iff_mem_of_isPreconnected hT
    (((convex_Ioo (-r) r).prod hIc).isPreconnected.image _ hcont)
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨e1, e2⟩ := D.phase_place hc (abs_lt.2 hq.1) (hIr _ hq.2).1
      exact hmemd (by rw [e1]; exact abs_lt.2 hq.1) (by rw [e2]; exact (hIr _ hq.2).2))
    (a := D.symm.side x) (b := D.place c (0, arcEnd r j))
    ⟨(phase f x, phase g x), ⟨abs_lt.1 hx.1, hxI⟩,
      congrArg D.symm.side D.place_foot⟩
    ⟨(0, arcEnd r j), ⟨⟨by linarith [D.pos], D.pos⟩, heI⟩,
      D.symm.side_of_level hsym.2 hsym.1.ge⟩
  obtain ⟨e1, e2⟩ := D.phase_place hc (q := (0, arcEnd r j)) (by simpa using D.pos) (hIr _ heI).1
  have harc : D.place c (0, arcEnd r j) ∈ T ↔ arcLabel D T j c = true := by
    have hfoot : D.foot (D.place c (0, arcEnd r j)) = c :=
      D.foot_place hc (by simpa using D.pos) (hIr _ heI).1
    conv_rhs => rw [← hfoot]
    refine mem_iff_arcLabel hT hw hwr (D.place_mem hc (by simpa using D.pos) (hIr _ heI).1) ?_
    rw [e1, e2]
    show riseWindow w 0 + riseWindow w (arcEnd r j) = _
    cases j
    · rw [riseWindow_zero, riseWindow_of_le hw (by simp [arcEnd]; linarith [D.pos])]
      simp
    · rw [riseWindow_zero, riseWindow_of_ge hw (by simp [arcEnd]; linarith [D.pos])]
      norm_num
  rw [Bool.eq_iff_iff]
  simpa [sideLabel] using key.trans harc

/-- On the second sheet off the window the part has the label of the side. -/
theorem mem_iff_sideLabel (hw : 0 < w) (hwr : w < r / 4) {x : N} (hx : g x = 1)
    (hx' : w < |phase f x|) : x ∈ T ↔ sideLabel D T x = true := by
  have hv : phase g x = 0 := Circle.phase_eq_zero_iff.2 hx
  rcases lt_or_ge |phase f x| (r / 2) with h | h
  · have hbox : x ∈ crossingBox f g r := ⟨by linarith [D.pos], by rw [hv, abs_zero]; exact D.pos⟩
    have hne : phase f x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hx'; linarith
    rw [sideLabel_eq_arcLabel hT hw hwr hbox hne]
    refine mem_iff_arcLabel hT hw hwr hbox ?_
    show riseWindow w (phase f x) + riseWindow w (phase g x) = _
    rw [hv, riseWindow_zero]
    rcases le_abs.1 hx'.le with h1 | h1
    · rw [riseWindow_of_ge hw h1, if_pos (decide_eq_true (hw.trans_le h1))]
      norm_num
    · rw [riseWindow_of_le hw (by linarith), if_neg (by simp; linarith)]
      norm_num
  · simp [sideLabel, D.side_of_level hx h]

end Manifold3.JunkSwap

end
