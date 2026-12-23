import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSides.Gaps
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.LevelArcs
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.MeridianDiscs
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Transport
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.Marks
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.SettingSurgery

/-!
# Drawing the arcs between a surgery sphere and a good level

The trace on a good level runs in rays inside the meridian discs at the points of the knot, so it
pairs the ends of the rays by arcs. The map of the surgery carries these arcs to the reducing
sphere, a point of the ray towards a mark to the point at the same radius of the ray towards that
point of the knot in the disc over the mark.

## Main results

* `Canon.PropertyR.SurgerySphere.GoodLevel.nonempty_drawing`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

local instance maps_nonempty : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

namespace Canon.PropertyR.SurgerySphere.GoodLevel

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {K : Knot} {S : SurgerySphere K} (L : S.GoodLevel)

local instance : NeZero L.points.card := ⟨L.points_nonempty.card_pos.ne'⟩

variable [NeZero S.marks.card]

/-- The meridian discs on the two spheres, as charts numbered by the gaps. -/
private structure Discs where
  markAngle : ZMod S.marks.card → ℝ
  markStop : ZMod S.marks.card → ℝ
  marks_gaps : CircleGaps S.marks markAngle markStop
  pointAngle : ZMod L.points.card → ℝ
  pointStop : ZMod L.points.card → ℝ
  points_gaps : CircleGaps L.points pointAngle pointStop
  markSide : ZMod S.marks.card → Bool
  markChart : ZMod S.marks.card → ℂ → Sphere2
  contDiffOn_markChart : ∀ i, ContDiffOn ℝ ∞ (fun w => (markChart i w).1) (ball 0 2)
  injOn_markChart : ∀ i, InjOn (markChart i) (ball 0 2)
  markDet_pos : ∀ i, ∀ w ∈ ball 0 2, 0 < chartDet (markChart i) w
  disjoint_markChart : Pairwise fun i k =>
    Disjoint (markChart i '' ball 0 2) (markChart k '' ball 0 2)
  collar_markChart : ∀ i, ∀ w ∈ ball (0 : ℂ) 2,
    S.collar (markChart i (mirror (markSide i) w), 0) =
      S.newTube (Circle.exp (markAngle i), w / 2)
  markSide_eq : ∃ e : ℤˣ, ∀ i, markSide i = decide (S.markSign (Circle.exp (markAngle i)) = e)
  pointSide : ZMod L.points.card → Bool
  pointChart : ZMod L.points.card → ℂ → Sphere2
  contDiffOn_pointChart : ∀ j, ContDiffOn ℝ ∞ (fun w => (pointChart j w).1) (ball 0 2)
  injOn_pointChart : ∀ j, InjOn (pointChart j) (ball 0 2)
  pointDet_pos : ∀ j, ∀ w ∈ ball 0 2, 0 < chartDet (pointChart j) w
  disjoint_pointChart : Pairwise fun j k =>
    Disjoint (pointChart j '' ball 0 2) (pointChart k '' ball 0 2)
  collar_pointChart : ∀ j, ∀ w ∈ ball (0 : ℂ) 2,
    L.collar (pointChart j (mirror (pointSide j) w), 0) =
      S.tube (Circle.exp (pointAngle j), w / 2)
  pointSide_eq_iff : ∀ j l, pointSide j = pointSide l ↔
    (0 < deriv (fun t => L.side (S.tube (Circle.exp (pointAngle j) * Circle.exp t, 0))) 0 ↔
      0 < deriv (fun t => L.side (S.tube (Circle.exp (pointAngle l) * Circle.exp t, 0))) 0)

private theorem nonempty_discs : Nonempty L.Discs := by
  classical
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := exists_circle_gaps S.marks
  obtain ⟨c, d, k1, k2, k3, k4, k5, k6⟩ := exists_circle_gaps L.points
  have hM : CircleGaps S.marks a b := ⟨h1, h2, h3, h4, h5, h6⟩
  have hP : CircleGaps L.points c d := ⟨k1, k2, k3, k4, k5, k6⟩
  obtain ⟨sQ, χQ, hQs, hQi, hQd, hQj, hQc, e, hQe⟩ := exists_vertexCharts S.surgered.orientation
    S.collar_isOpenEmbedding S.collar_isLocalDiffeomorph
    (S.gluing.newTube_isOpenEmbedding ()).injective (S.gluing.newTube_isLocalDiffeomorph ())
    a (fun i => S.markSign (Circle.exp (a i)))
    (fun i k h => h1.injOn (mem_univ i) (mem_univ k) h)
    (fun i w _ => (S.newTube_mem_iff _ w).2 (h1.mapsTo (mem_univ i)))
    (fun i => S.eventually_newTube_sign (h1.mapsTo (mem_univ i)) rfl 0)
  let D : ZMod L.points.card → ℝ := fun j =>
    deriv (fun t => L.side (S.tube (Circle.exp (c j) * Circle.exp t, 0))) 0
  have hon : ∀ j, ∀ w : ℂ, ‖w‖ ≤ 1 →
      S.tube (Circle.exp (c j), w) ∈ range fun y => L.collar (y, 0) := fun j w hw =>
    (L.side_eq_zero_iff _).1 ((L.tube_mem_iff _ w hw).2 (k1.mapsTo (mem_univ j)))
  have hsign : ∀ j, ∀ᶠ θ in 𝓝 (c j), S.tube (Circle.exp θ, 0) ∈ range L.collar ∧
      (0 < Function.extend L.collar Prod.snd 0 (S.tube (Circle.exp θ, 0)) ↔
        0 < (((if 0 < D j then 1 else -1 : ℤˣ) : ℤ) : ℝ) * (θ - c j)) := fun j => by
    have hne := L.crossing _ (k1.mapsTo (mem_univ j))
    have hd := (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    rw [← sub_self (c j)] at hd
    have hg : HasDerivAt (fun θ => L.side (S.tube (Circle.exp θ, 0))) (D j) (c j) := by
      have := hd.comp_sub_const (c j) (c j)
      simpa [← Circle.exp_add, D] using this
    have h0 : L.side (S.tube (Circle.exp (c j), 0)) = 0 :=
      (L.tube_mem_iff _ 0 (by simp)).2 (k1.mapsTo (mem_univ j))
    have hopen : ∀ᶠ θ in 𝓝 (c j), S.tube (Circle.exp θ, 0) ∈ range L.collar := by
      refine (S.seifert.1.isOpenEmbedding.continuous.comp
        (Circle.exp.continuous.prodMk continuous_const)).continuousAt.preimage_mem_nhds
        (L.collar_isOpenEmbedding.isOpen_range.mem_nhds ?_)
      obtain ⟨y, hy⟩ := hon j 0 (by simp)
      exact ⟨(y, 0), hy⟩
    filter_upwards [eventually_pos_iff_units hg h0 hne, hopen] with θ hθ hr
    obtain ⟨⟨y, t⟩, hy⟩ := hr
    exact ⟨⟨(y, t), hy⟩, by
      rw [← hθ, ← hy, L.collar_isOpenEmbedding.injective.extend_apply, L.side_collar_pos]⟩
  obtain ⟨sP, χP, hPs, hPi, hPd, hPj, hPc, e', hPe⟩ := exists_vertexCharts
    (ManifoldOrientation.sphere 3) L.collar_isOpenEmbedding L.collar_isLocalDiffeomorph
    S.seifert.1.isOpenEmbedding.injective S.seifert.1.isLocalDiffeomorph c _
    (fun j k h => k1.injOn (mem_univ j) (mem_univ k) h) (fun j w hw => hon j w hw.le) hsign
  refine ⟨⟨a, b, hM, c, d, hP, sQ, χQ, hQs, hQi, hQd, hQj, hQc, ⟨e, hQe⟩, sP, χP, hPs, hPi, hPd,
    hPj, hPc, fun j l => ?_⟩⟩
  change sP j = sP l ↔ (0 < D j ↔ 0 < D l)
  rw [hPe, hPe]
  by_cases hj : 0 < D j <;> by_cases hl : 0 < D l <;>
    rcases Int.units_eq_one_or e' with rfl | rfl <;> simp [hj, hl]

namespace Discs

variable {L} (C : L.Discs)

/-- The point of the rim over a mark, seen on the level. -/
private def pointRim (j : ZMod L.points.card) (i : ZMod S.marks.card) : ℂ :=
  mirror (C.pointSide j) (Circle.exp (C.markAngle i) : ℂ)

/-- The point of the rim over a point of the knot, seen on the surgery sphere. -/
private def markRim (i : ZMod S.marks.card) (j : ZMod L.points.card) : ℂ :=
  mirror (C.markSide i) (Circle.exp (C.pointAngle j) : ℂ)

private theorem norm_pointRim (j i) : ‖C.pointRim j i‖ = 1 := by simp [pointRim]

private theorem norm_markRim (i j) : ‖C.markRim i j‖ = 1 := by simp [markRim]

private theorem mem_ball {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) {p : ℂ} (hp : ‖p‖ = 1) :
    (r : ℂ) * p ∈ ball (0 : ℂ) 2 := by simp [hp, abs_of_pos hr.1, hr.2]

/-- A point of a ray on the level, in the tube. -/
private theorem collar_pointChart_ray (j i) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    L.collar (C.pointChart j ((r : ℂ) * C.pointRim j i), 0) =
      S.tube (Circle.exp (C.pointAngle j), ((r / 2 : ℝ) : ℂ) * Circle.exp (C.markAngle i)) := by
  have h := C.collar_pointChart j _
    (mem_ball (p := (Circle.exp (C.markAngle i) : ℂ)) hr (by simp))
  rw [mirror_real_mul] at h
  rw [pointRim, h]
  congr 2
  push_cast
  ring

/-- The rays correspond under the transport. -/
private theorem transport_ray (j i) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    C.pointChart j ((r : ℂ) * C.pointRim j i) ∈ L.pointZeros ∧
      L.transport (C.pointChart j ((r : ℂ) * C.pointRim j i)) =
        C.markChart i ((r : ℂ) * C.markRim i j) := by
  have hr2 : 0 < r / 2 := half_pos hr.1
  have hmem : C.pointChart j ((r : ℂ) * C.pointRim j i) ∈ L.pointZeros := by
    show L.collar _ ∈ S.planar
    rw [C.collar_pointChart_ray j i hr, S.tube_mem_planar_iff _ _ hr2]
    exact C.marks_gaps.bijOn.mapsTo (mem_univ i)
  refine ⟨hmem, L.transport_eq ?_⟩
  have h := C.collar_markChart i _
    (mem_ball (p := (Circle.exp (C.pointAngle j) : ℂ)) hr (by simp))
  rw [mirror_real_mul] at h
  rw [C.collar_pointChart_ray j i hr, S.map_tube _ _ hr2, markRim, h]
  congr 2
  push_cast
  ring

/-- Inside the discs on the level the trace is the rays. -/
private theorem mem_pointZeros_iff (j : ZMod L.points.card) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) :
    C.pointChart j w ∈ L.pointZeros ↔
      ∃ i, ∃ r ∈ Ioo (0 : ℝ) 2, w = (r : ℂ) * C.pointRim j i := by
  refine ⟨fun h => ?_, fun ⟨i, r, hr, he⟩ => he ▸ (C.transport_ray j i hr).1⟩
  have hc := C.collar_pointChart j _ (mapsTo_mirror (C.pointSide j) hw)
  rw [mirror_mirror] at hc
  have hp : L.collar (C.pointChart j w, 0) ∈ S.planar := h
  rw [hc] at hp
  have hw0 : w ≠ 0 := fun h0 => hp.1 ⟨Circle.exp (C.pointAngle j), by simp [h0]⟩
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set w' := mirror (C.pointSide j) w with hw'
  have hn : ‖w'‖ = ‖w‖ := norm_mirror _ _
  have hpol : w' = (‖w‖ : ℂ) * Circle.exp (Complex.arg w') := by
    rw [← hn, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  rw [hpol, show (‖w‖ : ℂ) * Circle.exp (Complex.arg w') / 2 =
    ((‖w‖ / 2 : ℝ) : ℂ) * Circle.exp (Complex.arg w') by push_cast; ring,
    S.tube_mem_planar_iff _ _ (half_pos hwpos)] at hp
  obtain ⟨i, -, hi⟩ := C.marks_gaps.bijOn.surjOn hp
  simp only at hi
  refine ⟨i, ‖w‖, ⟨hwpos, mem_ball_zero_iff.1 hw⟩, ?_⟩
  rw [pointRim, hi, ← mirror_real_mul, ← hpol, hw', mirror_mirror]

/-- Only the rays on the level are carried into the discs over the marks. -/
private theorem exists_ray_of_transport_eq {y : Sphere2} (hy : y ∈ L.pointZeros)
    (i : ZMod S.marks.card) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2)
    (h : L.transport y = C.markChart i w) : ∃ j, ∃ r ∈ Ioo (0 : ℝ) 2,
      y = C.pointChart j ((r : ℂ) * C.pointRim j i) ∧ w = (r : ℂ) * C.markRim i j := by
  set x := L.collar (y, 0)
  have hx : x ∈ (⋃ _ : Unit, coreCircle S.tube)ᶜ := by rw [iUnion_const]; exact hy.1
  have hc := C.collar_markChart i _ (mapsTo_mirror (C.markSide i) hw)
  rw [mirror_mirror, ← h, L.collar_transport hy] at hc
  set w' := mirror (C.markSide i) w with hw'
  have hn : ‖w'‖ = ‖w‖ := norm_mirror _ _
  have hw0 : w ≠ 0 := fun h0 => S.gluing.map_notMem_core hx ()
    ⟨Circle.exp (C.markAngle i), by rw [hc, hw', h0]; simp⟩
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hr : ‖w‖ < 2 := mem_ball_zero_iff.1 hw
  set z := Circle.exp (Complex.arg w')
  have hpol : w' = (‖w‖ : ℂ) * z := by
    rw [← hn, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  set q : ℂ := ((‖w‖ / 2 : ℝ) : ℂ) * Circle.exp (C.markAngle i) with hq
  have hxt : x = S.tube (z, q) := by
    refine S.gluing.injOn hx ?_ ?_
    · rw [iUnion_const]
      exact S.gluing.notMem_core () () (mul_ne_zero
        (mod_cast (half_pos hwpos).ne') (Circle.coe_ne_zero _))
    · rw [hc, S.map_tube _ _ (half_pos hwpos), hpol]
      congr 2
      push_cast
      ring
  have hz : z ∈ L.points := (L.tube_mem_iff z q (by
    rw [hq, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hwpos).le]
    linarith)).1 (hxt ▸ (L.side_eq_zero_iff _).2 (mem_range_self y))
  obtain ⟨j, -, hj⟩ := C.points_gaps.bijOn.surjOn hz
  simp only at hj
  refine ⟨j, ‖w‖, ⟨hwpos, hr⟩, congrArg Prod.fst (L.collar_isOpenEmbedding.injective
    (a₁ := (y, (0 : ℝ))) (a₂ := (_, (0 : ℝ))) ?_), ?_⟩
  · rw [C.collar_pointChart_ray j i ⟨hwpos, hr⟩, hj]
    exact hxt
  · rw [markRim, hj, ← mirror_real_mul, ← hpol, hw', mirror_mirror]

/-- The trace on the level, with the meridian discs at the points of the knot. -/
private def rays : RayLevel (ZMod L.points.card)
    (GraphDart (ZMod L.points.card) S.marks.card) :=
  { toPuncturedLevel := L.traceLevel (fun j => C.pointChart j 0)
      (fun j => Circle.exp (C.pointAngle j))
      (fun p hp => by obtain ⟨j, -, hj⟩ := C.points_gaps.bijOn.surjOn hp; exact ⟨j, hj⟩)
      (fun j => by simpa using C.collar_pointChart j 0 (mem_ball_self two_pos))
    chart := C.pointChart
    centre_eq := fun _ => rfl
    contDiffOn_chart := C.contDiffOn_pointChart
    injOn_chart := C.injOn_pointChart
    chartDet_pos := C.pointDet_pos
    disjoint_chart := C.disjoint_pointChart
    base := Prod.fst
    point := fun d => C.pointRim d.1 d.2
    norm_point := fun d => C.norm_pointRim _ _
    eq_of_point_eq := fun {d e} hb hp => by
      obtain ⟨j, i⟩ := d
      obtain ⟨j', k⟩ := e
      obtain rfl : j = j' := hb
      exact Prod.ext rfl (C.marks_gaps.bijOn.injOn (mem_univ i) (mem_univ k)
        (Circle.coe_inj.1 ((mirror (C.pointSide j)).injective hp)))
    mem_zeros_iff := fun j w hw => by
      refine ((L.mem_pointZeros_iff _).symm.trans (C.mem_pointZeros_iff j hw)).trans ?_
      exact ⟨fun ⟨i, r, hr, he⟩ => ⟨(j, i), r, rfl, hr, he⟩,
        fun ⟨⟨_, i⟩, r, hb, hr, he⟩ => by cases hb; exact ⟨i, r, hr, he⟩⟩ }

/-- Across the ray towards a mark the coordinate rises with the sign of the mark. -/
private theorem raySlope_pos_iff (d : GraphDart (ZMod L.points.card) S.marks.card)
    (hne : C.rays.raySlope d ≠ 0) : 0 < C.rays.raySlope d ↔
      ((S.markSign (Circle.exp (C.markAngle d.2)) = 1) ↔ C.pointSide d.1 = true) := by
  obtain ⟨j, i⟩ := d
  set a := C.markAngle i
  set s := C.pointSide j
  set p := C.pointRim j i with hp
  set F : ℂ → EuclideanSpace ℝ (Fin 3) := fun w => (C.pointChart j w).1
  have hp2 : p ∈ ball (0 : ℂ) 2 := by simp [p, C.norm_pointRim]
  have hF : HasFDerivAt F (fderiv ℝ F p) p :=
    (((C.contDiffOn_pointChart j).differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hp2)).hasFDerivAt
  have hexp : HasDerivAt (fun θ : ℝ => (Circle.exp θ : ℂ))
      ((Circle.exp a : ℂ) * Complex.I) a := by
    simpa [Circle.coe_exp] using ((hasDerivAt_id a).ofReal_comp.mul_const Complex.I).cexp
  have hh : HasDerivAt (fun θ : ℝ => mirror s (Circle.exp θ : ℂ))
      (mirror s ((Circle.exp a : ℂ) * Complex.I)) a :=
    ((mirror s : ℂ →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivAt a hexp
  have hzero : C.pointChart j p ∈ L.pointZeros := by
    simpa [p] using (C.transport_ray j i (r := 1) ⟨one_pos, one_lt_two⟩).1
  obtain ⟨hdom, hval⟩ := (L.mem_pointZeros_iff _).1 hzero
  have hG : HasFDerivAt L.traceFun (fderiv ℝ L.traceFun (F p)) (F p) :=
    ((L.contDiffOn_traceFun.differentiableOn (by simp)).differentiableAt
      (L.isOpen_traceDom.mem_nhds hdom)).hasFDerivAt
  set D := fderiv ℝ L.traceFun (F p) (fderiv ℝ F p (mirror s ((Circle.exp a : ℂ) * Complex.I)))
  have hg : HasDerivAt (fun θ => L.traceFun (F (mirror s (Circle.exp θ : ℂ)))) D a :=
    HasFDerivAt.comp_hasDerivAt_of_eq a hG (HasFDerivAt.comp_hasDerivAt_of_eq a hF hh rfl) rfl
  have hev : ∀ᶠ θ in 𝓝 a, (0 < L.traceFun (F (mirror s (Circle.exp θ : ℂ))) ↔
      0 < ((S.markSign (Circle.exp a) : ℤ) : ℝ) * (θ - a)) := by
    filter_upwards [S.eventually_meridian_sign (C.marks_gaps.bijOn.mapsTo (mem_univ i)) rfl
      (Circle.exp (C.pointAngle j)) (r := 1 / 2) (by norm_num)] with θ hθ
    have hc : L.collar (C.pointChart j (mirror s (Circle.exp θ : ℂ)), 0) =
        S.tube (Circle.exp (C.pointAngle j), ((1 / 2 : ℝ) : ℂ) * Circle.exp θ) := by
      rw [C.collar_pointChart j _ (by simp)]
      congr 2
      push_cast
      ring
    have : L.traceFun (F (mirror s (Circle.exp θ : ℂ))) =
        S.collarHeight (S.tube (Circle.exp (C.pointAngle j),
          ((1 / 2 : ℝ) : ℂ) * Circle.exp θ)) := by
      simp only [F, traceFun_coe, hc]
      exact S.coordinate_eq_collarHeight hθ.1
    rw [this]
    exact hθ.2
  have hD : D = if s then C.rays.raySlope (j, i) else -C.rays.raySlope (j, i) := by
    show D = if s then fderiv ℝ L.traceFun (F p) (fderiv ℝ F p (Complex.I * p))
      else -fderiv ℝ L.traceFun (F p) (fderiv ℝ F p (Complex.I * p))
    simp only [D, hp, pointRim, s]
    cases C.pointSide j <;> simp [a, mul_comm Complex.I]
  have hD0 : D ≠ 0 := by rw [hD]; split <;> simpa using hne
  have key := deriv_pos_iff_eq_one hg hval hD0 hev
  rcases lt_or_gt_of_ne hne with hlt | hlt <;> cases hs : s <;>
    simp [hD, hs, hlt, hlt.not_gt] at key ⊢ <;> simpa [s, hs] using key

end Discs

/-- The step to the next label anticlockwise. -/
private def step {V : Type*} {n : ℕ} (side : V → Bool) : Equiv.Perm (GraphDart V n) :=
  Equiv.prodShear (Equiv.refl V) fun v => if side v then Equiv.addRight 1 else Equiv.subRight 1

private theorem step_apply {V : Type*} {n : ℕ} (side : V → Bool) (d : GraphDart V n) :
    step side d = (d.1, if side d.1 then d.2 + 1 else d.2 - 1) := by
  cases h : side d.1 <;> simp [step, h]

/-- **The two drawings exist.** -/
theorem nonempty_drawing : Nonempty L.Drawing := by
  classical
  obtain ⟨C⟩ := L.nonempty_discs
  obtain ⟨flip, arc, hff, hfne, hac, has, had, hai, ha0, haf, heq, haz, -, hchart, hclosed,
    hslope, hsigns⟩ := C.rays.exists_arcs
  have hz : ∀ d t, arc d t ∈ L.pointZeros := fun d t => (L.mem_pointZeros_iff _).2 (haz d t)
  have hsmT := fun d => L.contDiff_transport_comp (has d) (had d) (hz d)
  -- the drawing on the level
  let GP : SphereGraph (ZMod L.points.card) (GraphDart (ZMod L.points.card) S.marks.card) :=
    { chart := C.pointChart
      contDiffOn_chart := C.contDiffOn_pointChart
      injOn_chart := C.injOn_pointChart
      chartDet_pos := C.pointDet_pos
      disjoint_chart := C.disjoint_pointChart
      base := Prod.fst
      point := fun d => C.pointRim d.1 d.2
      norm_point := C.rays.norm_point
      eq_of_point_eq := C.rays.eq_of_point_eq
      flip := flip
      flip_flip := hff
      flip_ne := hfne
      rotation := step C.pointSide
      base_rotation := fun d => by simp [step_apply]
      rotation_next := fun ⟨j, i⟩ => by
        obtain ⟨θ, hθ, h1, h2⟩ := C.marks_gaps.exists_next_angle (C.pointSide j) i
        refine ⟨θ, hθ, by simpa [step_apply, Discs.pointRim] using h1, ?_⟩
        rintro ⟨j', k⟩ hb
        obtain rfl : j' = j := hb
        exact h2 k
      arc := arc
      continuousOn_arc := hac
      contDiffOn_arc := fun d => ((has d).of_le (by simp)).contDiffOn
      deriv_arc_ne := fun d t _ => had d t
      injOn_arc := hai
      arc_zero := ha0
      arc_flip := haf
      eq_of_arc_eq := fun hs ht h => heq _ _ _ _ hs ht h
      chart_mem_arcs := hchart }
  -- the drawing on the surgery sphere
  let swap := Equiv.prodComm (ZMod S.marks.card) (ZMod L.points.card)
  let GQ : SphereGraph (ZMod S.marks.card) (GraphDart (ZMod S.marks.card) L.points.card) :=
    { chart := C.markChart
      contDiffOn_chart := C.contDiffOn_markChart
      injOn_chart := C.injOn_markChart
      chartDet_pos := C.markDet_pos
      disjoint_chart := C.disjoint_markChart
      base := Prod.fst
      point := fun d => C.markRim d.1 d.2
      norm_point := fun d => C.norm_markRim _ _
      eq_of_point_eq := fun {d e} hb hp => by
        obtain ⟨i, j⟩ := d
        obtain ⟨i', k⟩ := e
        obtain rfl : i = i' := hb
        exact Prod.ext rfl (C.points_gaps.bijOn.injOn (mem_univ j) (mem_univ k)
          (Circle.coe_inj.1 ((mirror (C.markSide i)).injective hp)))
      flip := (swap.trans flip).trans swap.symm
      flip_flip := fun d => by simp [swap, hff]
      flip_ne := fun d h => hfne (swap d) (swap.symm_apply_eq.1 h)
      rotation := step C.markSide
      base_rotation := fun d => by simp [step_apply]
      rotation_next := fun ⟨i, j⟩ => by
        obtain ⟨θ, hθ, h1, h2⟩ := C.points_gaps.exists_next_angle (C.markSide i) j
        refine ⟨θ, hθ, by simpa [step_apply, Discs.markRim] using h1, ?_⟩
        rintro ⟨i', k⟩ hb
        obtain rfl : i' = i := hb
        exact h2 k
      arc := fun d t => L.transport (arc (swap d) t)
      continuousOn_arc := fun d => L.continuousOn_transport.comp (hac _) fun t _ => hz _ t
      contDiffOn_arc := fun d => ((hsmT _).1.of_le (by simp)).contDiffOn
      deriv_arc_ne := fun d t _ => (hsmT _).2 t
      injOn_arc := fun d s hs t ht h => hai _ hs ht (L.injOn_transport (hz _ s) (hz _ t) h)
      arc_zero := fun ⟨i, j⟩ => by
        show L.transport (arc (j, i) 0) = _
        rw [ha0]
        show L.transport (C.pointChart j (C.pointRim j i)) = _
        simpa using (C.transport_ray j i (r := 1) ⟨one_pos, one_lt_two⟩).2
      arc_flip := fun d t => by simp [swap, haf]
      eq_of_arc_eq := fun {d e s t} hs ht h => by
        rcases heq _ _ _ _ hs ht (L.injOn_transport (hz _ s) (hz _ t) h) with h | h
        · exact Or.inl (swap.injective h)
        · exact Or.inr (swap.eq_symm_apply.2 h)
      chart_mem_arcs := fun i w hw => by
        simp only [mem_iUnion, mem_image]
        constructor
        · rintro ⟨d, t, ht, he⟩
          obtain ⟨j, r, hr, hy, hwr⟩ := C.exists_ray_of_transport_eq (hz _ t) i hw he
          have hball := Discs.mem_ball (p := C.pointRim j i) hr (C.norm_pointRim j i)
          obtain ⟨⟨j', i'⟩, r', hb, hr', hw'⟩ := (hchart j _ hball).1
            (mem_iUnion.2 ⟨swap d, t, ht, hy⟩)
          obtain rfl : r = r' := by
            have := congrArg (fun z : ℂ => ‖z‖) hw'
            simpa [C.norm_pointRim, C.rays.norm_point, abs_of_pos hr.1,
              abs_of_pos (zero_lt_one.trans_le hr'.1)] using this
          exact ⟨(i, j), r, rfl, hr', hwr⟩
        · rintro ⟨⟨i', j⟩, r, hb, hr, rfl⟩
          obtain rfl : i' = i := hb
          have hr0 : r ∈ Ioo (0 : ℝ) 2 := ⟨zero_lt_one.trans_le hr.1, hr.2⟩
          obtain ⟨d, t, ht, he⟩ := mem_iUnion.1 ((hchart j _
            (Discs.mem_ball hr0 (C.norm_pointRim j i'))).2 ⟨(j, i'), r, rfl, hr, rfl⟩)
          exact ⟨swap.symm d, t, ht, by
            rw [Equiv.apply_symm_apply, he]; exact (C.transport_ray j i' hr0).2⟩ }
  -- the carriers correspond
  have hcarrier : ∀ y ∈ L.pointZeros, L.transport y ∈ GQ.carrier ↔ y ∈ GP.carrier := by
    intro y hy
    simp only [SphereGraph.carrier, mem_union, mem_iUnion, mem_image]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨i, w, hw, he⟩
      obtain ⟨j, r, hr, hyj, rfl⟩ := C.exists_ray_of_transport_eq hy i
        (SphereGraph.closedBall_subset_ball hw) he.symm
      refine ⟨j, _, ?_, hyj.symm⟩
      simpa [C.norm_markRim, C.norm_pointRim] using hw
    · rintro ⟨j, w, hw, rfl⟩
      obtain ⟨i, r, hr, rfl⟩ :=
        (C.mem_pointZeros_iff j (SphereGraph.closedBall_subset_ball hw)).1 hy
      refine ⟨i, _, ?_, (C.transport_ray j i hr).2.symm⟩
      simpa [C.norm_markRim, C.norm_pointRim] using hw
    · rintro ⟨d, t, ht, he⟩
      exact ⟨swap d, t, ht, L.injOn_transport (hz _ t) hy he⟩
    · rintro ⟨d, t, ht, rfl⟩
      exact ⟨swap.symm d, t, ht, by simp [GQ, GP]⟩
  have hpz : L.pointZeros = C.rays.zeros := ext fun y => L.mem_pointZeros_iff y
  have hclP : IsClosed (L.pointZeros \ GP.carrier) := by rw [hpz]; exact hclosed
  have hclQ : IsClosed (L.markZeros \ GQ.carrier) := by
    have h : L.markZeros \ GQ.carrier = L.transport '' (L.pointZeros \ GP.carrier) := by
      rw [L.markZeros_eq]
      ext y'
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hn⟩
        exact ⟨y, ⟨hy, fun h => hn ((hcarrier y hy).2 h)⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, fun h => hn ((hcarrier y hy).1 h)⟩
    rw [h]
    exact (hclP.isCompact.image_of_continuousOn
      (L.continuousOn_transport.mono sdiff_subset)).isClosed
  obtain ⟨e, he⟩ := C.markSide_eq
  refine ⟨{
    markAngle := C.markAngle
    markStop := C.markStop
    marks_gaps := C.marks_gaps
    pointAngle := C.pointAngle
    pointStop := C.pointStop
    points_gaps := C.points_gaps
    markSide := C.markSide
    pointSide := C.pointSide
    markSide_eq_iff := fun i k => ?_
    pointSide_eq_iff := C.pointSide_eq_iff
    markDraw := GQ
    pointDraw := GP
    collar_markDraw := C.collar_markChart
    collar_pointDraw := C.collar_pointChart
    base_markDraw := fun _ => rfl
    base_pointDraw := fun _ => rfl
    point_markDraw := fun _ => rfl
    point_pointDraw := fun _ => rfl
    rotation_markDraw := step_apply _
    rotation_pointDraw := step_apply _
    flip_swap := fun d => by simp [GP, GQ, swap]
    parity := fun d => ?_
    arc_mem_planar := fun d t _ => hz d t
    map_arc := fun d t _ => (L.collar_transport (hz d t)).symm.trans (by simp [GQ, swap])
    isClosed_markCircles := hclQ
    isClosed_pointCircles := hclP }⟩
  · rw [he, he]
    rcases Int.units_eq_one_or e with rfl | rfl <;>
      rcases Int.units_eq_one_or (S.markSign (Circle.exp (C.markAngle i))) with h | h <;>
      rcases Int.units_eq_one_or (S.markSign (Circle.exp (C.markAngle k))) with h' | h' <;>
      simp [h, h']
  · obtain ⟨i, j⟩ := d
    show (C.markSide i == C.pointSide j) ≠
      (C.markSide (flip (j, i)).2 == C.pointSide (flip (j, i)).1)
    have h1 := C.raySlope_pos_iff (j, i) (hslope _)
    have h2 := C.raySlope_pos_iff (flip (j, i)) (hslope _)
    rw [hsigns, ← not_le] at h2
    have h3 : ((S.markSign (Circle.exp (C.markAngle i)) = 1) ↔ C.pointSide j = true) ↔
        ¬((S.markSign (Circle.exp (C.markAngle (flip (j, i)).2)) = 1) ↔
          C.pointSide (flip (j, i)).1 = true) := by
      rw [← h1, ← h2, not_not]
      exact ⟨le_of_lt, fun h => h.lt_of_ne (hslope _).symm⟩
    rw [he, he]
    rcases Int.units_eq_one_or (S.markSign (Circle.exp (C.markAngle i))) with hu | hu <;>
      rcases Int.units_eq_one_or (S.markSign (Circle.exp (C.markAngle (flip (j, i)).2)))
        with hv | hv <;>
      rcases Int.units_eq_one_or e with rfl | rfl <;>
      cases hs : C.pointSide j <;> cases ht : C.pointSide (flip (j, i)).1 <;>
      simp_all

end Canon.PropertyR.SurgerySphere.GoodLevel

end
