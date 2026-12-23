import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.InnerSweep
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.StraightChart
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TransportCurves
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneChart
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# The innermost bases of the meridian lattice

Beside the links outside a level near the top a small loop round a point between the sides
bounds a disc of its level, so it is a trivial circle up to a power of `-A³`. And a graph over the
turn along the inner circle passes to a graph over the angle around it: the two differ only at
turns without chord.

## Main definitions

* `Canon.PretzelTwoThree.smallBase`
* `Canon.PretzelTwoThree.fallingGraph`, `Canon.PretzelTwoThree.crossBase`

## Main results

* `Canon.PretzelTwoThree.mk_union_smallBase_isFramingMultiple`
* `Canon.PretzelTwoThree.exists_isGraph_fallingGraph`
* `Canon.PretzelTwoThree.mk_union_crossBase_isFramingMultiple`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology
open Canon.Skein (unitLoop unitLoop_eq norm_unitLoop contDiff_unitLoop exists_int_of_unitLoop_eq)

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

lemma re_ofReal_mul_unitLoop (r x : ℝ) : ((r : ℂ) * unitLoop x).re = r * cos (2 * π * x) := by
  simp [unitLoop_eq, Complex.exp_re]

lemma im_ofReal_mul_unitLoop (r x : ℝ) : ((r : ℂ) * unitLoop x).im = r * sin (2 * π * x) := by
  simp [unitLoop_eq, Complex.exp_im]

/-- The distances of the levels near the top from the inner circle. -/
lemma innerRadius_mem {θ : ℝ} (hθ : θ ∈ Icc (31 / 200 : ℝ) (18 / 100)) :
    knotRadius θ ∈ Ioo (1 / 5 : ℝ) (3 / 5) := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  have hlo : (48 / 100 : ℝ) ≤ π * θ := by nlinarith [hθ.1]
  have hhi : π * θ ≤ (57 / 100 : ℝ) := by nlinarith [hθ.2]
  have hs := sin_gt_sub_cube (x := π * θ) (by linarith)
  have h3 : (π * θ) ^ 3 ≤ (57 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hhi 3
  have hl := sin_lt (x := π * θ) (by linarith)
  rw [knotRadius]
  constructor <;> linarith

/-- The squared distance from the inner circle of a point of a top level. -/
lemma side_sq_straightPoint {n : ℤ} {θ : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ 22 / 100) (u w : ℝ) :
    (toSphereThree (straightPoint n (u, w, θ))).1 2 ^ 2 +
      (toSphereThree (straightPoint n (u, w, θ))).1 3 ^ 2 = knotRadius θ ^ 2 := by
  have hr : 0 ≤ knotRadius θ := mul_nonneg (by norm_num)
    (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le h0)
      (mul_le_of_le_one_right pi_pos.le (by linarith)))
  have hlt : ‖(innerCoords θ (u, w)).2‖ = knotRadius θ := by
    simp [innerCoords, Skein.norm_unitLoop, abs_of_nonneg hr]
  rw [straightPoint_eq_innerPoint h0 h (u, w),
    side_sq_innerPoint (by rw [hlt]; linarith [(abs_le.1 (abs_knotRadius_le θ)).2]), hlt]

/-- A straight point of a level up to `θ` is not a point further out from the inner circle. -/
lemma straightPoint_ne_of_lt {n : ℤ} {θ : ℝ} (hθ : θ ≤ 22 / 100) {y : ℝ × ℝ × ℝ}
    (hy : y.2.2 ∈ Icc (0 : ℝ) θ) {q : SphereThree}
    (hq : knotRadius θ ^ 2 < q.1 2 ^ 2 + q.1 3 ^ 2) : toSphereThree (straightPoint n y) ≠ q := by
  intro e
  rw [show y = (y.1, y.2.1, y.2.2) from rfl] at e
  rw [← e, side_sq_straightPoint hy.1 (hy.2.trans hθ)] at hq
  exact absurd (pow_le_pow_left₀ (mul_nonneg (by norm_num)
    (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hy.1)
      (mul_le_of_le_one_right pi_pos.le (by linarith [hy.2]))))
    (knotRadius_le_of_le hy.1 hy.2 (hθ.trans (by norm_num))) 2) (not_le.2 hq)

/-! ### The small loop -/

/-- The small loop round the point `(1/2, 0)` of a level. -/
def smallBase (t : ℝ) : ℝ × ℝ :=
  (1 / 2 + 1 / 40 * cos (2 * π * t), -(1 / 40) * sin (2 * π * t))

/-- The small loop avoids the sides. -/
lemma isLevelLoop_smallBase : IsLevelLoop smallBase where
  smooth := by unfold smallBase; fun_prop
  periodic := ⟨0, 0, fun t => by simp [smallBase, mul_add, cos_add_two_pi, sin_add_two_pi]⟩
  injective a b := fun ⟨k, l, e⟩ => by
    simp only [smallBase, Prod.mk_add_mk, Prod.mk.injEq] at e
    have b1 := abs_le.1 (abs_cos_le_one (2 * π * a))
    have b2 := abs_le.1 (abs_cos_le_one (2 * π * b))
    have b3 := abs_le.1 (abs_sin_le_one (2 * π * a))
    have b4 := abs_le.1 (abs_sin_le_one (2 * π * b))
    have hz : ∀ {m : ℤ}, |(m : ℝ)| < 1 → m = 0 := fun {m} h => by
      obtain ⟨p, q⟩ := abs_lt.1 h
      have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast p, by exact_mod_cast q⟩
      omega
    rw [hz (abs_lt.2 ⟨by linarith, by linarith⟩ : |(k : ℝ)| < 1),
      hz (abs_lt.2 ⟨by linarith, by linarith⟩ : |(l : ℝ)| < 1)] at e
    push_cast at e
    obtain ⟨m, hm⟩ := exists_int_of_cos_sin (a := a) (b := b) (by linarith [e.1])
      (by linarith [e.2])
    exact ⟨-m, by push_cast; linarith⟩
  moving t e := by
    have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hd : HasDerivAt smallBase (1 / 40 * (-sin (2 * π * t) * (2 * π)),
        -(1 / 40) * (cos (2 * π * t) * (2 * π))) t :=
      ((ha.cos.const_mul _).const_add _).prodMk (ha.sin.const_mul _)
    rw [hd.deriv] at e
    simp [pi_ne_zero] at e
    simpa [e.1, e.2] using sin_sq_add_cos_sq (2 * π * t)
  free t k l := by
    have b4 := abs_le.1 (abs_sin_le_one (2 * π * t))
    constructor <;> intro e <;> simp only [smallBase, Prod.mk.injEq] at e
    · have p : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith [e.2])
      have q : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith [e.2])
      omega
    · have p : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith [e.2])
      have q : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith [e.2])
      omega

variable {n : ℤ} {θ : ℝ} {L ν ν' : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
  {R : Type*} [CommRing R]

/-- The small loop bounds a disc of its level: beside every link further out it is a trivial
circle up to a power of `-A³`. -/
theorem mk_union_smallBase_isFramingMultiple (hθ : θ ∈ Icc (31 / 200 : ℝ) (18 / 100))
    (hL : ∀ p ∈ L.image, knotRadius (θ + 3 / 1000) ^ 2 < (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2)
    (hν : IsStraightBand n ν (levelCurve θ smallBase)) (hd : Disjoint L.image ν.image) (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd))
      ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) •
        SkeinModule.mk (modelKnot n).complementOrientation R A L) := by
  have hwin : IsWindow ((1 / 2 : ℝ), (0 : ℝ), θ) 1 (1 / 20) (-1 / 1000) := by
    refine ⟨.inl rfl, by norm_num, by norm_num, by norm_num, ?_, ?_, fun a b _ hb k l => ?_⟩
    · norm_num; linarith [hθ.1]
    · norm_num; linarith [hθ.2]
    · obtain ⟨b1, b2⟩ := abs_le.1 hb
      constructor <;> intro e <;> simp only [Prod.mk.injEq] at e
      · have p : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith [e.2])
        have q : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith [e.2])
        omega
      · have p : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith [e.2])
        have q : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith [e.2])
        omega
  have hθ' : θ ∈ Icc (3 / 20 : ℝ) (9 / 20) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨hk, ha⟩ := isStraightKnot_levelCurve isLevelLoop_smallBase hθ'
  have hs := hk.isSpaceKnot (n := n)
  have hknot : Skein.IsSpaceKnot (fun t => straightPoint n (levelCurve θ smallBase t))
      fun t => (-1 / 1000 : ℝ) • straightField n (levelCurve θ smallBase t) :=
    ⟨hs.smooth, (contDiff_const (c := (-1 / 1000 : ℝ))).smul hs.smooth_framing,
      fun t => ⟨(hs.periodic t).1, by simp only [(hs.periodic t).2]⟩, hs.injective, fun t => by
        rw [LinearIndependent.pair_iff]
        intro a b hab
        rw [smul_smul] at hab
        have := (LinearIndependent.pair_iff.1 (hs.independent t)) a (b * (-1 / 1000)) hab
        exact ⟨this.1, by linarith [this.2]⟩⟩
  obtain ⟨μ, hμ⟩ := (modelKnot n).exists_isSpaceBand hknot fun t =>
    straightPoint_notMem ha (hk.time_mem t)
  have hlt : ∀ y : ℝ × ℝ × ℝ, y.2.2 ∈ Icc (0 : ℝ) (θ + 3 / 1000) → ∀ p ∈ L.image,
      toSphereThree (straightPoint n y) ≠ p.1 := fun y hy p hp =>
    straightPoint_ne_of_lt (by linarith [hθ.2]) hy (hL p hp)
  have hdμ : Disjoint L.image μ.image := hμ.disjoint fun t => hlt _
    ⟨show 0 ≤ θ by linarith [hθ.1], show θ ≤ θ + 3 / 1000 by linarith⟩
  refine (Knot.IsSpaceBand.mk_union_isFramingMultiple
    (P := fun t => straightPoint n (levelCurve θ smallBase t)) hν hμ hd hdμ A).trans
    (.of_eq ((SkeinModule.mk_trivialCircleExtension (L := L)
      ⟨hwin.chart n, hwin.isPositiveEmbedding_chart, ?_, ?_⟩).trans (by rw [neg_add'])))
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨q, hq, e⟩
    refine hlt (windowPoint (1 / 2, 0, θ) 1 (1 / 20) (-1 / 1000) (Skein.boxMap 1 1 q)) ?_
      v.proj ⟨v, hv, rfl⟩ (congrArg Subtype.val e)
    obtain ⟨-, -, b2⟩ := Skein.abs_boxMap_lt (δ := 1) (μ := 1) one_ne_zero one_ne_zero q
    rw [abs_one, mul_one] at b2
    obtain ⟨c1, c2⟩ := abs_lt.1 b2
    simp only [windowPoint, Prod.snd_add]
    constructor <;> linarith [hθ.1]
  · rw [FramedLink.support_union]
    congr 1
    refine (modelKnot n).injective_tangentMap_val.image_injective ?_
    rw [hμ.image_support, hwin.localPiece_chart]
    have e : windowPoint (1 / 2, 0, θ) 1 (1 / 20) (-1 / 1000) ''
        (Skein.unknotModel ∩ Skein.modelBox) = range (levelCurve θ smallBase) := by
      ext y
      constructor
      · rintro ⟨q, ⟨⟨h1, h2⟩, -⟩, rfl⟩
        obtain ⟨t, hs', hc'⟩ := Skein.Closure.exists_sn_cn (S := -2 * q 1) (C := 2 * q 0)
          (by linear_combination 4 * h1)
        refine ⟨t, ?_⟩
        rw [Skein.Closure.sn] at hs'
        rw [Skein.Closure.cn] at hc'
        simp [levelCurve, smallBase, windowPoint, hs', hc', h2]
        constructor <;> ring
      · rintro ⟨t, rfl⟩
        refine ⟨!₂[cos (2 * π * t) / 2, -sin (2 * π * t) / 2, 0], ⟨⟨?_, rfl⟩, fun i => ?_⟩, ?_⟩
        · simp
          linear_combination (1 / 4 : ℝ) * sin_sq_add_cos_sq (2 * π * t)
        · have := abs_cos_le_one (2 * π * t)
          have := abs_sin_le_one (2 * π * t)
          fin_cases i <;> simp [abs_div] <;> linarith
        · simp [levelCurve, smallBase, windowPoint]
          constructor <;> ring
    rw [e, straightFrames, ← range_comp]
    rfl

/-- Bands in straight coordinates on one set of points are isotopic beside a link. -/
theorem IsStraightBand.isIsotopic_union_of_range_eq {c c' : ℝ → ℝ × ℝ × ℝ}
    (h : IsStraightBand n ν c) (h' : IsStraightBand n ν' c') (e : range c = range c')
    (hd : Disjoint L.image ν.image) (hd' : Disjoint L.image ν'.image) :
    (L.union ν hd).IsIsotopic (L.union ν' hd') := by
  refine FramedLink.isIsotopic_of_support_eq ?_
  rw [FramedLink.support_union, FramedLink.support_union]
  congr 1
  refine (modelKnot n).injective_tangentMap_val.image_injective ?_
  rw [Knot.IsSpaceBand.image_support h, Knot.IsSpaceBand.image_support h']
  have := congrArg (fun S => (fun y => tangentMap (𝓡 3) (𝓡 3) toSphereThree
    (Skein.spaceFramedPoint (straightPoint n y) (straightField n y))) '' S) e
  simpa [← range_comp, comp_def] using this

/-! ### A graph over the turn and a graph over the angle -/

/-- A falling graph over the turn along the inner circle. -/
def fallingGraph (u : ℝ) : ℝ := 1 - u + 1 / 20 * sin (2 * π * u)

/-- The same graph with a step up where there is no chord. -/
def crossBase (u : ℝ) : ℝ := fallingGraph u + stair (1 / 20) (1 / 5) u - 1

lemma contDiff_fallingGraph : ContDiff ℝ ∞ fallingGraph := by unfold fallingGraph; fun_prop

lemma fallingGraph_add_int (u : ℝ) (k : ℤ) : fallingGraph (u + k) = fallingGraph u - k := by
  rw [fallingGraph, fallingGraph, show 2 * π * (u + k) = 2 * π * u + k * (2 * π) by ring,
    sin_add_int_mul_two_pi]
  ring

lemma fallingGraph_quarter : fallingGraph (1 / 4) = 4 / 5 := by
  rw [fallingGraph, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two]; norm_num

lemma fallingGraph_threeQuarters : fallingGraph (3 / 4) = 1 / 5 := by
  rw [fallingGraph, show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  norm_num

lemma deriv_fallingGraph_neg (u : ℝ) : deriv fallingGraph u < 0 := by
  have ha : HasDerivAt (fun v : ℝ => 2 * π * v) (2 * π) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * π)
  have hd : HasDerivAt fallingGraph (-1 + 1 / 20 * (cos (2 * π * u) * (2 * π))) u :=
    (((hasDerivAt_id' u).const_sub 1).add (ha.sin.const_mul (1 / 20))).congr_deriv (by ring)
  rw [hd.deriv]
  nlinarith [abs_le.1 (abs_cos_le_one (2 * π * u)), pi_pos, pi_lt_d2]

lemma injective_fallingGraph : Injective fallingGraph :=
  (strictAnti_of_deriv_neg deriv_fallingGraph_neg).injective

theorem isCrossGraph_crossBase : IsCrossGraph (-1) 0 crossBase where
  smooth := (contDiff_fallingGraph.add
    (contDiff_stair (by norm_num) (by norm_num) (by norm_num))).sub contDiff_const
  periodic u := by
    have h := fallingGraph_add_int u 1
    have h' := stair_add_int (1 / 20) (1 / 5) u 1
    push_cast at h h'
    simp only [crossBase, h, h']
    ring
  threeQuarters := by
    rw [crossBase, fallingGraph_threeQuarters, stair_of_mem (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), step_of_ge (by norm_num) (by norm_num)]
    norm_num
  quarter := by
    rw [crossBase, fallingGraph_quarter, stair_of_mem (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), step_of_ge (by norm_num) (by norm_num)]
    norm_num

/-- The falling graph is the graph of a function of the angle around the inner circle. -/
theorem exists_isGraph_fallingGraph :
    ∃ g, IsGraph (-1) (-1) 0 g ∧ ∀ t, fallingGraph (g t) = t := by
  have hb : ∀ u, 1 - u - 1 / 20 ≤ fallingGraph u ∧ fallingGraph u ≤ 1 - u + 1 / 20 := fun u => by
    obtain ⟨a, b⟩ := abs_le.1 (abs_sin_le_one (2 * π * u))
    rw [fallingGraph]
    constructor <;> linarith
  obtain ⟨k, hk, -, hr⟩ := PlaneCurves.exists_smooth_inverse (h := fun u => -fallingGraph u)
    contDiff_fallingGraph.neg (fun u => by rw [deriv.fun_neg]; linarith [deriv_fallingGraph_neg u])
    (Filter.tendsto_atTop_mono
      (fun u => by linarith [(hb u).2] : ∀ u : ℝ, u + -(21 / 20) ≤ -fallingGraph u)
      (Filter.tendsto_id.atTop_add tendsto_const_nhds))
    (Filter.tendsto_atBot_mono
      (fun u => by linarith [(hb u).1] : ∀ u : ℝ, -fallingGraph u ≤ u + 1)
      (Filter.tendsto_id.atBot_add tendsto_const_nhds))
  have hg : ∀ t, fallingGraph (k (-t)) = t := fun t => neg_injective (hr (-t))
  have hanti := strictAnti_of_deriv_neg deriv_fallingGraph_neg
  have h14 := fallingGraph_quarter
  have h34 := fallingGraph_threeQuarters
  refine ⟨fun t => k (-t), ⟨hk.comp contDiff_neg, fun t => injective_fallingGraph ?_, ?_, ?_⟩, hg⟩
  · rw [hg, fallingGraph_add_int, hg]
    push_cast
    ring
  · push_cast
    constructor
    · rw [← hanti.lt_iff_gt, hg, show (3 / 4 : ℝ) + -1 = 3 / 4 + ((-1 : ℤ) : ℝ) by norm_num,
        fallingGraph_add_int, h34]
      norm_num
    · rw [← hanti.lt_iff_gt, hg, show (7 / 4 : ℝ) + -1 = 3 / 4 by norm_num, h34]
      norm_num
  · push_cast
    constructor
    · rw [← hanti.lt_iff_gt, hg, add_zero, h14]
      norm_num
    · rw [← hanti.lt_iff_gt, hg, add_zero, show (5 / 4 : ℝ) = 1 / 4 + ((1 : ℤ) : ℝ) by norm_num,
        fallingGraph_add_int, h14]
      norm_num

lemma isLevelLoop_fallingGraph : IsLevelLoop fun u => (u, fallingGraph u) where
  smooth := contDiff_id.prodMk contDiff_fallingGraph
  periodic := ⟨1, -1, fun u => by
    have h := fallingGraph_add_int u 1
    push_cast at h
    simp [h, sub_eq_add_neg]⟩
  injective a b := fun ⟨k, l, e⟩ => ⟨-k, by
    have := congrArg Prod.fst e
    simp at this
    push_cast
    linarith⟩
  moving u e := by
    have : HasDerivAt (fun u => (u, fallingGraph u)) (1, deriv fallingGraph u) u :=
      (hasDerivAt_id' u).prodMk (contDiff_fallingGraph.differentiable (by simp) u).hasDerivAt
    rw [this.deriv] at e
    simpa using congrArg Prod.fst e
  free u k l := by
    constructor <;> intro e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨e1, e2⟩ := e
    · rw [e1, fallingGraph_add_int, fallingGraph_threeQuarters] at e2
      exact int_add_ne_of_mem (c := 1 / 5) (x := 1 / 4 + l) (m := l) (k := -k)
        ⟨by linarith, by linarith⟩ (by push_cast; linarith)
    · rw [e1, fallingGraph_add_int, fallingGraph_quarter] at e2
      exact int_add_ne_of_mem (c := 4 / 5) (x := 3 / 4 + l) (m := l - 1) (k := -k)
        ⟨by push_cast; linarith, by push_cast; linarith⟩ (by push_cast; linarith)

/-- The way from the periodic graph to the falling one: a straight line in the second coordinate
at each turn along the inner circle. -/
def crossSweep (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℂ :=
  (x.2, (((1 - x.1) * knotRadius θ : ℝ) : ℂ) * unitLoop (crossBase x.2) +
    ((x.1 * knotRadius θ : ℝ) : ℂ) * unitLoop (fallingGraph x.2))

lemma contDiff_crossSweep (θ : ℝ) : ContDiff ℝ ∞ (crossSweep θ) :=
  contDiff_snd.prodMk
    (((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.sub contDiff_fst).mul contDiff_const)).mul
      (contDiff_unitLoop.comp (isCrossGraph_crossBase.smooth.comp contDiff_snd))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)).mul
      (contDiff_unitLoop.comp (contDiff_fallingGraph.comp contDiff_snd))))

lemma isInnerKnot_crossSweep (hθ : θ ∈ Icc (4 / 25 : ℝ) (18 / 100)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsInnerKnot (knotRadius θ) (fun t => crossSweep θ (s, t))
      fun _ => 1 := by
  have hr0 : 0 < knotRadius θ := by linarith [(innerRadius_mem ⟨by linarith [hθ.1], hθ.2⟩).1]
  have per : Periodic unitLoop 1 := Skein.unitLoop_add_one
  refine ⟨(contDiff_crossSweep θ).comp (contDiff_const.prodMk contDiff_id), contDiff_const,
    fun t => ⟨1, ?_⟩, fun _ => rfl, fun a b ⟨k, e⟩ => ⟨-k, ?_⟩, fun t a b hab => ?_, fun t => ?_,
    fun t ht e => ?_⟩
  · have h := fallingGraph_add_int t 1
    push_cast at h
    simp [crossSweep, isCrossGraph_crossBase.periodic t, h, per.sub_eq]
  · have := congrArg Prod.fst e
    simp [crossSweep] at this
    push_cast
    linarith
  · have h := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t
      (((contDiff_crossSweep θ).comp
        (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun u : ℝ => (s, u))).differentiable
          (by simp) t).hasDerivAt
    have h1 := congrArg Prod.fst hab
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_zero] at h1
    have hu : (deriv (fun t => crossSweep θ (s, t)) t).1 = 1 := h.unique (hasDerivAt_id' t)
    have ha : a = 0 := by simpa [hu] using h1
    subst ha
    exact ⟨rfl, by simpa using congrArg Prod.snd hab⟩
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_unitLoop, mul_one, Complex.norm_real, norm_eq_abs]
    rw [← abs_mul, ← abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hr0.le),
      abs_of_nonneg (mul_nonneg hs.1 hr0.le)]
    linarith
  · have hm := chordShift_mem (crossSweep θ (s, t)).2.im
    set v := Int.fract t with hv
    change v = _ at e
    have hst : stair (1 / 20) (1 / 5) t = ⌊t⌋ + 1 := by
      rw [stair, step_of_ge (by norm_num) (by linarith [hm.1, show v = Int.fract t from hv])]
    have hc : crossBase t = fallingGraph t + (⌊t⌋ : ℤ) := by rw [crossBase, hst]; ring
    have hζ : (crossSweep θ (s, t)).2 = (knotRadius θ : ℂ) * unitLoop (fallingGraph t) := by
      simp only [crossSweep, hc]
      rw [show unitLoop (fallingGraph t + (⌊t⌋ : ℤ)) = unitLoop (fallingGraph t) by
        simpa using per.int_mul ⌊t⌋ (fallingGraph t)]
      push_cast
      ring
    change (crossSweep θ (s, t)).2.re = 0 at ht
    rw [hζ, re_ofReal_mul_unitLoop] at ht
    have hcos : cos (2 * π * fallingGraph t) = 0 := (mul_eq_zero.1 ht).resolve_left hr0.ne'
    have hsin : sin (2 * π * fallingGraph t) = 1 ∨ sin (2 * π * fallingGraph t) = -1 := by
      simpa [hcos] using sin_sq_add_cos_sq (2 * π * fallingGraph t)
    have hsh := chordShift_knotRadius (θ := θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have ht' : t = v + (⌊t⌋ : ℤ) := by rw [hv, Int.fract]; ring
    rw [hζ, im_ofReal_mul_unitLoop] at e
    rw [ht', fallingGraph_add_int, mul_sub, mul_comm (2 * π) ((⌊t⌋ : ℤ) : ℝ),
      cos_sub_int_mul_two_pi] at hcos
    rcases hsin with h | h <;> rw [h] at e
    · rw [mul_one, hsh] at e
      rw [show v = 3 / 4 by linarith, fallingGraph_threeQuarters] at hcos
      linarith [cos_pos_of_mem_Ioo (x := 2 * π * (1 / 5))
        ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩]
    · rw [mul_neg, mul_one, chordShift_neg, hsh] at e
      rw [show v = 1 / 4 by linarith, fallingGraph_quarter,
        show 2 * π * (4 / 5) = 2 * π - 2 * π * (1 / 5) by ring, cos_two_pi_sub] at hcos
      linarith [cos_pos_of_mem_Ioo (x := 2 * π * (1 / 5))
        ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩]

/-- Beside every link outside their level the periodic graph over the turn and the graph over the
angle agree up to a power of `-A³`. -/
theorem mk_union_crossBase_isFramingMultiple (hθ : θ ∈ Icc (4 / 25 : ℝ) (18 / 100)) {g : ℝ → ℝ}
    (hg : ∀ t, fallingGraph (g t) = t)
    (hL : ∀ p ∈ L.image, knotRadius θ ^ 2 < (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2)
    (hν : IsStraightBand n ν (levelCurve θ fun u => (u, crossBase u)))
    (hν' : IsStraightBand n ν' (levelCurve θ (graphLoop g))) (hd : Disjoint L.image ν.image)
    (hd' : Disjoint L.image ν'.image) (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd))
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν' hd')) := by
  obtain ⟨hk, ha⟩ := isStraightKnot_levelCurve (θ := θ) isLevelLoop_fallingGraph
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨μ, hμ⟩ := exists_isStraightBand (n := n) hk ha
  have hdμ : Disjoint L.image μ.image := Knot.IsSpaceBand.disjoint hμ fun t p hp =>
    straightPoint_ne_of_lt (by linarith [hθ.2] : θ ≤ 22 / 100)
      ⟨show 0 ≤ θ by linarith [hθ.1], le_refl θ⟩ (hL p hp)
  have hsweep := mk_union_innerSweep_isFramingMultiple
    (innerRadius_mem ⟨by linarith [hθ.1], hθ.2⟩).2
    (θ₀ := θ) (θ₁ := θ) (b₀ := fun u => (u, crossBase u)) (b₁ := fun u => (u, fallingGraph u))
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    (crossSweep θ) (contDiff_crossSweep θ) (fun _ => 1) contDiff_const
    (fun s hs => isInnerKnot_crossSweep hθ hs)
    (fun t => by simp [crossSweep, innerCoords]) (fun t => by simp [crossSweep, innerCoords])
    hL hν hμ hd hdμ A
  refine hsweep.trans (.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic
    (hμ.isIsotopic_union_of_range_eq hν' ?_ hdμ hd')))
  ext y
  constructor <;> rintro ⟨t, rfl⟩
  · refine ⟨fallingGraph t, ?_⟩
    simp [levelCurve, graphLoop, injective_fallingGraph (hg (fallingGraph t))]
  · exact ⟨g t, by simp [levelCurve, graphLoop, hg]⟩

end Canon.PretzelTwoThree

end
