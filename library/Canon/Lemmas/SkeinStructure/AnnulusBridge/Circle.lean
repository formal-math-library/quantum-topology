/-
The relation of a trivial circle of bands in the skein of a plane region.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.PlaneLinks

/-!
# The circle relation

The flat ring in a cube is framed by the vertical of the cube and shrinks inside the cube to the
unit circle, so adding it beside bands that miss the cube is the circle relation of the skein of
the plane region.

## Main results

* `SkeinStructure.BandBridge.bandValue_circle`: the relation for bands over a region.
* `SkeinStructure.BandBridge.linkValue_circle`: the relation for placed links.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein SelfLinkingOrder
open Knot.BallCurve (vec)
open scoped ContDiff Manifold Real

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] {F : Set ℂ} {v : Rˣ} {z δ : R} {n : ℕ} {J φ : R3 → R3}
  {b : Fin n → ℝ × ℝ → R3}

/-- Three vectors with only the trivial relation have non-zero determinant. -/
theorem det3E_ne_zero_of_forall {T S W : R3}
    (h : ∀ x y w : ℝ, x • T + y • S + w • W = 0 → x = 0 ∧ y = 0 ∧ w = 0) :
    det3E T S W ≠ 0 := by
  intro h0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  obtain ⟨e0, e1, e2⟩ := h (u 0) (u 1) (u 2) (by
    ext k
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hu0 k)
  exact hu (funext fun k => by fin_cases k <;> assumption)

/-- The circle of radius `r` about the origin in the horizontal plane, of period one. -/
def roundCircle (r t : ℝ) : R3 :=
  vec (r * Real.cos (2 * π * t)) (r * Real.sin (2 * π * t)) 0

/-- The velocity of the circle. -/
theorem hasDerivAt_roundCircle (r t : ℝ) :
    HasDerivAt (roundCircle r)
      (vec (r * (-Real.sin (2 * π * t) * (2 * π))) (r * (Real.cos (2 * π * t) * (2 * π))) 0) t := by
  have h : HasDerivAt (fun y : ℝ => 2 * π * y) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact Knot.BallCurve.hasDerivAt_vec (h.cos.const_mul r) (h.sin.const_mul r)
    (hasDerivAt_const t 0)

/-- Circles of radius at most three lie in the cube. -/
theorem roundCircle_mem {r : ℝ} (hr : |r| ≤ 3) (t : ℝ) : roundCircle r t ∈ standardBall := by
  intro k
  fin_cases k
  · simpa [roundCircle, abs_mul] using
      (mul_le_mul hr (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 3)
  · simpa [roundCircle, abs_mul] using
      (mul_le_mul hr (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 3)
  · simp [roundCircle]

/-- The circle passes once through each point in a period. -/
theorem roundCircle_eq {r t t' : ℝ} (hr : r ≠ 0) (h : roundCircle r t = roundCircle r t') :
    ∃ k : ℤ, t - t' = k := by
  have h0 := congrArg (fun p : R3 => p 0) h
  have h1 := congrArg (fun p : R3 => p 1) h
  simp [roundCircle, hr] at h0 h1
  have hang : ((2 * π * t : ℝ) : Real.Angle) = ((2 * π * t' : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj h0 h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  exact ⟨k, mul_left_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity) (by linarith)⟩

/-- The bands with the circle of radius `r` of the chart. -/
def ringCurves (φ : R3 → R3) (b : Fin n → ℝ × ℝ → R3) (r : ℝ) : Fin (n + 1) → ℝ → R3 :=
  Fin.append (level b 0) fun _ t => φ (roundCircle r t)

/-- The normals of the bands with the vertical of the chart along the circle. -/
def ringFields (φ : R3 → R3) (b : Fin n → ℝ × ℝ → R3) (r : ℝ) : Fin (n + 1) → ℝ → R3 :=
  Fin.append (normal b) fun _ t => fderiv ℝ φ (roundCircle r t) vertical

/-- The chart is injective to first order along the circle. -/
theorem eq_zero_of_fderiv_eq_zero (hC : IsCubeChart J φ) {x u : R3} (hx : x ∈ standardBall)
    (h : fderiv ℝ φ x u = 0) : u = 0 := by
  rw [← hC.fderiv_left_inv x hx u, h, map_zero]

/-- A map with smooth value and smooth vector of directions has smooth derivative along it. -/
theorem contDiff_fderiv_vertical (hC : IsCubeChart J φ) {G : ℝ × ℝ → R3} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun p => fderiv ℝ φ (G p) vertical :=
  ((hC.contDiff.fderiv_right (by simp)).comp hG).clm_apply contDiff_const

/-- The circle as a function of radius and parameter is smooth. -/
theorem contDiff_roundCircle {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => roundCircle (g p) p.2 :=
  Knot.BallCurve.contDiff_vec (hg.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)))
    (hg.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))) contDiff_const

/-- The velocity of the circle in the chart. -/
theorem deriv_chartCircle (hC : IsCubeChart J φ) (r t : ℝ) :
    deriv (fun s => φ (roundCircle r s)) t = fderiv ℝ φ (roundCircle r t)
      (vec (r * (-Real.sin (2 * π * t) * (2 * π))) (r * (Real.cos (2 * π * t) * (2 * π))) 0) :=
  ((hC.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_roundCircle r t)).deriv

/-- The velocity of the circle and the vertical of the chart are independent. -/
theorem indep_chartCircle (hC : IsCubeChart J φ) {r : ℝ} (hr : r ≠ 0) (t : ℝ)
    (hin : roundCircle r t ∈ standardBall) :
    LinearIndependent ℝ ![deriv (fun s => φ (roundCircle r s)) t,
      fderiv ℝ φ (roundCircle r t) vertical] := by
  rw [LinearIndependent.pair_iff]
  intro x y e
  rw [deriv_chartCircle hC, ← map_smul, ← map_smul, ← map_add] at e
  have e' := eq_zero_of_fderiv_eq_zero hC hin e
  have hy : y = 0 := by simpa [vertical] using congrArg (fun p : R3 => p 2) e'
  subst hy
  rw [zero_smul, add_zero] at e'
  refine ⟨(smul_eq_zero.1 e').resolve_right fun h => ?_, rfl⟩
  have e0 := congrArg (fun p : R3 => p 0) h
  have e1 := congrArg (fun p : R3 => p 1) h
  simp [hr, Real.pi_ne_zero] at e0 e1
  have hsc := Real.sin_sq_add_cos_sq (2 * π * t)
  rw [e0, e1] at hsc
  norm_num at hsc

/-- The bands with a circle in a cube missing them are framed curves over the region. -/
theorem isCurvesIn_ring (hC : IsCubeChart J φ) (hball : φ '' standardBall ⊆ thickening F)
    (hb : IsBandsIn F b) (hd : Disjoint (φ '' standardBall) (bandSet b)) {r : ℝ} (hr : 0 < r)
    (hr3 : r ≤ 3) : IsCurvesIn F (ringCurves φ b r) (ringFields φ b r) := by
  have h0 := hb.isCurvesIn_transverse (fun i => (hb.normal_regular i).1)
    (fun i => (hb.normal_regular i).2) fun i s => (hb.det_normal_pos i s).ne'
  have hin : ∀ t, roundCircle r t ∈ standardBall :=
    roundCircle_mem (by rw [abs_of_pos hr]; exact hr3)
  have hcd : ContDiff ℝ ∞ (roundCircle r) := by
    have h := (contDiff_roundCircle (g := fun _ => r) contDiff_const).comp
      (contDiff_const (c := (0 : ℝ)).prodMk (contDiff_id (E := ℝ) (n := ∞)))
    exact h
  have hcp : Periodic (roundCircle r) 1 := fun t => by
    simp [roundCircle, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i i' t t' h => ?_, fun i t =>
      ?_⟩,
    fun i t => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa [ringCurves] using h0.1.contDiff i
    | right i => simpa [ringCurves, comp_def] using hC.contDiff.comp hcd
  · induction i using Fin.addCases with
    | left i => simpa [ringFields] using h0.1.contDiff_field i
    | right i =>
      simpa [ringFields] using
        ((hC.contDiff.fderiv_right (by simp)).comp hcd).clm_apply (contDiff_const (c := vertical))
  · induction i using Fin.addCases with
    | left i => simpa [ringCurves] using h0.1.periodic i
    | right i => intro t; simp [ringCurves, hcp t]
  · induction i using Fin.addCases with
    | left i => simpa [ringFields] using h0.1.periodic_field i
    | right i => intro t; simp [ringFields, hcp t]
  · induction i using Fin.addCases with
    | left i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp [ringCurves] at h
        obtain ⟨rfl, hk⟩ := h0.1.inj i i' t t' h
        exact ⟨rfl, hk⟩
      | right i' =>
        simp [ringCurves] at h
        exact absurd (⟨i, t, 0, abs_zero_le_one, h⟩ : φ (roundCircle r t') ∈ bandSet b)
          (disjoint_left.1 hd (mem_image_of_mem φ (hin t')))
    | right i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp [ringCurves] at h
        exact absurd (⟨i', t', 0, abs_zero_le_one, h.symm⟩ : φ (roundCircle r t) ∈ bandSet b)
          (disjoint_left.1 hd (mem_image_of_mem φ (hin t)))
      | right i' =>
        simp [ringCurves] at h
        exact ⟨by rw [Subsingleton.elim i i'], roundCircle_eq hr.ne' (hC.injOn (hin t) (hin t') h)⟩
  · induction i using Fin.addCases with
    | left i => simpa [ringCurves, ringFields] using h0.1.indep i t
    | right i =>
      simp only [ringCurves, ringFields, Fin.append_right]
      exact indep_chartCircle hC hr.ne' t (hin t)
  · induction i using Fin.addCases with
    | left i => simpa [ringCurves] using h0.2 i t
    | right i => simpa [ringCurves] using hball (mem_image_of_mem φ (hin t))

/-- The class of bands with the flat ring of a cube. -/
theorem bandClass_append_circleBand (hC : IsCubeChart J φ)
    (hball : φ '' standardBall ⊆ thickening F) (hb : IsBandsIn F b)
    (hd : Disjoint (φ '' standardBall) (bandSet b))
    (hb' : IsBandsIn F (Fin.append b (circleBand φ))) :
    bandClass F (Fin.append b (circleBand φ)) hb' =
      curveClass F (ringCurves φ b 1) (ringFields φ b 1)
        (isCurvesIn_ring hC hball hb hd one_pos (by norm_num)) := by
  have h32 : IsCurvesIn F (ringCurves φ b (3 / 2)) (ringFields φ b (3 / 2)) :=
    isCurvesIn_ring hC hball hb hd (by norm_num) (by norm_num)
  have hlev : level (Fin.append b (circleBand φ)) 0 = ringCurves φ b (3 / 2) := by
    funext i t
    induction i using Fin.addCases with
    | left i => simp [level, ringCurves]
    | right i =>
      simp only [level, ringCurves, Fin.append_right, circleBand]
      congr 1
      ext k
      fin_cases k <;> simp [flatRing, roundCircle]
  have hdet : ∀ i t, det3E (deriv (level (Fin.append b (circleBand φ)) 0 i) t)
      (side (Fin.append b (circleBand φ)) 0 i t) (ringFields φ b (3 / 2) i t) ≠ 0 := by
    intro i t
    induction i using Fin.addCases with
    | left i =>
      have e : level (Fin.append b (circleBand φ)) 0 (Fin.castAdd 1 i) = level b 0 i := by
        funext s; simp [level]
      rw [e]
      simpa [side, ringFields] using (hb.det_normal_pos i t).ne'
    | right i =>
      have hin := roundCircle_mem (r := (3 / 2 : ℝ)) (by rw [abs_of_pos] <;> norm_num) t
      have hA : HasDerivAt (fun s : ℝ => flatRing (2 * π * t, s))
          (vec (1 / 2 * Real.cos (2 * π * t)) (1 / 2 * Real.sin (2 * π * t)) 0) 0 := by
        have hq : HasDerivAt (fun s : ℝ => 3 / 2 + s / 2) (1 / 2) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add (3 / 2)
        refine (Knot.BallCurve.hasDerivAt_vec (hq.mul_const (Real.cos (2 * π * t)))
          (hq.mul_const (Real.sin (2 * π * t))) (hasDerivAt_const (0 : ℝ)
              (0 : ℝ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => ?_)
        ext k
        fin_cases k <;> simp [flatRing]
      have hpt : flatRing (2 * π * t, 0) = roundCircle (3 / 2) t := by
        ext k
        fin_cases k <;> simp [flatRing, roundCircle]
      have hS : side (Fin.append b (circleBand φ)) 0 (Fin.natAdd n i) t =
          fderiv ℝ φ (roundCircle (3 / 2) t)
            (vec (1 / 2 * Real.cos (2 * π * t)) (1 / 2 * Real.sin (2 * π * t)) 0) := by
        have hd' := (((hb'.contDiff (Fin.natAdd n i)).differentiable (by simp))
            (t, 0)).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
        have h2 := (hC.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA
        rw [← hpt]
        exact hd'.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
          simp [circleBand]))
      rw [hlev, hS]
      simp only [ringCurves, ringFields, Fin.append_right]
      rw [deriv_chartCircle hC]
      refine det3E_ne_zero_of_forall fun x y w e => ?_
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add] at e
      refine eq_zero_of_det3E_ne_zero ?_ (eq_zero_of_fderiv_eq_zero hC hin e)
      have hsc := Real.sin_sq_add_cos_sq (2 * π * t)
      intro h
      simp [det3E, Matrix.det_fin_three, vertical] at h
      nlinarith [Real.pi_pos]
  have h1 : bandClass F (Fin.append b (circleBand φ)) hb' =
      curveClass F (ringCurves φ b (3 / 2)) (ringFields φ b (3 / 2)) h32 :=
    (bandClass_eq_of_transverse hb' (fun i => h32.1.contDiff_field i)
      (fun i => h32.1.periodic_field i) hdet).trans (curveClass_congr hlev rfl)
  rw [h1]
  refine curveClass_eq_of_family h32 _ (fun u => ringCurves φ b (3 / 2 - u / 2))
    (fun u => ringFields φ b (3 / 2 - u / 2)) (fun i => ?_) (fun i => ?_)
    (fun u hu => isCurvesIn_ring hC hball hb hd (by linarith [hu.2]) (by linarith [hu.1]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  all_goals have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => 3 / 2 - p.1 / 2 :=
    contDiff_const.sub (contDiff_fst.div_const 2)
  · induction i using Fin.addCases with
    | left i =>
      simpa [ringCurves, comp_def] using
        ((hb.isCurvesIn_level (t := (0 : ℝ)) abs_zero_le_one).1.contDiff i).comp
          (contDiff_snd (E := ℝ) (F := ℝ))
    | right i => simpa [ringCurves, comp_def] using hC.contDiff.comp (contDiff_roundCircle hg)
  · induction i using Fin.addCases with
    | left i =>
      simpa [ringFields, comp_def] using
        ((hb.normal_regular i).1).comp (contDiff_snd (E := ℝ) (F := ℝ))
    | right i => simpa [ringFields] using contDiff_fderiv_vertical hC (contDiff_roundCircle hg)

/-- **The circle relation** of bands beside a flat ring in a cube which misses them. -/
theorem bandValue_circle (hφ : IsChartIn (thickening F) φ) (hb : IsBandsIn F b)
    (hd : Disjoint (φ '' standardBall) (bandSet b))
    (hb' : IsBandsIn F (Fin.append b (circleBand φ))) :
    z • bandValue F v z (Fin.append b (circleBand φ)) hb' =
      ((↑v⁻¹ : R) - v) • bandValue F v z b hb := by
  obtain ⟨J, hC⟩ := exists_isCubeChart hφ.1
  have hT' := isCurvesIn_ring hC hφ.2 hb hd one_pos (by norm_num)
  have hT := hb.isCurvesIn_transverse (fun i => (hb.normal_regular i).1)
    (fun i => (hb.normal_regular i).2) fun i s => (hb.det_normal_pos i s).ne'
  rw [bandValue_eq_mk (bandClass_append_circleBand hC hφ.2 hb hd hb'),
    bandValue_eq_mk (bandClass_eq_normal hb)]
  set T : ClosedLink F := ⟨closedCurves (level b 0) (normal b), hT.isSurfaceTangle⟩
  set T' : ClosedLink F := ⟨closedCurves (ringCurves φ b 1) (ringFields φ b 1), hT'.isSurfaceTangle⟩
  set P : Set (R3 × R3 × R3) := framedPointsOn (fun t => φ (roundCircle 1 t))
    (fun t => fderiv ℝ φ (roundCircle 1 t) vertical) univ with hP
  have hsplit : T'.1.points = T.1.points ∪ P := by
    show (closedCurves _ _).points = (closedCurves _ _).points ∪ _
    rw [points_closedCurves, points_closedCurves]
    ext q
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left i => exact Or.inl ⟨i, by simpa [ringCurves, ringFields] using hi⟩
      | right i => exact Or.inr (by simpa [ringCurves, ringFields, hP] using hi)
    · rintro (⟨i, hi⟩ | hq)
      · exact ⟨Fin.castAdd 1 i, by simpa [ringCurves, ringFields] using hi⟩
      · exact ⟨Fin.natAdd n 0, by simpa [ringCurves, ringFields, hP] using hq⟩
  have hin : ∀ t, roundCircle 1 t ∈ standardBall := roundCircle_mem (by norm_num)
  have hTout : ∀ q ∈ T.1.points, q.1 ∉ φ '' standardBall := by
    intro q hq
    rw [show T.1.points = _ from points_closedCurves _ _] at hq
    obtain ⟨i, s, -, a, e, c, -, -, rfl⟩ := mem_iUnion.1 hq
    exact fun h => disjoint_left.1 hd h ⟨i, s, 0, abs_zero_le_one, rfl⟩
  have hPin : P ⊆ Prod.fst ⁻¹' (φ '' standardBall) := by
    rintro q ⟨t, -, a, e, c, -, -, rfl⟩
    exact mem_image_of_mem φ (hin t)
  have hTK : T.1.points ∩ Prod.fst ⁻¹' (φ '' standardBall) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun q hq => hTout q hq.1 hq.2
  have hs1 : ShowsPicture φ ∅ T := by
    rw [ShowsPicture, hTK]
    simp
  have hs2 : ShowsPicture φ trivialCircle T' := by
    rw [ShowsPicture, hsplit, union_inter_distrib_right, hTK, empty_union, inter_eq_left.2 hPin]
    have hu : ∀ t, Knot.unknot 0 (2 * π * t) = roundCircle 1 t := fun t => by
      ext k
      fin_cases k <;> simp [roundCircle] <;> rfl
    have hd1 : ∀ t, deriv (roundCircle 1) t = (2 * π) • deriv (Knot.unknot 0) (2 * π * t) := by
      intro t
      rw [← deriv_comp_mul_left (2 * π) (Knot.unknot 0) t]
      congr 1
      funext x
      exact (hu x).symm
    have hdd : ∀ t, deriv (fun x => φ (roundCircle 1 x)) t =
        (2 * π) • fderiv ℝ φ (roundCircle 1 t) (deriv (Knot.unknot 0) (2 * π * t)) := fun t => by
      rw [← map_smul, ← hd1]
      exact (((hC.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_roundCircle 1 t).differentiableAt.hasDerivAt)).deriv
    have h2π : (0 : ℝ) < 2 * π := by positivity
    ext q
    constructor
    · rintro ⟨t, -, a, e, c, ha, he, rfl⟩
      refine ⟨(Knot.unknot 0 (2 * π * t), (a * (2 * π)) • deriv (Knot.unknot 0) (2 * π * t),
        e • vertical + (c * (2 * π)) • deriv (Knot.unknot 0) (2 * π * t)),
        ⟨⟨2 * π * t, mem_univ _, _, _, _, mul_pos ha h2π, he, rfl⟩, by
          show Knot.unknot 0 (2 * π * t) ∈ standardBall
          rw [hu]; exact hin t⟩, ?_⟩
      simp only [hu, hdd, map_add, map_smul, smul_smul]
    · rintro ⟨p, ⟨⟨s, -, a, e, c, ha, he, rfl⟩, -⟩, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, 2 * π * t = s := ⟨s / (2 * π), by field_simp⟩
      refine ⟨t, mem_univ _, a / (2 * π), e, c / (2 * π), div_pos ha h2π, he, ?_⟩
      simp only [hu, hdd, map_add, map_smul, smul_smul, div_mul_cancel₀ _ h2π.ne']
  have hag : AgreeOff φ T T' := by
    rw [AgreeOff, hsplit, union_sdiff_distrib, sdiff_eq_empty.2 hPin, union_empty]
  have h : ((↑v⁻¹ : R) - v) • Finsupp.single (Quot.mk _ T) (1 : R) -
      z • Finsupp.single (Quot.mk _ T') 1 ∈ Submodule.span R
        (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) 1 v z ∪ circleRelators F v z) :=
    Submodule.subset_span <| Or.inr ⟨φ, T, T', hφ, hs1, hs2, hag, by simp⟩
  have := (ClosedSkein.proj_eq_proj_iff (x := 1) (v := v) (z := z)).2 h
  rw [map_smul, map_smul] at this
  exact this.symm

section Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3}

/-- **The circle relation** of placed links, with the value `δ` of the circle. -/
theorem linkValue_circle (hj : IsPlacement F o j) (hz : IsUnit z)
    (hδ : δ * z = (↑v⁻¹ : R) - v) {b : Fin n → ℝ × ℝ → M} {φ : R3 → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I (Fin.append b (circleBand φ))) (hφ : IsOrientedBall o φ)
    (hd : Disjoint (φ '' standardBall) (bandSet b)) :
    linkValue hj v z (OrientedLinkClass.mk (Fin.append b (circleBand φ)) hb') =
      δ • linkValue hj v z (OrientedLinkClass.mk b hb) := by
  rw [linkValue_mk, linkValue_mk]
  have e : (fun i p => j (Fin.append b (circleBand φ) i p)) =
      Fin.append (fun i p => j (b i p)) (circleBand (j ∘ φ)) := by
    funext i p
    induction i using Fin.addCases <;> simp [circleBand_comp]
  have h1 : IsBandsIn F (Fin.append (fun i p => j (b i p)) (circleBand (j ∘ φ))) :=
    e ▸ hj.isBandsIn hb'
  have hdis : Disjoint ((j ∘ φ) '' standardBall) (bandSet fun i p => j (b i p)) := by
    rw [image_comp, bandSet_comp]
    exact (disjoint_image_iff hj.injective).2 hd
  have hval : bandValue F v z _ (hj.isBandsIn hb') = bandValue F v z _ h1 :=
    bandValue_congr (bandClass_reindex _ h1 (Equiv.refl _) fun i => by
      funext p
      exact (congrFun (congrFun e i) p).symm)
  refine (hz.smul_left_cancel).1 ?_
  rw [hval, bandValue_circle (hj.isChartIn hφ) (hj.isBandsIn hb) hdis h1, smul_smul, mul_comm z,
    hδ]

end Links

end SkeinStructure.BandBridge
