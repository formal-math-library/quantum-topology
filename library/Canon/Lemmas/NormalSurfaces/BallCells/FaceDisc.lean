/-
The face of a tetrahedron as a round disc, compatibly with the relabellings.
-/
import Canon.Lemmas.NormalSurface.Skeleton.FaceFamily
import Canon.Lemmas.NormalSurfaces.BallCells.ChordHull

/-!
# A face as a round disc

The face opposite `a` is carried onto the unit disc along the rays from its centre, the side
becoming the circle.  A relabelling of the corners becomes an isometry of the disc.  So hulls in
the disc, read back in the faces, commute with the relabellings.

* `NormalSurfaces.faceCoord`: the map; `NormalSurfaces.faceHomeomorph`: it as a homeomorphism.
* `NormalSurfaces.faceHull`: the hull of a part of a face in its round model.
* `NormalSurfaces.image_permPoint_faceHull`: relabellings carry hulls to hulls.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric NormalSurface

namespace NormalSurfaces

/-- The barycentre of the face opposite `a`. -/
noncomputable def triangleCentre (a : Fin 4) : Fin 4 → ℝ := fun i => if i = a then 0 else 1 / 3

/-- Three times the largest fall of a coordinate: it is one on the sides of a face, seen from the
centre. -/
noncomputable def triangleGauge (v : Fin 4 → ℝ) : ℝ := 3 * ‖fun i => max (-(v i)) 0‖

/-- Orthonormal coordinates in the plane of the face opposite `a`. -/
noncomputable def planeCoord (a : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] E₂ where
  toFun v := !₂[(v (a.succAbove 0) - v (a.succAbove 1)) / Real.sqrt 2,
    (v (a.succAbove 0) + v (a.succAbove 1) - 2 * v (a.succAbove 2)) / Real.sqrt 6]
  map_add' v w := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by
    ext i; fin_cases i <;> simp <;> ring

/-- The vector of the plane of the face opposite `a` with given coordinates. -/
noncomputable def planeVector (a : Fin 4) : E₂ →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun u := a.insertNth 0 ![u 0 / Real.sqrt 2 + u 1 / Real.sqrt 6,
    -(u 0 / Real.sqrt 2) + u 1 / Real.sqrt 6, -(2 * (u 1 / Real.sqrt 6))]
  map_add' u w := by
    ext i
    refine Fin.succAboveCases a ?_ (fun j => ?_) i
    · simp
    · fin_cases j <;> simp <;> ring
  map_smul' r u := by
    ext i
    refine Fin.succAboveCases a ?_ (fun j => ?_) i
    · simp
    · fin_cases j <;> simp <;> ring

/-- The vectors of a plane of a face: no coordinate at the opposite corner, sum zero. -/
def InPlane (a : Fin 4) (v : Fin 4 → ℝ) : Prop := v a = 0 ∧ ∑ i, v i = 0

/-- The face opposite `a` in the round model: the rays from the centre are rescaled. -/
noncomputable def faceCoord (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) : E₂ :=
  let v := (x : Fin 4 → ℝ) - triangleCentre a
  (triangleGauge v / ‖planeCoord a v‖) • planeCoord a v

variable {a : Fin 4}

/-- A vector of a plane has the coordinates of the plane. -/
theorem planeVector_planeCoord {v : Fin 4 → ℝ} (hv : InPlane a v) :
    planeVector a (planeCoord a v) = v := by
  obtain ⟨ha, hs⟩ := hv
  rw [Fin.sum_univ_succAbove _ a, ha, zero_add, Fin.sum_univ_three] at hs
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  ext i
  refine Fin.succAboveCases a ?_ (fun j => ?_) i
  · simp [planeVector, ha]
  · fin_cases j <;> simp [planeVector, planeCoord] <;> field_simp <;> simp only [h2, h6] <;>
      linarith

/-- Coordinates determine their vector. -/
theorem planeCoord_planeVector (u : E₂) : planeCoord a (planeVector a u) = u := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  ext i
  fin_cases i <;> simp [planeVector, planeCoord] <;> field_simp
  · rw [h2]; ring
  · rw [h6]; ring

/-- Vectors with given coordinates lie in the plane. -/
theorem inPlane_planeVector (u : E₂) : InPlane a (planeVector a u) := by
  refine ⟨by simp [planeVector], ?_⟩
  rw [Fin.sum_univ_succAbove _ a, Fin.sum_univ_three]
  simp [planeVector]
  ring

/-- The coordinates keep lengths. -/
theorem norm_planeCoord_sq {v : Fin 4 → ℝ} (hv : InPlane a v) :
    ‖planeCoord a v‖ ^ 2 = ∑ i, v i ^ 2 := by
  obtain ⟨ha, hs⟩ := hv
  rw [Fin.sum_univ_succAbove _ a, ha, zero_add, Fin.sum_univ_three] at hs
  rw [Fin.sum_univ_succAbove _ a, ha, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_three]
  have e : v (a.succAbove 2) = -(v (a.succAbove 0) + v (a.succAbove 1)) := by linarith
  simp [planeCoord, div_pow, e, Real.sq_sqrt]
  ring

/-- A point of a face seen from the centre lies in its plane. -/
theorem inPlane_sub_centre {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet a) :
    InPlane a ((x : Fin 4 → ℝ) - triangleCentre a) := by
  have hx' : (x : Fin 4 → ℝ) a = 0 := hx
  refine ⟨by simp [triangleCentre, hx'], ?_⟩
  have h : ∑ i, (x : Fin 4 → ℝ) i = 1 := x.2.2
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, h]
  rw [Fin.sum_univ_succAbove _ a, Fin.sum_univ_three]
  simp [triangleCentre, Fin.succAbove_ne]
  norm_num

/-- The gauge is not negative. -/
theorem triangleGauge_nonneg (v : Fin 4 → ℝ) : 0 ≤ triangleGauge v := by
  unfold triangleGauge
  positivity

/-- The gauge grows linearly along rays. -/
theorem triangleGauge_smul {t : ℝ} (ht : 0 ≤ t) (v : Fin 4 → ℝ) :
    triangleGauge (t • v) = t * triangleGauge v := by
  have : (fun i => max (-((t • v) i)) 0) = t • fun i => max (-(v i)) 0 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_max_of_nonneg _ _ ht, mul_zero, mul_neg]
  rw [triangleGauge, this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, triangleGauge]
  ring

/-- In a plane the gauge vanishes only at zero. -/
theorem triangleGauge_eq_zero {v : Fin 4 → ℝ} (hv : InPlane a v) :
    triangleGauge v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [triangleGauge, h]⟩
  have h0 : ∀ i, 0 ≤ v i := fun i => by
    have := norm_le_pi_norm (fun i => max (-(v i)) 0) i
    unfold triangleGauge at h
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (max (-(v i)) 0), le_max_left (-(v i)) 0]
  exact funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 hv.2 i
    (Finset.mem_univ i)

/-- A point of the plane is in the face when its gauge is at most one. -/
theorem triangleGauge_le_one_iff {v : Fin 4 → ℝ} (hv : InPlane a v) :
    triangleGauge v ≤ 1 ↔ ∀ i, 0 ≤ triangleCentre a i + v i := by
  rw [triangleGauge, ← le_div_iff₀' three_pos, pi_norm_le_iff_of_nonneg (by norm_num)]
  refine forall_congr' fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), max_le_iff]
  rcases eq_or_ne i a with rfl | hi
  · simp [triangleCentre, hv.1]
  · simp only [triangleCentre, hi, if_false]
    constructor
    · intro h; linarith [h.1]
    · intro h; constructor <;> linarith

/-- A point of the plane is on the sides of the face when its gauge is one. -/
theorem triangleGauge_eq_one_iff {v : Fin 4 → ℝ} (hv : InPlane a v) :
    triangleGauge v = 1 ↔
      (∀ i, 0 ≤ triangleCentre a i + v i) ∧ ∃ i, i ≠ a ∧ triangleCentre a i + v i = 0 := by
  constructor
  · intro h
    have hle := (triangleGauge_le_one_iff hv).1 h.le
    refine ⟨hle, by_contra fun hne => ?_⟩
    push Not at hne
    have hlt : ‖fun i => max (-(v i)) 0‖ < 1 / 3 := by
      rw [pi_norm_lt_iff (by norm_num)]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), max_lt_iff]
      refine ⟨?_, by norm_num⟩
      rcases eq_or_ne i a with rfl | hi
      · rw [hv.1]; norm_num
      · have := (hle i).lt_of_ne (hne i hi).symm
        simp only [triangleCentre, hi, if_false] at this
        linarith
    unfold triangleGauge at h
    linarith
  · rintro ⟨hle, i, hi, h0⟩
    refine le_antisymm ((triangleGauge_le_one_iff hv).2 hle) ?_
    have := norm_le_pi_norm (fun i => max (-(v i)) 0) i
    simp only [triangleCentre, hi, if_false] at h0
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)] at this
    unfold triangleGauge
    linarith [le_max_left (-(v i)) 0]

/-- The round coordinates have the gauge as their length. -/
theorem norm_faceCoord {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet a) :
    ‖faceCoord a x‖ = triangleGauge ((x : Fin 4 → ℝ) - triangleCentre a) := by
  have hv := inPlane_sub_centre hx
  rw [faceCoord, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
    abs_of_nonneg (triangleGauge_nonneg _)]
  rcases eq_or_ne (planeCoord a ((x : Fin 4 → ℝ) - triangleCentre a)) 0 with h | h
  · have := planeVector_planeCoord hv
    rw [h, map_zero] at this
    rw [h, norm_zero, mul_zero, ← this]
    exact ((triangleGauge_eq_zero (a := a) (v := 0) ⟨rfl, by simp⟩).2 rfl).symm
  · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

/-- The round coordinates are continuous. -/
theorem continuous_faceCoord (a : Fin 4) :
    ContinuousOn (faceCoord a) (faceSet a) := by
  set w : stdSimplex ℝ (Fin 4) → E₂ :=
    fun x => planeCoord a ((x : Fin 4 → ℝ) - triangleCentre a)
  set G : stdSimplex ℝ (Fin 4) → ℝ := fun x => triangleGauge ((x : Fin 4 → ℝ) - triangleCentre a)
  have hw : Continuous w := (planeCoord a).continuous_of_finiteDimensional.comp
    (continuous_subtype_val.sub continuous_const)
  have hG : Continuous G := continuous_const.mul (continuous_norm.comp (continuous_pi fun i =>
    (((continuous_apply i).comp (continuous_subtype_val.sub continuous_const)).neg).max
      continuous_const))
  intro x hx
  rcases eq_or_ne (w x) 0 with h | h
  · have hG0 : G x = 0 := by
      have := planeVector_planeCoord (inPlane_sub_centre hx)
      rw [show planeCoord a _ = w x from rfl, h, map_zero] at this
      show triangleGauge _ = 0
      rw [← this]
      exact (triangleGauge_eq_zero (a := a) ⟨rfl, by simp⟩).2 rfl
    have h0 : faceCoord a x = 0 := by
      show (G x / ‖w x‖) • w x = 0
      rw [h, smul_zero]
    rw [ContinuousWithinAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    refine Filter.Tendsto.congr' ?_ (hG0 ▸ (hG.tendsto x).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with y hy using (norm_faceCoord hy).symm
  · exact ((hG.continuousAt.div (hw.norm.continuousAt) (norm_ne_zero_iff.2 h)).smul
      hw.continuousAt).continuousWithinAt

/-- The round coordinates determine the point. -/
theorem injOn_faceCoord (a : Fin 4) : InjOn (faceCoord a) (faceSet a) := by
  intro x hx y hy e
  have hvx := inPlane_sub_centre hx
  have hvy := inPlane_sub_centre hy
  set vx := (x : Fin 4 → ℝ) - triangleCentre a
  set vy := (y : Fin 4 → ℝ) - triangleCentre a
  have hg : triangleGauge vx = triangleGauge vy := by
    rw [← norm_faceCoord hx, ← norm_faceCoord hy, e]
  have hvv : vx = vy := by
    rcases eq_or_ne (triangleGauge vx) 0 with h0 | h0
    · rw [(triangleGauge_eq_zero hvx).1 h0, (triangleGauge_eq_zero hvy).1 (hg ▸ h0)]
    have hne : ∀ {v}, InPlane a v → triangleGauge v ≠ 0 → 0 < ‖planeCoord a v‖ := by
      intro v hv h
      refine norm_pos_iff.2 fun e0 => h ((triangleGauge_eq_zero hv).2 ?_)
      rw [← planeVector_planeCoord hv, e0, map_zero]
    have hpx := hne hvx h0
    have hpy := hne hvy (hg ▸ h0)
    have e' : (triangleGauge vx / ‖planeCoord a vx‖) • vx =
        (triangleGauge vy / ‖planeCoord a vy‖) • vy := by
      have := congrArg (planeVector a) e
      simp only [faceCoord, map_smul] at this
      rwa [planeVector_planeCoord hvx, planeVector_planeCoord hvy] at this
    have hs : vx = (‖planeCoord a vx‖ / ‖planeCoord a vy‖) • vy := by
      have := congrArg (fun v => (‖planeCoord a vx‖ / triangleGauge vx) • v) e'
      simp only [smul_smul] at this
      rw [show triangleGauge vx = triangleGauge vy from hg] at this
      rw [show ‖planeCoord a vx‖ / triangleGauge vy * (triangleGauge vy / ‖planeCoord a vx‖) = 1 by
        field_simp [hg ▸ h0, hpx.ne'], one_smul] at this
      refine this.trans ?_
      congr 1
      field_simp [hg ▸ h0]
    set t := ‖planeCoord a vx‖ / ‖planeCoord a vy‖
    have ht : t = 1 := by
      have := triangleGauge_smul (show 0 ≤ t by positivity) vy
      rw [← hs, hg] at this
      exact mul_right_cancel₀ (hg ▸ h0) (this.symm.trans (one_mul _).symm)
    rw [hs, ht, one_smul]
  exact Subtype.ext (sub_left_injective hvv)

/-- The face goes onto the disc. -/
theorem image_faceCoord (a : Fin 4) : faceCoord a '' faceSet a = closedBall 0 1 := by
  refine Subset.antisymm ?_ fun u hu => ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_faceCoord hx,
      triangleGauge_le_one_iff (inPlane_sub_centre hx)]
    intro i
    simp
  rw [mem_closedBall_zero_iff] at hu
  have hp := inPlane_planeVector (a := a) u
  set t := ‖u‖ / triangleGauge (planeVector a u)
  have ht : 0 ≤ t := div_nonneg (norm_nonneg _) (triangleGauge_nonneg _)
  have hv : InPlane a (t • planeVector a u) :=
    ⟨by simp [hp.1], by simp [← Finset.mul_sum, hp.2]⟩
  have hg : triangleGauge (t • planeVector a u) = ‖u‖ := by
    rw [triangleGauge_smul ht]
    rcases eq_or_ne (triangleGauge (planeVector a u)) 0 with h0 | h0
    · have : u = 0 := by
        rw [← planeCoord_planeVector (a := a) u, (triangleGauge_eq_zero hp).1 h0, map_zero]
      simp [t, this]
    · exact div_mul_cancel₀ _ h0
  have hmem := (triangleGauge_le_one_iff hv).1 (hg.le.trans hu)
  let x : stdSimplex ℝ (Fin 4) := ⟨triangleCentre a + t • planeVector a u, fun i => hmem i, by
    rw [show (triangleCentre a + t • planeVector a u) = fun i =>
      triangleCentre a i + (t • planeVector a u) i from rfl, Finset.sum_add_distrib, hv.2,
      Fin.sum_univ_succAbove _ a, Fin.sum_univ_three]
    simp [triangleCentre, Fin.succAbove_ne]
    norm_num⟩
  refine ⟨x, show triangleCentre a a + (t • planeVector a u) a = 0 by simp [triangleCentre, hp.1],
    ?_⟩
  have hx : (x : Fin 4 → ℝ) - triangleCentre a = t • planeVector a u := add_sub_cancel_left _ _
  simp only [faceCoord]
  rw [hx, hg, map_smul, planeCoord_planeVector]
  rcases eq_or_ne u 0 with rfl | h0
  · simp
  have ht0 : t ≠ 0 := by
    refine div_ne_zero (norm_ne_zero_iff.2 h0) fun h => h0 ?_
    rw [← planeCoord_planeVector (a := a) u, (triangleGauge_eq_zero hp).1 h, map_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, smul_smul]
  rw [show ‖u‖ / (t * ‖u‖) * t = 1 by field_simp [norm_ne_zero_iff.2 h0], one_smul]

/-- The sides of the face go onto the circle. -/
theorem norm_faceCoord_eq_one_iff {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet a) :
    ‖faceCoord a x‖ = 1 ↔ x ∈ faceBoundary a := by
  have hx' : (x : Fin 4 → ℝ) a = 0 := hx
  rw [norm_faceCoord hx, triangleGauge_eq_one_iff (inPlane_sub_centre hx)]
  simp [faceBoundary, hx']

/-- The face as a disc. -/
noncomputable def faceHomeomorph (a : Fin 4) : faceSet a ≃ₜ closedBall (0 : E₂) 1 :=
  have : CompactSpace (faceSet a) := isCompact_iff_compactSpace.1
    (isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const).isCompact
  (((continuous_faceCoord a).domRestrict).subtype_mk fun x =>
    (image_faceCoord a).subset (mem_image_of_mem _ x.2)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun x : faceSet a => (⟨faceCoord a x, (image_faceCoord a).subset (mem_image_of_mem _ x.2)⟩ :
        closedBall (0 : E₂) 1))
      ⟨fun x y e => Subtype.ext (injOn_faceCoord a x.2 y.2 (congrArg Subtype.val e)), fun u => by
        obtain ⟨x, hx, e⟩ := (image_faceCoord a).superset u.2
        exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩)

/-- The value of the disc map. -/
theorem coe_faceHomeomorph (x : faceSet a) : (faceHomeomorph a x : E₂) = faceCoord a x := rfl

/-- A relabelling acts on the discs as an isometry. -/
theorem exists_isometry_faceCoord (σ : Equiv.Perm (Fin 4)) (a : Fin 4) :
    ∃ O : E₂ →ₗᵢ[ℝ] E₂, ∀ x ∈ faceSet a,
      faceCoord (σ a) (permPoint σ x) = O (faceCoord a x) := by
  let P : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.funLeft ℝ ℝ σ.symm
  have hP : ∀ {v}, InPlane a v → InPlane (σ a) (P v) := fun {v} hv =>
    ⟨by simpa [P, LinearMap.funLeft_apply] using hv.1,
      (Equiv.sum_comp σ.symm v).trans hv.2⟩
  refine ⟨⟨(planeCoord (σ a)).comp (P.comp (planeVector a)), fun u => ?_⟩, fun x hx => ?_⟩
  · have hu := inPlane_planeVector (a := a) u
    have h1 := norm_planeCoord_sq (hP hu)
    have h2 := norm_planeCoord_sq hu
    rw [planeCoord_planeVector] at h2
    rw [show ∑ i, P (planeVector a u) i ^ 2 = ∑ i, planeVector a u i ^ 2 from
      Equiv.sum_comp σ.symm fun i => planeVector a u i ^ 2, ← h2] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hv := inPlane_sub_centre hx
  set v := (x : Fin 4 → ℝ) - triangleCentre a
  have hσv : ((permPoint σ x : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) - triangleCentre (σ a) = P v := by
    funext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    simp [P, v, permPoint_apply, triangleCentre, LinearMap.funLeft_apply]
  have hgauge : triangleGauge (P v) = triangleGauge v := by
    unfold triangleGauge
    congr 1
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    · exact norm_le_pi_norm (fun i => max (-(v i)) 0) (σ.symm i)
    · simpa [P, LinearMap.funLeft_apply] using
        norm_le_pi_norm (fun i => max (-(P v i)) 0) (σ i)
  have hnorm : ‖planeCoord (σ a) (P v)‖ = ‖planeCoord a v‖ := by
    have h1 := norm_planeCoord_sq (hP hv)
    rw [show ∑ i, P v i ^ 2 = ∑ i, v i ^ 2 from Equiv.sum_comp σ.symm fun i => v i ^ 2,
      ← norm_planeCoord_sq hv] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  show _ = (planeCoord (σ a)) (P (planeVector a (faceCoord a x)))
  simp only [faceCoord]
  rw [hσv, hgauge, hnorm, map_smul, map_smul, map_smul, planeVector_planeCoord hv]

/-- The hull of a part of a face in its round model. -/
noncomputable def faceHull (a : Fin 4) (U : Set (stdSimplex ℝ (Fin 4))) :
    Set (stdSimplex ℝ (Fin 4)) :=
  faceSet a ∩ faceCoord a ⁻¹' convexHull ℝ (faceCoord a '' (faceSet a ∩ U))

/-- In the round model the hull is the hull. -/
theorem image_faceHull (a : Fin 4) (U : Set (stdSimplex ℝ (Fin 4))) :
    faceCoord a '' faceHull a U = convexHull ℝ (faceCoord a '' (faceSet a ∩ U)) := by
  rw [faceHull, image_inter_preimage, image_faceCoord, inter_eq_right]
  exact convexHull_min ((image_mono inter_subset_left).trans (image_faceCoord a).subset)
    (convex_closedBall _ _)

/-- Relabellings carry hulls to hulls. -/
theorem image_permPoint_faceHull (σ : Equiv.Perm (Fin 4)) (a : Fin 4)
    (U : Set (stdSimplex ℝ (Fin 4))) :
    permPoint σ '' faceHull a U = faceHull (σ a) (permPoint σ '' U) := by
  obtain ⟨O, hO⟩ := exists_isometry_faceCoord σ a
  have hface : faceSet (σ a) ∩ permPoint σ '' U = permPoint σ '' (faceSet a ∩ U) := by
    rw [image_inter (permPoint σ).injective]
    congr 1
    ext y
    obtain ⟨x, rfl⟩ := (permPoint σ).surjective y
    rw [permPoint_mem_faceSet_iff, (permPoint σ).injective.mem_set_image]
  ext y
  obtain ⟨x, rfl⟩ := (permPoint σ).surjective y
  rw [(permPoint σ).injective.mem_set_image, faceHull, faceHull, mem_inter_iff, mem_inter_iff,
    permPoint_mem_faceSet_iff, hface, mem_preimage, mem_preimage]
  refine and_congr_right fun hx => ?_
  rw [hO x hx, image_image]
  have : (fun z => faceCoord (σ a) (permPoint σ z)) '' (faceSet a ∩ U) =
      O.toLinearMap '' (faceCoord a '' (faceSet a ∩ U)) := by
    rw [image_image]
    exact image_congr fun z hz => hO z hz.1
  rw [this, ← O.toLinearMap.image_convexHull]
  exact (O.injective.mem_set_image).symm

end NormalSurfaces
