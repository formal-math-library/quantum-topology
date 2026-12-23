import Canon.Skein.Surface.ThickenedOrientation
import Canon.Skein.Stated.MarkedSurface
import Canon.Lemmas.Skein.Stated.AffineOrientedCharts

/-!
# The thickened half plane

Near a boundary edge, a thickened marked surface looks like the product of the half plane
`x₀ ≥ 0` with `[-1, 1]`. This file sets up that model. The basic tool is a single retraction
`thickPoint : ℝ³ → H² × [-1,1]`, inverse to the coordinate map on the model. Restricting it gives
the affine cube charts `aff m r`, which turn out to be oriented charts of `orientation`.
-/

noncomputable section

open Set Topology unitInterval
open scoped Manifold ContDiff

namespace ThickHalfPlane

local notation "E2" =>
  EuclideanSpace ℝ (Fin 2)
local notation "H2" =>
  EuclideanHalfSpace 2

/-- The model space: the half plane times the interval `[-1,1]`. -/
abbrev Thick : Type :=
  H2 × ↥(Icc (-1 : ℝ) 1)

/-- The unit vector normal to the edge of the half plane, pointing inwards. -/
def e0 : E2 := !₂[1, 0]

/-- The unit vector along the edge of the half plane. -/
def e1 : E2 := !₂[0, 1]

@[simp]
theorem e0_zero : e0 0 = 1 :=
  rfl

@[simp]
theorem e0_one : e0 1 = 0 :=
  rfl

@[simp]
theorem e1_zero : e1 0 = 0 :=
  rfl

@[simp]
theorem e1_one : e1 1 = 1 :=
  rfl

/-- Retracts `ℝ³` onto the thickened half plane. The three coordinates are, in order, the distance
to the edge, the position along the edge, and the height. -/
def thickPoint (w : ℝ × ℝ × ℝ) : Thick :=
  ⟨⟨!₂[max w.1 0, w.2.1], le_max_right w.1 0⟩,
    ThickenedOrientation.clamp w.2.2⟩

theorem continuous_thickPoint : Continuous thickPoint := by
  have hheight : Continuous fun w : ℝ × ℝ × ℝ => ThickenedOrientation.clamp w.2.2 :=
    ThickenedOrientation.continuous_clamp.comp (continuous_snd.comp continuous_snd)
  exact (Continuous.subtype_mk (by fun_prop) _).prodMk hheight

theorem thickPoint_zero {w : ℝ × ℝ × ℝ} (hw : 0 ≤ w.1) : (thickPoint w).1.val 0 = w.1 := by
  change max w.1 0 = w.1
  exact max_eq_left hw

theorem thickPoint_one (w : ℝ × ℝ × ℝ) :
    (thickPoint w).1.val 1 = w.2.1 :=
  rfl

theorem thickPoint_height {w : ℝ × ℝ × ℝ}
    (hw : w.2.2 ∈ Icc (-1 : ℝ) 1) : ((thickPoint w).2 : ℝ) = w.2.2 := by
  have hclamp : ThickenedOrientation.clamp w.2.2 = ⟨w.2.2, hw⟩ := by
    rw [ThickenedOrientation.clamp, projIcc_of_mem _ hw]
  have hval := congrArg Subtype.val hclamp
  exact hval

/-- Each of the three coordinates of a point of the cube lies between `-1` and `1`. -/
theorem cube_bounds (x : SkeinCube) :
    -1 ≤ x.1.1 ∧ -1 ≤ x.1.2.1 ∧ -1 ≤ x.1.2.2 ∧
      x.1.1 ≤ 1 ∧ x.1.2.1 ≤ 1 ∧ x.1.2.2 ≤ 1 := by
  obtain ⟨lo, hi⟩ := x.2
  exact ⟨lo.1, lo.2.1, lo.2.2, hi.1, hi.2.1, hi.2.2⟩

/-- The cube of depth `2` whose base is the segment `m + r·[-1,1]` of the edge. -/
def aff (m r : ℝ) : C(SkeinCube, Thick) where
  toFun := fun x => thickPoint (x.1.2.1 + 1, m + r * x.1.1, x.1.2.2)
  continuous_toFun := continuous_thickPoint.comp (by fun_prop)

/-- What the two plane coordinates and the height of `aff m r x` are. -/
theorem aff_coord (m r : ℝ) (x : SkeinCube) :
    (aff m r x).1.val 0 = x.1.2.1 + 1 ∧
      (aff m r x).1.val 1 = m + r * x.1.1 ∧ ((aff m r x).2 : ℝ) = x.1.2.2 := by
  obtain ⟨-, hdepth, hlow, -, -, hhigh⟩ := cube_bounds x
  exact ⟨thickPoint_zero (by linarith [hdepth]), rfl, thickPoint_height ⟨hlow, hhigh⟩⟩

theorem isEmbedding_aff (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    IsEmbedding (aff m r) := by
  have hausdorff : T2Space H2 :=
    inferInstanceAs (T2Space {y : E2 // 0 ≤ y 0})
  have hinj : Function.Injective (aff m r) := by
    intro x y hxy
    obtain ⟨xdepth, xedge, xheight⟩ := aff_coord m r x
    obtain ⟨ydepth, yedge, yheight⟩ := aff_coord m r y
    rw [hxy] at xdepth xedge xheight
    have hedge : r * x.1.1 = r * y.1.1 := by linarith
    have hnormal : x.1.2.1 = y.1.2.1 := by linarith
    have hheight : x.1.2.2 = y.1.2.2 := xheight.symm.trans yheight
    exact Subtype.ext (Prod.ext (mul_left_cancel₀ hr hedge) (Prod.ext hnormal hheight))
  exact ((aff m r).continuous.isClosedEmbedding hinj).isEmbedding

theorem finrank_thick : Module.finrank ℝ (E2 × ThickenedOrientation.E1) = 3 := by
  refine Module.finrank_prod.trans ?_
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

theorem fact_finrank_thick :
    Fact (Module.finrank ℝ (E2 × ThickenedOrientation.E1) = 3) :=
  Fact.mk finrank_thick

theorem secondCountableTopology_halfPlane :
    SecondCountableTopology H2 :=
  IsInducing.subtypeVal.secondCountableTopology

/-- Global linear coordinates on the thickened half plane; all its charts are affine in them. -/
def thickCoord (x : Thick) : E2 × ThickenedOrientation.E1 :=
  ⟨x.1.val, ThickenedOrientation.toE x.2⟩

/-- Every extended chart has the form `w ↦ (0, 1) + (id × ±1) (thickCoord w)`. -/
theorem extChartAt_thick (p w : Thick) :
    extChartAt ((𝓡∂ 2).prod (𝓡∂ 1)) p w =
      (0, ThickenedOrientation.toE 1) +
        (ContinuousLinearEquiv.refl ℝ E2).prodCongr
          (ThickenedOrientation.chartSign p.2) (thickCoord w) := by
  simp only [extChartAt_prod, PartialEquiv.prod_coe,
    ThickenedOrientation.extChartAt_Icc, extChartAt_self_apply]
  refine Prod.ext ?_ ?_
  · exact (zero_add _).symm
  · rfl

/-- The linear isomorphism `(x, y, z) ↦ ((y, x), z)` taking the cube's axes to the coordinates of
the model. -/
def thickIso :
    (ℝ × ℝ × ℝ) ≃L[ℝ] E2 × ThickenedOrientation.E1 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun v => (!₂[v.2.1, v.1], ThickenedOrientation.toE v.2.2)
    invFun := fun w => (w.1 1, w.1 0, ThickenedOrientation.toE.symm w.2)
    map_add' := fun v v' => by
      refine Prod.ext ?planeAdd (map_add _ _ _)
      ext k
      fin_cases k <;> rfl
    map_smul' := fun s v => by
      refine Prod.ext ?planeSmul (map_smul _ _ _)
      ext k
      fin_cases k <;> rfl
    left_inv := fun v => by simp
    right_inv := fun w => by
      refine Prod.ext ?planeInv (ThickenedOrientation.toE.apply_symm_apply _)
      ext k
      fin_cases k <;> rfl }

/-- The orientation of the model for which (edge, inward normal, height), the frame of the cube,
is a positive frame. -/
def orientation :
    ManifoldOrientation ((𝓡∂ 2).prod (𝓡∂ 1)) Thick :=
  ManifoldOrientation.ofAffineCharts thickCoord
    (0, ThickenedOrientation.toE 1) _ extChartAt_thick <|
    Orientation.reindex ℝ (E2 × ThickenedOrientation.E1)
      (finCongr finrank_thick).symm <|
      Orientation.map (Fin 3) thickIso.toLinearEquiv
        Canon.Skein.StandardBall.orientation

/-- The standard orientation is unchanged when the first axis is scaled by a positive factor and
the other two by a common nonzero one. -/
theorem orientation_map_axes {s t : ℝˣ} (hs : 0 < (s : ℝ)) :
    Orientation.map (Fin 3)
        ((ContinuousLinearEquiv.smulLeft s).prodCongr (ContinuousLinearEquiv.smulLeft t) :
          (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ).toLinearEquiv
        Canon.Skein.StandardBall.orientation =
      Canon.Skein.StandardBall.orientation := by
  have hblock :
      (((ContinuousLinearEquiv.smulLeft s).prodCongr (ContinuousLinearEquiv.smulLeft t) :
        (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ).toLinearEquiv : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) =
      LinearMap.prodMap ((s : ℝ) • LinearMap.id) ((t : ℝ) • LinearMap.id) :=
    LinearMap.ext fun v => by simp [Units.smul_def]
  have ht := sq_pos_of_ne_zero t.ne_zero
  rw [Orientation.map_eq_iff_det_pos _ _ (by simp), hblock, LinearMap.det_prodMap,
    LinearMap.det_smul, LinearMap.det_smul]
  simp only [LinearMap.det_id, Module.finrank_self, Module.finrank_prod, mul_one, pow_one]
  exact mul_pos hs ht

attribute [local instance] secondCountableTopology_halfPlane
attribute [local instance] fact_finrank_thick

/-- For `r > 0`, shrinking `aff m r` to the half-size cube yields an oriented cube chart. -/
theorem aff_comp_halfBall_mem (m : ℝ) {r : ℝ} (hr : 0 < r) :
    (aff m r).comp SkeinCube.halfBall ∈
      SkeinCube.orientedCharts orientation := by
  have hausdorff : T2Space H2 :=
    inferInstanceAs (T2Space {y : E2 // 0 ≤ y 0})
  -- The chart extends to a map `F` of all of `ℝ³`.
  let F : ℝ × ℝ × ℝ → Thick := fun u =>
    thickPoint (u.2.1 / 2 + 1, m + r * (u.1 / 2), u.2.2 / 2)
  have hF : Continuous F :=
    continuous_thickPoint.comp (by fun_prop)
  have hrestrict : (aff m r).comp SkeinCube.halfBall =
      ⟨fun x => F x.1, hF.comp continuous_subtype_val⟩ := by
    ext1 x
    simp only [aff, F, SkeinCube.halfBall, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    all_goals (dsimp only <;> ring)
  -- The linear part of `F` is `S` followed by `thickIso`.
  let s : ℝˣ := Units.mk0 (r / 2) (by positivity)
  let t : ℝˣ := Units.mk0 (2⁻¹ : ℝ) (by norm_num)
  let S : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearEquiv.smulLeft s).prodCongr (ContinuousLinearEquiv.smulLeft t)
  have hs : 0 < ((s : ℝˣ) : ℝ) := by simp [s, hr]
  have hlin : (S.trans thickIso).toLinearEquiv =
      S.toLinearEquiv.trans thickIso.toLinearEquiv := rfl
  -- On the open set `W` around the cube, `F` is affine in the coordinates.
  let W : Set (ℝ × ℝ × ℝ) := univ ×ˢ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2
  have hW : IsOpen W := isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)
  have key := mem_orientedCharts_ofAffineCharts_add thickCoord _ _ extChartAt_thick F hF W hW
    (fun u hu => by
      obtain ⟨-, ylow, zlow, -, yhigh, zhigh⟩ := cube_bounds ⟨u, hu⟩
      exact ⟨trivial, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    (!₂[1, m], 0) (S.trans thickIso) ?_
  · rw [hlin, ← ManifoldOrientation.orientation_map_map, orientation_map_axes hs] at key
    rw [hrestrict]
    exact key
  · rintro u ⟨-, hnormal, hheight⟩
    have hpos : (0 : ℝ) ≤ u.2.1 / 2 + 1 := by linarith [hnormal.1]
    refine Prod.ext ?_ ?_
    · ext k
      fin_cases k <;>
        simp [thickCoord, F, S, thickIso, thickPoint, s, t, Units.smul_def,
          max_eq_left hpos] <;> ring
    · simp only [thickCoord, F, Prod.snd_add, zero_add]
      rw [thickPoint_height ⟨by linarith [hheight.1], by linarith [hheight.2]⟩]
      simp [S, thickIso, t, Units.smul_def]
      ring

end ThickHalfPlane
