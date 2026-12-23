/-
A disc of a surface as the plane.
-/
import Canon.Lemmas.Links3.HeegaardFloer.OneEntryTuples
import Canon.Lemmas.RefinedNotions.SignedNaturality.ProductDiscs.GluedSections

/-!
# The disc of a chart as the plane

The open unit disc of a chart of a surface, as a set of tuples of one point, is diffeomorphic to the
plane.

## Main definitions

* `RefinedNotions.SignedNaturality.discNumber`: the point of the disc that belongs to one of the plane.
* `RefinedNotions.SignedNaturality.planeCoord`: the coordinates in the plane.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The number in the open unit disc that belongs to the point `p` of the plane. -/
def discNumber (p : ℝ × ℝ) : ℂ :=
  OpenPartialHomeomorph.univUnitBall (Complex.equivRealProdCLM.symm p)

/-- It lies in the open unit disc. -/
theorem norm_discNumber_lt (p : ℝ × ℝ) : ‖discNumber p‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _))

/-- Far points of the plane belong to points near the boundary of the disc. -/
theorem lt_norm_discNumber {p : ℝ × ℝ} (h : 5 < ‖p‖) : 1 / 4 < ‖discNumber p‖ := by
  set x := Complex.equivRealProdCLM.symm p
  have h1 : 5 < ‖x‖ := by
    rcases lt_max_iff.1 (Prod.norm_def p ▸ h) with h | h
    · exact h.trans_le (Complex.abs_re_le_norm x)
    · exact h.trans_le (Complex.abs_im_le_norm x)
  have h2 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h3 := Real.sqrt_pos.2 h2
  rw [discNumber, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos h3, ← div_eq_inv_mul, div_lt_div_iff₀ (by norm_num) h3, one_mul]
  refine (Real.sqrt_lt' (by linarith)).2 ?_
  nlinarith

/-- It depends smoothly on the point. -/
theorem contDiff_discNumber : ContDiff ℝ ∞ discNumber :=
  OpenPartialHomeomorph.contDiff_univUnitBall.comp Complex.equivRealProdCLM.symm.contDiff

variable {S : Type*} [TopologicalSpace S] {κ : OpenPartialHomeomorph S ℂ}

/-- The unit disc of coordinates of a surface, as a set of tuples of one point, as the plane. -/
def planeCoord (κ : OpenPartialHomeomorph S ℂ) :
    OpenPartialHomeomorph (SymmetricProductSpace S 1) (ℝ × ℝ) :=
  (((SymmetricProductSpace.chart κ).transHomeomorph
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).trans
      (ContinuousLinearEquiv.neg ℂ)).toHomeomorph).trans
        OpenPartialHomeomorph.univUnitBall.symm).transHomeomorph
          Complex.equivRealProdCLM.toHomeomorph

/-- The tuple of the point with the number `w`. -/
theorem chart_symm_apply {w : ℂ} (hw : w ∈ κ.target) :
    (fun _ => -w) ∈ (SymmetricProductSpace.chart (d := 1) κ).target ∧
      (SymmetricProductSpace.chart κ).symm (fun _ => -w) =
        SymmetricProductSpace.mk fun _ : Fin 1 => κ.symm w := by
  have h1 := SymmetricProductSpace.mk_const_mem_chart_source_iff.2 (κ.map_target hw)
  have h2 : SymmetricProductSpace.chart κ (SymmetricProductSpace.mk fun _ : Fin 1 => κ.symm w) =
      fun _ => -w := by
    rw [SymmetricProductSpace.chart_mk_const, κ.right_inv hw]
  exact ⟨h2 ▸ (SymmetricProductSpace.chart κ).map_source h1,
    h2 ▸ (SymmetricProductSpace.chart κ).left_inv h1⟩

/-- The disc lies in the domain of the coordinates. -/
theorem planeCoord_source_subset :
    (planeCoord κ).source ⊆ (SymmetricProductSpace.chart (d := 1) κ).source := fun _ h => h.1

variable (hb : ball 0 1 ⊆ κ.target)
include hb

/-- The point that belongs to one of the plane. -/
theorem planeCoord_symm_apply (p : ℝ × ℝ) : (planeCoord κ).symm p =
    SymmetricProductSpace.mk fun _ : Fin 1 => κ.symm (discNumber p) :=
  (chart_symm_apply (hb (mem_ball_zero_iff.2 (norm_discNumber_lt p)))).2

/-- Every point of the plane belongs to one of the disc. -/
theorem planeCoord_target : (planeCoord κ).target = univ :=
  eq_univ_of_forall fun p =>
    ⟨mem_univ _, (chart_symm_apply (hb (mem_ball_zero_iff.2 (norm_discNumber_lt p)))).1⟩

/-- The points of the disc are in its domain. -/
theorem mem_planeCoord_source {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (SymmetricProductSpace.mk fun _ : Fin 1 => κ.symm w) ∈ (planeCoord κ).source := by
  have h1 : discNumber
      (Complex.equivRealProdCLM (OpenPartialHomeomorph.univUnitBall.symm w)) = w := by
    rw [discNumber, ContinuousLinearEquiv.symm_apply_apply]
    exact OpenPartialHomeomorph.univUnitBall.right_inv hw
  have h2 := (planeCoord κ).map_target (planeCoord_target hb ▸ mem_univ
    (Complex.equivRealProdCLM (OpenPartialHomeomorph.univUnitBall.symm w)))
  rwa [planeCoord_symm_apply hb, h1] at h2

/-- A point off the unit disc is not in its domain. -/
theorem notMem_planeCoord_source {z : SymmetricProductSpace S 1}
    (hz : ∀ q ∈ SymmetricProductSpace.points z, q ∉ κ.symm '' ball 0 1) :
    z ∉ (planeCoord κ).source := fun h => by
  have h1 : (planeCoord κ).symm (planeCoord κ z) = z := (planeCoord κ).left_inv h
  rw [planeCoord_symm_apply hb] at h1
  exact hz _ (h1 ▸ SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩)
    ⟨_, mem_ball_zero_iff.2 (norm_discNumber_lt _), rfl⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
include hκ

omit hb in
/-- The coordinates of the surface are complex coordinates of the tuples of one point. -/
theorem chart_mem_maximalAtlas : SymmetricProductSpace.chart (d := 1) κ ∈
    IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (SymmetricProductSpace S 1) :=
  IsManifold.subset_maximalAtlas ⟨κ, hκ, rfl⟩

omit hb in
/-- The coordinates in the plane are smooth. -/
theorem contMDiffOn_planeCoord :
    ContMDiffOn 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (planeCoord κ) (planeCoord κ).source := by
  have h1 : ContDiffOn ℝ ∞ (fun w : Fin 1 → ℂ => Complex.equivRealProdCLM
      (OpenPartialHomeomorph.univUnitBall.symm (-w 0))) {w | -w 0 ∈ ball (0 : ℂ) 1} :=
    Complex.equivRealProdCLM.contDiff.comp_contDiffOn
      (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp
        (contDiff_apply ℝ ℂ (0 : Fin 1)).neg.contDiffOn fun w hw => hw)
  have h2 : ∀ z ∈ (planeCoord κ).source,
      -SymmetricProductSpace.chart (d := 1) κ z 0 ∈ ball (0 : ℂ) 1 := fun z hz => hz.2
  have h3 := h1.contMDiffOn.comp ((contMDiffOn_coord (chart_mem_maximalAtlas hκ)).mono
    planeCoord_source_subset) h2
  exact h3

/-- Their inverse is smooth. -/
theorem contMDiff_planeCoord_symm :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℂ) ∞ (planeCoord κ).symm :=
  (contMDiffOn_coord_symm (chart_mem_maximalAtlas hκ)).comp_contMDiff
    (f := fun (p : ℝ × ℝ) (_ : Fin 1) => -discNumber p)
    (contDiff_pi.2 fun _ => contDiff_discNumber.neg).contMDiff fun p =>
      (chart_symm_apply (hb (mem_ball_zero_iff.2 (norm_discNumber_lt p)))).1

end RefinedNotions.SignedNaturality
