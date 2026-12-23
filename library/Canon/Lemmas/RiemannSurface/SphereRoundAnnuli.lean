import Canon.Geometry.Manifold.RiemannSurface.OpenClosed
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Round annuli on the Riemann sphere

For `0 < r < R` the sphere `OnePoint ℂ` minus the discs `|z| < r` and `|z| > R`, with the
coordinates `z / r` and `R / z` at `0` and `∞`, is a capped surface with one incoming circle,
parametrised by `ζ ↦ r ζ⁻¹`, and one outgoing circle, parametrised by `ζ ↦ R ζ`.  Two of them
with a common circle cover the one between the two other circles and meet in that circle, the
outgoing parametrisation of the inner one being the incoming one of the outer, run backwards.
-/

open Set Topology OnePoint
open scoped Manifold ContDiff
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace SphereRoundAnnulus

/-- A dilation of the plane is an analytic change of coordinates. -/
theorem mulLeft₀_mem_contDiffGroupoid {c : ℂ} (hc : c ≠ 0) :
    (Homeomorph.mulLeft₀ c hc).toOpenPartialHomeomorph ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid] using
      ((contDiff_const.mul contDiff_id : ContDiff ℂ ω fun z : ℂ => c * z)).contDiffOn
  · simpa [contDiffPregroupoid] using
      ((contDiff_const.mul contDiff_id : ContDiff ℂ ω fun z : ℂ => c⁻¹ * z)).contDiffOn

/-- A chart of the sphere followed by a dilation lies in the maximal atlas. -/
theorem trans_mulLeft₀_mem_maximalAtlas {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) {c : ℂ} (hc : c ≠ 0) :
    e ≫ₕ (Homeomorph.mulLeft₀ c hc).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) := by
  have hR := mulLeft₀_mem_contDiffGroupoid hc
  intro e' he'
  obtain ⟨h1, h2⟩ :=
    (IsManifold.subset_maximalAtlas he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ)) e' he'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans ((contDiffGroupoid ω 𝓘(ℂ)).symm hR) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans h2 hR

/-- The two coordinates `z / r` and `R / z`. -/
def coordAt (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    Fin 2 → OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  ![chartZero ≫ₕ (Homeomorph.mulLeft₀ ((r⁻¹ : ℝ) : ℂ)
      (by exact_mod_cast inv_ne_zero hr.ne')).toOpenPartialHomeomorph,
    chartInfty ≫ₕ (Homeomorph.mulLeft₀ (R : ℂ)
      (by exact_mod_cast hR.ne')).toOpenPartialHomeomorph]

/-- The point with coordinate `w` of `z / r` is `r w`. -/
theorem coordAt_zero_symm_apply {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℂ) :
    (coordAt r R hr hR 0).symm w = (((r : ℂ) * w : ℂ) : OnePoint ℂ) := by
  simp [coordAt]

/-- The point with coordinate `w` of `R / z` is the inverse of `w / R`. -/
theorem coordAt_one_symm_apply {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℂ) :
    (coordAt r R hr hR 1).symm w = sphereInv (((R : ℂ)⁻¹ * w : ℂ) : OnePoint ℂ) := by
  simp [coordAt, chartInfty_symm_apply]

/-- The holes `|z| < r` and `|z| > R`. -/
def holes (r R : ℝ) (hr : 0 < r) (hrR : r < R) : BoundaryCoordinates (OnePoint ℂ) 2 where
  point := ![((0 : ℂ) : OnePoint ℂ), ∞]
  coord := coordAt r R hr (hr.trans hrR)
  coord_mem i := by
    fin_cases i <;> simp only [coordAt, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one]
    · exact trans_mulLeft₀_mem_maximalAtlas chartZero_mem_atlas _
    · exact trans_mulLeft₀_mem_maximalAtlas chartInfty_mem_atlas _
  point_mem i := by
    fin_cases i <;> simp [coordAt, chartZero_source, chartInfty_source]
  coord_point i := by
    fin_cases i <;> simp [coordAt, chartInfty_apply]
  closedBall_subset i := by
    fin_cases i <;> simp [coordAt, chartZero_target, chartInfty_target]
  pairwise_disjoint := by
    have key : Disjoint ((coordAt r R hr (hr.trans hrR) 0).symm '' Metric.closedBall 0 1)
        ((coordAt r R hr (hr.trans hrR) 1).symm '' Metric.closedBall 0 1) := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, h⟩
      rw [coordAt_zero_symm_apply, coordAt_one_symm_apply] at h
      rw [mem_closedBall_zero_iff] at hw hv
      rcases eq_or_ne v 0 with rfl | hv0
      · simp at h
      · rw [sphereInv_coe_of_ne (mul_ne_zero (inv_ne_zero (by exact_mod_cast (hr.trans hrR).ne'))
          hv0), OnePoint.coe_eq_coe] at h
        have hn := congrArg norm h
        rw [norm_inv, norm_mul, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (hr.trans hrR).le] at hn
        have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
        have h1 : R ≤ (R⁻¹ * ‖v‖)⁻¹ := by
          rw [mul_inv, inv_inv]
          exact le_mul_of_one_le_right (hr.trans hrR).le ((one_le_inv₀ hvp).2 hv)
        rw [hn] at h1
        nlinarith [mul_le_of_le_one_right hr.le hw]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key
    · exact key.symm
    · exact absurd rfl hij

variable {r R : ℝ} {hr : 0 < r} {hrR : r < R}

/-- The circle around `0` is parametrised by `ζ ↦ r ζ⁻¹`. -/
theorem boundaryParam_zero (ζ : Circle) : (holes r R hr hrR).boundaryParam 0 ζ =
    (((r : ℂ) * (ζ : ℂ)⁻¹ : ℂ) : OnePoint ℂ) :=
  coordAt_zero_symm_apply hr (hr.trans hrR) _

/-- The circle around `∞` is parametrised by `ζ ↦ R ζ`. -/
theorem boundaryParam_one (ζ : Circle) : (holes r R hr hrR).boundaryParam 1 ζ =
    (((R : ℂ) * ζ : ℂ) : OnePoint ℂ) := by
  refine (coordAt_one_symm_apply hr (hr.trans hrR) _).trans ?_
  rw [sphereInv_coe_of_ne (mul_ne_zero (inv_ne_zero (by exact_mod_cast (hr.trans hrR).ne'))
    (inv_ne_zero (Circle.coe_ne_zero ζ))), mul_inv, inv_inv, inv_inv]

/-- The point `∞` is cut out. -/
theorem infty_notMem_surface : (∞ : OnePoint ℂ) ∉ (holes r R hr hrR).surface := fun h =>
  h 1 ⟨0, Metric.mem_ball_self one_pos, (coordAt_one_symm_apply hr (hr.trans hrR) 0).trans (by simp)⟩

/-- A point `z` of the plane is left exactly when `r ≤ ‖z‖ ≤ R`. -/
theorem coe_mem_surface_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ (holes r R hr hrR).surface ↔ r ≤ ‖z‖ ∧ ‖z‖ ≤ R := by
  have hR : 0 < R := hr.trans hrR
  constructor
  · intro h
    refine ⟨not_lt.1 fun hz => h 0 ⟨(r : ℂ)⁻¹ * z, ?_, ?_⟩, not_lt.1 fun hz => ?_⟩
    · rwa [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
    · refine (coordAt_zero_symm_apply hr hR _).trans ?_
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne')]
    · have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans hz)
      refine h 1 ⟨(R : ℂ) * z⁻¹, ?_, ?_⟩
      · rwa [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hR.le, mul_inv_lt_iff₀ (hR.trans hz), one_mul]
      · refine (coordAt_one_symm_apply hr hR _).trans ?_
        rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hR.ne'),
          sphereInv_coe_of_ne (inv_ne_zero hz0), inv_inv]
  · rintro ⟨h1, h2⟩ i
    fin_cases i
    · rintro ⟨w, hw, h⟩
      rw [mem_ball_zero_iff] at hw
      have h' : (r : ℂ) * w = z :=
        OnePoint.coe_injective ((coordAt_zero_symm_apply hr hR w).symm.trans h)
      rw [← h', norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h1
      nlinarith
    · rintro ⟨w, hw, h⟩
      rw [mem_ball_zero_iff] at hw
      have h' := (coordAt_one_symm_apply hr hR w).symm.trans h
      rcases eq_or_ne w 0 with rfl | hw0
      · simp at h'
      · rw [sphereInv_coe_of_ne (mul_ne_zero (inv_ne_zero (by exact_mod_cast hR.ne')) hw0),
          OnePoint.coe_eq_coe] at h'
        rw [← h', norm_inv, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le,
          mul_inv, inv_inv] at h2
        have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
        have := (one_lt_inv₀ hwp).2 hw
        nlinarith

/-- The surface is the annulus `r ≤ |z| ≤ R` of the plane. -/
theorem surface_eq : (holes r R hr hrR).surface = (↑) '' {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  ext x
  induction x using OnePoint.rec with
  | infty => exact iff_of_false infty_notMem_surface fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h
  | coe z =>
    rw [coe_mem_surface_iff]
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨w, hw, h⟩ => OnePoint.coe_injective h ▸ hw⟩

/-- The round annulus `r ≤ |z| ≤ R` as a surface from one circle to one circle. -/
def capped (r R : ℝ) (hr : 0 < r) (hrR : r < R) : CappedOpenClosedSurface 1 1 0 0 where
  carrier := OnePoint ℂ
  holes := 2
  coords := holes r R hr hrR
  closed := ⟨Sum.elim (fun _ => 0) fun _ => 1, by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
    · exact absurd (show (1 : Fin 2) = 0 from h) (by decide)
    · exact congrArg Sum.inr (Subsingleton.elim a b)⟩
  openHole o := isEmptyElim o
  openStart _ := 1
  openLength _ := Real.pi
  openLength_mem _ := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  openHole_not_mem o := isEmptyElim o
  disjoint_open o := isEmptyElim o
  standing x :=
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, Or.inl ⟨0, rfl⟩⟩

/-- Both circles of the round annulus are closed boundaries: none is free. -/
theorem freeBoundary_eq_empty : (capped r R hr hrR).freeBoundary = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨i, -, ⟨hi, -⟩, -⟩
  change Fin 2 at i
  fin_cases i
  · exact hi ⟨.inl 0, rfl⟩
  · exact hi ⟨.inr 0, rfl⟩

/-- The round annulus with its empty labelling, for any set of branes. -/
def surface (Λ : Type*) (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    CappedDBraneSurface (⟨1, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Λ)
      ⟨1, 0, Fin.elim0, Fin.elim0⟩ where
  surface := capped r R hr hrR
  label x := (Set.eq_empty_iff_forall_notMem.1 freeBoundary_eq_empty x.1 x.2).elim
  isLocallyConstant_label _ := by
    have : IsEmpty (capped r R hr hrR).freeBoundary := isEmpty_coe_sort.2 freeBoundary_eq_empty
    convert isOpen_empty using 1
    exact Set.eq_empty_of_isEmpty _
  label_start o := isEmptyElim o
  label_end o := isEmptyElim o

variable {M : ℝ} {hrM : r < M} {hM : 0 < M} {hMR : M < R}

/-- The outgoing circle of the inner annulus, run backwards, is the incoming circle of the outer
one. -/
theorem boundaryParam_one_eq_zero (x : ℝ) :
    (holes r M hr hrM).boundaryParam 1 (Circle.exp (-x)) =
      (holes M R hM hMR).boundaryParam 0 (Circle.exp x) := by
  rw [boundaryParam_one, boundaryParam_zero, Circle.exp_neg, Circle.coe_inv]

/-- Two round annuli with a common circle cover the round annulus between the other two
circles. -/
theorem surface_union :
    (holes r M hr hrM).surface ∪ (holes M R hM hMR).surface = (holes r R hr hrR).surface := by
  rw [surface_eq, surface_eq, surface_eq, ← image_union]
  congr 1
  ext z
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans hMR.le⟩
    · exact ⟨hrM.le.trans h1, h2⟩
  · rintro ⟨h1, h2⟩
    rcases le_total ‖z‖ M with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h, h2⟩

/-- Two round annuli with a common circle meet in that circle. -/
theorem surface_inter :
    (holes r M hr hrM).surface ∩ (holes M R hM hMR).surface =
      (fun t : ℝ => (holes r M hr hrM).boundaryParam 1 (Circle.exp (-(2 * Real.pi * t)))) ''
        Icc 0 1 := by
  rw [surface_eq, surface_eq, ← image_inter OnePoint.coe_injective]
  ext x
  constructor
  · rintro ⟨z, ⟨⟨-, h2⟩, h3, -⟩, rfl⟩
    have hz : ‖z‖ = M := le_antisymm h2 h3
    set ζ : Circle := ⟨z / (M : ℂ), by
      simp [Submonoid.unitSphere, hz, abs_of_pos hM, hM.ne']⟩
    obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = ζ := ⟨Complex.arg ζ, Circle.exp_arg ζ⟩
    refine ⟨Int.fract (-a / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have hexp : Circle.exp (-(2 * Real.pi * Int.fract (-a / (2 * Real.pi)))) = ζ := by
      rw [← ha]
      refine Circle.exp_eq_exp.2 ⟨⌊-a / (2 * Real.pi)⌋, ?_⟩
      rw [Int.fract]
      field_simp
      ring
    dsimp only
    rw [boundaryParam_one, hexp]
    simp only [ζ]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hM.ne')]
  · rintro ⟨t, -, rfl⟩
    refine ⟨(M : ℂ) * Circle.exp (-(2 * Real.pi * t)), ?_, (boundaryParam_one _).symm⟩
    have hn : ‖(M : ℂ) * Circle.exp (-(2 * Real.pi * t))‖ = M := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hM.le]
    exact ⟨⟨by rw [hn]; exact hrM.le, hn.le⟩, hn.ge, by rw [hn]; exact hMR.le⟩

end SphereRoundAnnulus
