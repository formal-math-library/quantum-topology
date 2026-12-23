import Canon.Other.Proofs.Lemmas.Manifold.PolygonGluingExamples
import Canon.Other.Proofs.Lemmas.Manifold.RiemannSphere
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.Manifold.SurfaceOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The orientation of the Riemann sphere and its equator

The one-point compactification of the plane, oriented by the coordinates `z` and `1/z`, and the
path once around its equator from `1`.
-/

open Set Metric Filter Topology OnePoint

noncomputable section

namespace Canon.RiemannSphere

/-- Every point is interior. -/
theorem mem_manifoldInterior (x : OnePoint ℂ) : x ∈ manifoldInterior 2 (OnePoint ℂ) := by
  induction x using OnePoint.rec with
  | infty => exact ⟨infiniteChart, by simp [source_infiniteChart]⟩
  | coe z => exact ⟨finiteChart, by simp [source_finiteChart]⟩

/-- The change of coordinates `z ↦ 1/z` preserves the orientation of the plane. -/
theorem isPlaneOrientationPreservingAt_coordinate_inversion {z : ℂ} (hz : z ≠ 0) :
    IsPlaneOrientationPreservingAt (fun w => coordinate (inversion (w : OnePoint ℂ))) z := by
  refine (isPlaneOrientationPreservingAt_of_hasDerivAt (hasDerivAt_inv hz) (by simp [hz]) ?_).congr
    ?_
  · filter_upwards [isOpen_ne.mem_nhds hz] with w hw using continuousAt_inv₀ hw
  · filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [inversion, hw]

/-- The Riemann sphere is a closed surface. -/
theorem isClosedTopologicalManifold_onePoint : IsClosedTopologicalManifold 2 (OnePoint ℂ) where
  compactSpace := inferInstance
  t2Space := inferInstance
  secondCountable :=
    (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)).secondCountableTopology
  interior_eq_univ := eq_univ_of_forall mem_manifoldInterior

/-- The Riemann sphere, oriented by the coordinates `z` and `1/z`. -/
def orientation : SurfaceOrientation (OnePoint ℂ) where
  charts := {coordinate, coordinateAtInfinity}
  exists_chart x _ := by
    by_cases hx : x = ∞
    · exact ⟨_, Or.inr rfl, by simp [hx]⟩
    · exact ⟨_, Or.inl rfl, by simp [hx]⟩
  compatible := by
    rintro e (rfl | rfl) e' (rfl | rfl) x ⟨h, h'⟩
    · exact (isPlaneOrientationPreservingAt_id _).congr (Eventually.of_forall fun w => by simp)
    · refine (isPlaneOrientationPreservingAt_coordinate_inversion ?_).congr
        (Eventually.of_forall fun w => by simp)
      induction x using OnePoint.rec with
      | infty => simp at h
      | coe z => simpa using h'
    · refine (isPlaneOrientationPreservingAt_coordinate_inversion ?_).congr
        (Eventually.of_forall fun w => by simp)
      induction x using OnePoint.rec with
      | infty => simp at h'
      | coe z => simp_all [inversion]
    · exact (isPlaneOrientationPreservingAt_id _).congr
        (Eventually.of_forall fun w => by simp [inversion_inversion])

/-- The inclusion of the plane is positive. -/
theorem isPositiveAt_coe (z : ℂ) : orientation.IsPositiveAt ((↑) : ℂ → OnePoint ℂ) z := by
  refine ⟨mem_manifoldInterior _, continuous_coe.continuousAt, ?_⟩
  rintro e (rfl | rfl) h
  · exact (isPlaneOrientationPreservingAt_id _).congr (Eventually.of_forall fun w => by simp)
  · exact (isPlaneOrientationPreservingAt_coordinate_inversion (by simpa using h)).congr
      (Eventually.of_forall fun w => by simp)

/-- The inverse of the coordinate at infinity is positive. -/
theorem isPositiveAt_inversion (z : ℂ) :
    orientation.IsPositiveAt (fun w => inversion (w : OnePoint ℂ)) z := by
  refine ⟨mem_manifoldInterior _,
    (inversionHomeomorph.continuous.comp continuous_coe).continuousAt, ?_⟩
  rintro e (rfl | rfl) h
  · refine (isPlaneOrientationPreservingAt_coordinate_inversion ?_).congr
      (Eventually.of_forall fun w => rfl)
    rintro rfl
    simp [inversion] at h
  · exact (isPlaneOrientationPreservingAt_id _).congr
      (Eventually.of_forall fun w => by simp [inversion_inversion])

/-- The equator from `1` once around anticlockwise. -/
def equatorPath (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

theorem norm_equatorPath (t : ℝ) : ‖equatorPath t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem inv_equatorPath (t : ℝ) : (equatorPath t)⁻¹ = equatorPath (1 - t) := by
  rw [equatorPath, equatorPath, ← Complex.exp_neg, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-1, by push_cast; ring⟩

theorem equatorPath_ne_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : equatorPath t ≠ 1 := by
  rw [equatorPath, Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h : (2 * Real.pi * t : ℝ) = n * (2 * Real.pi) := by
    simpa using congrArg Complex.im hn
  obtain rfl : t = n := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have h0 : (0 : ℤ) < n := by exact_mod_cast ht.1
  have h1 : n < (1 : ℤ) := by exact_mod_cast ht.2
  omega

theorem injOn_equatorPath : InjOn equatorPath (Ioo 0 1) := by
  intro s hs t ht h
  rw [equatorPath, equatorPath, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h : (2 * Real.pi * s : ℝ) = 2 * Real.pi * t + n * (2 * Real.pi) := by
    simpa using congrArg Complex.im hn
  have h' : s = t + n := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have h0 : -1 < n := by
    have : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hs.1, ht.2]
    exact_mod_cast this
  have h1 : n < 1 := by
    have : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.2, ht.1]
    exact_mod_cast this
  obtain rfl : n = 0 := by omega
  simpa using h'

theorem exists_equatorPath_eq {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, equatorPath t = z := by
  have he : Complex.exp (z.arg * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  have h0 : z.arg ≠ 0 := fun h => h1 (by simpa [h] using he.symm)
  have hp := Real.pi_pos
  have hl := Complex.neg_pi_lt_arg z
  have hu := Complex.arg_le_pi z
  rcases lt_or_gt_of_ne h0 with h | h
  · refine ⟨1 + z.arg / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · rw [← sub_pos]; field_simp; linarith
    · simp only [add_lt_iff_neg_left]; exact div_neg_of_neg_of_pos h (by positivity)
    · conv_rhs => rw [← he]
      rw [equatorPath, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨1, by push_cast; field_simp; ring⟩
  · refine ⟨z.arg / (2 * Real.pi), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · conv_rhs => rw [← he]
      rw [equatorPath]
      congr 1
      push_cast
      field_simp

open PolygonGluing.Examples in
/-- The two monogons have one vertex. -/
instance instSubsingletonVertexMonogons : Subsingleton monogons.Vertex :=
  ⟨fun v w => Quotient.inductionOn₂ v w fun a b => (origin_eq_iff monogons_label a b).2 rfl⟩

/-- An inverted point of the open unit disc is infinity or has norm more than one. -/
theorem inversion_coe_ne {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) :
    inversion (z : OnePoint ℂ) ≠ w := by
  intro h
  by_cases h0 : z = 0
  · simp [inversion, h0] at h
  · rw [inversion] at h
    simp only [OnePoint.elim_some, h0, if_false, OnePoint.coe_eq_coe] at h
    have := one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 h0, hz⟩
    rw [← h, norm_inv] at hw
    linarith

end Canon.RiemannSphere
