/-
The `Spin^c` structure of the annulus open book of `S² × S¹`.
-/
import Canon.Lemmas.HeegaardFloer.SphereCircleTorsion
import Canon.Lemmas.HeegaardFloer.TiltedRadialField
import Canon.Manifold3.ContactSpinClass
import Canon.Models.FurtherNotions.AnnulusBook.Vertex
import Canon.Models.FurtherNotions.PlusHomology.TorsionClass

/-!
# The `Spin^c` structure of the annulus book

In the global frame of `S² × S¹` a field on which the standard contact form is positive misses the
direction of the axis of the poles, so its class is that of the frame.  The generators of the
diagram of the book have a `Spin^c` structure with torsion first Chern class, and this is the class
of the frame too.

## Main results

* `HeegaardFloer.AnnulusBook.isContactSpinClass_frameClass`: the structure of the contact form.
* `HeegaardFloer.AnnulusBook.isContactSpinClass_of_mem`: it is the structure of the generators.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace HeegaardFloer.AnnulusBook

open FloerAnalysis.SphereCircleFinger (spaceVelocity)
open SphereCircleModel (Space frame frameClass)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Coordinates in the frame at a point of the sphere: at time zero those of a field on which the
form is positive, at time one those of the first field of the frame. -/
def coords (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![(1 - t) * (y 2 - y 1 * y 0) + t, (1 - t) * (-y 1 ^ 2 - t), (1 - t) * (-y 0 - y 1 * y 2)]

/-- The coordinates are smooth. -/
theorem contDiff_coords : ContDiff ℝ ∞ fun a : ℝ × EuclideanSpace ℝ (Fin 3) => coords a.1 a.2 := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [coords, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    fun_prop

/-- The coordinates never vanish together. -/
theorem coords_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : Space) : coords t p.1 ≠ 0 := by
  have hy := sum_sq p
  generalize (p.1 : EuclideanSpace ℝ (Fin 3)) = y at hy ⊢
  intro h
  have h0 : (1 - t) * (y 2 - y 1 * y 0) + t = 0 := congrFun h 0
  have h1 : (1 - t) * (-y 1 ^ 2 - t) = 0 := congrFun h 1
  have h2 : (1 - t) * (-y 0 - y 1 * y 2) = 0 := congrFun h 2
  rcases mul_eq_zero.1 h1 with h1 | h1
  · rw [h1] at h0
    linarith
  have h3 : y 1 ^ 2 = 0 := le_antisymm (by linarith [ht.1]) (sq_nonneg _)
  rw [h3] at h1 hy
  rw [pow_eq_zero_iff two_ne_zero] at h3
  obtain rfl : t = 0 := by linarith
  simp only [h3, sub_zero, one_mul, zero_mul, add_zero, neg_eq_zero] at h0 h2
  rw [h0, h2] at hy
  norm_num at hy

/-- The form on a field with given coordinates in the frame. -/
theorem form_sum_smul_frame (p : Space) (c : Fin 3 → ℝ) :
    form p (fun _ => ∑ j, c j • frame j p) = dotProduct (coords 0 p.1) c / 2 := by
  have h : spaceVelocity p (∑ j, c j • frame j p) =
      ∑ j, c j • (1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, FloerAnalysis.SphereCircleFinger.spaceVelocity_eq]
    exact congrArg (c j • ·) (SphereCircleModel.mfderiv_developing_frame j p)
  rw [form_apply p _ _ rfl, h]
  simp [radial, coords, dotProduct, Fin.sum_univ_three]
  ring

/-- **The structure of the contact form** is that of the frame. -/
theorem isContactSpinClass_frameClass :
    Manifold3.IsContactSpinClass (-SphereCircleModel.orientation) form frameClass := by
  have hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3)
      fun p : Space => ∑ j, coords 0 p.1 j • frame j p :=
    ⟨(ContMDiff.sum_section fun j _ => ContMDiff.smul_section
        ((contDiff_pi.1 (contDiff_coords.comp (contDiff_const.prodMk contDiff_id)) j).comp_contMDiff
          SphereCircleModel.contMDiff_coe_fst) (SphereCircleModel.contMDiff_frame j)).continuous,
      fun p => SphereCircleModel.sum_smul_frame_ne_zero (coords_ne_zero ⟨le_rfl, zero_le_one⟩ p),
      fun p hp => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
        exact absurd hp (notMem_empty p)⟩
  refine ⟨isContactForm_form, _, hu, fun p => ?_, ?_⟩
  · rw [form_sum_smul_frame]
    exact half_pos (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) fun h =>
      coords_ne_zero ⟨le_rfl, zero_le_one⟩ p (dotProduct_self_eq_zero.1 h.symm))
  · have h := SphereCircleModel.homologous_sum_smul_frame (fun t p => coords t p.1)
      (contDiff_coords.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
      fun t ht => coords_ne_zero ht
    have h1 : (fun p : Space => ∑ j, coords 1 p.1 j • frame j p) = frame 0 :=
      funext fun p => by simp [coords, Fin.sum_univ_three]
    rw [h1] at h
    exact Quotient.sound h

/-- **The generators belong to the structure of the contact form.** -/
theorem isContactSpinClass_of_mem {s : based.SpinClass} {x : diagram.Generator}
    (hx : x ∈ diagram.spinGenerators s) :
    Manifold3.IsContactSpinClass (-SphereCircleModel.orientation) form s := by
  have h := (FurtherNotions.PlusHomology.hasTorsionChernClass_iff
    FloerAnalysis.SphereCircleFinger.inclusion_torusBasepoint_mem hx).2 (by
      rw [FloerAnalysis.SphereCircleFinger.inclusion_torusBasepoint]
      exact FloerAnalysis.SphereCircleFinger.bigons_outerPoint.2)
  rw [SphereCircleModel.eq_frameClass_of_hasTorsionChernClass h]
  exact isContactSpinClass_frameClass

end HeegaardFloer.AnnulusBook

end
