/-
The topological types of the plane and of the open cylinder.
-/
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.Puncture
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The plane and the open cylinder

The plane is a sphere without a point and the open cylinder `Circle × ℝ` a sphere without two
points.

## Main results

* `Surface.isOfType_plane`, `Surface.isOfType_complex`: the plane has type `(0, 0, 1)`.
* `Surface.isOfType_circle_prod_real`: the open cylinder has type `(0, 0, 2)`.
-/

open Set

noncomputable section

namespace Surface

/-- The plane is a surface of genus zero with one puncture and no boundary circle: the inverse
stereographic projection identifies it with the unit sphere without the point `(0, 0, 1)`. -/
theorem isOfType_plane : IsOfType (EuclideanSpace ℝ (Fin 2)) 0 0 1 := by
  have hN : point₃ 0 0 1 ∈ standard 0 := point₃_mem_standard_zero (by norm_num)
  refine ⟨fun j => j.elim0, {⟨point₃ 0 0 1, hN⟩}, fun j => j.elim0, fun i => i.elim0,
    fun j => j.elim0, Finset.card_singleton _, ⟨?_⟩⟩
  have h : ((⋃ j : Fin 0, (Fin.elim0 j : EuclideanSpace ℝ (Fin 2) → standard 0) ''
      Metric.ball 0 1) ∪ (({⟨point₃ 0 0 1, hN⟩} : Finset (standard 0)) : Set (standard 0)))ᶜ =
      {q : standard 0 | (q : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} := by
    ext q
    simp only [Set.iUnion_of_empty, Set.empty_union, Finset.coe_singleton, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro rfl
      rfl
    · intro h2
      have hs := mem_standard_zero.1 q.2
      rw [h2] at hs
      have h0 : (q : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith
      have h1 : (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith
      apply Subtype.ext
      refine (point₃_eta _).symm.trans ?_
      rw [h0, h1, h2]
  exact planeHomeomorphPunctured.trans (Homeomorph.setCongr h.symm)

/-- The complex plane is a surface of genus zero with one puncture. -/
theorem isOfType_complex : IsOfType ℂ 0 0 1 :=
  isOfType_plane.of_homeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

/-- The open annulus `Circle × ℝ` is a surface of genus zero with two punctures: polar
coordinates `(u, t) ↦ exp t * u` identify it with the complex plane without the origin. -/
theorem isOfType_circle_prod_real : IsOfType (Circle × ℝ) 0 0 2 := by
  classical
  have h := isOfType_complex.compl_finset {0}
  rw [Finset.card_singleton] at h
  have hne : ∀ z : {z : ℂ // z ∉ ({0} : Finset ℂ)}, (z : ℂ) ≠ 0 := fun z hz =>
    z.2 (Finset.mem_singleton.2 hz)
  refine h.of_homeomorph (Homeomorph.symm
    { toFun := fun p => ⟨(Real.exp p.2 : ℂ) * (p.1 : ℂ), fun hp =>
        mul_ne_zero (by exact_mod_cast (Real.exp_pos p.2).ne') p.1.coe_ne_zero
          (Finset.mem_singleton.1 hp)⟩
      invFun := fun z => (Circle.ofNonzero ⟨z, hne z⟩, Real.log ‖(z : ℂ)‖)
      left_inv := fun p => ?_
      right_inv := fun z => ?_
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      continuous_invFun := ?_ })
  · have hn : ‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖ = Real.exp p.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos p.2)]
    refine Prod.ext (Circle.ext ?_) ?_
    · change (Real.exp p.2 : ℂ) * (p.1 : ℂ) / (‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖ : ℂ) = p.1
      rw [hn]
      have h0 : (Real.exp p.2 : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos p.2).ne'
      field_simp
    · change Real.log ‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖ = p.2
      rw [hn, Real.log_exp]
  · have hz : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 (hne z)
    have hz' : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hz
    refine Subtype.ext ?_
    change (Real.exp (Real.log ‖(z : ℂ)‖) : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = z
    rw [Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))]
    field_simp
  · refine Continuous.prodMk (Circle.ofNonzero.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _)) ?_
    exact Continuous.log (by fun_prop) fun z => norm_ne_zero_iff.2 (hne z)

end Surface
