/-
Twisting the fibres of a Seifert manifold with two solid tori.
-/
import Canon.Lemmas.FurtherTheory.LocalSign
import Canon.Lemmas.Links3.Seifert.Presentation
import Canon.Lemmas.Links3.Seifert.TubeSign

/-!
# Twisted presentations of lens spaces

A manifold that is made of an annulus times the circle and two solid tori is fibred in many ways:
the annulus can be turned while its circle is run through.

## Main result

* `Published3.SeifertPresentation.exists_twist`: the same manifold with fibres that turn once around
  the annulus.
-/

open Metric Manifold3 Topology
open scoped Manifold

namespace Published3.SeifertPresentation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β : Fin 2 → ℤ}

/-- A rotation takes the annulus to itself. -/
theorem mul_mem_holedAnnulus_zero (z : holedAnnulus 0) (t : Circle) :
    (z : ℂ) * t ∈ holedAnnulus 0 := by
  have h := z.2
  simp only [holedAnnulus, Set.iUnion_of_empty, Set.sdiff_empty, Set.mem_sdiff,
    mem_closedBall_zero_iff, mem_ball_zero_iff] at h ⊢
  rwa [norm_mul, Circle.norm_coe, mul_one]

/-- A rotation of the annulus rotates its boundary circles, the inner one in the opposite
direction. -/
theorem boundaryCircle_mul (i : Fin 2) (v t : Circle) :
    (boundaryCircle 0 i v : ℂ) * t = boundaryCircle 0 i (v * t ^ (![1, -1] i : ℤ)) := by
  fin_cases i
  · show ((2 : ℝ) : ℂ) * v * t = ((2 : ℝ) : ℂ) * ((v * t ^ (1 : ℤ) : Circle) : ℂ)
    rw [zpow_one, Circle.coe_mul, mul_assoc]
  · show ((1 / 4 : ℝ) : ℂ) * (v⁻¹ : Circle) * t =
      ((1 / 4 : ℝ) : ℂ) * (((v * t ^ (-1 : ℤ))⁻¹ : Circle) : ℂ)
    rw [zpow_neg_one, mul_inv, inv_inv, Circle.coe_mul, mul_assoc]

/-- The annulus times the circle, turned while the circle is run through. -/
noncomputable def twist : holedAnnulus 0 × Circle ≃ₜ holedAnnulus 0 × Circle where
  toFun x := (⟨x.1 * x.2, mul_mem_holedAnnulus_zero x.1 x.2⟩, x.2)
  invFun x := (⟨x.1 * (x.2⁻¹ : Circle), mul_mem_holedAnnulus_zero x.1 x.2⁻¹⟩, x.2)
  left_inv x := Prod.ext (Subtype.ext (by
    show (x.1 : ℂ) * x.2 * (x.2⁻¹ : Circle) = x.1
    rw [mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_one])) rfl
  right_inv x := Prod.ext (Subtype.ext (by
    show (x.1 : ℂ) * (x.2⁻¹ : Circle) * x.2 = x.1
    rw [mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, mul_one])) rfl
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd
    fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd
    fun_prop

/-- The twist on a boundary torus. -/
theorem twist_boundaryCircle (i : Fin 2) (v t : Circle) :
    twist (boundaryCircle 0 i v, t) = (boundaryCircle 0 i (v * t ^ (![1, -1] i : ℤ)), t) :=
  Prod.ext (Subtype.ext (boundaryCircle_mul i v t)) rfl

/-- The twist preserves the orientation of space, in the coordinates of the annulus and an angle of
the circle. -/
theorem isOrientationPreservingAt_twist (y : EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreservingAt (fun p : EuclideanSpace ℝ (Fin 3) =>
      (!₂[p 0 * Real.cos (p 2) - p 1 * Real.sin (p 2), p 0 * Real.sin (p 2) + p 1 * Real.cos (p 2),
        p 2] : EuclideanSpace ℝ (Fin 3))) y := by
  have hp : ∀ j : Fin 3, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => p j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  refine EuclideanSpace.isOrientationPreservingAt_of_hasFDerivAt_apply
    (A := !![Real.cos (y 2), -Real.sin (y 2), -(y 0 * Real.sin (y 2)) - y 1 * Real.cos (y 2);
      Real.sin (y 2), Real.cos (y 2), y 0 * Real.cos (y 2) - y 1 * Real.sin (y 2); 0, 0, 1])
    (fun i => ?_) (Filter.Eventually.of_forall fun y => Continuous.continuousAt (by fun_prop)) ?_
  · fin_cases i
    · refine (((hp 0).mul (hp 2).cos).sub ((hp 1).mul (hp 2).sin)).congr_fderiv ?_
      ext v
      simp [Fin.sum_univ_three]
      ring
    · refine (((hp 0).mul (hp 2).sin).add ((hp 1).mul (hp 2).cos)).congr_fderiv ?_
      ext v
      simp [Fin.sum_univ_three]
      ring
    · refine (hp 2).congr_fderiv ?_
      ext v
      simp [Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]
    simp
    nlinarith [Real.sin_sq_add_cos_sq (y 2)]

/-- A manifold with two solid tori has also the fibres that turn once around the annulus. -/
theorem exists_twist (P : SeifertPresentation (n := 0) o α β) :
    ∃ P' : SeifertPresentation (n := 0) o α fun i => β i - ![1, -1] i * α i,
      P'.bundle = P.bundle ∘ twist := by
  have hb : ∀ (i : Fin 2) (u w : Circle),
      twist (boundaryCircle 0 i (u ^ (β i - ![1, -1] i * α i) *
        w ^ (P.b i - ![1, -1] i * P.a i)), u ^ α i * w ^ P.a i) =
          (boundaryCircle 0 i (u ^ β i * w ^ P.b i), u ^ α i * w ^ P.a i) := fun i u w => by
    rw [twist_boundaryCircle, mul_zpow, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm, ← zpow_add,
      ← zpow_add, mul_comm (α i), mul_comm (P.a i), sub_add_cancel, sub_add_cancel]
  refine ⟨{
    bundle := P.bundle ∘ twist
    tube := P.tube
    a := P.a
    b := fun i => P.b i - ![1, -1] i * P.a i
    det_eq_one := fun i => by linear_combination P.det_eq_one i
    isDehnFillingGluing := isDehnFillingGluing_comp P.isDehnFillingGluing twist
      (fun _ => Homeomorph.refl _) (fun i => ?_) (fun _ _ => Iff.rfl) fun i u => ?_
    tube_boundary := fun i u w => (P.tube_boundary i u w).trans (congrArg P.bundle (hb i u w).symm)
    isPositive := ?_ }, rfl⟩
  · ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨v, rfl⟩, rfl⟩
      exact ⟨_, (congrArg Prod.fst (twist_boundaryCircle i v t)).symm⟩
    · obtain ⟨z, t⟩ := x
      rintro ⟨v, rfl⟩
      refine ⟨(boundaryCircle 0 i (v * t ^ (-![1, -1] i : ℤ)), t), ⟨_, rfl⟩, ?_⟩
      rw [twist_boundaryCircle, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  · have h1 := P.tube_boundary i u 1
    have h2 := hb i u 1
    simp only [one_zpow, mul_one] at h1 h2
    exact h1.trans (congrArg P.bundle h2.symm)
  · obtain ⟨f, hf, hs⟩ := P.isPositive
    have hc : ∀ y : EuclideanSpace ℝ (Fin 3),
        (⟨y 0 * Real.cos (y 2) - y 1 * Real.sin (y 2),
          y 0 * Real.sin (y 2) + y 1 * Real.cos (y 2)⟩ : ℂ) =
            ⟨y 0, y 1⟩ * Circle.exp (y 2) := fun y => by
      rw [Circle.coe_exp, Complex.exp_mul_I]
      apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    refine ⟨fun y => f !₂[y 0 * Real.cos (y 2) - y 1 * Real.sin (y 2),
      y 0 * Real.sin (y 2) + y 1 * Real.cos (y 2), y 2], fun y h => ?_, fun y hy => ?_⟩
    · have h1 := mul_mem_holedAnnulus_zero ⟨_, h⟩ (Circle.exp (y 2))
      rw [← hc] at h1
      exact (hf _ h1).trans (congrArg P.bundle (Prod.ext (Subtype.ext (hc y)) rfl))
    · refine (hs _ ?_).comp_isOrientationPreservingAt (isOrientationPreservingAt_twist y)
      refine mem_interior_holedAnnulus_iff.2 ⟨?_, fun j => j.elim0⟩
      have h1 := (congrArg norm (hc y)).trans (norm_mul _ _)
      rw [Circle.norm_coe, mul_one] at h1
      exact h1.symm ▸ (mem_interior_holedAnnulus_iff.1 hy).1

end Published3.SeifertPresentation
