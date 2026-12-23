/-
Frame coefficients on a periodic tube extend over its core.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.LoopClass
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.SolidTorus
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.Turn

/-!
# Frame coefficients on a tube

A field of linear maps of `ℝ × ℂ` of positive determinant, given on a tube periodic along its core
and away from the core, is a field of positive frames of three-space.  Where one meridian loop is
null-homotopic it agrees outside any smaller tube with a periodic field on the whole tube, and
multiplying it by turns of the plane on either side changes the nullity by the parity of the
degree of the turn.

## Main definitions and results

* `Manifold3.KKT.coefficientFrames`: linear maps of `ℝ × ℂ` as tuples of vectors of three-space.
* `Manifold3.KKT.exists_contDiff_extend_tube`: the extension.
* `Manifold3.KKT.coefficientFrames_comp_axisTurn`: turns on the right are plane turns of the
  frames.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Module Function Manifold.ClosedBall
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.KKT

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ

/-- A linear map of `ℝ × ℂ` as the tuple of the images of the standard vectors of three-space. -/
def coefficientFrames : (V₃ →L[ℝ] V₃) ≃L[ℝ] (Fin 3 → E₃) :=
  ((Gauge.tubeCoord.symm.trans (EuclideanSpace.equiv (Fin 3) ℝ)).arrowCongr
    Gauge.tubeCoord.symm).trans (ContinuousLinearEquiv.piRing (Fin 3))

/-- The vectors of the tuple of a linear map. -/
theorem coefficientFrames_apply (A : V₃ →L[ℝ] V₃) (i : Fin 3) :
    coefficientFrames A i =
      Gauge.tubeCoord.symm (A (Gauge.tubeCoord (EuclideanSpace.single i 1))) :=
  rfl

/-- The coordinates of a vector of three-space. -/
theorem tubeCoord_eq (v : E₃) : Gauge.tubeCoord v = (v 0, ⟨v 1, v 2⟩) := by
  have hv : v = ∑ i, v i • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i := by
    simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v).symm
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, Gauge.tubeCoord_basisFun, Fin.sum_univ_three,
    realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two]
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp

/-- The determinant of the tuple is that of the linear map. -/
theorem det_coefficientFrames (A : V₃ →L[ℝ] V₃) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (coefficientFrames A) = A.det := by
  set e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L : E₃ →ₗ[ℝ] E₃ := Gauge.tubeCoord.symm.toLinearEquiv.toLinearMap ∘ₗ
    (A : V₃ →ₗ[ℝ] V₃) ∘ₗ Gauge.tubeCoord.toLinearEquiv.toLinearMap
  have h : coefficientFrames A = L ∘ e := funext fun i => by
    rw [coefficientFrames_apply]
    simp [L, e, EuclideanSpace.basisFun_apply]
  rw [h, e.det_comp, e.det_self, mul_one]
  exact LinearMap.det_conj (A : V₃ →ₗ[ℝ] V₃) Gauge.tubeCoord.symm.toLinearEquiv

/-- Linear maps of positive determinant are the positive frames. -/
theorem coefficientFrames_mem_iff (A : V₃ →L[ℝ] V₃) :
    coefficientFrames A ∈ PositiveFrames 3 ↔ 0 < A.det := by
  rw [← det_coefficientFrames A]
  rfl

/-- A turn on the right turns the plane of the second and third vectors. -/
theorem coefficientFrames_comp_axisTurn (A : V₃ →L[ℝ] V₃) (z : Circle) :
    coefficientFrames (A.comp (axisTurn z)) =
      PositiveFrames.rotate (coefficientFrames A) 1 2 z := by
  funext i
  have key : ∀ a : V₃, ∀ b : V₃, ∀ x y : ℝ,
      x • Gauge.tubeCoord.symm (A a) + y • Gauge.tubeCoord.symm (A b) =
        Gauge.tubeCoord.symm (A (x • a + y • b)) := fun a b x y => by simp
  fin_cases i
  · simp only [PositiveFrames.rotate, coefficientFrames_apply]
    simp [tubeCoord_eq, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  all_goals
    simp only [PositiveFrames.rotate, coefficientFrames_apply]
    simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_true, if_false, key]
    refine congrArg Gauge.tubeCoord.symm ?_
    simp only [ContinuousLinearMap.comp_apply, axisTurn_apply]
    refine congrArg A ?_
    simp [tubeCoord_eq, Prod.ext_iff, Complex.ext_iff]

/-- A field periodic along the core is periodic by all multiples of the period. -/
theorem periodic_int {α : Type*} {f : V₃ → α} {w : ℂ}
    (hper : ∀ t : ℝ, f (t + 2 * π, w) = f (t, w)) (t : ℝ) (m : ℤ) :
    f (t + m * (2 * π), w) = f (t, w) :=
  Function.Periodic.int_mul (f := fun s : ℝ => f (s, w)) hper m t

/-- The meridian loop over `0` of radius `ρ` of a field of linear maps of positive determinant. -/
def meridianLoop {f : V₃ → (V₃ →L[ℝ] V₃)} (hf : ContDiffOn ℝ ∞ f {p | p.2 ≠ 0})
    (hdet : ∀ p : V₃, p.2 ≠ 0 → 0 < (f p).det) {ρ : ℝ} (hρ : 0 < ρ) :
    C(Circle, PositiveFrames 3) :=
  ⟨fun z => ⟨coefficientFrames (f (0, ρ • (z : ℂ))),
      (coefficientFrames_mem_iff _).2 (hdet _ (smul_ne_zero hρ.ne' z.coe_ne_zero))⟩,
    (coefficientFrames.continuous.comp (hf.continuousOn.comp_continuous (by fun_prop)
      fun z => smul_ne_zero hρ.ne' z.coe_ne_zero)).subtype_mk _⟩

/-- **A field on a tube extends over its core.** A periodic field of linear maps of positive
determinant off the core, with a null-homotopic meridian loop, agrees outside the tube of radius
`r` with a periodic one on the whole tube. -/
theorem exists_contDiff_extend_tube {f : V₃ → (V₃ →L[ℝ] V₃)}
    (hf : ContDiffOn ℝ ∞ f {p | p.2 ≠ 0})
    (hper : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → f (t + 2 * π, w) = f (t, w))
    (hdet : ∀ p : V₃, p.2 ≠ 0 → 0 < (f p).det) {r : ℝ} (hr : 0 < r)
    (hnull : (meridianLoop hf hdet (half_pos hr)).Nullhomotopic) :
    ∃ F : V₃ → (V₃ →L[ℝ] V₃), ContDiff ℝ ∞ F ∧
      (∀ (t : ℝ) (w : ℂ), F (t + 2 * π, w) = F (t, w)) ∧ (∀ p, 0 < (F p).det) ∧
      ∀ p : V₃, r ≤ ‖p.2‖ → F p = f p := by
  let g : Circle × ℂ → (Fin 3 → E₃) := fun q => coefficientFrames (f ((q.1 : ℂ).arg, q.2))
  -- independence of the choice of the angle
  have hch : ∀ (θ : ℝ) (z : Circle) (w : ℂ), w ≠ 0 → Circle.exp θ = z →
      g (z, w) = coefficientFrames (f (θ, w)) := by
    intro θ z w hw hθ
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((Circle.exp_arg z).trans hθ.symm)
    change coefficientFrames (f ((z : ℂ).arg, w)) = _
    rw [hm, periodic_int (fun t => hper t w hw)]
  have hU : IsOpen {p : Circle × ℂ | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hg : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → E₃) ∞ g {p | p.2 ≠ 0} := by
    rintro ⟨z₀, w₀⟩ hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hin : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V₃) ∞
        (fun q : Circle × ℂ => (Manifold.circleSection z₀ q.1, q.2)) (z₀, w₀) :=
      (ContMDiffAt.comp (I' := 𝓡 1) (x := ((z₀, w₀) : Circle × ℂ))
        (Manifold.contMDiffAt_circleSection z₀) contMDiffAt_fst).prodMk_space contMDiffAt_snd
    have hout : ContDiffAt ℝ ∞ (fun x : V₃ => coefficientFrames (f x))
        (Manifold.circleSection z₀ z₀, w₀) :=
      coefficientFrames.contDiff.contDiffAt.comp _ (hf.contDiffAt
        ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp))
    refine (hout.contMDiffAt.comp (z₀, w₀) hin).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hch _ q.1 q.2 hq (Manifold.circleExp_circleSection z₀ q.1)
  have hgmem : ∀ p : Circle × ℂ, p.2 ≠ 0 → g p ∈ PositiveFrames 3 := fun p hp =>
    (coefficientFrames_mem_iff _).2 (hdet _ hp)
  obtain ⟨D, hD, hDmem, hDg⟩ := PositiveFrames.exists_disc_of_nullhomotopic hnull (half_pos hr)
  obtain ⟨G, hG, hGmem, hGg⟩ := SolidTorus.exists_contMDiff_positiveFrames_extend hg hgmem hr hD
    hDmem fun w hw => by
      have hw0 : (w : ℂ) ≠ 0 := fun h => by simp [h] at hw; linarith
      have hz : (r / 2)⁻¹ • (w : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
          Real.norm_of_nonneg (half_pos hr).le, hw, inv_mul_cancel₀ (half_pos hr).ne']
      have hwz : (w : ℂ) = (r / 2) • ((⟨_, hz⟩ : Circle) : ℂ) := by
        rw [smul_smul, mul_inv_cancel₀ (half_pos hr).ne', one_smul]
      rw [hDg ⟨_, hz⟩ w hwz, hch 0 1 _ hw0 Circle.exp_zero]
      change coefficientFrames (f (0, (r / 2) • _)) = _
      rw [← hwz]
  refine ⟨fun p => coefficientFrames.symm (G (Circle.exp p.1, p.2)), ?_, fun t w => ?_,
    fun p => ?_, fun p hp => ?_⟩
  · rw [← contMDiff_iff_contDiff]
    exact coefficientFrames.symm.contDiff.contMDiff.comp (hG.comp
      ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff))
  · simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
  · rw [← coefficientFrames_mem_iff, ContinuousLinearEquiv.apply_symm_apply]
    exact hGmem _
  · change coefficientFrames.symm (G (Circle.exp p.1, p.2)) = f p
    have hp0 : p.2 ≠ 0 := fun h => by simp [h] at hp; linarith
    rw [hGg (Circle.exp p.1, p.2) hp, hch p.1 _ p.2 hp0 rfl,
      ContinuousLinearEquiv.symm_apply_apply]

end Manifold3.KKT

end
