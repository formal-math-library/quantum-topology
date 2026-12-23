import Canon.Other.Proofs.Lemmas.Knot.Dilation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DiscBlowDown
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples

/-!
# A disc that misses a link is shrunk to a small circle far from it

An embedded disc that misses a link is flattened to the unit disc with the link pushed out of the
ball of radius two. A dilation takes the link as far away as wanted, and the edge of the disc then
shrinks to a circle of any radius without moving the link.

## Main results

* `Canon.exists_ambientIsotopy_disc_to_circle`
-/

noncomputable section

open Set Function Metric Real
open scoped ContDiff

namespace Canon

open SurgeryExamples (circle contDiff_circle circle_periodic deriv_circle_ne_zero circle_eq_imp)

private abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma norm_circle {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖circle r 0 t‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Real.sqrt_eq_iff_mul_self_eq (by positivity) hr]
  simp [circle, mul_pow]
  linear_combination r ^ 2 * sin_sq_add_cos_sq (2 * π * t)

private lemma smul_mem_range_circle {r : ℝ} {p : E} (hp : p ∈ horizontalUnitCircle) :
    r • p ∈ range (circle r 0) := by
  obtain ⟨h1, h2⟩ := hp
  set z : ℂ := ⟨p 0, p 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, show z.re * z.re + z.im * z.im = 1 by
      simp only [z]; linarith, Real.sqrt_one]
  refine ⟨z.arg / (2 * π), ?_⟩
  have e : 2 * π * (z.arg / (2 * π)) = z.arg := by field_simp
  ext j
  fin_cases j <;> simp [circle, e, h2]
  · exact Or.inl (by simpa [hz] using Complex.norm_mul_cos_arg z)
  · exact Or.inl (by simpa [hz] using Complex.norm_mul_sin_arg z)

/-- The edge of a disc that misses a link is carried onto a horizontal circle of radius `r` round
the origin by an ambient isotopy that takes the link out of the ball of radius `R`. -/
theorem exists_ambientIsotopy_disc_to_circle {G : Link} {d : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hd : ContDiff ℝ ∞ d) (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z))
    (hinj : InjOn d (closedBall 0 1)) (hmiss : ∀ z, ‖z‖ ≤ 1 → ∀ k t, G.curve k t ≠ d z)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ ψ : AmbientIsotopy,
      ψ.toFun 1 '' (d '' sphere 0 1) = range (SurgeryExamples.circle r 0) ∧
        ∀ k t, R < ‖ψ.toFun 1 (G.curve k t)‖ := by
  obtain ⟨Θ, hΘ, hout⟩ := exists_ambientIsotopy_flatDisc G.isCompact_image.isClosed hd himm hinj
    fun z hz hm => by
      obtain ⟨k, t, ht⟩ := mem_iUnion.1 hm
      exact hmiss z hz k t ht
  set c := max r (max R 1)
  have hc : 0 < c := hr.trans_le (le_max_left _ _)
  set Φ := Θ.trans (dilationIsotopy (log c))
  have hΦ : ∀ x, Φ.toFun 1 x = c • Θ.toFun 1 x := fun x => by
    simp [Φ, AmbientIsotopy.trans, dilationIsotopy, exp_log hc]
  have hfar : ∀ k t, 2 * c < ‖Φ.toFun 1 (G.curve k t)‖ := fun k t => by
    rw [hΦ, norm_smul, Real.norm_of_nonneg hc.le, mul_comm 2 c]
    exact mul_lt_mul_of_pos_left (hout _ (mem_iUnion.2 ⟨k, t, rfl⟩)) hc
  set H : ℝ → ℝ → E := fun u t => Φ.invFun 1 (circle ((1 - u) * c + u * r) 0 t)
  have hH : ContDiff ℝ ∞ (uncurry H) := by
    refine (Φ.smooth_inv_at 1).comp ((contDiff_euclidean (𝕜 := ℝ)).2 fun j => ?_)
    fin_cases j <;> simp [circle] <;> fun_prop
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) * c + u * r ∧ (1 - u) * c + u * r ≤ c :=
    fun u hu => ⟨by rcases eq_or_lt_of_le hu.2 with h | h <;> [simp [h, hr]; nlinarith [hu.1]],
      by nlinarith [hu.1, le_max_left r (max R 1)]⟩
  have hextra : ∀ u ∈ Icc (0 : ℝ) 1, G.IsExtraCurve (H u) := fun u hu => by
    obtain ⟨h0, h1⟩ := hpos u hu
    refine ⟨hH.comp (contDiff_const.prodMk contDiff_id),
      fun t => congrArg (Φ.invFun 1) (circle_periodic _ _ t), fun t e => ?_,
      fun s t e => (circle_eq_imp h0 h0 ((Φ.symm.injective_at 1) e)).2.2, fun k s t e => ?_⟩
    · refine deriv_circle_ne_zero h0.ne' 0 t ?_
      have hh : HasDerivAt (fun t => Φ.toFun 1 (H u t))
          (fderiv ℝ (Φ.toFun 1) (H u t) (deriv (H u) t)) t :=
        ((Φ.smooth_at 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          ((hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
      rw [e, map_zero, funext fun t => Φ.right_inv 1 _] at hh
      exact hh.deriv
    · have h2 : circle ((1 - u) * c + u * r) 0 s = Φ.toFun 1 (G.curve k t) := by
        rw [← e]
        exact (Φ.right_inv 1 _).symm
      have h3 := hfar k t
      rw [← h2, norm_circle h0.le] at h3
      linarith
  obtain ⟨ψ, hψG, hψ⟩ := G.exists_ambientIsotopy_of_extraFamily hH hextra
  refine ⟨ψ.trans Φ, subset_antisymm ?_ ?_, fun k t => ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := smul_mem_range_circle (r := c)
      (hΘ ▸ mem_image_of_mem _ (mem_image_of_mem d hz))
    have e : H 0 t = d z := by
      simp only [H, sub_zero, one_mul, zero_mul, add_zero, ht, ← hΦ, Φ.left_inv]
    refine ⟨t, ?_⟩
    show _ = Φ.toFun 1 (ψ.toFun 1 (d z))
    rw [← e, hψ t]
    simp [H, Φ.right_inv]
  · rintro _ ⟨t, rfl⟩
    obtain ⟨p, hp, hpe⟩ : c⁻¹ • circle c 0 t ∈ Θ.toFun 1 '' (d '' sphere 0 1) := by
      rw [hΘ]
      refine ⟨?_, by simp [circle]⟩
      simp [circle]
      field_simp
      linear_combination sin_sq_add_cos_sq (2 * π * t)
    refine ⟨p, hp, ?_⟩
    have e : p = H 0 t := by
      have h : Φ.toFun 1 p = circle c 0 t := by rw [hΦ, hpe, smul_smul, mul_inv_cancel₀ hc.ne',
        one_smul]
      simp [H, ← h, Φ.left_inv]
    show Φ.toFun 1 (ψ.toFun 1 p) = _
    rw [e, hψ t]
    simp [H, Φ.right_inv]
  · show R < ‖Φ.toFun 1 (ψ.toFun 1 _)‖
    rw [hψG]
    linarith [hfar k t, (le_max_left R 1).trans (le_max_right r (max R 1))]

end Canon
