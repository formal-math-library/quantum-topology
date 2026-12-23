/-
Germs of curves in space which do not leave vertically, by their distance from the vertical axis.
-/
import Canon.Lemmas.Analysis.EndInverse
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Curves read by their distance from the vertical axis

A smooth curve in `ℂ × ℝ` which starts at the origin in a direction that is not vertical is, near
the origin, the multiple by its distance from the vertical axis of a smooth curve on the cylinder
about this axis.

## Main results

* `Skein.exists_contDiff_smul_eq`: a smooth curve through the origin is a multiple of its parameter.
* `Skein.exists_planarGerm`: the germ read by its distance from the vertical axis.
-/

open Set
open scoped ContDiff Topology

namespace Skein

/-- A smooth curve which is `0` at `0` is the parameter times a smooth curve. -/
theorem exists_contDiff_smul_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {f : ℝ → G} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) :
    ∃ q : ℝ → G, ContDiff ℝ ∞ q ∧ ∀ t, f t = t • q t :=
  ⟨fun t => Hadamard.meanFDeriv f t 1, (Hadamard.contDiff_meanFDeriv hf).clm_apply contDiff_const,
    fun t => by
      rw [← map_smul, smul_eq_mul, mul_one, Hadamard.meanFDeriv_apply hf, h0, sub_zero]⟩

/-- **A germ read by its distance from the vertical axis.**  A smooth curve in `ℂ × ℝ` which starts
at the origin with a velocity that is not vertical is `t ↦ R t • Q (R t)` near the origin, where
`R t` is the distance from the vertical axis and `Q` has the distance `1` from it. -/
theorem exists_planarGerm {γ : ℝ → ℂ × ℝ} {δ : ℝ} (hδ : 0 < δ) (hγ : ContDiffOn ℝ ∞ γ (Icc 0 δ))
    (h0 : γ 0 = 0) (hv : (derivWithin γ (Icc 0 δ) 0).1 ≠ 0) :
    ∃ (R : ℝ → ℝ) (Q : ℝ → ℂ × ℝ) (b : ℝ), 0 < b ∧ b < δ ∧ ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ Q ∧
      R 0 = 0 ∧ (∀ t, 0 < t → 0 < R t) ∧ (∀ t ∈ Icc 0 b, 0 < deriv R t) ∧
      (∀ t ∈ Icc 0 b, γ t = R t • Q (R t)) ∧ ∀ s ∈ Icc 0 (R b), ‖(Q s).1‖ = 1 := by
  obtain ⟨γ', hγ', hγγ'⟩ : ∃ γ' : ℝ → ℂ × ℝ, ContDiff ℝ ∞ γ' ∧ ∀ t ∈ Icc 0 δ, γ' t = γ t := by
    obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
      (P := PUnit.{1}) (S := univ) convex_univ (by rw [interior_univ]; exact univ_nonempty)
      isClosed_univ hδ (f := fun x => γ x.2) (hγ.comp contDiff_snd.contDiffOn fun x hx => hx.2)
    rw [univ_prod_univ, contDiffOn_univ] at hg
    exact ⟨fun t => g (PUnit.unit, t), hg.comp (by fun_prop), fun t ht => hgf _ (mem_univ _) t ht⟩
  have h00 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  obtain ⟨q, hq, hγq⟩ := exists_contDiff_smul_eq hγ' ((hγγ' 0 h00).trans h0)
  have hq0 : (q 0).1 ≠ 0 := by
    have h1 : HasDerivAt γ' (q 0) 0 := by
      have h2 := (hasDerivAt_id (0 : ℝ)).smul (hq.differentiable (by simp) 0).hasDerivAt
      simp only [id, zero_smul, one_smul, zero_add] at h2
      exact h2.congr_of_eventuallyEq (.of_forall hγq)
    rwa [(h1.hasDerivWithinAt.congr (fun t ht => (hγγ' t ht).symm)
      (hγγ' 0 h00).symm).derivWithin (uniqueDiffOn_Icc hδ 0 h00)] at hv
  -- the distance from the axis
  obtain ⟨a, ha, hqa⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (hq.continuous.fst.continuousAt.eventually_ne hq0)
  have hM : ∀ t, 0 < ‖(q t).1‖ ^ 2 + Real.smoothTransition (t ^ 2 / a ^ 2 - 1) := fun t => by
    rcases le_or_gt |t| a with ht | ht
    · have h1 := norm_pos_iff.2 (hqa (x := t) (by rwa [Metric.mem_closedBall, dist_zero_right]))
      have h2 := Real.smoothTransition.nonneg (t ^ 2 / a ^ 2 - 1)
      positivity
    · have h1 : 0 < Real.smoothTransition (t ^ 2 / a ^ 2 - 1) := by
        refine Real.smoothTransition.pos_of_pos (sub_pos.2 ((one_lt_div (by positivity)).2 ?_))
        rw [← sq_abs t]
        gcongr
      positivity
  let N : ℝ → ℝ := fun t => √(‖(q t).1‖ ^ 2 + Real.smoothTransition (t ^ 2 / a ^ 2 - 1))
  have hN : ContDiff ℝ ∞ N := by
    refine ContDiff.sqrt ?_ fun t => (hM t).ne'
    exact (hq.fst.norm_sq ℝ).add (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hNpos : ∀ t, 0 < N t := fun t => Real.sqrt_pos.2 (hM t)
  have hNq : ∀ t ∈ Icc 0 a, N t = ‖(q t).1‖ := fun t ht => by
    show √_ = _
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one (by positivity)).2 ?_)),
      add_zero, Real.sqrt_sq (norm_nonneg _)]
    have := ht.1
    have := ht.2
    gcongr
  let R : ℝ → ℝ := fun t => t * N t
  have hR : ContDiff ℝ ∞ R := contDiff_id.mul hN
  have hR0 : R 0 = 0 := zero_mul _
  have hRd : deriv R 0 = N 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).mul (hN.differentiable (by simp) 0).hasDerivAt
    simp only [id, zero_mul, one_mul, add_zero] at h1
    exact h1.deriv
  obtain ⟨b₁, hb₁, hRb₁⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hR.continuous_deriv (by simp)).continuousAt.eventually_const_lt (hRd ▸ hNpos 0))
  -- its inverse
  have hη : 0 < min (min a b₁) (δ / 2) := lt_min (lt_min ha hb₁) (half_pos hδ)
  obtain ⟨lam, ε, hε, hlam, hlam0, -, hinv⟩ :=
    MonotoneInterpolation.exists_contDiff_rightInverse_of_nonneg hη hR hR0
      (fun σ hσ => mul_nonneg hσ.1 (hNpos σ).le) (hRd ▸ (hNpos 0).ne')
  obtain ⟨l, hl, hlaml⟩ := exists_contDiff_smul_eq hlam hlam0
  have hderiv : ∀ t ∈ Icc 0 (min (min a b₁) (δ / 2)), 0 < deriv R t := fun t ht => by
    refine hRb₁ (x := t) ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg ht.1]
    exact ht.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmono : StrictMonoOn R (Icc 0 (min (min a b₁) (δ / 2))) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hR.continuous.continuousOn fun t ht =>
      hderiv t (interior_subset ht)
  obtain ⟨b, hbε, hb⟩ := (((hR.continuous.tendsto' 0 0 hR0).eventually_lt_const hε).filter_mono
    nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT hη)).exists
  have hsub : Icc 0 b ⊆ Icc 0 (min (min a b₁) (δ / 2)) := Icc_subset_Icc_right hb.2
  have hRmem : ∀ t ∈ Icc 0 b, R t ∈ Icc 0 ε := fun t ht =>
    ⟨mul_nonneg ht.1 (hNpos t).le,
      (hmono.monotoneOn (hsub ht) (hsub ⟨hb.1.le, le_rfl⟩) ht.2).trans hbε.le⟩
  have hleft : ∀ t ∈ Icc 0 b, lam (R t) = t := fun t ht =>
    hmono.injOn (hinv _ (hRmem t ht)).1 (hsub ht) (hinv _ (hRmem t ht)).2
  have hQ : Continuous fun s => ‖(l s • q (lam s)).1‖ :=
    (hl.continuous.smul (hq.continuous.comp hlam.continuous)).fst.norm
  refine ⟨R, fun s => l s • q (lam s), b, hb.1, hb.2.trans_lt ((min_le_right _ _).trans_lt
    (half_lt_self hδ)), hR, hl.smul (hq.comp hlam), hR0, fun t ht => mul_pos ht (hNpos t),
    fun t ht => hderiv t (hsub ht), fun t ht => ?_, fun s hs => ?_⟩
  · rw [smul_smul, ← smul_eq_mul (R t), ← hlaml, hleft t ht, ← hγq, hγγ' t ⟨ht.1, ?_⟩]
    exact ht.2.trans (hb.2.trans ((min_le_right _ _).trans (half_le_self hδ.le)))
  · have hcl : s ∈ closure (Ioc 0 (R b)) := by
      rwa [closure_Ioc (mul_pos hb.1 (hNpos b)).ne]
    refine closure_minimal (fun s hs => ?_) (isClosed_eq hQ continuous_const) hcl
    have h1 := hinv s ⟨hs.1.le, hs.2.trans hbε.le⟩
    refine (mul_eq_left₀ hs.1.ne').1 ?_
    calc s * ‖(l s • q (lam s)).1‖ = ‖s • l s‖ * ‖(q (lam s)).1‖ := by
          rw [Prod.smul_fst, norm_smul, norm_smul, Real.norm_of_nonneg hs.1.le, mul_assoc]
      _ = lam s * N (lam s) := by
          rw [← hlaml, Real.norm_of_nonneg h1.1.1,
            hNq _ ⟨h1.1.1, h1.1.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩]
      _ = s := h1.2

end Skein
