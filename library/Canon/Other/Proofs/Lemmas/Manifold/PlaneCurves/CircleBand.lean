import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.RadialChart
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.StarCurve

/-!
# Bands about round circles

A map of the plane which is a local diffeomorphism and one to one on an annulus gives a band
about its middle circle, and it has such an annulus about every circle on which it is one to one.

## Main results

* `exists_injOn_annulus`: the annulus;
* `isAnnularBand_comp_turnPolar`: the band.
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {f : EuclideanSpace ℝ (Fin 2) → M} {c : EuclideanSpace ℝ (Fin 2)} {R w : ℝ}

/-- A map that is a local diffeomorphism along a circle and one to one on it is so on a thin
annulus. -/
theorem exists_injOn_annulus [T2Space M] (hR : 0 < R)
    (hf : ∀ x ∈ sphere c R, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x) (hfi : InjOn f (sphere c R)) :
    ∃ δ ∈ Ioo (0 : ℝ) R, InjOn f {x | |‖x - c‖ - R| < δ} ∧
      ∀ x, |‖x - c‖ - R| < δ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x := by
  have hU : ∀ᶠ x in 𝓝ˢ (sphere c R), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x := by
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    obtain ⟨φ, hxφ, hφ⟩ := hf x hx
    exact eventually_of_mem (φ.open_source.mem_nhds hxφ) fun y hy => ⟨φ, hy, hφ⟩
  obtain ⟨T, hT, hTi⟩ := hfi.exists_mem_nhdsSet (isCompact_sphere c R)
    (fun x hx => (hf x hx).contMDiffAt.continuousAt) (fun x hx => by
      obtain ⟨φ, hxφ, hφ⟩ := hf x hx
      exact ⟨φ.source, φ.open_source.mem_nhds hxφ, fun y hy z hz h =>
        φ.toPartialEquiv.injOn hy hz ((hφ hy).symm.trans (h.trans (hφ hz)))⟩)
  obtain ⟨O, hO, hsO, hOsub⟩ := mem_nhdsSet_iff_exists.1 (Filter.inter_mem hT hU)
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_sphere c R).exists_thickening_subset_open hO hsO
  have hmem : ∀ x, |‖x - c‖ - R| < min δ (R / 2) → x ∈ O := fun x hx => hδO <| by
    have hlt := (lt_min_iff.1 hx)
    have hn : 0 < ‖x - c‖ := by linarith [(abs_lt.1 hlt.2).1]
    refine mem_thickening_iff.2 ⟨c + (R / ‖x - c‖) • (x - c), ?_, ?_⟩
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hR hn), div_mul_cancel₀ _ hn.ne']
    · rw [dist_eq_norm, show x - (c + (R / ‖x - c‖) • (x - c)) =
          (1 - R / ‖x - c‖) • (x - c) by rw [sub_smul, one_smul]; abel, norm_smul,
        Real.norm_eq_abs, show 1 - R / ‖x - c‖ = (‖x - c‖ - R) / ‖x - c‖ by field_simp,
        abs_div, abs_norm, div_mul_cancel₀ _ hn.ne']
      exact hlt.1
  exact ⟨min δ (R / 2), ⟨lt_min hδ (half_pos hR), (min_le_right _ _).trans_lt (half_lt_self hR)⟩,
    fun x hx y hy => hTi (hOsub (hmem x hx)).1 (hOsub (hmem y hy)).1,
    fun x hx => (hOsub (hmem x hx)).2⟩

/-- The band about a circle, in an annulus on which a map is one to one. -/
theorem isAnnularBand_comp_turnPolar [IsManifold (𝓡 2) ∞ M] {δ : ℝ} (hδR : δ ≤ R) (hw : 0 < w)
    (hwδ : 2 * w ≤ δ) (hfi : InjOn f {x | |‖x - c‖ - R| < δ})
    (hf : ∀ x, |‖x - c‖ - R| < δ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x) (t₀ : ℝ) :
    IsAnnularBand (𝓡 2) fun p : ℝ × ℝ =>
      f (c + turnPolar (p.1 + t₀, R + w * Real.arctan p.2)) := by
  set G : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + t₀, R + w * Real.arctan p.2)
  set P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => c + turnPolar (G p)
  have hG : ContDiff ℝ ∞ G := (contDiff_fst.add contDiff_const).prodMk
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd)))
  have hh : ∀ p, |(G p).2 - R| < δ ∧ 0 < (G p).2 := fun p => by
    have h2 : |w * Real.arctan p.2| < δ := by
      rw [abs_mul, abs_of_pos hw]
      have : |Real.arctan p.2| < 2 := abs_lt.2
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan p.2, Real.pi_le_four],
          by linarith [Real.arctan_lt_pi_div_two p.2, Real.pi_le_four]⟩
      nlinarith
    obtain ⟨h3, -⟩ := abs_lt.1 h2
    exact ⟨by simpa [G] using h2, by simp only [G]; linarith⟩
  have hA : ∀ p, |‖P p - c‖ - R| < δ := fun p => by
    simpa [P, norm_turnPolar, abs_of_pos (hh p).2] using (hh p).1
  have hP : ContDiff ℝ ∞ P := contDiff_const.add (contDiff_turnPolar.comp hG)
  refine ⟨fun p => (hf _ (hA p)).contMDiffAt.comp p hP.contMDiff.contMDiffAt, fun x s => ?_,
    fun p q h => ?_, fun p => ?_⟩
  · simp [add_right_comm x 1 t₀, turnPolar_add_one]
  · obtain ⟨h2, m, h1⟩ := turnPolar_eq (hh p).2 (hh q).2 (add_left_cancel (hfi (hA p) (hA q) h))
    simp only [G] at h1 h2
    exact ⟨Real.arctan_injective (mul_left_cancel₀ hw.ne' (add_left_cancel h2)), m, by linarith⟩
  · rw [show (fun p : ℝ × ℝ => f (c + turnPolar (p.1 + t₀, R + w * Real.arctan p.2))) = f ∘ P
      from rfl, mfderiv_comp p ((hf _ (hA p)).mdifferentiableAt (by simp))
      (hP.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    refine (bijective_differential (hf _ (hA p)) (by simp)).comp ?_
    have hd : HasFDerivAt P ((fderiv ℝ turnPolar (G p)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((w * (1 / (1 + p.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
      refine (((contDiff_turnPolar.differentiable (by simp) _).hasFDerivAt).comp p
        ((hasFDerivAt_fst.add_const t₀).prodMk ?_)).const_add c
      rw [← smul_smul]
      exact (((Real.hasDerivAt_arctan p.2).comp_hasFDerivAt p hasFDerivAt_snd).const_mul
        w).const_add R
    rw [show fderiv ℝ P p = _ from hd.fderiv]
    refine (bijective_fderiv_turnPolar (q := G p) (hh p).2).comp
      ⟨fun u v h => ?_, fun v => ⟨(v.1, v.2 / (w * (1 / (1 + p.2 ^ 2)))), ?_⟩⟩
    · have hne : w * (1 / (1 + p.2 ^ 2)) ≠ 0 := by positivity
      change (u.1, _ * u.2) = (v.1, _ * v.2) at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext h1 (mul_left_cancel₀ hne h2)
    · have hne : w * (1 / (1 + p.2 ^ 2)) ≠ 0 := by positivity
      exact Prod.ext rfl (mul_div_cancel₀ _ hne)

end Canon

end
