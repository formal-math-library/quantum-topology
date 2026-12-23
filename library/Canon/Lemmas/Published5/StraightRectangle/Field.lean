/-
Sections along rectangles between horizontal and vertical lines.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.FrameChange
import Canon.Lemmas.Published5.StraightRectangle.Disk
import Canon.Lemmas.Published5.StraightRectangle.Liouville

/-!
# Sections along rectangles with straight sides

## Main results

* `Published5.StraightRectangle.mem_tangentVectors_iff`: the tangent spaces of the sides.
* `Published5.StraightRectangle.eq_zero_of_section`: in no frame a section solves the equation of a
  change of height.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs
open Published5.TurnedTriangle

noncomputable section

namespace Published5.StraightRectangle

variable {d : ℕ} {h : ℝ}

/-- The velocities of the curves in an affine subspace. -/
theorem apply_eq_zero_of_mem_tangentVectors (L : ℂ →L[ℝ] ℝ) {a : ℝ} {q v : Fin d → ℂ}
    (hv : v ∈ tangentVectors {w : Fin d → ℂ | ∀ k, L (w k) = a} q) (k : Fin d) : L (v k) = 0 := by
  obtain ⟨γ, hγ, hsub, -, rfl⟩ := hv
  have hd : DifferentiableAt ℝ γ 0 :=
    ((contMDiff_iff_contDiff.1 hγ).differentiable (by simp)).differentiableAt
  show L ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) γ 0 : ℝ →L[ℝ] Fin d → ℂ) (1 : ℝ) k) = 0
  rw [mfderiv_eq_fderiv]
  have h1 := L.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_pi'.1 hd.hasFDerivAt k)
  rw [show (⇑L ∘ fun τ => γ τ k) = fun _ => a from funext fun τ => hsub (mem_range_self τ) k] at h1
  exact DFunLike.congr_fun (h1.unique (hasFDerivAt_const a (0 : ℝ))) (1 : ℝ)

/-- The tangent spaces of an affine subspace. -/
theorem mem_tangentVectors_iff (L : ℂ →L[ℝ] ℝ) {a : ℝ} {q v : Fin d → ℂ} (hq : ∀ k, L (q k) = a) :
    v ∈ tangentVectors {w : Fin d → ℂ | ∀ k, L (w k) = a} q ↔ ∀ k, L (v k) = 0 := by
  refine ⟨apply_eq_zero_of_mem_tangentVectors L, fun hv => ⟨fun τ : ℝ => q + τ • v,
    contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.smul contDiff_const)), ?_, by simp,
    ?_⟩⟩
  · rintro _ ⟨τ, rfl⟩ k
    show L (q k + τ • v k) = a
    rw [map_add, map_smul, hq k, hv k, smul_zero, add_zero]
  · show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun τ : ℝ => q + τ • v) 0 :
      ℝ →L[ℝ] Fin d → ℂ) (1 : ℝ) = _
    rw [mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun (((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add q).fderiv
      (1 : ℝ)).trans (by simp)

/-- A frame in a vector space is smooth as a field of linear maps. -/
theorem contDiffOn_frame {r : StripRep d (Fin d → ℂ)} {S : Set (ℝ × ℝ)} (hr : IsFramedOn r S) :
    ContDiffOn ℝ ∞ r.frame S := fun p hp => by
  have h1 := (contDiffWithinAt_frameInChart hr hp (mem_extChartAt_source (r.map p))).1
  rwa [frameInChart_vectorSpace] at h1

/-- The inverse frame is smooth as well. -/
theorem contDiffOn_coframe {r : StripRep d (Fin d → ℂ)} {S : Set (ℝ × ℝ)} (hr : IsFramedOn r S) :
    ContDiffOn ℝ ∞ r.coframe S := by
  have hi : ∀ p ∈ S, IsUnit (r.frame p) ∧ Ring.inverse (r.frame p) = r.coframe p := fun p hp => by
    let e : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ :=
      ⟨r.frame p, r.coframe p, (hr.1 p hp).1, (hr.1 p hp).2⟩
    exact ⟨e.isUnit, Ring.inverse_unit e⟩
  exact (contDiffOn_inverse (contDiffOn_frame hr) fun p hp => (hi p hp).1).congr
    fun p hp => (hi p hp).2.symm

/-- The frame is bounded at an end. -/
theorem exists_norm_frame_le {r : StripRep d (Fin d → ℂ)} {x : Fin d → ℂ} {σ : ℤˣ}
    (he : r.HasEnd x σ) :
    ∃ C T : ℝ, ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖r.frame p‖ ≤ C := by
  obtain ⟨l, -, -, hl, -, -, hf, -⟩ := he
  rw [frameInChart_vectorSpace] at hf
  obtain ⟨δ, hδ, C, R, hC⟩ := hf 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hl.continuousOn
  refine ⟨M + |C|, R, fun p hp ht => ?_⟩
  have h1 := hC p hp ht
  rw [norm_iteratedFDerivWithin_zero] at h1
  have h2 : C * Real.exp (-δ * |p.2|) ≤ |C| := (mul_le_mul_of_nonneg_right (le_abs_self C)
    (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2
      (by nlinarith [abs_nonneg p.2])))
  have h3 := norm_le_norm_add_norm_sub' (r.frame p) (l p.1)
  linarith [hM p.1 hp.1]

/-- A function that decays at an end is bounded there. -/
theorem exists_norm_le_of_convergesAtEnd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {σ : ℤˣ} (hf : ConvergesAtEnd f (fun _ => 0) σ) :
    ∃ C T : ℝ, ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖f p‖ ≤ C := by
  obtain ⟨δ, hδ, C, R, hC⟩ := hf 0
  refine ⟨|C|, R, fun p hp ht => ?_⟩
  have h1 := hC p hp ht
  rw [norm_iteratedFDerivWithin_zero, sub_zero] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg p.2]))))

/-- **No section of any frame solves the equation of a change of height.** -/
theorem eq_zero_of_section (hh : 0 < h) {A B a : ℝ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (h0 : χ 0 ≠ χ h) {r : StripRep d (Fin d → ℂ)}
    {ξ : ℝ × ℝ → Fin d → ℂ} (hr : IsFramedOn r (strip \ {(0, 0), (0, h)}))
    (he : ∀ t : ℝ, r.frame (1, t) '' realVectors d = tangentVectors (level d 0) (r.map (1, t)) ∧
      (t < 0 → r.frame (0, t) '' realVectors d = tangentVectors (column d 0) (r.map (0, t))) ∧
      (0 < t → t < h →
        r.frame (0, t) '' realVectors d = tangentVectors (level d A) (r.map (0, t))) ∧
      (h < t → r.frame (0, t) '' realVectors d = tangentVectors (column d B) (r.map (0, t))))
    (hend : ∀ σ, ∃ x, r.HasEnd x σ)
    (hcorner : ∀ k, k = 0 ∨ k = h → ∃ (r' : StripRep d (Fin d → ℂ)) (x : Fin d → ℂ),
      r'.HasEnd x (-1) ∧ ∀ q, r'.frame q = r.frame (cornerPoint q + (0, k)))
    (hξ0 : ∀ p ∉ strip \ {(0, 0), (0, h)}, ξ p = 0)
    (hξ : ContDiffOn ℝ ∞ ξ (strip \ {(0, 0), (0, h)}))
    (hξe : ∀ σ, ConvergesAtEnd ξ (fun _ => 0) σ)
    (hξc : ∀ k, k = 0 ∨ k = h →
      ConvergesAtEnd (fun q => ξ (cornerPoint q + (0, k))) (fun _ => 0) (-1))
    (hξr : ∀ t : ℝ, ξ (0, t) ∈ realVectors d ∧ ξ (1, t) ∈ realVectors d) (k : Fin d)
    (heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      fderiv ℝ (fun q => r.frame q (ξ q)) p (1, 0) k +
        I * fderiv ℝ (fun q => r.frame q (ξ q)) p (0, 1) k =
          a * I * deriv χ p.2 * (slowness h (pt p))⁻¹) : a = 0 := by
  have hν : ContDiffOn ℝ ∞ (fun q => r.frame q (ξ q)) (strip \ {(0, 0), (0, h)}) :=
    (contDiffOn_frame hr).clm_apply hξ
  have hνk : ContDiffOn ℝ ∞ (fun q => r.frame q (ξ q) k) (strip \ {(0, 0), (0, h)}) :=
    contDiffOn_pi.1 hν k
  refine eq_zero_of_equation hh (ν := fun q => r.frame q (ξ q) k) hχ hχc h0 hνk.continuousOn
    (fun k' hk' => ?_) (fun p hp => ?_) (fun t => ?_) ?_ fun k' hk' => ?_
  · show r.frame (0, k') (ξ (0, k')) k = 0
    rw [hξ0 (0, k') fun e => e.2 (by rcases hk' with rfl | rfl <;> simp)]
    simp
  · have hS : strip \ {((0 : ℝ), (0 : ℝ)), (0, h)} ∈ 𝓝 p :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun q hq =>
        ⟨⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩, fun e => by
          rcases e with rfl | rfl <;> exact lt_irrefl _ hq.1.1⟩
    have hd := (hν.contDiffAt hS).differentiableAt (by simp) |>.hasFDerivAt
    have hk := hasFDerivAt_pi'.1 hd k
    refine ⟨hk.differentiableAt, ?_⟩
    rw [hk.fderiv]
    exact heq p hp
  · have hmem : ∀ {s : ℝ} {L : ℂ →L[ℝ] ℝ} {c : ℝ}, ξ (s, t) ∈ realVectors d →
        r.frame (s, t) '' realVectors d =
          tangentVectors {w : Fin d → ℂ | ∀ k, L (w k) = c} (r.map (s, t)) →
        L (r.frame (s, t) (ξ (s, t)) k) = 0 := fun hr' e =>
      apply_eq_zero_of_mem_tangentVectors _ (e ▸ mem_image_of_mem _ hr') k
    obtain ⟨e1, e2, e3, e4⟩ := he t
    exact ⟨hmem (L := imCLM) (hξr t).2 e1, fun ht => hmem (L := reCLM) (hξr t).1 (e2 ht),
      fun ht ht' => hmem (L := imCLM) (hξr t).1 (e3 ht ht'),
      fun ht => hmem (L := reCLM) (hξr t).1 (e4 ht)⟩
  · have key : ∀ σ : ℤˣ, ∃ C T : ℝ, ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 →
        ‖r.frame p (ξ p) k‖ ≤ C := fun σ => by
      obtain ⟨x, hx⟩ := hend σ
      obtain ⟨C, T, hC⟩ := exists_norm_frame_le hx
      obtain ⟨C', T', hC'⟩ := exists_norm_le_of_convergesAtEnd (hξe σ)
      refine ⟨C * C', max T T', fun p hp ht => (norm_le_pi_norm _ k).trans
        (((r.frame p).le_opNorm _).trans ?_)⟩
      have h2 := hC p hp ((le_max_left _ _).trans ht)
      exact mul_le_mul h2 (hC' p hp ((le_max_right _ _).trans ht)) (norm_nonneg _)
        ((norm_nonneg _).trans h2)
    obtain ⟨C, T, hC⟩ := key 1
    obtain ⟨C', T', hC'⟩ := key (-1)
    refine ⟨max C C', max T T', fun p hp ht => ?_⟩
    rcases le_total 0 p.2 with h2 | h2
    · rw [abs_of_nonneg h2] at ht
      exact (hC p hp (by simpa using (le_max_left _ _).trans ht)).trans (le_max_left _ _)
    · rw [abs_of_nonpos h2] at ht
      exact (hC' p hp (by simpa using (le_max_right _ _).trans ht)).trans (le_max_right _ _)
  · obtain ⟨r', x, hx, e⟩ := hcorner k' hk'
    obtain ⟨C, T, hC⟩ := exists_norm_frame_le hx
    obtain ⟨C', T', hC'⟩ := exists_norm_le_of_convergesAtEnd (hξc k' hk')
    refine ⟨C * C', max T T', fun q hq ht => (norm_le_pi_norm _ k).trans
      (((r.frame _).le_opNorm _).trans ?_)⟩
    have h2 := hC q hq (by simpa using (le_max_left _ _).trans ht)
    rw [e] at h2
    exact mul_le_mul h2 (hC' q hq (by simpa using (le_max_right _ _).trans ht)) (norm_nonneg _)
      ((norm_nonneg _).trans h2)

end Published5.StraightRectangle

end
