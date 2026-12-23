/-
Compact sets that contain the surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedLines

/-!
# The surface of a disc lies in compact sets

At all times the surface of a holomorphic disc lies in the closed pages, on the lines behind them
that are near those of the curves, and on the axes of the handles. Near the ends of the pages the
points of the disc are uniformly near the curves, since they move exponentially slowly for large
times.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.nearLines`: the lines near those of the curves.

## Main results

* `SeibergWitten.HeegaardPlug.IsGuide.eventually_norm_sub_le`: the points near the ends of pages.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_mem_of_mem_surface`: the compact sets.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A path with exponentially small velocity does not move far. -/
private theorem norm_sub_le_div {f f' : ℝ → ℂ} {c κ : ℝ} (hκ : 0 < κ)
    (hf : ∀ s, HasDerivAt f (f' s) s) (h : ∀ s, ‖f' s‖ ≤ c * Real.exp (-κ * |s|)) (s : ℝ) :
    ‖f s - f 0‖ ≤ c / κ := by
  have h1 {f f' : ℝ → ℂ} (hf : ∀ s, HasDerivAt f (f' s) s)
      (h : ∀ s, ‖f' s‖ ≤ c * Real.exp (-κ * |s|)) {s : ℝ} (hs : 0 ≤ s) : ‖f s - f 0‖ ≤ c / κ := by
    have hB (t : ℝ) : HasDerivAt (fun t => c / κ * (1 - Real.exp (-κ * t)))
        (c * Real.exp (-κ * t)) t := by
      refine ((((hasDerivAt_id' t).const_mul (-κ)).exp.const_sub 1).const_mul
        (c / κ)).congr_deriv ?_
      field_simp
    have hc : 0 ≤ c / κ := div_nonneg (by simpa using (norm_nonneg _).trans (h 0)) hκ.le
    refine (image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => f t - f 0)
      (fun t _ => ((hf t).sub_const _).continuousAt.continuousWithinAt)
        (fun t _ => ((hf t).sub_const _).hasDerivWithinAt) (by simp) hB (fun t ht => ?_)
          ⟨hs, le_rfl⟩).trans (mul_le_of_le_one_right hc (sub_le_self _ (Real.exp_pos _).le))
    simpa [abs_of_nonneg ht.1] using h t
  rcases le_total 0 s with hs | hs
  · exact h1 hf h hs
  · have h2 := h1 (f := fun t => f (-t)) (f' := fun t => -f' (-t)) (s := -s)
      (fun t => by simpa [Function.comp_def] using (hf (-t)).scomp t (hasDerivAt_neg t))
      (fun t => by simpa using h (-t)) (by linarith)
    simpa using h2

/-- In the pages, near their ends, a curve of points is uniformly near the points at the end. -/
theorem IsGuide.eventually_norm_sub_le {σ K κ ℓ η μ d D : ℝ} {ν : ℂ × ℝ → ℂ} {h : ℝ → ℝ}
    {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ} (hξ : IsGuide σ K κ ℓ η μ d D ν h ξ V) (hκ : 0 < κ)
    (hℓ : 0 < ℓ) (hD : 0 < D) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s, ∀ t ∈ Icc (-r) 0, ‖ξ (s, t) - ξ (s, 0)‖ ≤ ρ := by
  have hU : IsOpen ((univ : Set ℝ) ×ˢ Ioo (-ℓ) D) := isOpen_univ.prod isOpen_Ioo
  have h0 : (0 : ℝ) ∈ Ioo (-ℓ) D := ⟨by linarith, hD⟩
  have hs (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (-ℓ) D) : ContDiffAt ℝ ∞ ξ (s, t) :=
    hξ.contDiffOn_curve.contDiffAt (hU.mem_nhds ⟨trivial, ht⟩)
  have h1 (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (-ℓ) D) : HasFDerivAt ξ (fderiv ℝ ξ (s, t)) (s, t) :=
    ((hs s ht).differentiableAt (by simp)).hasFDerivAt
  have h2 (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (-ℓ) D) : DifferentiableAt ℝ
      (fun x => fderiv ℝ ξ x (1, 0)) (s, t) :=
    (((hs s ht).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  have hx (s t : ℝ) : HasDerivAt (fun s => ((s, t) : ℝ × ℝ)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hy (s t : ℝ) : HasDerivAt (fun t => ((s, t) : ℝ × ℝ)) (0, 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  obtain ⟨C, hC⟩ := hξ.exists_norm_le 1
  have h3 (s : ℝ) {t : ℝ} (ht : t ∈ Ioc (-ℓ) 0) :
      ‖fderiv ℝ ξ (s, t) (1, 0) - fderiv ℝ ξ (s, 0) (1, 0)‖ ≤ C * |t| * Real.exp (-κ * |s|) := by
    have h4 : Icc t 0 ⊆ Ioo (-ℓ) D := fun x hx => ⟨ht.1.trans_le hx.1, hx.2.trans_lt hD⟩
    have h5 := (convex_Icc t 0).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => fderiv ℝ ξ (s, x) (1, 0)) (C := C * Real.exp (-κ * |s|))
      (fun x hx => ((h2 s (h4 hx)).hasFDerivAt.comp_hasDerivAt x (hy s x)).hasDerivWithinAt)
      (fun x hx => ?_)
      (right_mem_Icc.2 ht.2) (left_mem_Icc.2 ht.2)
    · refine h5.trans_eq ?_
      rw [sub_zero, Real.norm_eq_abs]
      ring
    · have h6 := hC s x (h4 hx)
      rw [norm_iteratedFDeriv_one] at h6
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      simpa [Prod.norm_def] using h6
  have h4 : Tendsto (fun t => ‖ξ (0, t) - ξ (0, 0)‖ + C * |t| / κ) (𝓝 0) (𝓝 0) := by
    have h5 : ContinuousAt (fun t : ℝ => ξ (0, t)) 0 :=
      (h1 0 h0).continuousAt.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    have h6 : Tendsto (fun t : ℝ => C * |t| / κ) (𝓝 0) (𝓝 (C * |0| / κ)) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h5).add h6
  obtain ⟨r, hr, h5⟩ := Metric.eventually_nhds_iff.1 ((h4.eventually_lt_const hρ).and
    (Ioi_mem_nhds (neg_neg_of_pos hℓ)))
  filter_upwards [Ioo_mem_nhdsGT hr] with r' hr' s t ht
  obtain ⟨h6, h7⟩ := h5 (y := t) (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonpos ht.2]
    linarith [ht.1, hr'.2])
  have h8 := norm_sub_le_div hκ (f := fun s => ξ (s, t) - ξ (s, 0)) (c := C * |t|)
    (fun s => ((h1 s ⟨h7, ht.2.trans_lt hD⟩).comp_hasDerivAt s (hx s t)).sub
      ((h1 s h0).comp_hasDerivAt s (hx s 0)))
    (fun s => h3 s ⟨h7, ht.2⟩) s
  calc _ = ‖ξ (s, t) - ξ (s, 0) - (ξ (0, t) - ξ (0, 0)) + (ξ (0, t) - ξ (0, 0))‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

namespace AlignedField

variable (N) in
/-- The coordinates of the lines behind the pages that are near those of the curves, from the time
`-ρ` on. They end shortly before the ends of the necks. -/
def nearLines (η ρ : ℝ) (j : Fin g ⊕ Fin g) : Set (ℂ × ℝ) :=
  {p | p.2 ∈ Icc (-ρ) (N.delay j - μ / 2) ∧ |p.1.im| ≤ η / 2 * N.height j (max p.2 0)}

namespace IsGuided

variable (h : N.IsGuided K κ ℓ η q G ξ V)
include h

/-- The surface of a disc lies in the pages, on the lines behind them that are near those of the
curves, and on the axes of the handles. -/
theorem exists_mem_of_mem_surface (hμ : 0 < μ) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hd : 0 ≤ d)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius 1 < B) : ∃ ρ > 0,
      (∀ j, ∀ p ∈ N.nearLines η ρ j, p ∈ lineDomain δ μ (-δ) (N.delay j) ∧
        (p.2 ≤ 0 ∨ p ∈ N.strip η j)) ∧ ∀ x ∈ N.surface q ξ,
        x.2 ∈ F.slab (1 + ε + ρ) (2 - ε - ρ) ∨ (∃ j, ∃ p ∈ N.nearLines η ρ j, N.line j p = x.2) ∨
          ∃ j, ∃ r ∈ Icc 0 (H.radius (1 / 2)), N.handle j (spacePoint (r, 0)) = x.2 := by
  have h0 (j : Fin g ⊕ Fin g) (t : ℝ) : 0 < N.height j t :=
    mul_pos (pow_pos hμ 2) (pow_pos (H.stretch_pos _) 2)
  have hj (j : Fin g ⊕ Fin g) : μ < N.delay j := by nlinarith [N.lt_delay j]
  have hξ (j : Fin g ⊕ Fin g) (s : ℝ) {t : ℝ} (ht : t ∈ Ico 0 (N.delay j)) :
      |(ξ j (s, t)).im| ≤ K * μ * N.height j t := by
    linarith [((h.isGuide j).norm_curve_le s t ht).1, abs_nonneg (fderiv ℝ (ξ j) (s, t) (1, 0)).im]
  have hK (j : Fin g ⊕ Fin g) (t : ℝ) : K * μ * N.height j t < η / 2 * N.height j t :=
    mul_lt_mul_of_pos_right (by linarith [h.mul_lt]) (h0 j t)
  have hη (j : Fin g ⊕ Fin g) : 0 < η := by
    have h1 := (abs_nonneg _).trans_lt
      ((hξ j 0 ⟨le_rfl, hμ.trans (hj j)⟩).trans_lt (hK j 0))
    linarith [(mul_pos_iff_of_pos_right (h0 j 0)).1 h1]
  have hδ (j : Fin g ⊕ Fin g) : η / 2 * N.height j 0 < δ :=
    (mul_lt_mul_of_pos_right (half_lt_self (hη j)) (h0 j 0)).trans_le
      (h.mul_height_le j hμ (hη j) (hμ.trans (hj j)))
  obtain ⟨ρ, ⟨hρℓ, hρ⟩, hρ0⟩ : ∃ ρ, (ρ < ℓ ∧ ∀ j, ρ < δ ∧ ∀ s, ∀ t ∈ Icc (-ρ) 0,
      |(ξ j (s, t)).im| ≤ η / 2 * N.height j 0) ∧ 0 < ρ := by
    have h1 {x : ℝ} (hx : 0 < x) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < x :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)
    refine ((h1 hℓ).and (eventually_all.2 fun j => (h1 ((mul_pos (half_pos (hη j))
      (h0 j 0)).trans (hδ j))).and ?_) |>.and self_mem_nhdsWithin).exists
    filter_upwards [(h.isGuide j).eventually_norm_sub_le hκ hℓ (hμ.trans (hj j))
      (sub_pos.2 (hK j 0))] with r hr s t ht
    have h2 := (abs_im_le_norm _).trans (hr s t ht)
    rw [sub_im] at h2
    have h3 := abs_sub_abs_le_abs_sub (ξ j (s, t)).im (ξ j (s, 0)).im
    linarith [hξ j s (t := 0) ⟨le_rfl, hμ.trans (hj j)⟩]
  refine ⟨ρ, hρ0, fun j p hp => ?_, ?_⟩
  · obtain h1 | h1 := le_or_gt p.2 0
    · have h2 := hp.2
      rw [max_eq_right h1] at h2
      exact ⟨⟨⟨by linarith [hp.1.1, (hρ j).1], by linarith [hj j]⟩, by
        simpa [max_eq_right h1] using h2.trans_lt (hδ j)⟩, .inl h1⟩
    · have h2 := hp.2
      rw [max_eq_left h1.le] at h2
      have h3 : p.2 ∈ Ioo 0 (N.delay j) := ⟨h1, by linarith [hp.1.2]⟩
      have h4 := h2.trans_lt (mul_lt_mul_of_pos_right (half_lt_self (hη j)) (h0 j p.2))
      exact ⟨h.mem_lineDomain j p h3 h4.le, .inr ⟨h3, h4⟩⟩
  rintro x ((⟨ζ, hζ, p, hp, hpc, rfl⟩ | ⟨j, t, ht, hx⟩) | ⟨j, r, hr, hx⟩)
  · by_cases h1 : 2 - ζ.re ∈ Icc (1 + ε + ρ) (2 - ε - ρ)
    · exact .inl (F.mem_slab h1 (F.winding_page (p, 2 - ζ.re) (PlugField.mem_page_source_of_mem_Ioo
        hpc ⟨by linarith [h1.1, hε.1], by linarith [h1.2, hε.1]⟩)))
    obtain ⟨t, ht, hζt⟩ : ∃ t ∈ Ioc (-ρ) 0, ζ.re = ε - t ∨ ζ.re = 1 - ε + t := by
      rw [mem_Icc, not_and_or, not_le, not_le] at h1
      obtain h1 | h1 := h1
      · exact ⟨ζ.re - (1 - ε), ⟨by linarith, by linarith [hζ.2]⟩, .inr (by ring)⟩
      · exact ⟨ε - ζ.re, ⟨by linarith, by linarith [hζ.1]⟩, .inl (by ring)⟩
    have h2 (i : Fin g ⊕ Fin g) := (hρ i).2 ζ.im t ⟨ht.1.le, ht.2⟩
    obtain ⟨k⟩ := nonempty_of_mem_points hp
    obtain ⟨i, hi⟩ := h.exists_line_eq ⟨by linarith [ht.1], ht.2⟩
      ⟨by linarith [ht.1, (hρ (.inl k)).1], by linarith [ht.2]⟩ (fun i => (h2 i).trans_lt (hδ i))
        hζt hp
    refine .inr (.inl ⟨i, _, ⟨⟨ht.1.le, ?_⟩, ?_⟩, (congrArg Prod.snd hi).symm⟩)
    · linarith [ht.2, hj i]
    · simpa [max_eq_right ht.2] using h2 i
  · obtain h1 | h1 := le_or_gt t (N.delay j - μ / 2)
    · refine .inr (.inl ⟨j, _, ⟨⟨by linarith [ht.1], h1⟩, ?_⟩, hx⟩)
      simpa [max_eq_left ht.1] using (hξ j x.1 ht).trans (hK j t).le
    · have h2 : t ∈ Ico (N.delay j - μ) (N.delay j) := ⟨by linarith, ht.2⟩
      have h3 : (N.delay j - t) / μ ≤ 1 / 2 := by
        rw [div_le_iff₀ hμ]
        linarith
      rw [(h.isGuide j).curve_eq_zero _ _ h2, N.line_eq_axis j hμ hB h2] at hx
      exact .inr (.inr ⟨j, _, ⟨(H.radius_pos (div_nonneg (by linarith [ht.2]) hμ.le)).le,
        H.strictMono_radius.monotone h3⟩, hx⟩)
  · exact .inr (.inr ⟨j, r, ⟨hr.1, hr.2.trans (H.strictMono_radius.monotone (by norm_num))⟩, hx⟩)

end IsGuided

end AlignedField

end SeibergWitten.HeegaardPlug
