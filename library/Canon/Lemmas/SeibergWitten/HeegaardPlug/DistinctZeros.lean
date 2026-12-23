/-
The zeros of a field of the plug are different points.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField

/-!
# The zeros of a field of the plug

The lines of a curve of the diagram begin or end at a zero of the field.  In the flat ball about the
zero of another curve such lines would run in the plane of the collar of this curve.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.injective_zero`: **the zeros are different.**
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L σ w δ R₀ : ℝ}

namespace PlugField

variable (F : PlugField o ι a b c thin T L)

theorem isFlatZero (j : Fin g ⊕ Fin g) :
    F.IsFlatZero (zeroSign j) F.scale (Sum.elim F.lower F.upper j) := by
  rcases j with i | i
  exacts [F.isFlatZero_lower i, F.isFlatZero_upper i]

theorem zero_mem_source (j : Fin g ⊕ Fin g) :
    (0 : ℂ × ℝ) ∈ (Sum.elim F.lower F.upper j).source := by
  rw [(F.isFlatZero j).source_eq]
  simp

theorem target_subset (j : Fin g ⊕ Fin g) : (Sum.elim F.lower F.upper j).target ⊆ F.handles := by
  rcases j with i | i
  exacts [subset_union_left.trans (F.balls_subset i), subset_union_right.trans (F.balls_subset i)]

/-- The height of a line of a page in the flat ball about a zero. -/
private theorem exists_hasDerivAt_snd (hσ : σ * σ = 1) {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : F.IsFlatZero σ F.scale f) {p : S} {t₀ s : ℝ} (hs : (p, t₀ + σ * s) ∈ F.page.source)
    (hfs : F.page (p, t₀ + σ * s) ∈ f.target) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt (fun s => (f.symm (F.page (p, t₀ + σ * s))).2)
      (-k * (f.symm (F.page (p, t₀ + σ * s))).2) s := by
  obtain ⟨k, hk, hv⟩ := F.vector_page _ hs
  set q := f.symm (F.page (p, t₀ + σ * s)) with hq
  have hqs : q ∈ f.source := f.map_target hfs
  have hfq : f q = F.page (p, t₀ + σ * s) := f.right_inv hfs
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (p, t₀ + σ * s)) s
      ((0 : ℝ →L[ℝ] ℂ).prod (σ • .id ℝ ℝ)) :=
    (hasMFDerivAt_const p s).prodMk
      (((hasFDerivAt_id s).const_mul σ).const_add t₀).hasMFDerivAt
  have h2 := (F.isSmoothChart_page.mdifferentiable.mdifferentiableAt hs).hasMFDerivAt
  have h3 := (hf.isSmoothChart.mdifferentiable.mdifferentiableAt_symm hfs).hasMFDerivAt
  have h4 := (h3.comp s (h2.comp s h1)).hasFDerivAt
  have hρ := F.scale_pos
  have h5 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) f.symm (F.page (p, t₀ + σ * s))
      (F.vector ((σ / k) • F.field (F.page (p, t₀ + σ * s))) (F.page (p, t₀ + σ * s))) =
        (((k * F.scale)⁻¹ / 2) • q.1, -(k * F.scale)⁻¹ * q.2) := by
    rw [← hfq, hf.field_apply q hqs]
    have h5 := hf.mfderiv_apply q hqs (((k * F.scale)⁻¹ / 2) • q.1, -(k * F.scale)⁻¹ * q.2)
    have h6 := congrArg (fun A => A (((k * F.scale)⁻¹ / 2) • q.1, -(k * F.scale)⁻¹ * q.2))
      (hf.isSmoothChart.mdifferentiable.symm_comp_deriv hqs)
    refine Eq.trans (congrArg _ (Eq.trans (congrArg (F.vector · (f q)) ?_) h5.symm)) h6
    funext i
    fin_cases i
    · simp
      field_simp
      linear_combination hσ * q.1.re
    · simp
      field_simp
      linear_combination hσ * q.1.im
    · simp
      field_simp
      linear_combination hσ * q.2
  let A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, t₀ + σ * s)
  have h6 : A (0, σ) =
      F.vector ((σ / k) • F.field (F.page (p, t₀ + σ * s))) (F.page (p, t₀ + σ * s)) := by
    rw [← F.coord_symm_apply, map_smul, F.coord_symm_apply, hv, smul_smul, div_mul_cancel₀ _ hk.ne']
    exact (congrArg A (by simp)).trans (map_smul A σ (0, 1))
  refine ⟨(k * F.scale)⁻¹, inv_pos.2 (mul_pos hk F.scale_pos), ?_⟩
  refine (hasFDerivAt_snd.comp s h4).hasDerivAt.congr_deriv ?_
  refine Eq.trans ?_ (congrArg Prod.snd h5)
  rw [← h6]
  exact congrArg (fun v : ℝ => (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) f.symm (F.page (p, t₀ + σ * s))
    (A (0, v))).2) (mul_one σ)

variable {F}

/-- The lines which begin or end at a zero are those of the points of the curve. -/
theorem HasCollar.mem_of_tendsto {f : OpenPartialHomeomorph (ℂ × ℝ) M} {C : Set S} {P : ℂ → S}
    (h : F.HasCollar σ w δ R₀ f C P) (hf : F.IsFlatZero σ F.scale f) (hσ : σ * σ = 1) (hw : 0 < w)
    (hδ : 0 < δ) (hR₀ : 0 < R₀) {p : S} {t₀ : ℝ}
    (hs : ∀ᶠ s in 𝓝[>] 0, (p, t₀ + σ * s) ∈ F.page.source)
    (hl : Tendsto (fun s => F.page (p, t₀ + σ * s)) (𝓝[>] 0) (𝓝 (f 0))) : p ∈ C := by
  have h0 : (0 : ℂ × ℝ) ∈ f.source := by simp [hf.source_eq]
  have h1 := hl.eventually (f.open_target.mem_nhds (f.map_source h0))
  obtain ⟨η, hη, h2⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (hs.and h1)
  have h3 : Tendsto (fun s => f.symm (F.page (p, t₀ + σ * s))) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (f.continuousAt_symm (f.map_source h0)).tendsto.comp hl
    rwa [f.left_inv h0] at h3
  set q := fun s => f.symm (F.page (p, t₀ + σ * s)) with hq
  have h4 (s : ℝ) (hs : s ∈ Ioo 0 η) : ∃ k : ℝ, 0 < k ∧
      HasDerivAt (fun s => (q s).2) (-k * (q s).2) s :=
    F.exists_hasDerivAt_snd hσ hf (h2 hs).1 (h2 hs).2
  have h5 : AntitoneOn (fun s => (q s).2 ^ 2) (Ioo 0 η) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 η) (fun s hs => ?_) (fun s hs => ?_)
      fun s hs => ?_
    · obtain ⟨k, hk, h⟩ := h4 s hs
      exact (h.fun_pow 2).continuousAt.continuousWithinAt
    · obtain ⟨k, hk, h⟩ := h4 s (interior_subset hs)
      exact (h.fun_pow 2).differentiableAt.differentiableWithinAt
    · obtain ⟨k, hk, h⟩ := h4 s (interior_subset hs)
      rw [(h.fun_pow 2).deriv]
      have h5 := mul_nonneg hk.le (sq_nonneg (q s).2)
      norm_num
      nlinarith
  have h6 (s : ℝ) (hs : s ∈ Ioo 0 η) : (q s).2 = 0 := by
    have h6 : Tendsto (fun s => (q s).2 ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_snd.tendsto (0 : ℂ × ℝ)).comp h3).pow 2
    have h7 : (q s).2 ^ 2 ≤ 0 := ge_of_tendsto h6 <| by
      filter_upwards [Ioo_mem_nhdsGT hs.1] with r hr
      exact h5 ⟨hr.1, hr.2.trans hs.2⟩ hs hr.2.le
    exact pow_eq_zero_iff two_ne_zero |>.1 (h7.antisymm (sq_nonneg _))
  obtain ⟨s, hs, hR⟩ : ∃ s ∈ Ioo 0 η, ‖(q s).1‖ < R₀ := by
    have h7 : Tendsto (fun s => ‖(q s).1‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_fst.tendsto (0 : ℂ × ℝ)).comp h3).norm
    exact ((eventually_mem_set.2 (Ioo_mem_nhdsGT hη)).and
      (h7.eventually (gt_mem_nhds hR₀))).exists
  have h7 : f (q s) = F.page (p, t₀ + σ * s) := f.right_inv (h2 hs).2
  have h8 : (q s).1 ≠ 0 := fun h8 => by
    obtain ⟨k, hk, h9⟩ := F.vector_page _ (h2 hs).1
    have h10 : q s = 0 := Prod.ext h8 (h6 s hs)
    rw [← h7, h10, hf.field_zero, ← F.coord_symm_apply, map_zero] at h9
    have h11 := F.isSmoothChart_page.mdifferentiable.mfderiv_injective (h2 hs).1
      (((smul_eq_zero_iff_right hk.ne').1 h9.symm).trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd h11)
  have h9 : flatPoint σ F.scale w ‖(q s).1‖ ((w / (2 * π) * arg (q s).1 : ℝ) : ℂ) = q s := by
    refine Prod.ext ?_ ?_
    · have h9 : 2 * π * (w / (2 * π) * arg (q s).1) / w = arg (q s).1 := by field_simp
      simp only [flatPoint, ofReal_re]
      rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, ← ofReal_div, h9, norm_mul_exp_arg_mul_I]
    · rw [h6 s hs]
      simp only [flatPoint, ofReal_im, mul_zero, zero_div]
  obtain ⟨-, t, ht, h10⟩ := h.exists_page_eq ((w / (2 * π) * arg (q s).1 : ℝ) : ℂ) ‖(q s).1‖
    (norm_pos_iff.2 h8) hR.le (by rw [ofReal_im, abs_zero]; positivity)
  rw [h9, h7] at h10
  have h11 : P _ = p := congrArg Prod.fst (F.page.injOn ht (h2 hs).1 h10)
  exact h11 ▸ (h.isCollar.mem_iff _ (by rwa [ofReal_im, abs_zero])).2 (ofReal_im _)

/-- The curves do not meet the disc about the basepoint. -/
private theorem notMem_image_symm (hD : IsPlugDiagram a b c T) {j : Fin g ⊕ Fin g} {p : S}
    (hp : p ∈ range (Sum.elim a b j)) : p ∉ c.symm '' closedBall 0 2 := by
  cases j
  exacts [disjoint_left.1 (hD.disjoint_lower _) hp, disjoint_left.1 (hD.disjoint_upper _) hp]

/-- The lines of a curve begin or end at its zero. -/
private theorem tendsto_page (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T)
    (j : Fin g ⊕ Fin g) {p : S} (hp : p ∈ range (Sum.elim a b j)) :
    (∀ᶠ s in 𝓝[>] 0, (p, (3 - zeroSign j) / 2 + zeroSign j * s) ∈ F.page.source) ∧
      Tendsto (fun s => F.page (p, (3 - zeroSign j) / 2 + zeroSign j * s)) (𝓝[>] 0)
        (𝓝 (Sum.elim F.lower F.upper j 0)) := by
  have h1 : p ∉ ({c.symm 0} : Set S) := fun h =>
    notMem_image_symm hD hp ⟨0, by simp, (mem_singleton_iff.1 h).symm⟩
  cases j with
  | inl i =>
    have h2 (s : ℝ) : (3 - zeroSign (.inl i)) / 2 + zeroSign (.inl i) * s = 1 + s := by
      simp only [zeroSign, Sum.elim_inl]
      ring
    have h3 : Tendsto (fun s : ℝ => 1 + s) (𝓝[>] 0) (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Continuous fun s : ℝ => 1 + s := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
    simp only [h2]
    refine ⟨?_, (F.tendsto_lower i p hp).comp h3⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    rw [F.page_source]
    exact ⟨h1, ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun h => by linarith [hs.1],
      fun h => by linarith [hs.2]⟩
  | inr i =>
    have h2 (s : ℝ) : (3 - zeroSign (.inr i)) / 2 + zeroSign (.inr i) * s = 2 - s := by
      simp only [zeroSign, Sum.elim_inr]
      ring
    have h3 : Tendsto (fun s : ℝ => 2 - s) (𝓝[>] 0) (𝓝[<] 2) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Continuous fun s : ℝ => 2 - s := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
    simp only [h2]
    refine ⟨?_, (F.tendsto_upper i p hp).comp h3⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    rw [F.page_source]
    exact ⟨h1, ⟨by linarith [hs.2], by linarith [hs.1]⟩, fun h => by linarith [hs.2],
      fun h => by linarith [hs.1]⟩

/-- The winding of a zero gives its time. -/
theorem winding_zero (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T)
    (j : Fin g ⊕ Fin g) : F.winding (Sum.elim F.lower F.upper j 0) =
      exp (2 * π / T * (((3 - zeroSign j) / 2 : ℝ) * I)) := by
  obtain ⟨p, hp⟩ : (range (Sum.elim a b j)).Nonempty := range_nonempty _
  obtain ⟨h1, h2⟩ := F.tendsto_page hD j hp
  have h0 : F.height p = 0 := F.height_eq_zero p fun h =>
    notMem_image_symm hD hp (image_mono (closedBall_subset_closedBall (by simp)) h)
  refine tendsto_nhds_unique ((F.contMDiff_winding.continuous.tendsto _).comp h2) ?_
  have h3 : Continuous fun s : ℝ =>
      exp (2 * π / T * (((3 - zeroSign j) / 2 + zeroSign j * s : ℝ) * I)) := by fun_prop
  have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [mul_zero, add_zero] at h4
  refine h4.congr' (h1.mono fun s hs => ?_)
  refine .symm ((F.winding_page _ hs).trans ?_)
  simp only [h0, ofReal_zero, zero_add]

/-- **The zeros of a field of the plug are different.** -/
theorem injective_zero (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T)
    (hw : 0 < w) (hδ : 0 < δ) (hR₀ : 0 < R₀) {P : Fin g ⊕ Fin g → ℂ → S}
    (hP : ∀ j, F.HasCollar (zeroSign j) w δ R₀ (Sum.elim F.lower F.upper j)
      (range (Sum.elim a b j)) (P j)) :
    Function.Injective fun j => Sum.elim F.lower F.upper j 0 := by
  intro j j' (h : Sum.elim F.lower F.upper j 0 = Sum.elim F.lower F.upper j' 0)
  have h2 (j : Fin g ⊕ Fin g) : zeroSign j * zeroSign j = 1 := by
    cases j <;> simp [zeroSign]
  obtain ⟨p, hp⟩ : (range (Sum.elim a b j')).Nonempty := range_nonempty _
  obtain ⟨h3, h4⟩ := F.tendsto_page hD j' hp
  have h5 := F.winding_zero hD j
  have h6 := F.winding_zero hD j'
  rw [h, h6] at h5
  have h7 : zeroSign j = zeroSign j' := by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h5
    have hT : 0 < T := by linarith [hD.lt]
    have h7 : zeroSign j - zeroSign j' = 2 * n * T := by
      have h7 := congrArg im hn
      simp only [← ofReal_ofNat, ← ofReal_intCast, ← ofReal_mul, ← ofReal_div, ← mul_assoc,
        add_im, im_ofReal_mul, I_im, mul_one] at h7
      field_simp at h7
      linarith
    have h8 : |zeroSign j - zeroSign j'| ≤ 2 := by cases j <;> cases j' <;> norm_num [zeroSign]
    rcases eq_or_ne n 0 with rfl | h9
    · simpa [sub_eq_zero] using h7
    · have h10 : (1 : ℝ) ≤ |(n : ℝ)| := mod_cast Int.one_le_abs h9
      rw [h7, abs_mul, abs_mul, abs_two, abs_of_pos hT] at h8
      nlinarith [hD.lt]
  have h8 : p ∈ range (Sum.elim a b j) := by
    rw [← h7, ← h] at h4
    rw [← h7] at h3
    exact (hP j).mem_of_tendsto (F.isFlatZero j) (h2 j) hw hδ hR₀ h3 h4
  cases j <;> cases j'
  · exact congrArg _ (by_contra fun hi =>
      disjoint_left.1 (hD.isCurveFamily_lower.disjoint hi) h8 hp)
  · norm_num [zeroSign] at h7
  · norm_num [zeroSign] at h7
  · exact congrArg _ (by_contra fun hi =>
      disjoint_left.1 (hD.isCurveFamily_upper.disjoint hi) h8 hp)

end PlugField

end SeibergWitten.HeegaardPlug
