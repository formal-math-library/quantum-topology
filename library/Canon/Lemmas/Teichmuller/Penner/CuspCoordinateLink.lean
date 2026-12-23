/-
The cusp coordinates of decorated Teichmüller space and the cusp charts of a punctured surface.
-/
import Canon.Lemmas.Teichmuller.Penner.Cusp
import Canon.Lemmas.Teichmuller.Penner.IsometryPlane
import Canon.Lemmas.Teichmuller.Penner.MetricClass
import Canon.Teichmuller.Decorated

/-!
# Cusp coordinates and cusp charts

For a finite-area metric on a punctured surface a matrix is a cusp coordinate at a puncture in the
sense of decorated Teichmüller space exactly when it is a cusp chart there.

* `Teichmuller.IsCuspCoordinate.isCuspChart`, `Teichmuller.IsCuspChart.isCuspCoordinate`.
* `Teichmuller.mem_liftedHorocycle_iff`: the horocycle in heights.
-/

open UpperHalfPlane Topology MeasureTheory Set Filter
open scoped MatrixGroups

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {Δ : Subgroup SL(2, ℝ)}
  {p : ℍ → S} {ι : S → Sbar}

/-- The translation matrix adds to the point. -/
theorem trans_smul_eq_vadd (b : ℝ) (z : ℍ) : trans b • z = b +ᵥ z :=
  UpperHalfPlane.ext (by rw [trans_smul_coe, UpperHalfPlane.coe_vadd, add_comm])

/-- A point is on a lifted horocycle when it has the height of the horocycle. -/
theorem mem_liftedHorocycle_iff {g : SL(2, ℝ)} {h : ℝ} {u : ℍ} :
    u ∈ liftedHorocycle g h ↔ (g⁻¹ • u).im = 1 / h := by
  refine ⟨?_, fun hu => ⟨g⁻¹ • u, hu, smul_inv_smul _ _⟩⟩
  rintro ⟨z, hz, rfl⟩
  rwa [inv_smul_smul]

/-- A cusp chart followed by a translation is a cusp chart. -/
theorem IsCuspChart.comp_trans {q : ℍ → Sbar} {v : Sbar} {c c' : SL(2, ℝ)}
    (hc : IsCuspChart Δ q v c) {b : ℝ} (h : ∀ w : ℍ, c' • w = c • trans b • w) :
    IsCuspChart Δ q v c' where
  exists_trans := by
    obtain ⟨γ, hγ, e⟩ := hc.exists_trans
    refine ⟨γ, hγ, fun w => ?_⟩
    rw [h, h, e, ← mul_smul (trans 1), ← mul_smul (trans b), ← trans_add, ← trans_add, add_comm]
  exists_height := by
    obtain ⟨Y, hY, e⟩ := hc.exists_height
    refine ⟨Y, hY, fun γ hγ w w' hw hw' he => ?_⟩
    rw [h, h] at he
    obtain ⟨m, hm⟩ := e γ hγ _ _ (by rwa [trans_smul_im]) (by rwa [trans_smul_im]) he
    refine ⟨m, fun u => ?_⟩
    rw [h, h, hm, ← mul_smul (trans m), ← mul_smul (trans b), ← trans_add, ← trans_add, add_comm]
  tendsto_atImInfty := by
    simp only [h]
    refine hc.tendsto_atImInfty.comp (atImInfty_basis.tendsto_right_iff.2 fun A _ => ?_)
    exact (atImInfty_mem _).2 ⟨A, fun w hw => show A ≤ (trans b • w).im by rwa [trans_smul_im]⟩
  image_mem_nhdsWithin := fun Y => by
    refine mem_of_superset (hc.image_mem_nhdsWithin Y) (image_mono fun u hu => ?_)
    have e : c'⁻¹ • u = trans (-b) • c⁻¹ • u := by
      rw [inv_smul_eq_iff, h, ← mul_smul (trans b), ← trans_add, add_neg_cancel, trans_zero,
        one_smul, smul_inv_smul]
    show Y < (c'⁻¹ • u).im
    rwa [e, trans_smul_im]

/-- A cusp chart at a puncture is a cusp coordinate there. -/
theorem IsCuspChart.isCuspCoordinate (hp : IsUniformization Δ p) {q : Puncture ι} {c : SL(2, ℝ)}
    (hc : IsCuspChart Δ (ι ∘ p) q.1 c) : IsCuspCoordinate ι p q c := by
  refine ⟨hc.tendsto_atImInfty, fun z => ?_, fun t ht => ?_⟩
  · obtain ⟨γ, hγ, h⟩ := hc.exists_trans
    rw [← trans_smul_eq_vadd, ← h, hp.apply_smul hγ]
  · by_contra hcon
    push Not at hcon
    obtain ⟨Y, hY, h⟩ := hc.exists_height
    let w : ℍ := ⟨⟨0, Y + 1⟩, show 0 < Y + 1 by linarith⟩
    have hw : Y < w.im := lt_add_one Y
    have e := hcon w
    rw [← trans_smul_eq_vadd] at e
    obtain ⟨γ, hγ, hγw⟩ := (hp.2.2.2 _ _).1 e.symm
    obtain ⟨m, hm⟩ := h γ hγ w (trans t • w) hw (by rwa [trans_smul_im]) hγw
    have h2 := congrArg UpperHalfPlane.re ((smul_left_cancel_iff c).1 ((hm w).symm.trans hγw))
    rw [trans_smul_re, trans_smul_re] at h2
    have h3 : (m : ℝ) = t := by linarith
    have h4 : (0 : ℤ) < m := by exact_mod_cast h3 ▸ ht.1
    have h5 : (m : ℤ) < 1 := by exact_mod_cast h3 ▸ ht.2
    omega

/-- A cusp coordinate of a finite-area metric at a puncture is a cusp chart there. -/
theorem IsCuspCoordinate.isCuspChart {g n : ℕ} (hp : IsUniformization Δ p)
    (hι : Surface.IsPuncturedSurface ι g n) (hpA : IsFiniteAreaUniformization p) {q : Puncture ι}
    {c : SL(2, ℝ)} (hc : IsCuspCoordinate ι p q c) : IsCuspChart Δ (ι ∘ p) q.1 c := by
  obtain ⟨htend, hper, hmin⟩ := hc
  obtain ⟨D, hDm, hDs, hDf⟩ := hpA.exists_measurableSet
  obtain ⟨c₀, hc₀⟩ := hp.exists_isCuspChart hι hDm hDs hDf q.2
  have hfib := hp.exists_smul_of_comp_eq hι.2.1.injective
  have hv : ∀ u, (ι ∘ p) u ≠ q.1 := comp_ne_of_notMem_range q.2
  -- the high horoballs of `c` lie in one translate of a horoball of `c₀`
  obtain ⟨Y₀, hY₀, hsub⟩ := hc₀.exists_subset_horoball
  have hall : ∀ Y, ∃ A : ℝ, 0 ≤ A ∧ ∀ u ∈ cuspHoroball c A,
      ∃ γ ∈ Δ, u ∈ cuspHoroball (γ * c₀) Y := fun Y => by
    obtain ⟨A, hA⟩ := (atImInfty_mem _).1
      (htend (hc₀.exists_forall_mem_translate hv hfib Y))
    refine ⟨max A 0, le_max_right _ _, fun u hu => ?_⟩
    exact hA (c⁻¹ • u) ((le_max_left A 0).trans hu.le) u (by simp)
  obtain ⟨A, hA0, hA⟩ := hall Y₀
  let w : ℍ := ⟨⟨0, A + 1⟩, show 0 < A + 1 by linarith⟩
  obtain ⟨γ, hγ, hwγ⟩ := hA _ (smul_mem_cuspHoroball.2 (show A < w.im from lt_add_one A))
  have hd := hc₀.translate (fun _ hδ u => hp.comp_smul hδ u) hγ
  have hin : ∀ u ∈ cuspHoroball c A, u ∈ cuspHoroball (γ * c₀) Y₀ := fun u hu =>
    hsub Y₀ le_rfl _ (isPreconnected_cuspHoroball c hA0) hA γ hγ
      ⟨_, smul_mem_cuspHoroball.2 (show A < w.im from lt_add_one A), hwγ⟩ hA hu
  set d := γ * c₀
  set M := d⁻¹ * c with hM
  obtain ⟨Y₂, hY₂, hh⟩ := hd.exists_height
  obtain ⟨A₂, hA₂0, hA₂⟩ := hall (max Y₀ Y₂)
  have hhigh : ∀ w : ℍ, max A A₂ < w.im → Y₂ < (M • w).im := fun w hw => by
    have hw' := max_lt_iff.1 hw
    obtain ⟨δ, hδ, hwδ⟩ := hA₂ _ (smul_mem_cuspHoroball.2 hw'.2)
    have h1 := hsub (max Y₀ Y₂) (le_max_left _ _) {c • w} isPreconnected_singleton
      (by rintro u rfl; exact ⟨γ, hγ, hin _ (smul_mem_cuspHoroball.2 hw'.1)⟩) γ hγ
      ⟨_, rfl, hin _ (smul_mem_cuspHoroball.2 hw'.1)⟩
      (by rintro u rfl; exact ⟨δ, hδ, hwδ⟩) rfl
    rw [hM, mul_smul d⁻¹ c]
    exact (le_max_right _ _).trans_lt h1
  have hlow : M 1 0 = 0 := lower_left_eq_zero_of_forall_im hY₂ hhigh
  have hdet := sl2_det M
  rw [hlow, mul_zero, sub_zero] at hdet
  have h00 : M 0 0 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  set a := M 0 0 ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hMt : ∀ (t : ℝ) (w : ℍ), M • trans t • w = trans (a * t) • M • w := fun t w => by
    apply UpperHalfPlane.ext
    rw [trans_smul_coe, smul_coe_of_lower_left_eq_zero hlow, smul_coe_of_lower_left_eq_zero hlow,
      trans_smul_coe, ha]
    push_cast
    ring
  have hcM : ∀ w : ℍ, c • w = d • M • w := fun w => by
    rw [hM, mul_smul d⁻¹ c, smul_inv_smul]
  let w' : ℍ := ⟨⟨0, max A A₂ + 1⟩, show 0 < max A A₂ + 1 by linarith [le_max_left A A₂]⟩
  have hw' : max A A₂ < w'.im := lt_add_one _
  -- the translation by one has an integral length in the chart
  obtain ⟨m, hm⟩ : ∃ m : ℤ, a = m := by
    have hp1 := (hper w').symm
    rw [← trans_smul_eq_vadd, hcM, hcM (trans 1 • w'), hMt, mul_one] at hp1
    obtain ⟨δ, hδ, hδw⟩ := (hp.2.2.2 _ _).1 hp1
    obtain ⟨m, hm⟩ := hh δ hδ _ _ (hhigh w' hw') (by rw [trans_smul_im]; exact hhigh w' hw') hδw
    refine ⟨m, ?_⟩
    have h2 := congrArg UpperHalfPlane.re
      ((smul_left_cancel_iff d).1 (hδw.symm.trans (hm (M • w'))))
    rw [trans_smul_re, trans_smul_re] at h2
    linarith
  -- and this length is one, as no shorter translation is a symmetry
  have ha1 : a = 1 := by
    have hm0 : (0 : ℤ) < m := by exact_mod_cast hm ▸ ha0
    by_contra h1
    have hm1 : (1 : ℤ) < m := lt_of_le_of_ne hm0 fun h => h1 (by rw [hm, ← h, Int.cast_one])
    obtain ⟨z, hz⟩ := hmin a⁻¹ ⟨inv_pos.2 ha0, inv_lt_one_of_one_lt₀
      (by rw [hm]; exact_mod_cast hm1)⟩
    obtain ⟨δ, hδ, hδt⟩ := hd.exists_trans
    refine hz ?_
    rw [← trans_smul_eq_vadd, hcM, hMt, mul_inv_cancel₀ ha0.ne', ← hδt, hp.apply_smul hδ, ← hcM]
  refine hd.comp_trans (b := M 0 0 * M 0 1) fun u => ?_
  rw [hcM]
  congr 1
  apply UpperHalfPlane.ext
  rw [smul_coe_of_lower_left_eq_zero hlow, trans_smul_coe, ← ha, ha1]
  simp

end Teichmuller
