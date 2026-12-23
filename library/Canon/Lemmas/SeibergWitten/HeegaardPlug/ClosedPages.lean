/-
Closed pages of a manifold with a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSequence

/-!
# Closed pages

The points of the closed pages that do not lie on the short orbit lie on the lines through the
Heegaard surface, or on those outside the plug, at the time of their page.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.isCompact_slab`,
  `SeibergWitten.HeegaardPlug.PlugField.isCompact_screen`: compact sets.
* `SeibergWitten.HeegaardPlug.PlugField.exists_page_eq`,
  `SeibergWitten.HeegaardPlug.PlugField.exists_back_eq`: the points of the closed pages.
* `SeibergWitten.HeegaardPlug.PlugField.exists_height_le`: the heights are bounded above.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The exponential of the complex time determines the time up to multiples of `T`. -/
theorem eq_of_exp_eq {T : ℝ} (hT : 0 < T) {h h' t t' : ℝ} (ht : |t - t'| < T)
    (he : exp (2 * π / T * (h + t * I)) = exp (2 * π / T * (h' + t' * I))) : t = t' := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
  have h1 := congrArg im hn
  have h2 (h t : ℝ) : (2 * π / T * (h + t * I) : ℂ).im = 2 * π / T * t := by
    have h3 : (2 * π / T * (h + t * I) : ℂ) =
        ((2 * π / T * h : ℝ) : ℂ) + (2 * π / T * t : ℝ) * I := by
      push_cast
      ring
    rw [h3]
    simp
  have h4 : (n * (2 * π * I) : ℂ).im = n * (2 * π) := by simp
  rw [add_im, h2, h2, h4] at h1
  have h5 : t - t' = n * T := by
    field_simp at h1
    nlinarith [Real.pi_pos]
  rw [h5, abs_mul, abs_of_pos hT, mul_lt_iff_lt_one_left hT, ← Int.cast_abs] at ht
  have h6 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ht)
  rw [h6, Int.cast_zero, zero_mul, sub_eq_zero] at h5
  exact h5

namespace PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L)

/-- The values of the exponential of the complex time are bounded. -/
theorem exists_norm_winding_le : ∃ R, ∀ x, ‖F.winding x‖ ≤ R := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    F.contMDiff_winding.continuous.continuousOn
  exact ⟨R, fun x => hR x trivial⟩

/-- The closed pages between two times form a compact set. -/
theorem isCompact_slab (s t : ℝ) : IsCompact (F.slab s t) := by
  obtain ⟨R, hR⟩ := F.exists_norm_winding_le
  have h1 : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) * exp (2 * π / T * (p.2 * I))) ''
      Icc 0 R ×ˢ Icc s t) := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have h2 : F.slab s t = F.winding ⁻¹' ((fun p : ℝ × ℝ => (p.1 : ℂ) *
      exp (2 * π / T * (p.2 * I))) '' Icc 0 R ×ˢ Icc s t) := by
    ext x
    simp only [slab, mem_iUnion₂, slice]
    constructor
    · rintro ⟨t', ht', r, hr, h⟩
      refine ⟨(r, t'), ⟨⟨hr, ?_⟩, ht'⟩, h.symm⟩
      have h3 := hR x
      have h4 : (2 * π / T * (t' * I) : ℂ) = ((2 * π / T * t' : ℝ) : ℂ) * I := by
        push_cast
        ring
      rwa [h, norm_mul, h4, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr] at h3
    · rintro ⟨p, hp, h⟩
      exact ⟨p.2, hp.2, p.1, hp.1.1, h.symm⟩
  rw [h2]
  exact (h1.isClosed.preimage F.contMDiff_winding.continuous).isCompact

/-- The screen is compact. -/
theorem isCompact_screen : IsCompact F.screen := by
  refine ((F.isCompact_slab _ _).union (F.isCompact_slab _ _)).union ?_
  have hr := F.short.radius_pos
  have h1 : F.short '' {p | ‖p.2‖ ≤ F.short.radius / 2} =
      F.short '' Icc 0 F.short.period ×ˢ Metric.closedBall 0 (F.short.radius / 2) := by
    refine subset_antisymm ?_ (image_mono fun p hp => mem_closedBall_zero_iff.1 hp.2)
    rintro _ ⟨p, hp : ‖p.2‖ ≤ _, rfl⟩
    have hp' : ‖p.2‖ < F.short.radius := hp.trans_lt (by linarith)
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico F.short.period_pos p.1 0
    refine ⟨(p.1 + k • F.short.period, p.2), ⟨⟨hk.1, by simpa using hk.2.le⟩,
      mem_closedBall_zero_iff.2 hp⟩, ?_⟩
    refine (F.short.eq_iff (p.1 + k • F.short.period, p.2) p hp' hp').2 ⟨rfl, -k, ?_⟩
    simp
  rw [h1]
  refine (isCompact_Icc.prod (isCompact_closedBall 0 _)).image_of_continuousOn
    (F.short.contMDiffOn.continuousOn.mono fun p hp => ?_)
  exact (mem_closedBall_zero_iff.1 hp.2).trans_lt (by linarith)

omit [CompactSpace M] in
/-- Points with a complex time between two times lie on the closed pages between them. -/
theorem mem_slab {s t h t' : ℝ} (ht : t' ∈ Icc s t) {x : M}
    (hx : F.winding x = exp (2 * π / T * (h + t' * I))) : x ∈ F.slab s t := by
  refine mem_iUnion₂.2 ⟨t', ht, Real.exp (2 * π / T * h), (Real.exp_pos _).le, ?_⟩
  rw [hx, ofReal_exp, ← exp_add]
  congr 1
  push_cast
  ring

omit [CompactSpace M] in
/-- A point of a closed page off the short orbit has a complex time. -/
theorem exists_winding_eq (hT : 0 < T) {s t : ℝ} {x : M} (hx : x ∈ F.slab s t)
    (h0 : F.winding x ≠ 0) :
    ∃ h : ℝ, ∃ t' ∈ Icc s t, F.winding x = exp (2 * π / T * (h + t' * I)) := by
  obtain ⟨t', ht', r, hr, h⟩ := mem_iUnion₂.1 hx
  have hr0 : 0 < r := hr.lt_of_ne fun h1 => h0 (by simp [h, ← h1])
  refine ⟨T / (2 * π) * Real.log r, t', ht', ?_⟩
  have h1 : (2 * π / T * ((T / (2 * π) * Real.log r : ℝ) + t' * I) : ℂ) =
      (Real.log r : ℝ) + 2 * π / T * (t' * I) := by
    have h2 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    push_cast
    field_simp
  rw [h, h1, exp_add, ← ofReal_exp, Real.exp_log hr0]

omit [CompactSpace M] in
/-- The points of the closed pages off the short orbit, at times between `1` and `2`, lie on the
lines through the surface. -/
theorem exists_page_eq (hT : 6 < T) {s t : ℝ} (hs : 1 < s) (ht : t < 2) {x : M}
    (hx : x ∈ F.slab s t) (h0 : F.winding x ≠ 0) :
    ∃ q ∈ F.page.source, q.2 ∈ Icc s t ∧ F.page q = x := by
  obtain ⟨h, t', ht', he⟩ := F.exists_winding_eq (by linarith) hx h0
  have h1 : x ∈ F.page.target := F.mem_page x (h + t' * I)
    (by
      rw [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
      exact ⟨hs.trans_le ht'.1, ht'.2.trans_lt ht⟩) he
  have h2 := F.page.map_target h1
  refine ⟨_, h2, ?_, F.page.right_inv h1⟩
  have h3 := F.winding_page _ h2
  rw [F.page.right_inv h1, he] at h3
  have h4 : (F.page.symm x).2 ∈ Ioo (3 / 4 : ℝ) (9 / 4) := (F.page_source ▸ h2).2.1
  rwa [← eq_of_exp_eq (by linarith) (abs_lt.2 ⟨?_, ?_⟩) h3]
  · linarith [h4.2, ht'.1]
  · linarith [h4.1, ht'.2]

omit [CompactSpace M] in
/-- The points of the closed pages off the short orbit, at times between `5 / 2` and `T + 1 / 2`,
lie on the lines outside the plug. -/
theorem exists_back_eq (hT : 6 < T) {s t : ℝ} (hs : 5 / 2 < s) (ht : t < T + 1 / 2) {x : M}
    (hx : x ∈ F.slab s t) (h0 : F.winding x ≠ 0) :
    ∃ q ∈ F.back.source, q.2 ∈ Icc s t ∧ F.back q = x := by
  obtain ⟨h, t', ht', he⟩ := F.exists_winding_eq (by linarith) hx h0
  have h1 : x ∈ F.back.target := F.mem_back x (h + t' * I)
    (by
      rw [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
      exact ⟨hs.trans_le ht'.1, ht'.2.trans_lt ht⟩) he
  have h2 := F.back.map_target h1
  refine ⟨_, h2, ?_, F.back.right_inv h1⟩
  have h3 := F.winding_back _ h2
  rw [F.back.right_inv h1, he] at h3
  have h4 : (F.back.symm x).2 ∈ Ioo (1 / 2 : ℝ) (T + 1 / 2) := (F.back_source ▸ h2).1
  rwa [← eq_of_exp_eq (by linarith) (abs_lt.2 ⟨?_, ?_⟩) h3]
  · linarith [h4.2, ht'.1]
  · linarith [h4.1, ht'.2]

/-- The heights are bounded above. -/
theorem exists_height_le (hT : 0 < T) : ∃ H, (∀ q ∈ F.page.source, F.height q.1 ≤ H) ∧
    ∀ q ∈ F.back.source, F.backHeight q.1 ≤ H := by
  obtain ⟨R, hR⟩ := F.exists_norm_winding_le
  have h1 (h t : ℝ) (x : M) (hx : F.winding x = exp (2 * π / T * (h + t * I))) :
      h ≤ T / (2 * π) * R := by
    have h2 : (2 * π / T * (h + t * I) : ℂ) =
        ((2 * π / T * h : ℝ) : ℂ) + (2 * π / T * t : ℝ) * I := by
      push_cast
      ring
    have h3 := hR x
    rw [hx, h2, exp_add, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_exp_ofReal] at h3
    have h4 := (Real.add_one_le_exp (2 * π / T * h)).trans h3
    have h5 : h = T / (2 * π) * (2 * π / T * h) := by
      field_simp
    rw [h5]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨_, fun q hq => h1 _ _ _ (F.winding_page q hq), fun q hq => h1 _ _ _ (F.winding_back q hq)⟩

end PlugField

end SeibergWitten.HeegaardPlug
