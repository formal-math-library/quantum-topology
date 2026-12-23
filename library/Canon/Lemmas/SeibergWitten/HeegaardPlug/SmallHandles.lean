/-
Small handles are near the zeros of a field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TubeWinding

/-!
# Small handles

The handles of an aligned field lie in the flat balls about the zeros of a field of the plug. If the
scale `μ` is small, they are near the zeros. The zeros lie before and behind the pages, and so do
the points near them.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsFlat.target_subset`: the handles in the flat balls.
* `SeibergWitten.HeegaardPlug.AlignedField.eventually_target_subset`: small handles are near the
  zeros.
* `SeibergWitten.HeegaardPlug.AlignedField.eventually_winding`: the complex time near the zeros.
-/

open Complex Filter Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ B : ℝ}

/-- Small scales. -/
theorem eventually_sq_mul_lt (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ^ 2 * B ^ 3 < ε := by
  have h : ContinuousAt (fun μ : ℝ => μ ^ 2 * B ^ 3) 0 := by fun_prop
  refine (h.eventually_lt_const ?_).filter_mono nhdsWithin_le_nhds
  simpa using hε

/-- The centre of a flat ball is that of a handle. -/
theorem IsFlat.apply_zero {μ ρ : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (hN : N.IsFlat ρ f) (hB : 0 < B)
    (j : Fin g ⊕ Fin g) : f j 0 = N.handle j 0 := by
  obtain ⟨l, α, -, -, h⟩ := hN j
  have h0 : spacePoint 0 = 0 := by
    ext k
    fin_cases k <;> rfl
  have h1 := (h 0 (by rw [h0]; exact mem_ball_self hB)).2
  rw [h0, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_zero] at h1
  exact h1.symm

/-- The handles are near the centres of the flat balls. -/
theorem IsFlat.exists_apply_eq {μ ρ r : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (hN : N.IsFlat ρ f) (hr : 0 ≤ r)
    (hμ : μ ^ 2 * B ^ 3 < ρ ^ 2 * r ^ 3) (j : Fin g ⊕ Fin g) :
    ∃ l α : ℝ, 0 < l ∧ ∀ p : ℂ × ℝ, spacePoint p ∈ ball 0 B →
      (l * exp (α * I) * p.1, l * p.2) ∈ ball (0 : ℂ × ℝ) r ∧
        N.handle j (spacePoint p) = f j (l * exp (α * I) * p.1, l * p.2) := by
  obtain ⟨l, α, hl, hlμ, h4⟩ := hN j
  refine ⟨l, α, hl, fun q hqB => ⟨?_, (h4 q hqB).2⟩⟩
  have h7 : l * B < r := by
    refine lt_of_pow_lt_pow_left₀ 3 hr (lt_of_mul_lt_mul_left ?_ (sq_nonneg ρ))
    rwa [mul_pow, ← mul_assoc, hlμ]
  have h8 : l * ‖spacePoint q‖ < r :=
    (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hqB) hl).trans h7
  have h9 := norm_spacePoint_sq q
  rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff, norm_mul, norm_mul, norm_exp_ofReal_mul_I,
    mul_one, norm_real, norm_mul, Real.norm_of_nonneg hl.le]
  exact ⟨(mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by linarith [sq_nonneg q.2])) hl.le).trans_lt h8, (mul_le_mul_of_nonneg_left
    (abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖q.1‖]) (norm_nonneg _)) hl.le).trans_lt h8⟩

/-- The handles are in small balls about the centres of the flat balls. -/
theorem IsFlat.target_subset {μ ρ r : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (hN : N.IsFlat ρ f) (hr : 0 ≤ r)
    (hμ : μ ^ 2 * B ^ 3 < ρ ^ 2 * r ^ 3) (j : Fin g ⊕ Fin g) :
    (N.handle j).target ⊆ f j '' ball 0 r := by
  intro x hx
  obtain ⟨l, α, -, h⟩ := hN.exists_apply_eq hr hμ j
  obtain ⟨q, hq⟩ := exists_spacePoint ((N.handle j).symm x)
  obtain ⟨h1, h2⟩ := h q (by
    rw [hq, ← (N.isScaled j).source_eq]
    exact (N.handle j).map_target hx)
  exact ⟨_, h1, by rw [← h2, hq, (N.handle j).right_inv hx]⟩

/-- **Small handles** are near the zeros. -/
theorem eventually_target_subset {ρ : ℝ} (hρ : 0 < ρ)
    {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (hf : ∀ j, 0 ∈ (f j).source) {O : Set M}
    (hO : ∀ i, O ∈ 𝓝 (F.lower i 0) ∧ O ∈ 𝓝 (F.upper i 0)) :
    ∀ᶠ μ in 𝓝[>] 0, ∀ N : AlignedField F A H P ν ε δ μ B, N.IsFlat ρ f →
      ∀ j, (N.handle j).target ⊆ O := by
  have h1 : ∀ᶠ q in 𝓝 (0 : ℂ × ℝ), ∀ j,
      f j 0 = Sum.elim (fun i => F.lower i 0) (fun i => F.upper i 0) j → f j q ∈ O := by
    refine eventually_all.2 fun j => ?_
    by_cases h : f j 0 = Sum.elim (fun i => F.lower i 0) (fun i => F.upper i 0) j
    · have h2 : O ∈ 𝓝 (f j 0) := by
        rw [h]
        exact j.rec (fun i => (hO i).1) fun i => (hO i).2
      filter_upwards [((f j).continuousAt (hf j)).eventually h2] with q hq _ using hq
    · exact .of_forall fun q hq => absurd hq h
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [eventually_sq_mul_lt B (show 0 < ρ ^ 2 * r ^ 3 by positivity)]
    with μ hμ N hN j x hx
  have hB : 0 < B := (norm_nonneg _).trans_lt
    (mem_ball_zero_iff.1 ((N.isScaled j).source_eq ▸ (N.handle j).map_target hx))
  obtain ⟨q, hq, rfl⟩ := hN.target_subset hr.le hμ j hx
  exact h2 q hq j ((hN.apply_zero hB j).trans (N.handle_zero j))

/-- The complex time near the zeros. -/
theorem eventually_winding [T2Space M] [CompactSpace M] (hD : IsPlugDiagram a b c T) (hε : 0 < ε)
    (i : Fin g) :
    ∀ x ∈ ({F.lower i 0, F.upper i 0} : Set M), ∀ᶠ x in 𝓝 x, 1 / 2 < ‖F.winding x‖ ∧
      ∀ z : ℂ, F.winding x = exp (2 * π / T * z) → z.im ∉ Icc (1 + ε) (2 - ε) := by
  have hT := hD.lt
  have hW := F.contMDiff_winding.continuous
  have key {p : M} {q : S} {l : Filter ℝ} [l.NeBot] {τ : ℝ} (hl : l ≤ 𝓝 τ)
      (hp : Tendsto (fun t => F.page (q, t)) l (𝓝 p)) (hph : p ∈ F.handles)
      (hq : Disjoint {q} (c.symm '' closedBall 0 2)) (hs : ∀ᶠ t in l, (q, t) ∈ F.page.source)
      (hτ : τ ∈ Icc 1 2) (hτε : τ ∉ Icc (1 + ε) (2 - ε)) :
      ∀ᶠ x in 𝓝 p, 1 / 2 < ‖F.winding x‖ ∧
        ∀ z : ℂ, F.winding x = exp (2 * π / T * z) → z.im ∉ Icc (1 + ε) (2 - ε) := by
    have h0 : F.height q = 0 := F.height_eq_zero q fun h => disjoint_left.1 hq rfl
      (image_mono (closedBall_subset_closedBall one_le_two) h)
    have hc : Continuous fun t : ℝ => exp (2 * π / T * ((0 : ℝ) + t * I)) := by fun_prop
    have h1 : F.winding p = exp (2 * π / T * ((0 : ℝ) + τ * I)) :=
      tendsto_nhds_unique ((hW.tendsto p).comp hp) (((hc.tendsto τ).mono_left hl).congr'
        (hs.mono fun t ht => by rw [Function.comp_apply, F.winding_page _ ht, h0]))
    have h2 : p ∉ F.slab (1 + ε) (2 - ε) := fun h => by
      obtain ⟨h', t', ht', h3⟩ := F.exists_winding_eq (by linarith) h (h1 ▸ exp_ne_zero _)
      have h4 := eq_of_exp_eq (by linarith) (abs_lt.2 ⟨by linarith [ht'.2, hτ.1],
        by linarith [ht'.1, hτ.2]⟩) (h1.symm.trans h3)
      exact hτε (h4 ▸ ht')
    have h3 : 1 / 2 < ‖F.winding p‖ := by
      rw [F.norm_winding_of_mem_handles hph]
      norm_num
    filter_upwards [hW.norm.continuousAt.eventually_const_lt h3,
      (F.isCompact_slab _ _).isClosed.isOpen_compl.mem_nhds h2] with x hx hx'
    refine ⟨hx, fun z hz hzI => hx' (F.mem_slab (h := z.re) hzI ?_)⟩
    rw [hz, re_add_im]
  have h0 {f : OpenPartialHomeomorph (ℂ × ℝ) M} {r : ℝ} (hf : F.IsFlatZero r F.scale f) :
      f 0 ∈ f.target := f.map_source (by simp [hf.source_eq])
  have h1 : c.symm 0 ∈ c.symm '' closedBall 0 2 :=
    mem_image_of_mem _ (mem_closedBall_self zero_le_two)
  rintro _ (rfl | rfl)
  · refine key nhdsWithin_le_nhds (F.tendsto_lower i _ (mem_range_self 1))
      (F.balls_subset i (.inl (h0 (F.isFlatZero_lower i))))
      ((hD.disjoint_lower i).mono_left (singleton_subset_iff.2 (mem_range_self 1))) ?_
      ⟨le_rfl, one_le_two⟩ fun h => by linarith [h.1]
    filter_upwards [Ioo_mem_nhdsGT one_lt_two] with t ht
    rw [F.page_source]
    exact ⟨fun h => disjoint_left.1 (hD.disjoint_lower i) (mem_range_self 1)
      ((show a i 1 = _ from h) ▸ h1), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun h => absurd ht.1 (not_lt.2 h), fun h => absurd ht.2 (not_lt.2 h)⟩
  · refine key nhdsWithin_le_nhds (F.tendsto_upper i _ (mem_range_self 1))
      (F.balls_subset i (.inr (h0 (F.isFlatZero_upper i))))
      ((hD.disjoint_upper i).mono_left (singleton_subset_iff.2 (mem_range_self 1))) ?_
      ⟨one_le_two, le_rfl⟩ fun h => by linarith [h.2]
    filter_upwards [Ioo_mem_nhdsLT one_lt_two] with t ht
    rw [F.page_source]
    exact ⟨fun h => disjoint_left.1 (hD.disjoint_upper i) (mem_range_self 1)
      ((show b i 1 = _ from h) ▸ h1), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun h => absurd ht.1 (not_lt.2 h), fun h => absurd ht.2 (not_lt.2 h)⟩

end SeibergWitten.HeegaardPlug.AlignedField
