/-
The points of a manifold with a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatShells

/-!
# The points of a manifold with a plug

Off the short orbit each point has a complex time. So it lies outside the plug or on a page, or its
time is near those of the zeros. In the last case it lies near a zero, or on a line at a distance
from the curves of the diagram. These lines form a compact set, which does not meet a given disc.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isCompact_cover`: the points of the manifold.
-/

open Complex FloerAnalysis HeegaardFloer Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Each number but zero is the exponential of a complex time. -/
theorem exists_eq_exp_time {T : ℝ} (hT : 0 < T) (t₀ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ∃ h : ℝ, ∃ t ∈ Ico t₀ (t₀ + T), z = exp (2 * π / T * (h + t * I)) := by
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hT (T / (2 * π) * log z : ℂ).im t₀
  refine ⟨(T / (2 * π) * log z : ℂ).re, _, hk, ?_⟩
  have h : 2 * π / T * ((T / (2 * π) * log z : ℂ).re +
      ((T / (2 * π) * log z : ℂ).im + k • T : ℝ) * I) = log z + k * (2 * π * I) := by
    rw [ofReal_add, add_mul, ← add_assoc, re_add_im]
    push_cast [zsmul_eq_mul]
    field_simp
  rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_log hz]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} (F : PlugField o ι a b c thin T L)
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- The points on the pages at the times of the zeros are not near the points of a disc. -/
theorem PlugField.notMem_closure_of_disc (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y u)
    {q : S × ℝ} (hq : q ∈ F.page.source) (hq2 : q.2 = 1 ∨ q.2 = 2) :
    F.page q ∉ closure {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (stripForm u (s, t)),
      p ≠ c.symm 0 ∧ F.page (p, 2 - s) = x} := by
  obtain ⟨C, hC, hqC, hCV⟩ : ∃ C : Set S, IsClosed C ∧ q.1 ∉ C ∧ ∀ V, C ⊆ V →
      (q.2 = 1 ∧ (∀ i, range (a i) ⊆ V) ∨ q.2 = 2 ∧ ∀ i, range (b i) ⊆ V) := by
    rw [F.page_source] at hq
    obtain h | h := hq2
    · exact ⟨_, isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hD.isCurveFamily_lower.continuous i)).isClosed, fun h1 =>
          (mem_iUnion.1 h1).elim (hq.2.2.1 h.le), fun V hV => .inl ⟨h, iUnion_subset_iff.1 hV⟩⟩
    · exact ⟨_, isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hD.isCurveFamily_upper.continuous i)).isClosed, fun h1 =>
          (mem_iUnion.1 h1).elim (hq.2.2.2 h.ge), fun V hV => .inr ⟨h, iUnion_subset_iff.1 hV⟩⟩
  obtain ⟨V, hV, hCV', hVq⟩ := normal_exists_closure_subset hC isOpen_compl_singleton
    (subset_compl_singleton_iff.2 hqC)
  obtain ⟨s, hs, h⟩ := F.exists_forall_mem_of_disc hu hV (hCV V hCV')
  refine fun hx => ?_
  obtain ⟨_, ⟨q', hq', rfl⟩, hqD⟩ := mem_closure_iff.1 hx _ (F.page.isOpen_image_source_inter
    (isClosed_closure.isOpen_compl.prod (isOpen_Ioo (a := q.2 - s) (b := q.2 + s))))
      ⟨q, ⟨hq, fun h1 => hVq h1 rfl, by linarith, by linarith⟩, rfl⟩
  exact hq'.2.1 (subset_closure (h q' hq'.1 hqD (abs_lt.2 ⟨by linarith [hq'.2.2.1],
    by linarith [hq'.2.2.2]⟩)))

/-- **The points of the manifold**: each point is near the short orbit, outside the plug, in the
gap, on a page, or in a flat ball about a zero, or it lies in a compact set of lines that does not
meet the disc `u`. -/
theorem exists_isCompact_cover [T2Space M] [CompactSpace M] (hD : IsPlugDiagram a b c T)
    (hF : F.HasTime) {r d : ℝ} (hr : 0 < r) (hd : d ∈ Ioc 0 F.short.radius)
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y u) :
    ∃ Z, IsCompact Z ∧ Z ⊆ F.page.target ∧ Disjoint Z (closure {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t,
      ∃ p ∈ points (stripForm u (s, t)), p ≠ c.symm 0 ∧ F.page (p, 2 - s) = x}) ∧
      ∃ s₁ > 0, ∀ s ∈ Ioc 0 s₁, ∀ x,
        x ∈ F.short.image d ∪ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} ∪ F.gap s ∪
            F.page '' {q ∈ F.page.source | q.2 ∈ Icc (1 + s) (2 - s)} ∪ interior Z ∨
          ∃ j, ∃ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < r ^ 2 ∧ Sum.elim F.lower F.upper j p = x := by
  have hT := hD.lt
  have hT0 : 0 < T := by linarith
  set φ := Sum.elim F.lower F.upper
  -- the points off the short orbit and the zeros
  obtain ⟨ρ, hρ, hρr, hρ1⟩ : ∃ ρ > 0, ρ ≤ r ∧ ρ ≤ 1 :=
    ⟨min r 1, lt_min hr one_pos, min_le_left _ _, min_le_right _ _⟩
  let B : Set M := ⋃ j, φ j '' {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < ρ ^ 2}
  have hB : IsOpen B := isOpen_iUnion fun j => (φ j).isOpen_image_of_subset_source
    (isOpen_lt (by fun_prop) continuous_const) fun p hp => by
      rw [(F.isFlatZero j).source_eq]
      exact lt_of_lt_of_le hp (pow_le_one₀ hρ.le hρ1)
  let K : Set M := (F.short.image d ∪ B)ᶜ
  have hK : IsCompact K := ((F.short.isOpen_image F.isFrame hd.2).union hB).isClosed_compl.isCompact
  have hK0 (x) (hx : x ∈ K) : F.winding x ≠ 0 := fun h0 => by
    obtain ⟨t, rfl⟩ := (F.winding_eq_zero_iff x).1 h0
    exact hx (.inl ⟨(t, 0), by simpa using hd.1, rfl⟩)
  have hKF (x) (hx : x ∈ K) : F.field x ≠ 0 := fun h0 => by
    have h1 : (0 : ℂ × ℝ) ∈ {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 < ρ ^ 2} := by
      simpa using pow_pos hρ 2
    obtain ⟨i, rfl | rfl⟩ := F.eq_of_field_eq_zero x h0
    exacts [hx (.inr (mem_iUnion.2 ⟨.inl i, 0, h1, rfl⟩)),
      hx (.inr (mem_iUnion.2 ⟨.inr i, 0, h1, rfl⟩))]
  -- the lines at the times of the zeros
  obtain ⟨Z, hZ, hKZ, hZD⟩ := exists_compact_between (hK.inter_right
    ((F.isCompact_slab 1 1).isClosed.union (F.isCompact_slab 2 2).isClosed))
    (F.page.open_target.inter (isClosed_closure (s := {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t,
      ∃ p ∈ points (stripForm u (s, t)), p ≠ c.symm 0 ∧ F.page (p, 2 - s) = x})).isOpen_compl)
    fun x hx => by
      obtain ⟨t, ht, hxt⟩ : ∃ t : ℝ, (t = 1 ∨ t = 2) ∧ x ∈ F.slab t t :=
        hx.2.elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨2, .inr rfl, h⟩
      obtain ⟨h, t', ht', h1⟩ := F.exists_winding_eq hT0 hxt (hK0 x hx.1)
      obtain rfl : t' = t := ht'.2.antisymm ht'.1
      have h2 := hF.mem_page_target hT (hKF x hx.1) (by rcases ht with rfl | rfl <;> norm_num) h1
      have h3 := F.page.map_target h2
      have h4 := F.winding_page _ h3
      rw [F.page.right_inv h2, h1] at h4
      have h5 := (F.page_source ▸ h3).2.1
      have h6 := eq_of_exp_eq hT0 (abs_lt.2 (by
        rcases ht with rfl | rfl <;> constructor <;> linarith [h5.1, h5.2])) h4
      exact ⟨h2, F.page.right_inv h2 ▸ F.notMem_closure_of_disc hD hu h3 (h6 ▸ ht)⟩
  -- the lines at times near these
  have hf : ContinuousOn (fun x => F.winding x / ‖F.winding x‖) K :=
    F.contMDiff_winding.continuous.continuousOn.div
      (continuous_ofReal.comp F.contMDiff_winding.continuous.norm).continuousOn
      fun x hx => ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hK0 x hx))
  have key {τ : ℝ} (hτ : τ = 1 ∨ τ = 2) : ∀ᶠ t : ℝ in 𝓝 τ, ∀ h : ℝ, ∀ x ∈ K,
      F.winding x = exp (2 * π / T * (h + t * I)) → x ∈ interior Z := by
    have h1 : IsClosed ((fun x => F.winding x / ‖F.winding x‖) '' (K \ interior Z)) :=
      ((hK.diff isOpen_interior).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
    have h2 : exp (2 * π / T * (τ * I)) ∉
        (fun x => F.winding x / ‖F.winding x‖) '' (K \ interior Z) := by
      rintro ⟨x, hx, hxτ⟩
      have h3 : x ∈ F.slab τ τ := mem_iUnion₂.2 ⟨τ, ⟨le_rfl, le_rfl⟩, _, norm_nonneg _, by
        rw [← hxτ, mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hK0 x hx.1)))]⟩
      exact hx.2 (hKZ ⟨hx.1, by rcases hτ with rfl | rfl; exacts [.inl h3, .inr h3]⟩)
    have h3 : Continuous fun t : ℝ => exp (2 * π / T * (t * I)) := by fun_prop
    filter_upwards [h3.continuousAt.eventually (h1.isOpen_compl.mem_nhds h2)] with t ht h x hx hxt
    by_contra h4
    refine ht ⟨x, ⟨hx, h4⟩, ?_⟩
    dsimp only
    rw [hxt, norm_exp_time, mul_add, exp_add, ofReal_exp]
    push_cast
    rw [mul_div_cancel_left₀ _ (exp_ne_zero _)]
  obtain ⟨s₁, hs₁, h₁⟩ := Metric.eventually_nhds_iff.1 (key (.inl rfl))
  obtain ⟨s₂, hs₂, h₂⟩ := Metric.eventually_nhds_iff.1 (key (.inr rfl))
  obtain ⟨s₀, hs₀, h01, h02, h03⟩ : ∃ s₀ > 0, s₀ < s₁ ∧ s₀ < s₂ ∧ s₀ < 1 / 4 := by
    obtain ⟨s₀, hs₀, h⟩ := exists_between
      (lt_min hs₁ (lt_min hs₂ (show (0 : ℝ) < 1 / 4 by norm_num)))
    exact ⟨s₀, hs₀, by simpa using h⟩
  refine ⟨Z, hZ, fun x hx => (hZD hx).1, disjoint_left.2 fun x hx => (hZD hx).2, s₀, hs₀,
    fun s hs x => ?_⟩
  by_cases hxB : x ∈ B
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hxB
    exact .inr ⟨j, p, lt_of_lt_of_le hp (by gcongr), rfl⟩
  refine .inl ?_
  by_cases hxS : x ∈ F.short.image d
  · exact .inl (.inl (.inl (.inl hxS)))
  have hxK : x ∈ K := fun h => h.elim hxS hxB
  obtain ⟨h, t, ht, hxt⟩ := exists_eq_exp_time hT0 (1 / 2) (hK0 x hxK)
  -- the times
  by_cases h1 : |t - 1| < s₁
  · exact .inr (h₁ h1 h x hxK hxt)
  by_cases h2 : |t - 2| < s₂
  · exact .inr (h₂ h2 h x hxK hxt)
  rw [abs_lt, not_and_or, not_lt, not_lt] at h1 h2
  have hs' := hs.2
  obtain h3 | h3 := h1
  · exact .inl (.inl (.inr ⟨h, t, .inl ⟨by linarith [ht.1], by linarith⟩, hxt⟩))
  obtain h4 | h4 := h2
  · have h5 := F.mem_page x (h + t * I) (by simp; constructor <;> linarith) hxt
    refine .inl (.inr ⟨_, ⟨F.page.map_target h5, ?_⟩, F.page.right_inv h5⟩)
    have h6 := F.winding_page _ (F.page.map_target h5)
    rw [F.page.right_inv h5, hxt] at h6
    have h7 := (F.page_source ▸ F.page.map_target h5).2.1
    rw [← eq_of_exp_eq hT0 (abs_lt.2 ⟨by linarith [h7.2], by linarith [h7.1]⟩) h6]
    constructor <;> linarith
  obtain h5 | h5 := le_or_gt t (5 / 2)
  · exact .inl (.inl (.inr ⟨h, t, .inr ⟨by linarith, by linarith⟩, hxt⟩))
  have h6 := F.mem_back x (h + t * I) (by simp; constructor <;> linarith [ht.2]) hxt
  refine .inl (.inl (.inl (.inr ⟨_, ?_, F.back.right_inv h6⟩)))
  have h7 := F.winding_back _ (F.back.map_target h6)
  rw [F.back.right_inv h6, hxt] at h7
  have h8 := (F.back_source ▸ F.back.map_target h6).1
  change _ ∈ Ioo _ _
  rw [← eq_of_exp_eq hT0 (abs_lt.2 ⟨by linarith [h8.2], by linarith [h8.1, ht.2]⟩) h7]
  exact ⟨h5, by linarith [ht.2]⟩

end SeibergWitten.HeegaardPlug
