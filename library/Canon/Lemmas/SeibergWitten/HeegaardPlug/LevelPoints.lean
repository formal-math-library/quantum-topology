/-
Points of the pages that a sequence of solutions leaves near a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelRoots
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# Limits far up

Let a sequence of solutions be near a generator of the Floer complex of a Heegaard diagram on long
intervals of time. Where the complex time is large, its limit contains no points of certain closed
pages but those near the lines of the generator.

## Main result

* `SeibergWitten.HeegaardPlug.HasPolynomials.exists_forall_eventually_notMem`
-/

open Complex Filter Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ} {P : PathSequence o}
  {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} {ε : ℝ} {x : SymmetricProductSpace S g} {k : ℕ} {δ : ℝ}
  {η : ℂ → ℂ} {k₀ : ℂ} {f : ℂ → Polynomial ℂ}

/-- The generator is a tuple of crossings. -/
theorem IsLevelSequence.mem_circleSet (h : IsLevelSequence F A D P ε x k) {p : S}
    (hp : p ∈ points x) : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b := by
  obtain ⟨⟨t, ht, rfl⟩, t', ht', he⟩ := h.mem_torus
  refine ⟨?_, ?_⟩
  · obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact mem_iUnion_of_mem i (ht i)
  · rw [← he] at hp
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact mem_iUnion_of_mem i (ht' i)

/-- The crossings of the generator are not near the basepoint. -/
theorem IsLevelSequence.notMem_image_closedBall (h : IsLevelSequence F A D P ε x k) {p q : S}
    (hp : p ∈ points x) (hq : q ∈ chartDisc p ε) : q ∉ c.symm '' closedBall 0 1 :=
  disjoint_left.1 (h.isFine.disjoint_basepoint p (h.mem_circleSet hp))
    (image_mono (ball_subset_ball (by linarith [h.isFine.pos])) hq)

/-- The lines near the crossings of the generator lie in the pages. -/
theorem IsLevelSequence.mem_page_source (h : IsLevelSequence F A D P ε x k) {p q : S}
    (hp : p ∈ points x) (hq : q ∈ chartDisc p ε) {t : ℝ} (ht : t ∈ Ioo 1 2) :
    (q, t) ∈ (F 0).page.source := by
  rw [(F 0).page_source]
  exact ⟨fun h1 => h.notMem_image_closedBall hp hq ⟨0, mem_closedBall_self zero_le_one, h1.symm⟩,
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h1 => absurd ht.1 h1.not_gt,
    fun h1 => absurd ht.2 h1.not_gt⟩

/-- The solutions are near the generator on each bounded interval. -/
theorem IsLevelSequence.eventually_forall_isNearLabel (h : IsLevelSequence F A D P ε x k) (s₁ : ℝ) :
    ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, IsNearLabel P (F 0) ε x k n s := by
  obtain ⟨ρ, hρ, hn⟩ := h.exists_isNearLabel
  filter_upwards [hn, hρ.eventually_ge_atTop s₁] with n h1 h2 s hs
  exact h1 s ⟨hs.1, hs.2.trans_le h2⟩

variable [T2Space M] [CompactSpace M]

/-- **Far up** there are no small spinors near the closed pages, off the lines of the generator. -/
theorem HasPolynomials.exists_forall_eventually_notMem {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} (hf : HasPolynomials F B E k δ η k₀ f) (hε : F.IsFine ε)
    (hT : 0 < T) (hE : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.IsSteadyAt D (F.tubeMap q).2 ∧
      P.IsBoxAt F.tubeMap q ∧ P.TendstoAt F.tubeMap E q)
    (hn : ∀ s₁, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, IsNearLabel P F ε x k n s) :
    ∃ s₀ : ℝ, ∀ (s : ℝ) (y : M), s₀ ≤ Real.exp (2 * π * s / T) * ‖F.winding y‖ →
      (∀ᶠ y in 𝓝 y, y ∈ F.screen ∧ ∀ p ∈ points x, ∀ q ∈ chartDisc p ε, ∀ t ∈ Ioo 1 2,
        y ≠ F.page (q, t)) → ∀ᶠ z in atTop ×ˢ 𝓝 (s, y), z.2 ∉ P.smallSet z.1 := by
  obtain ⟨R, hR⟩ := hf.exists_forall_eval_ne_zero (isCompact_closedBall 0 (1 / 2))
    (closedBall_subset_ball (by norm_num))
  obtain ⟨C, hC⟩ := F.exists_norm_winding_le
  have hr := F.short.radius_pos
  refine ⟨max R ((|C| + 1) * Real.exp (Real.log 2 / T)), fun s y hs hy => ?_⟩
  have h1 : Real.log 2 ≤ 2 * π * s := by
    have h2 : (|C| + 1) * Real.exp (Real.log 2 / T) ≤ (|C| + 1) * Real.exp (2 * π * s / T) := by
      refine ((le_max_right _ _).trans hs).trans ?_
      rw [mul_comm]
      gcongr
      exact (hC y).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    have h3 := Real.exp_le_exp.1 (le_of_mul_le_mul_left h2 (by positivity))
    exact (div_le_div_iff_of_pos_right hT).1 h3
  have hs0 : 0 < s := by
    have := Real.log_pos one_lt_two
    have := Real.pi_pos
    nlinarith
  rcases le_or_gt ‖F.winding y‖ ε with h2 | h2
  · have h3 : F.short.image (F.short.radius / 4) ⊆ F.short.image (F.short.radius / 2) :=
      image_mono fun p (hp : ‖p.2‖ < _) => hp.trans (by linarith)
    obtain ⟨q, hq, hqy, hE0⟩ := hf.exists_tubeMap_eq hs0 (h3 (hε.mem_short y h2)) fun X hX => by
      refine hR X ?_ _ ?_
      · have h5 := Real.exp_le_exp.2 (neg_le_neg h1)
        rwa [← hX, Real.exp_neg, Real.exp_log two_pos, inv_eq_one_div,
          ← mem_closedBall_zero_iff] at h5
      · rw [norm_mul, norm_exp]
        simpa using (le_max_left _ _).trans hs
    obtain ⟨h3, h4, h5⟩ := hE q (hq.trans (half_lt_self hr))
    exact hqy ▸ (h5.eq_zero_iff h3 h4.map_nhds).1 hE0
  · have h3 : ∀ᶠ z in 𝓝 (s, y), |z.1 - s| ≤ 1 ∧ z.2 ∈ F.screen ∧ ε ≤ ‖F.winding z.2‖ ∧
      ∀ p ∈ points x, ∀ q ∈ chartDisc p ε, ∀ t ∈ Ioo 1 2, z.2 ≠ F.page (q, t) := by
      have h4 := F.contMDiff_winding.continuous.norm.continuousAt.eventually (lt_mem_nhds h2)
      filter_upwards [continuousAt_fst.eventually (closedBall_mem_nhds s one_pos),
        continuousAt_snd.eventually (hy.and h4)] with z h5 h6
      exact ⟨h5, h6.1.1, h6.2.le, h6.1.2⟩
    filter_upwards [(hn (s + 1)).prod_mk h3] with z ⟨h4, h6, h7, h8, h9⟩
    exact (h4 s ⟨hs0, lt_add_one s⟩).notMem z.2.1 h6 z.2.2 h7 h8 h9

/-- Far up, for a sequence on a manifold with a plug. -/
theorem IsLevelSequence.exists_forall_eventually_notMem (h : IsLevelSequence F A D P ε x k)
    (hL : HasLimit P (F 0) N B E) (hf : HasPolynomials (F 0) B E k δ η k₀ f) :
    ∃ s₀ : ℝ, ∀ (s : ℝ) (y : M), s₀ ≤ Real.exp (2 * π * s / T) * ‖(F 0).winding y‖ →
      (∀ᶠ y in 𝓝 y, y ∈ (F 0).screen ∧ ∀ p ∈ points x, ∀ q ∈ chartDisc p ε, ∀ t ∈ Ioo 1 2,
        y ≠ (F 0).page (q, t)) → ∀ᶠ z in atTop ×ˢ 𝓝 (s, y), z.2 ∉ P.smallSet z.1 :=
  hf.exists_forall_eventually_notMem h.isFine (k.cast_nonneg.trans_lt h.lt)
    (fun q hq => ⟨h.isSteadyAt_tubeMap hq, h.isBoxAt_tubeMap hq, hL.short q hq⟩)
    h.eventually_forall_isNearLabel

end SeibergWitten.HeegaardPlug
