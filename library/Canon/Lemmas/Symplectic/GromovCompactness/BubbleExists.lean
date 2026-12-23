/-
Bubbles and trees of bubbles exist.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleMass
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleNeck
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleRecursion
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Extend

/-!
# Existence of bubbles

A sequence with one point of concentration, seen at the centres and scales that leave half the
quantum outside, has a subsequence with a limit off finitely many points, which extends over
them: it is a bubble.  The recursion then gives a tree of bubbles.

## Main results

* `Symplectic.GromovCompactness.IsCurveSetting.exists_bubbleNode`: a bubble.
* `Symplectic.GromovCompactness.IsCurveSetting.exists_quantum_bubbleTree`: a tree of bubbles.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- Centres and radii of concentration pass to subsequences. -/
theorem IsConcentrationScale.comp {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : ℕ → Measure X} {C : Set X} {z₀ : X} {m t : ℝ} {p : ℕ → X} {δ : ℕ → ℝ}
    (h : IsConcentrationScale μ C z₀ m t p δ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsConcentrationScale (μ ∘ φ) C z₀ m t (p ∘ φ) (δ ∘ φ) where
  hasLimitMass η hη := (h.hasLimitMass η hη).imp fun _ hε =>
    ⟨hε.1, fun ε hεI => hφ.eventually (hε.2 ε hεI)⟩
  lt := h.lt
  mem k := h.mem (φ k)
  tendsto_center := h.tendsto_center.comp hφ
  radius_pos k := h.radius_pos (φ k)
  tendsto_radius := h.tendsto_radius.comp hφ
  real_ball := hφ.eventually h.real_ball
  minimal := h.minimal.imp fun _ hε => ⟨hε.1, hφ.eventually hε.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- A setting reindexed by a map tending to infinity is a setting. -/
theorem IsCurveSetting.comp (h : IsCurveSetting L e Ω J) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : IsCurveSetting L e Ω (J ∘ Option.map φ) where
  compact := h.compact
  target := h.target
  family :=
    { sq_apply := fun i => h.family.sq_apply (Option.map φ i)
      bounded := fun ψ hψ y r hr hsub =>
        (h.family.bounded ψ hψ y r hr hsub).comp_index (Option.map φ)
      totallyReal_zero := fun ψ L' hL K hK hKc =>
        (h.family.totallyReal_zero ψ L' hL K hK hKc).imp fun _ hc i => hc (Option.map φ i)
      totallyReal_one := fun ψ L' hL K hK hKc =>
        (h.family.totallyReal_one ψ L' hL K hK hKc).imp fun _ hc i => hc (Option.map φ i) }
  tendsto x y hy := (h.tendsto x y hy).comp ((hφ.comp tendsto_fst).prodMk tendsto_snd)
  continuous_form := h.continuous_form
  form_self := h.form_self
  tamed := h.tamed.imp fun _ hc => ⟨hc.1, fun i => hc.2 (Option.map φ i)⟩

/-- **A bubble.**  With a suitable quantum, every sequence with one point of concentration of at
least the quantum has a subsequence with a bubble there. -/
theorem IsCurveSetting.exists_bubbleNode (h : IsCurveSetting L e Ω J) :
    ∃ ħ₀ > 0, ∀ ħ ∈ Ioc 0 ħ₀, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ S ρ v w m,
      IsBubbleSeq L e Ω (J ∘ Option.map φ) S ρ v w m → ħ ≤ m →
        ∃ (ψ : ℕ → ℕ) (p : ℕ → ℝ × ℝ) (δ : ℕ → ℝ) (u : ℝ × ℝ → X) (B : Finset (ℝ × ℝ))
          (mass : ℝ × ℝ → ℝ), StrictMono ψ ∧
          IsBubbleNode L e Ω (J none) ħ S (fun k => v (ψ k)) (w 0) m p δ u B mass := by
  classical
  obtain ⟨q, hq0, hqJ⟩ := h.exists_neck_threshold
  obtain ⟨ħ₁, hħ₁, hlimit⟩ := h.exists_subseq_limit
  refine ⟨min q ħ₁, lt_min hq0 hħ₁, fun ħ hħ φ hφ S ρ v w m hv₀ hm => ?_⟩
  have hκq : ħ / 2 < q := by linarith [hħ.1, hħ.2.trans (min_le_left q ħ₁)]
  have hthr := hqJ.comp φ
  obtain ⟨p₀, δ₀, hsc₀⟩ := hv₀.exists_isConcentrationScale (half_pos hħ.1) (by linarith [hħ.1])
  -- a domain on which the energy is bounded
  have hfin₀ := hv₀.isFiniteMeasure
  obtain ⟨ε₁, hε₁, hle⟩ := hsc₀.eventually_real_closedBall_le one_pos
  set ε := min ε₁ (ρ / 2) with hεdef
  have hε : 0 < ε := lt_min hε₁ (half_pos hv₀.pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hle.and ((tendsto_iff_dist_tendsto_zero.1
    hsc₀.tendsto_center).eventually_lt_const (half_pos hv₀.pos)))
  have hshift : Tendsto (fun k => k + N) atTop atTop := tendsto_add_atTop_nat N
  set v' : ℕ → ℝ × ℝ → X := fun k => v (k + N) with hv'def
  set p : ℕ → ℝ × ℝ := fun k => p₀ (k + N) with hpdef
  set δ : ℕ → ℝ := fun k => δ₀ (k + N) with hδdef
  have hv : IsBubbleSeq L e Ω (J ∘ Option.map (φ ∘ fun k => k + N)) S ρ v' w m := by
    rw [← reindex_comp]; exact hv₀.comp hshift
  have hthr' : IsNeckThreshold L e Ω (J ∘ Option.map (φ ∘ fun k => k + N)) q := hqJ.comp _
  have hsc : IsConcentrationScale (fun k => energyMeasure Ω e S (ball 0 ρ) (v' k))
      (scalingCentres S) 0 m (m - ħ / 2) p δ := hsc₀.comp hshift
  have hfin := hv.isFiniteMeasure
  set f : ℕ → ℝ × ℝ → X := fun k => v' k ∘ affineMap (p k) (δ k) with hfdef
  set D' : ℕ → Set (ℝ × ℝ) := fun k => ball 0 (ε / δ k) with hD'def
  have hmaps : ∀ k, MapsTo (affineMap (p k) (δ k)) (D' k) (closedBall (p k) ε) := fun k x hx => by
    rw [hD'def, mem_ball_zero_iff, lt_div_iff₀ (hsc.radius_pos k)] at hx
    simp [affineMap, norm_smul, abs_of_pos (hsc.radius_pos k), mem_closedBall, dist_eq_norm]
    linarith
  have hρball : ∀ k, closedBall (p k) ε ⊆ ball 0 ρ := fun k x hx => by
    have h1 := (hN (k + N) (Nat.le_add_left N k)).2
    rw [mem_closedBall] at hx
    rw [mem_ball]
    linarith [dist_triangle x (p k) 0, min_le_right ε₁ (ρ / 2)]
  have hholo : ∀ k, IsHolomorphicOn L (J (some (φ (k + N)))) S (D' k) (f k) := fun k =>
    (hv.isHolomorphicOn_comp_affine k (hsc.mem k) (hsc.radius_pos k)).mono isOpen_ball
      fun x hx => hρball k (hmaps k hx)
  have hA : ∀ k, energyOn Ω e S (f k) (D' k) ≤ ENNReal.ofReal (m + 1) := fun k => by
    rw [energyOn_comp_affine (hsc.radius_pos k) isOpen_univ
      (fun ζ _ => hsc.mem k (δ k) (hsc.radius_pos k) ζ) hv.side.uniqueDiffOn hv.side.uniqueDiffOn
      hv.side.isClosed.measurableSet measurableSet_ball (subset_univ _)]
    refine (energyOn_mono (hmaps k).image_subset).trans ?_
    rw [← energyMeasure_apply_of_subset (D := ball 0 ρ) _ measurableSet_closedBall (hρball k),
      ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((measureReal_mono (closedBall_subset_closedBall
      (min_le_left _ _))).trans (hN (k + N) (Nat.le_add_left N k)).1)
  have hexh : ∀ z ∈ (univ : Set (ℝ × ℝ)) ∩ S, ∃ r > 0, ∀ᶠ k in atTop, closedBall z r ⊆ D' k := by
    intro z _
    refine ⟨1, one_pos, ?_⟩
    have hlim : Tendsto (fun k => δ k * (‖z‖ + 1)) atTop (𝓝 0) := by
      simpa using hsc.tendsto_radius.mul_const (‖z‖ + 1)
    filter_upwards [hlim.eventually_lt_const hε] with k hk x hx
    rw [hD'def, mem_ball_zero_iff, lt_div_iff₀ (hsc.radius_pos k)]
    have h1 := mem_closedBall_iff_norm.1 hx
    nlinarith [norm_sub_norm_le x z, hsc.radius_pos k]
  obtain ⟨ψ, B, u, hψ, hBS, hu, hconv, hEw, hmass⟩ := hlimit S hv.side (φ ∘ fun k => k + N)
    (hφ.comp hshift) univ isOpen_univ D' f hholo hexh (m + 1) hA
  choose! mass hmassge hmassAt using hmass
  have hEu : energyOn Ω e S u univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEw
  have hconv' : TendstoSmoothlyOn e S ((B : Set (ℝ × ℝ))ᶜ) (fun k => f (ψ k)) u := by
    rwa [compl_eq_univ_sdiff]
  have hscψ := hsc.comp hψ.tendsto_atTop
  set ν' := energyMeasure Ω e S univ u with hν'def
  have : IsFiniteMeasure ν' := isFiniteMeasure_energyMeasure u hEu
  have hν'u : ν'.real univ = (energyOn Ω e S u univ).toReal := by
    rw [measureReal_def, hν'def, energyMeasure_apply_of_subset u MeasurableSet.univ Subset.rfl]
  have : ∀ k, IsFiniteMeasure (((fun k => energyMeasure Ω e S (ball 0 ρ) (v' k)) ∘ ψ) k) :=
    fun k => hfin (ψ k)
  have hlim : IsPuncturedMeasureLimit (fun k => rescale (p (ψ k)) (δ (ψ k))
      (energyMeasure Ω e S (ball 0 ρ) (v' (ψ k)))) ν' B mass := by
    refine ⟨fun z hz => (hmassAt z hz).hasLimitMass_rescale (v := fun k => v' (ψ k)) hv.side
      hscψ.mem hscψ.radius_pos hscψ.tendsto_center hscψ.tendsto_radius hv.pos,
      fun K hK hKB => ?_, fun x r => energyMeasure_sphere u x r, fun k x r => ?_⟩
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      have hKn : ∀ᶠ k in atTop, K ⊆ D' (ψ k) := by
        have hlim0 : Tendsto (fun k => δ (ψ k) * R) atTop (𝓝 0) := by
          simpa using hscψ.tendsto_radius.mul_const R
        filter_upwards [hlim0.eventually_lt_const hε] with k hk x hx
        rw [hD'def, mem_ball_zero_iff, lt_div_iff₀ (hsc.radius_pos _)]
        nlinarith [mem_closedBall_zero_iff.1 (hR hx), hsc.radius_pos (ψ k)]
      have ht := tendsto_energyOn h hv.side.isSideSet (i := fun k => some (φ (ψ k + N)))
        (fun k => hholo (ψ k)) hu hconv' hK (subset_univ _)
        (fun x hx => disjoint_left.1 hKB hx) hKn hK.measurableSet Subset.rfl
      rw [measureReal_def, hν'def, energyMeasure_apply_of_subset u hK.measurableSet (subset_univ _)]
      refine ht.congr' ?_
      filter_upwards [eventually_rescale_energyMeasure_eq (Ω := Ω) (e := e)
        (v := fun k => v' (ψ k)) hv.side hscψ.mem hscψ.radius_pos hscψ.tendsto_center
        hscψ.tendsto_radius hv.pos 0 R] with k hk
      rw [measureReal_def]
      exact (congrArg ENNReal.toReal (hk K hR hK.measurableSet)).symm
    · rw [rescale, Measure.map_apply (by fun_prop) isClosed_sphere.measurableSet]
      refine measure_mono_null ?_ (energyMeasure_sphere (Ω := Ω) (e := e) (S := S) (D := ball 0 ρ)
        (v' (ψ k)) (p (ψ k) + δ (ψ k) • x) (δ (ψ k) * r))
      intro y hy
      have hδk := hsc.radius_pos (ψ k)
      simp only [mem_preimage, mem_sphere, dist_eq_norm] at hy ⊢
      rw [show y - (p (ψ k) + δ (ψ k) • x) = δ (ψ k) • ((δ (ψ k))⁻¹ • (y - p (ψ k)) - x) by
        rw [smul_sub, smul_inv_smul₀ hδk.ne', sub_add_eq_sub_sub], norm_smul, hy,
        Real.norm_of_nonneg hδk.le]
  have hid := hscψ.eq_real_univ_add_sum hlim fun η hη =>
    (hv.exists_eventually_sub_le hthr' hκq hsc hη).imp fun R hR R' hR' =>
      hψ.tendsto_atTop.eventually (hR R' hR')
  refine ⟨fun k => ψ k + N, p ∘ ψ, δ ∘ ψ, u, B, mass, hψ.add_const N,
    { centre_mem := fun k => hsc.mem (ψ k)
      scale_pos := fun k => hsc.radius_pos (ψ k)
      tendsto_centre := hscψ.tendsto_center
      tendsto_scale := hscψ.tendsto_radius
      holomorphic := hu
      energy_ne_top := hEu
      subset := fun z hz => (hBS hz).2
      tendsto := hconv'
      hasMassAt := hmassAt
      le_mass := fun z hz => (hħ.2.trans (min_le_right _ _)).trans (hmassge z hz)
      mass_eq := hid.trans (by rw [hν'u])
      mass_le_sub := fun z hz hzC => hscψ.limitMass_le (hlim.hasLimitMass z hz)
        fun k => hv.side.affineMap_mem_scalingCentres (hscψ.mem k) hzC _
      stable := ?_
      neck := fun η hη => (hv.exists_neck_image h.target.isClosedEmbedding.continuous hthr' hκq
        hsc hη).imp fun R ⟨b, hb, hk⟩ => ⟨b, hb, hψ.tendsto_atTop.eventually hk⟩ }⟩
  by_cases hE0 : energyOn Ω e S u univ = 0
  · refine Or.inr ((hscψ.two_le_card_or hlim hid (by rw [hν'u, hE0, ENNReal.toReal_zero])
      (by linarith [hħ.1])).imp id ?_)
    rintro ⟨a, ha, k, hk⟩
    exact ⟨a, ha, fun haC => hk (hv.side.affineMap_mem_scalingCentres (hscψ.mem k) haC _)⟩
  · exact Or.inl hE0

/-- **The trees of bubbles.**  Below a positive amount every quantum gives trees of bubbles. -/
theorem IsCurveSetting.exists_quantum_bubbleTree (h : IsCurveSetting L e Ω J) :
    ∃ ħ₀ > 0, ∀ ħ ∈ Ioc 0 ħ₀, ∀ φ₀ : ℕ → ℕ, Tendsto φ₀ atTop atTop → ∀ S ρ v w m,
      IsBubbleSeq L e Ω (J ∘ Option.map φ₀) S ρ v w m → ħ ≤ m →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Nonempty (BubbleTree L e Ω (J none) ħ S (fun k => v (φ k)) w m) := by
  obtain ⟨ħ₀, hħ₀, hnode⟩ := h.exists_bubbleNode
  exact ⟨ħ₀, hħ₀, fun ħ hħ φ₀ hφ₀ S ρ v w m hv hm =>
    exists_bubbleTree hħ.1 (fun φ hφ => h.comp hφ) (hnode ħ hħ) hφ₀ hv hm⟩

end Symplectic.GromovCompactness
