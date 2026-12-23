/-
The means of exact lines over the pages are bounded by the largest values of the weights.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChainLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageFunctions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceCurvature

/-!
# The means of exact lines are bounded

Exact lines of a plug that are near a generator at early times follow a chain of holomorphic discs.
So at each time they are near a generator within a bounded time, and their masses are bounded. The
means of the curvature over the pages are then bounded by the largest values of the weights.

## Main results

* `SeibergWitten.HeegaardPlug.IsLevelChain.exists_forall_isNearLabel`: a time near a generator.
* `SeibergWitten.HeegaardPlug.exists_forall_abs_pageMeans_le`: **the bound**.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric Set
open SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L ε : ℝ} {P : PathSequence o}

/-- **At some time** the paths of a sequence that follows a chain of discs are near a generator, up
to the choice of a subsequence. -/
theorem IsLevelChain.exists_forall_isNearLabel [Nonempty S] {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} {m : ℕ} {s : ℕ → Fin m → ℝ}
    {q : Fin (m + 1) → SymmetricProductSpace S g × ℕ} {N : Fin m → ℂ → S → ℕ∞}
    {u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (h : IsLevelChain P F ε s q N u) : ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (t₀ : ℝ) (j : Fin (m + 1)),
      ∀ᶠ n in atTop, ∀ t ∈ Ioo (t₀ - 2) (t₀ + 2), IsNearLabel P F ε (q j).1 (q j).2 (φ n) t := by
  classical
  obtain ⟨R, hR⟩ := h.exists_isNearLabel
  obtain ⟨σ, -, φ, hφ, hσ⟩ := isCompact_univ.tendsto_subseq (x := fun n i => (s n i : EReal))
    fun n => mem_univ _
  rw [tendsto_pi_nhds] at hσ
  have hσm : Monotone σ := monotone_iff_forall_lt.2 fun i j hij =>
    le_of_tendsto_of_tendsto (hσ i) (hσ j) (((h.tendsto_sub i j hij).comp
      hφ.tendsto_atTop).eventually_ge_atTop 0 |>.mono fun n hn =>
        EReal.coe_le_coe_iff.2 (sub_nonneg.1 hn))
  -- a time after the discs at bounded times
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ i, σ i ≠ ⊤ → σ i < b := by
    refine Eventually.exists (f := atTop) (eventually_all.2 fun i => ?_)
    by_cases hi : σ i = ⊤
    · exact .of_forall fun b h => absurd hi h
    · obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 hi)
      filter_upwards [eventually_ge_atTop r] with b hb _
        using hr.trans_le (EReal.coe_le_coe_iff.2 hb)
  let j : Fin (m + 1) := (Finset.univ.filter fun i => σ i ≠ ⊤).sup Fin.succ
  have hj (i : Fin m) : i.castSucc < j ↔ σ i ≠ ⊤ := by
    simp only [j, Finset.lt_sup_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castSucc_lt_succ_iff]
    exact ⟨fun ⟨k, hk, hik⟩ => ne_top_of_le_ne_top hk (hσm hik), fun hi => ⟨i, hi, le_rfl⟩⟩
  refine ⟨φ, hφ, b + R + 2, j, ?_⟩
  have h1 (i : Fin m) : ∀ᶠ n in atTop, σ i ≠ ⊤ → s (φ n) i < b := by
    by_cases hi : σ i = ⊤
    · exact .of_forall fun b h => absurd hi h
    · filter_upwards [(hσ i).eventually_lt_const (hb i hi)] with n hn _
        using EReal.coe_lt_coe_iff.1 hn
  have h2 (i : Fin m) : ∀ᶠ n in atTop, σ i = ⊤ → b + 2 * R + 4 < s (φ n) i := by
    by_cases hi : σ i = ⊤
    · filter_upwards [(hσ i).eventually_const_lt (hi ▸ EReal.coe_lt_top (b + 2 * R + 4))]
        with n hn _ using EReal.coe_lt_coe_iff.1 hn
    · exact .of_forall fun b h => absurd h hi
  filter_upwards [hφ.tendsto_atTop.eventually hR, eventually_all.2 h1, eventually_all.2 h2]
    with n hn h1 h2 t ht
  exact hn j t (fun i hi => by linarith [h1 i ((hj i).1 hi), ht.1]) fun i hi => by
    linarith [h2 i (not_not.1 fun h => hi.not_gt ((hj i).2 h)), ht.2]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {N : Set (S × ℝ)}

/-- The means of the curvature over the pages are bounded for sequences of solutions that are near a
generator at some time. -/
private theorem IsPlugSequence.exists_forall_abs_integral_le {D : ℝ} (h : IsPlugSequence F A D P)
    (hD : IsPlugDiagram a b c T) (hε : (F 0).IsFine ε) {x : SymmetricProductSpace S g}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k : ℕ} {t₀ : ℝ}
    (hn : ∀ᶠ n in atTop, ∀ t ∈ Ioo (t₀ - 2) (t₀ + 2), IsNearLabel P (F 0) ε x k n t)
    (hN : IsCompact N) (hNc : N ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2) (R : ℝ) :
    ∃ C, ∀ᶠ n in atTop, ∀ (i : Weight × PageFunction c) (α β : ℝ), tsupport i.1.1 ⊆ Icc (-R) R →
      tsupport i.2.1 ⊆ N → (∀ t, |i.1.1 t| ≤ α) → (∀ p, |i.2.1 p| ≤ β) →
        |∫ t, i.1.1 t * (F n).curvature (fun x => (F n).vector (P.direction x) x) i.2.1
          (P.path n t)| ≤ C * (α * β) := by
  have hS := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have hNs : N ⊆ (F 0).page.source := fun p hp => PlugField.mem_page_source_of_mem_Ioo
    (fun h0 => (hNc hp).1 ⟨0, by simp, h0.symm⟩) (hNc hp).2
  have hK := hN.image_of_continuousOn ((F 0).page.continuousOn.mono hNs)
  obtain ⟨K', hK', hKK', hKt⟩ := exists_compact_between hK (F 0).page.open_target
    (image_subset_iff.2 fun p hp => (F 0).page.map_source (hNs hp))
  obtain ⟨C, hC⟩ := P.exists_forall_abs_integral_le hK hK' hKK'
    (fun y hy => h.isSteadyAt (.inl (.inl (hKt hy)))) (fun y hy => by
      rw [← (F 0).page.right_inv (hKt hy)]
      exact h.isSteadyOver.isBoundedAt_page hε hx ((closedBall_subset_closedBall one_le_two).trans
        hD.closedBall_subset) hD.lt hD.irrational hn isOpen_univ (subset_univ _) ordConnected_univ
          ((F 0).page.map_target (hKt hy)) trivial) R
  refine ⟨C, hC.mono fun n hn i α β h1 h2 h3 h4 => ?_⟩
  have hα : 0 ≤ α := (abs_nonneg _).trans (h3 0)
  have hβ : 0 ≤ β := (abs_nonneg _).trans (h4 (c.symm 0, 0))
  set w : M → ℝ := (F n).page.target.indicator (i.2.1 ∘ (F n).page.symm)
  have hw (t : ℝ) (y : M) : |i.1.1 t * w y| ≤ α * β := by
    refine (abs_mul _ _).trans_le (mul_le_mul (h3 t) ?_ (abs_nonneg _) hα)
    by_cases hy : y ∈ (F n).page.target
    · rw [show w y = _ from indicator_of_mem hy _]
      exact h4 _
    · rwa [show w y = 0 from indicator_of_notMem hy _, abs_zero]
  have h5 : ∫ t, i.1.1 t * (F n).curvature (fun x => (F n).vector (P.direction x) x) i.2.1
      (P.path n t) = ∫ t, ∫ y, i.1.1 t * w y * ((F n).field y ⬝ᵥ starCurvature (F n).isFrame
        (fun x => (F n).vector (P.direction x) x) (P.path n t).1 y) ∂frameVolume (F n).frame := by
    simp only [PlugField.curvature, ← integral_const_mul, mul_assoc, w]
  rw [h5]
  rcases (mul_nonneg hα hβ).eq_or_lt with h0 | h0
  · have h6 (t : ℝ) (y : M) : i.1.1 t * w y = 0 := abs_eq_zero.1 (le_antisymm
      ((hw t y).trans_eq h0.symm) (abs_nonneg _))
    simp [h6, ← h0]
  · have h6 := hn (fun t y => (α * β)⁻¹ * (i.1.1 t * w y)) ?_ (fun t y => ?_) fun t y hy => ?_
    · rw [h.field_eq n] at h6
      simp only [mul_assoc (α * β)⁻¹, integral_const_mul] at h6
      rwa [abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0, mul_comm] at h6
    · exact contMDiff_const.mul ((i.1.2.1.contMDiff.comp contMDiff_fst).mul
        (((F n).contMDiff_indicator i.2).comp contMDiff_snd))
    · rw [abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0, mul_one]
      exact hw t y
    · have h7 := right_ne_zero_of_mul hy
      refine ⟨h1 (subset_tsupport _ (left_ne_zero_of_mul h7)), ?_⟩
      have h8 := (F n).tsupport_indicator_subset i.2 (subset_tsupport _ (right_ne_zero_of_mul h7))
      rw [h.isThinning.page_eq n] at h8
      exact image_mono h2 h8

variable [CompactSpace S] [ConnectedSpace S] {d : M → Fin 3 → ℝ}

/-- The bound for lines with one early label. -/
private theorem exists_forall_abs_pageMeans_le_of_mem (hD : IsPlugDiagram a b c T)
    (hF : IsThinning F) (hA : IsShrinking F A) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) (hε : (F 0).IsFine ε) (hN : IsCompact N)
    (hNc : N ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2) (R D : ℝ) {y : SymmetricProductSpace S g}
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k : ℕ} (hk : k < T) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ), ∀ᶠ r in atTop,
        ∀ v, (F n).IsMotion (A n) f κ v → ∀ z,
          IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
          (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D * r) →
          (∀ᶠ t in atBot, z t ∈ (F n).labelSet d ε r y k) →
            ∀ (i : Weight × PageFunction c) (α β : ℝ), tsupport i.1.1 ⊆ Icc (-R) R →
              tsupport i.2.1 ⊆ N → (∀ t, |i.1.1 t| ≤ α) → (∀ p, |i.2.1 p| ≤ β) →
                |(F n).pageMeans hf (fun x => ∑ k, d x k • f k x) z i| ≤ C * (α * β) := by
  by_contra! H
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently fun j : ℕ =>
    (H j).and_eventually (hF.eventually_isThin hD.lt)
  choose h1 hthin using h1
  choose f hf κ h1 using h1
  obtain ⟨R', hR'⟩ := exists_forall_eq_zero_or_eq_top hD hF hA.isClosed
    (fun n => (hA.handles_subset n).trans interior_subset) hA.eventually_time hd hd1 D
  have h2 (j : ℕ) := ((h1 j).and_eventually ((eventually_ge_atTop (max (j : ℝ) (R' (φ j)))).and
    ((F (φ j)).eventually_isPathAt (hA.isClosed _) ((hA.handles_subset _).trans interior_subset) hd
      hd1 (hf j) (κ j) D))).exists
  choose r h2 hr h3 using h2
  choose v hv z hz hzD hzl i α β hi hiN hα hβ hC using h2
  have h4 (j : ℕ) := h3 j (v j) (hv j) (z j) (hz j) (hzD j)
  obtain ⟨P, rfl, hPr, hPp, hP⟩ := exists_isPlugSequence hF hA hφ hd hd1
    (tendsto_atTop_mono (fun j => (le_max_left _ _).trans (hr j)) tendsto_natCast_atTop_atTop)
    (fun j => (h4 j).1) (fun j => (h4 j).2.1) fun j => (h4 j).2.2
  subst hPr
  -- the generator at late times
  have hl (j : ℕ) : ∀ᶠ s in atTop, IsNearLabel P (F (φ 0)) ε y k j s := by
    obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 (hzl j)
    filter_upwards [eventually_ge_atTop (1 - t₀)] with s hs
    refine (hP.isThinning.isNearLabel_iff j).1 ((hthin j).isNearLabel_of_hasLabel hD
      ((hF.isFine_iff _).2 hε) hy (hP.field_eq j) (hPp ▸ (h4 j).1) fun t ht => ?_)
    obtain ⟨x, hx, hxl, hxn⟩ := ht₀ (-t) (by linarith [(abs_le.1 ht).1])
    refine ⟨x, hx, hxl, fun w => ?_⟩
    rw [hPp]
    exact (hxn w).le.trans (by norm_num)
  -- some generator at a bounded time
  obtain ⟨ψ, hψ, m, s, q, N', u, -, hq, hc⟩ := hP.exists_isLevelChain (p := (y, k)) hD
    ((hF.isFine_iff _).2 hε) (fun χ hχ s x k N B E h5 h6 ζ p h7 => hR' (φ ∘ χ) (hφ.comp hχ)
      ((P.comp hχ).shift s) ε x k N B E rfl (fun n => (le_max_right _ _).trans (hr (χ n))) h5
        ((hF.hasLimit_iff _).2 ((hF.hasLimit_iff _).1 h6)) ζ p (by rwa [← hF.page_eq (φ 0)])) hy hk
          hl
  obtain ⟨χ, hχ, t₀, j, hj⟩ := hc.exists_forall_isNearLabel
  have hj' : ∀ᶠ n in atTop, ∀ t ∈ Ioo (t₀ - 2) (t₀ + 2),
      IsNearLabel (P.comp (hψ.comp hχ)) (F (φ 0)) ε (q j).1 (q j).2 n t := hj.mono fun n hn t ht =>
    isNearLabel_comp_iff.2 ((isNearLabel_comp_iff (hφ := hψ)).1 (hn t ht))
  obtain ⟨C, hC'⟩ := (hP.comp (hψ.comp hχ)).exists_forall_abs_integral_le hD
    ((hF.isFine_iff _).2 hε) (hc.mem_torus hq j) (hj'.mono fun n hn t ht => (hF.isNearLabel_iff _).2
      ((hF.isNearLabel_iff _).1 (hn t ht))) hN hNc R
  obtain ⟨n, h5, h6, h7⟩ := (hC'.and (((hφ.comp (hψ.comp hχ)).tendsto_atTop.eventually
    (hA.eventually_pageMeans_eq hF hd1 hN hNc)).and ((hψ.comp hχ).tendsto_atTop.eventually
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop C)))).exists
  have h8 := h5 (⟨fun t => (i (ψ (χ n))).1.1 (-t), (i (ψ (χ n))).1.2.1.comp contDiff_neg,
    (i (ψ (χ n))).1.2.2.comp_homeomorph (Homeomorph.neg ℝ)⟩, (i (ψ (χ n))).2) (α (ψ (χ n)))
      (β (ψ (χ n))) (closure_minimal (fun t ht => ?_) isClosed_Icc) (hiN _) (fun t => hα _ (-t))
        (hβ _)
  · refine (hC (ψ (χ n))).not_ge ((congrArg abs ((h6 _ _ (hv (ψ (χ n))).frame_eq _ (hiN (ψ (χ n)))
      (z (ψ (χ n)))).trans ?_)).trans_le (h8.trans (mul_le_mul_of_nonneg_right h7
        (mul_nonneg ((abs_nonneg _).trans (hα _ 0)) ((abs_nonneg _).trans (hβ _ (c.symm 0, 0)))))))
    refine (integral_neg_eq_self _ _).symm.trans (integral_congr_ae (.of_forall fun t => ?_))
    have h9 : (P.path (ψ (χ n)) t).1 = -(z (ψ (χ n)) (-t)).1 := by rw [hPp]
    change _ = _ * PlugField.curvature _ _ _ (P.path (ψ (χ n)) t)
    simp only [PlugField.curvature, h9]
    rfl
  · have h9 := hi _ (subset_tsupport _ ht)
    exact ⟨by linarith [h9.2], by linarith [h9.1]⟩

/-- **The means of exact lines are bounded** by the largest values of the weights, if the lines are
near a generator at early times. -/
theorem exists_forall_abs_pageMeans_le (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) (hε : (F 0).IsFine ε) (hN : IsCompact N)
    (hNc : N ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2) (R D : ℝ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ), ∀ᶠ r in atTop,
        ∀ v, (F n).IsMotion (A n) f κ v → ∀ z,
          IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
          (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D * r) →
          ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
            (∀ᶠ t in atBot, z t ∈ (F n).labelSet d ε r y k) →
              ∀ (i : Weight × PageFunction c) (α β : ℝ), tsupport i.1.1 ⊆ Icc (-R) R →
                tsupport i.2.1 ⊆ N → (∀ t, |i.1.1 t| ≤ α) → (∀ p, |i.2.1 p| ≤ β) →
                  |(F n).pageMeans hf (fun x => ∑ k, d x k • f k x) z i| ≤ C * (α * β) := by
  have hfin : {q : SymmetricProductSpace S g × ℕ | q.1 ∈ (torus fun j => range (a j)) ∩
      torus (fun j => range (b j)) ∧ q.2 < T}.Finite :=
    ((finite_generators hD.isCurveFamily_lower hD.isCurveFamily_upper hD.crosses).prod
      ((finite_lt_nat ⌈T⌉₊).subset fun k (hk : (k : ℝ) < T) => Nat.lt_ceil.2 hk)).subset
        fun q hq => hq
  choose! C hC using fun (q : SymmetricProductSpace S g × ℕ) (hq : q.1 ∈ (torus fun j =>
    range (a j)) ∩ torus (fun j => range (b j)) ∧ q.2 < T) => exists_forall_abs_pageMeans_le_of_mem
      hD hF hA hd hd1 hε hN hNc R D hq.1 hq.2
  obtain ⟨B, hB⟩ := (hfin.image C).bddAbove
  refine ⟨B, ?_⟩
  filter_upwards [(eventually_all_finite hfin).2 hC] with n hn f hf κ
  filter_upwards [(eventually_all_finite hfin).2 fun q hq => hn q hq f hf κ]
    with r hr v hv z hz hzD y hy k hk hl i α β h1 h2 h3 h4
  exact (hr (y, k) ⟨hy, hk⟩ v hv z hz hzD hl i α β h1 h2 h3 h4).trans (mul_le_mul_of_nonneg_right
    (hB ⟨(y, k), ⟨hy, hk⟩, rfl⟩) (mul_nonneg ((abs_nonneg _).trans (h3 0))
      ((abs_nonneg _).trans (h4 (c.symm 0, 0)))))

end SeibergWitten.HeegaardPlug
