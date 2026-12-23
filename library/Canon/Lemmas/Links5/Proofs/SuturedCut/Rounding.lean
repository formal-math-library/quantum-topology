/-
The rounded cut with its sutures is carried onto the cut with corners.
-/
import Canon.Lemmas.Links5.Proofs.SuturedCut.Columns
import Canon.Lemmas.Links5.Proofs.SuturedCut.Narrow
import Canon.Lemmas.Links5.Proofs.SuturedCut.Pattern
import Canon.Lemmas.Manifold.InteriorNearBoundary

/-!
# From the rounded cut to the cut with corners

A sutured manifold that is a copy of the rounded cut of a piece is mapped onto the cut with corners.
The map carries `R₊`, `R₋` and the annuli to the parts of the edge that are made for them, and in
every component it agrees somewhere with the copy.

## Main results

* `Links5.SuturedCut.exists_roundingMap`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Sutured Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

/-- An open set of interior points that meets every component of the interior contains a compact
set that is a neighbourhood of a point in every component. -/
theorem exists_compact_meeting {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {O : Set M} (hO : IsOpen O) (hmeet : ∀ x ∈ (𝓡∂ 3).interior M,
      ∃ z ∈ connectedComponentIn ((𝓡∂ 3).interior M) x, z ∈ O) :
    ∃ P, IsCompact P ∧ P ⊆ O ∧ ∀ x ∈ (𝓡∂ 3).interior M,
      ∃ z ∈ connectedComponentIn ((𝓡∂ 3).interior M) x, P ∈ 𝓝 z := by
  classical
  have hW : ∀ x : M, ∃ W ∈ 𝓝 x, ∃ s, IsPreconnected s ∧ s ⊆ (𝓡∂ 3).interior M ∧
      (𝓡∂ 3).interior M ∩ W ⊆ s := fun x => by
    obtain ⟨W, hW, s, hs, hsO, hWs⟩ :=
      Manifold.exists_nhds_isPreconnected_interior (I := 𝓡∂ 3) (x := x) univ_mem
    rw [ModelWithCorners.compl_boundary] at hsO hWs
    exact ⟨W, hW, s, hs, fun z hz => (hsO hz).2, hWs⟩
  choose W hW s hs hsi hWs using hW
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover W fun x _ => hW x
  -- one point in every component that a chosen neighbourhood meets
  have hz : ∀ x : M, ((𝓡∂ 3).interior M ∩ W x).Nonempty →
      ∃ z ∈ O, ∀ w ∈ (𝓡∂ 3).interior M ∩ W x, z ∈ connectedComponentIn ((𝓡∂ 3).interior M) w := by
    rintro x ⟨w₀, hw₀⟩
    obtain ⟨z, hz, hzO⟩ := hmeet w₀ hw₀.1
    refine ⟨z, hzO, fun w hw => ?_⟩
    rwa [connectedComponentIn_eq ((hs x).subset_connectedComponentIn (hWs x hw) (hsi x)
      (hWs x hw₀))]
  choose! z hzO hzc using hz
  obtain ⟨P, hP, hPz, hPO⟩ := exists_compact_between
    ((t.filter fun x => ((𝓡∂ 3).interior M ∩ W x).Nonempty).finite_toSet.image z).isCompact hO (by
      rintro _ ⟨x, hx, rfl⟩
      exact hzO x (Finset.mem_filter.1 hx).2)
  refine ⟨P, hP, hPO, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  have hne : ((𝓡∂ 3).interior M ∩ W y).Nonempty := ⟨x, hx, hxy⟩
  exact ⟨z y, hzc y hne x ⟨hx, hxy⟩, mem_interior_iff_mem_nhds.1
    (hPz ⟨y, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hy, hne⟩), rfl⟩)⟩

/-- A change of the point that keeps the side and the gauge, where the gauge is small, and the sides
of two levels of `s` keeps the part above the new sutures. -/
theorem mem_upper_iff_of_eq {N : Type*} {s u g : N → ℝ} {a ε δ κ : ℝ} {x x' : N}
    (ha : 0 < a) (hκ : 4 * ε < a * κ) (hε : 0 < ε)
    (hg : g x < κ ∨ g x' < κ → u x' = u x ∧ g x' = g x) (h1 : δ < s x' ↔ δ < s x)
    (h2 : -δ < s x' ↔ -δ < s x) : x' ∈ upper s u g a ε δ ↔ x ∈ upper s u g a ε δ := by
  simp only [upper, mem_ofPred_eq, h1, h2]
  by_cases h : g x < κ ∨ g x' < κ
  · rw [(hg h).1, (hg h).2]
  · rw [not_or, not_lt, not_lt] at h
    have h3 : 4 * ε < a * g x := hκ.trans_le (mul_le_mul_of_nonneg_left h.1 ha.le)
    have h4 : 4 * ε < a * g x' := hκ.trans_le (mul_le_mul_of_nonneg_left h.2 ha.le)
    have h5 : ¬ a * g x < ε := by linarith
    have h6 : ¬ a * g x' < ε := by linarith
    simp only [h3.not_ge, h4.not_ge, h5, h6, and_false, false_and, not_false_eq_true, and_true,
      or_false]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {oN : Manifold.Orientation (𝓡 3) N}
  {P : Piece N} {φ : N → ℂ}

/-- **From the rounded cut to the cut with corners.**  The map `Ψ` carries the sutured manifold onto
the cut with corners, its parts to those of the edge, and agrees with a copy `f'` near a closed set
that is a neighbourhood of a point in every component. -/
theorem exists_roundingMap (hφ : P.IsSheet φ) : ∃ κ > 0, ∃ y > 0, ∀ m : ℝ → ℝ, Continuous m →
    StrictMono m → 0 < m 0 → m 0 < κ → (∀ t, y ≤ t → m t = t) → ∀ δ ∈ Ioo 0 κ,
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ s : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s →
      (∀ x, P.cutHeight φ ε x = 0 →
        (0 < s x ↔ 0 < P.cutSign φ x) ∧ (s x = 0 ↔ P.cutSign φ x = 0)) →
      (∀ x, P.cutHeight φ ε x = 0 → s x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ ε y, s y)) x)) →
      ∀ (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
        [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
        (o' : Manifold.Orientation (𝓡∂ 3) M') (γ' : SuturedManifold o') (f : M' → N),
        γ'.IsSideCopy oN (P.cutHeight φ ε) s f → ∃ f' Ψ : M' → N,
          γ'.IsSideCopy oN (P.cutHeight φ ε) s f' ∧ Continuous Ψ ∧ Injective Ψ ∧
          range Ψ = cornerCut P.height (Piece.cutGauge φ) m ε ∧
          Ψ '' (𝓡∂ 3).boundary M' = cornerEdge P.height (Piece.cutGauge φ) m ε ∧
          Ψ '' γ'.annuli = cornerEdge P.height (Piece.cutGauge φ) m ε \
            (upper P.sign (fun x => (φ x).im) (Piece.cutGauge φ) (m 0) ε δ ∪
              upper (-P.sign) (fun x => -(φ x).im) (Piece.cutGauge φ) (m 0) ε δ) ∧
          Ψ '' γ'.rPlus = closure (upper P.sign (fun x => (φ x).im) (Piece.cutGauge φ) (m 0) ε δ ∩
            cornerEdge P.height (Piece.cutGauge φ) m ε) ∧
          Ψ '' γ'.rMinus =
            closure (upper (-P.sign) (fun x => -(φ x).im) (Piece.cutGauge φ) (m 0) ε δ ∩
              cornerEdge P.height (Piece.cutGauge φ) m ε) ∧
          ∃ K, IsClosed K ∧ (∀ p ∈ K, (𝓡∂ 3).IsInteriorPoint p → Ψ =ᶠ[𝓝 p] f') ∧
            ∀ x ∈ (𝓡∂ 3).interior M',
              ∃ z ∈ connectedComponentIn ((𝓡∂ 3).interior M') x, K ∈ 𝓝 z := by
  obtain ⟨κ₁, hκ₁, y, hy, hcol⟩ := exists_columnMap hφ
  obtain ⟨κ₂, hκ₂, hpat⟩ := exists_patternIsotopy hφ
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, y, hy, fun m hmc hm hm0 hmκ hmy δ hδ => ?_⟩
  rw [lt_min_iff] at hmκ
  have hδ' := lt_min_iff.1 hδ.2
  obtain ⟨ε₁, hε₁, hcol⟩ := hcol m hmc hm hm0 hmy
  obtain ⟨ε₂, hε₂, hpat⟩ := hpat δ ⟨hδ.1, hδ'.2⟩ (m 0) ⟨hm0, hmκ.2⟩
  refine ⟨min (min ε₁ ε₂) (m 0 * κ₁ / 4), lt_min (lt_min hε₁ hε₂) (by positivity),
    fun ε hε s hs hss htr M' _ _ _ _ _ o' γ' f hf => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  rw [lt_min_iff, lt_min_iff] at hεlt
  obtain ⟨hreach, F, hFc, hFi, hFcut, hFedge, hFy, hFs⟩ := hcol ε ⟨hε0, hεlt.1.1⟩
  obtain ⟨δ₀, hδ₀, hpat⟩ := hpat ε ⟨hε0, hεlt.1.2⟩ s hs hss htr
  obtain ⟨f', δ', hδ'0, hδ'lt, hf', -, hfA, -, -, hfP, hfM⟩ := exists_narrowCopy hf hδ₀
  obtain ⟨G, hGc, hGb, hG0, hG1⟩ := hpat δ' ⟨hδ'0, hδ'lt⟩
  set B := (𝓡∂ 3).boundary M'
  have hmem : ∀ x, 0 ≤ P.cutHeight φ ε (f' x) := fun x => hf'.range_eq.subset (mem_range_self x)
  let β : B ≃ₜ {x // P.cutHeight φ ε x = 0} :=
    (hf'.isEmbedding.homeomorphImage B).trans (Homeomorph.setCongr hf'.image_boundary)
  have hβ : ∀ b, (β b : N) = f' b := fun _ => rfl
  have hβ' : ∀ x, f' (β.symm x) = x := fun x => by rw [← hβ, β.apply_symm_apply]
  -- a compact set in the interior, high in the piece, which meets every component
  have hint : ∀ x, x ∈ (𝓡∂ 3).interior M' ↔ 0 < P.cutHeight φ ε (f' x) := fun x => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← hf'.isEmbedding.injective.mem_set_image,
      hf'.image_boundary]
    exact ⟨fun h => (hmem x).lt_of_ne' h, fun h => h.ne'⟩
  have hOo : IsOpen {p | p ∈ (𝓡∂ 3).interior M' ∧ 2 * y < P.height (f' p)} :=
    ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).inter (isOpen_lt continuous_const
      (P.continuous_height.comp hf'.isEmbedding.continuous))
  obtain ⟨K, hK, hKO, hKm⟩ := exists_compact_meeting hOo fun x hx => by
    obtain ⟨z, hz, hzy⟩ := hreach (f' x) ((hint x).1 hx)
    set C := connectedComponentIn {x | 0 < P.cutHeight φ ε x} (f' x)
    have hC : C ⊆ {x | 0 < P.cutHeight φ ε x} := connectedComponentIn_subset _ _
    have hCr : C ⊆ range f' := fun w hw => hf'.range_eq.superset
      (show 0 ≤ P.cutHeight φ ε w from le_of_lt (hC hw))
    have hpre : IsPreconnected (f' ⁻¹' C) := by
      rw [← hf'.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset hCr]
      exact isPreconnected_connectedComponentIn
    obtain ⟨p, rfl⟩ := hCr hz
    have hp : p ∈ connectedComponentIn ((𝓡∂ 3).interior M') x :=
      hpre.subset_connectedComponentIn (mem_connectedComponentIn ((hint x).1 hx))
        (fun w hw => (hint w).2 (hC hw)) hz
    exact ⟨p, hp, connectedComponentIn_subset _ _ hp, hzy⟩
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hOo hKO
  obtain ⟨T, hT, hTL⟩ := exists_boundaryExtension (G := fun r b => β.symm (G r (β b)))
    (β.symm.continuous.comp
      (hGc.comp (continuous_fst.prodMk (β.continuous.comp continuous_snd))))
    (fun r => β.symm.bijective.comp ((hGb r).comp β.bijective))
    (fun b => by simp only [hG0, β.symm_apply_apply]) hL fun x hx => (hLO hx).1
  have hTb : ∀ b : B, f' (T b) = G 1 (β b) := fun b => by rw [hT, hβ']
  have hΨc : Continuous fun x => F (f' (T x)) :=
    hFc.comp_continuous (hf'.isEmbedding.continuous.comp T.continuous) fun x => hmem _
  have hΨi : Injective fun x => F (f' (T x)) := fun x x' h =>
    T.injective (hf'.isEmbedding.injective (hFi (hmem _) (hmem _) h))
  have hΨB : (fun x => F (f' (T x))) '' B = cornerEdge P.height (Piece.cutGauge φ) m ε := by
    rw [← hFedge]
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, (hTb ⟨b, hb⟩).symm ▸ (G 1 (β ⟨b, hb⟩)).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨w, hw⟩ := (hGb 1).2 ⟨x, hx⟩
      refine ⟨β.symm w, (β.symm w).2, ?_⟩
      show F (f' (T (β.symm w))) = F x
      rw [hTb, β.apply_symm_apply, hw]
  -- the parts of the edge
  set U := upper P.sign (fun x => (φ x).im) (Piece.cutGauge φ) (m 0) ε δ
  set V := upper (-P.sign) (fun x => -(φ x).im) (Piece.cutGauge φ) (m 0) ε δ
  have hδκ : δ ∈ Ioo (-κ₁) κ₁ ∧ -δ ∈ Ioo (-κ₁) κ₁ := by
    refine ⟨⟨?_, hδ'.1⟩, ?_, ?_⟩ <;> linarith [hδ.1, hδ'.1]
  have hgauge : ∀ x, 0 ≤ P.cutHeight φ ε x →
      Piece.cutGauge φ x < κ₁ ∨ Piece.cutGauge φ (F x) < κ₁ →
        (φ (F x)).im = (φ x).im ∧ Piece.cutGauge φ (F x) = Piece.cutGauge φ x := fun x hx h => by
    have h1 := (hFs x hx).1 h
    exact ⟨congrArg _ h1, congrArg (fun z => Complex.normSq (z - 1)) h1⟩
  have hU : ∀ x, 0 ≤ P.cutHeight φ ε x → (F x ∈ U ↔ x ∈ U) := fun x hx =>
    mem_upper_iff_of_eq hm0 (by linarith [hεlt.2]) hε0 (hgauge x hx) ((hFs x hx).2 _ hδκ.1).1
      ((hFs x hx).2 _ hδκ.2).1
  have hV : ∀ x, 0 ≤ P.cutHeight φ ε x → (F x ∈ V ↔ x ∈ V) := fun x hx =>
    mem_upper_iff_of_eq hm0 (by linarith [hεlt.2]) hε0
      (fun h => ⟨congrArg _ (hgauge x hx h).1, (hgauge x hx h).2⟩)
      (by simpa only [Pi.neg_apply, lt_neg] using ((hFs x hx).2 _ hδκ.2).2)
      (by simpa only [Pi.neg_apply, neg_lt_neg_iff] using ((hFs x hx).2 _ hδκ.1).2)
  have hpart : ∀ {A C : Set N}, (∀ x, 0 ≤ P.cutHeight φ ε x → (F x ∈ A ↔ x ∈ A)) →
      (∀ x : {x // P.cutHeight φ ε x = 0}, (G 1 x : N) ∈ A ↔ (x : N) ∈ C) →
      (fun x => F (f' (T x))) '' {b | b ∈ B ∧ f' b ∈ C} =
        A ∩ cornerEdge P.height (Piece.cutGauge φ) m ε := fun {A C} h1 h2 => by
    have key : ∀ b ∈ B, F (f' (T b)) ∈ A ↔ f' b ∈ C := fun b hb => by
      rw [h1 _ (hmem _), hTb ⟨b, hb⟩, h2]
      rfl
    rw [← hΨB]
    ext z
    constructor
    · rintro ⟨b, ⟨hb, hbC⟩, rfl⟩
      exact ⟨(key b hb).2 hbC, b, hb, rfl⟩
    · rintro ⟨hz, b, hb, rfl⟩
      exact ⟨b, ⟨hb, (key b hb).1 hz⟩, rfl⟩
  have hUp := hpart (C := {x | δ' < s x}) hU fun x => (hG1 x).1
  have hVp := hpart (C := {x | s x < -δ'}) hV fun x => (hG1 x).2
  have hcl : ∀ {R : Set M'} {A C : Set N}, f' '' R = closure {x | P.cutHeight φ ε x = 0 ∧ x ∈ C} →
      (fun x => F (f' (T x))) '' {b | b ∈ B ∧ f' b ∈ C} = A →
      (fun x => F (f' (T x))) '' R = closure A := fun {R A C} h1 h2 => by
    have h3 : f' '' {b | b ∈ B ∧ f' b ∈ C} = {x | P.cutHeight φ ε x = 0 ∧ x ∈ C} := by
      ext z
      constructor
      · rintro ⟨b, ⟨hb, hbC⟩, rfl⟩
        exact ⟨hf'.image_boundary.subset (mem_image_of_mem f' hb), hbC⟩
      · rintro ⟨hz, hzC⟩
        obtain ⟨b, hb, rfl⟩ := hf'.image_boundary.superset hz
        exact ⟨b, ⟨hb, hzC⟩, rfl⟩
    have hfc := hf'.contMDiff.continuous.isClosedEmbedding hf'.isEmbedding.injective
    rw [← h3, hfc.closure_image_eq] at h1
    rw [← h2, (hΨc.isClosedEmbedding hΨi).closure_image_eq,
      hf'.isEmbedding.injective.image_injective h1]
  refine ⟨f', fun x => F (f' (T x)), hf', hΨc, hΨi, ?_, hΨB, ?_, hcl hfP hUp, hcl hfM hVp,
    K, hK.isClosed, fun p hp _ => ?_, hKm⟩
  · rw [← hFcut, ← hf'.range_eq]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, mem_range_self (T x), rfl⟩
    · rintro ⟨-, ⟨x, rfl⟩, rfl⟩
      exact ⟨T.symm x, by simp only [T.apply_symm_apply]⟩
  · have hA : γ'.annuli = B \ ({b | b ∈ B ∧ f' b ∈ {x | δ' < s x}} ∪
        {b | b ∈ B ∧ f' b ∈ {x | s x < -δ'}}) := by
      ext x
      have hB : x ∈ B ↔ P.cutHeight φ ε (f' x) = 0 := by
        rw [← hf'.isEmbedding.injective.mem_set_image, hf'.image_boundary]
        rfl
      rw [← hf'.isEmbedding.injective.mem_set_image, hfA]
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_union, ← hB, not_or, not_and, not_lt, abs_le]
      exact and_congr_right fun h => ⟨fun h' => ⟨fun _ => h'.2, fun _ => h'.1⟩,
        fun h' => ⟨h'.2 h, h'.1 h⟩⟩
    rw [hA, image_sdiff hΨi, image_union, hUp, hVp, hΨB, ← union_inter_distrib_right,
      sdiff_inter_self_eq_sdiff]
  · filter_upwards [mem_interior_iff_mem_nhds.1 (hKL hp)] with q hq
    rw [hTL q hq]
    exact hFy _ (hLO hq).2.le

end Links5.SuturedCut

end
