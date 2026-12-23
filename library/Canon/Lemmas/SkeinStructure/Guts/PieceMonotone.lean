/-
Euler characteristics of nested collared pieces and of characteristic submanifolds.
-/
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.SkeinStructure.Guts.GutsEuler

/-!
# Nested pieces

In a compact oriented manifold each of whose boundary components carries a loop of infinite order,
let one collared piece with `π₁`-injective annuli lie in another.  Pushing the larger one out
along its collar makes the two frontiers disjoint, and what lies between them is a piece with
injective annuli, so of Euler characteristic at most zero.  Hence the larger piece has at most
the Euler characteristic of the smaller one.  As every fibred submanifold moves into a
characteristic one, the latter has the least Euler characteristic of bundle part.

## Main results

* `SkeinStructure.Guts.IsCollaredPiece.eulerCharacteristic_le_of_subset`.
* `SkeinStructure.Guts.eulerCharacteristic_intervalBundlePart_le`.
-/

open Set Topology AlgebraicTopology TopManifold Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X K Z : Type} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace Z]
  {Y Y' : Set X}

namespace IsCollaredPiece

/-- A homeomorphism carries a collared piece to one. -/
theorem image {c : K × ℝ → X} (h : IsCollaredPiece Y c) (e : X ≃ₜ X) :
    IsCollaredPiece (e '' Y) (e ∘ c) where
  isClosed := e.isClosed_image.2 h.isClosed
  isOpenEmbedding := e.isOpenEmbedding.comp h.isOpenEmbedding
  frontier_eq := by rw [← e.image_frontier, h.frontier_eq, ← range_comp]; rfl
  mem_iff k t := e.injective.mem_set_image.trans (h.mem_iff k t)

/-- A piece lies in the interior of its image under a push along the collar. -/
theorem exists_push_out [CompactSpace X] [T2Space X] [CompactSpace K] {c : K × ℝ → X}
    (h : IsCollaredPiece Y c) : ∃ e : X ≃ₜ X, Y ⊆ interior (e '' Y) := by
  classical
  let p : ℝ → ℝ := fun t => t + max 0 (1 - |t| / 2)
  have hpc : Continuous p := by fun_prop
  have hmono : StrictMono p := fun a b hab => by
    have h1 : |b| - |a| ≤ b - a :=
      (abs_sub_abs_le_abs_sub b a).trans (abs_of_pos (sub_pos.2 hab)).le
    have h2 : max 0 (1 - |a| / 2) ≤ max 0 (1 - |b| / 2) + (b - a) / 2 :=
      max_le (by linarith [le_max_left 0 (1 - |b| / 2)])
        (by linarith [le_max_right 0 (1 - |b| / 2)])
    dsimp only [p]
    linarith
  have hsurj : Function.Surjective p := by
    refine hpc.surjective (Filter.tendsto_atTop_mono (fun t => ?_) Filter.tendsto_id)
      (Filter.tendsto_atBot_mono (fun t => ?_) (Filter.tendsto_atBot_add_const_right _ 1
        Filter.tendsto_id))
    · exact le_add_of_nonneg_right (le_max_left _ _)
    · exact add_le_add le_rfl (max_le zero_le_one (by linarith [abs_nonneg t]))
  have hfix : ∀ t, t ∉ Icc (-2 : ℝ) 2 → p t = t := fun t ht => by
    have : 2 ≤ |t| := le_abs.2 (by
      simp only [mem_Icc, not_and_or, not_le] at ht
      exact ht.symm.imp (·.le) (fun h => by linarith))
    simp [p, max_eq_left (show 1 - |t| / 2 ≤ 0 by linarith)]
  let f : X → X := Function.extend c (fun q => c (q.1, p q.2)) id
  have hfc : ∀ q, f (c q) = c (q.1, p q.2) := fun q =>
    h.isOpenEmbedding.injective.extend_apply _ _ q
  have hout : ∀ {x}, x ∉ range c → f x = x := fun hx => Function.extend_apply' _ _ _ hx
  have hcl : IsClosed (c '' (univ ×ˢ Icc (-2 : ℝ) 2)) :=
    ((isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding.continuous).isClosed
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      refine h.isOpenEmbedding.continuousAt_iff.1 ?_
      rw [show f ∘ c = fun q => c (q.1, p q.2) from funext hfc]
      exact (h.isOpenEmbedding.continuous.comp (by fun_prop)).continuousAt
    · refine continuousAt_id.congr ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds fun hm => hx (image_subset_range _ _ hm)]
        with y hy
      by_cases hy' : y ∈ range c
      · obtain ⟨q, rfl⟩ := hy'
        rw [hfc, hfix _ fun hm => hy ⟨q, ⟨trivial, hm⟩, rfl⟩]
        rfl
      · exact (hout hy').symm
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
      · obtain ⟨q, rfl⟩ := hx
        obtain ⟨q', rfl⟩ := hy
        rw [hfc, hfc] at hxy
        obtain ⟨h1, h2⟩ := Prod.mk.inj (h.isOpenEmbedding.injective hxy)
        rw [show q = q' from Prod.ext h1 (hmono.injective h2)]
      · obtain ⟨q, rfl⟩ := hx
        rw [hfc, hout hy] at hxy
        exact absurd ⟨_, hxy⟩ hy
      · obtain ⟨q, rfl⟩ := hy
        rw [hfc, hout hx] at hxy
        exact absurd ⟨_, hxy.symm⟩ hx
      · rwa [hout hx, hout hy] at hxy
    · by_cases hy : y ∈ range c
      · obtain ⟨⟨k, t⟩, rfl⟩ := hy
        obtain ⟨s, rfl⟩ := hsurj t
        exact ⟨c (k, s), hfc _⟩
      · exact ⟨y, hout hy⟩
  let e : X ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hcont
  refine ⟨e, fun x hx => ?_⟩
  rw [← e.image_interior]
  by_cases hr : x ∈ range c
  · obtain ⟨⟨k, t⟩, rfl⟩ := hr
    obtain ⟨s, rfl⟩ := hsurj t
    have hs : s < 0 := hmono.lt_iff_lt.1 (((h.mem_iff k _).1 hx).trans_lt (by norm_num [p]))
    refine ⟨c (k, s), interior_maximal ?_
      (h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
      ⟨(k, s), ⟨trivial, hs⟩, rfl⟩, hfc _⟩
    rintro _ ⟨⟨k', t'⟩, ht', rfl⟩
    exact (h.mem_iff k' t').2 ht'.2.le
  · refine ⟨x, by_contra fun hi => hr ?_, hout hr⟩
    obtain ⟨k, hk⟩ := h.frontier_eq.subset ⟨subset_closure hx, hi⟩
    exact ⟨_, hk⟩

/-- The collar can be squeezed into any open set containing the piece. -/
theorem exists_squeeze [CompactSpace K] {c : K × ℝ → X} (h : IsCollaredPiece Y c) {U : Set X}
    (hU : IsOpen U) (hYU : Y ⊆ U) :
    ∃ c' : K × ℝ → X, IsCollaredPiece Y c' ∧ range c' ⊆ U ∧ ∀ k, c' (k, 0) = c (k, 0) := by
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage h.isOpenEmbedding.continuous) (by
      rintro ⟨k, t⟩ ⟨-, ht⟩
      obtain rfl : t = 0 := ht
      exact hYU (h.middle_mem k))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  have hs := turnSqueeze_spec (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hδ
  simp only [one_mul] at hs
  refine ⟨fun p => c (p.1, turnSqueeze δ p.2), ⟨h.isClosed, h.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (isOpenEmbedding_turnSqueeze hδ.ne')), ?_,
    fun k t => (h.mem_iff _ _).trans (hs t).2.1⟩, ?_, fun k => ?_⟩
  · simp only [(hs 0).2.2]
    exact h.frontier_eq
  · rintro _ ⟨⟨k, t⟩, rfl⟩
    exact huv ⟨hu (mem_univ k), hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]
                                          exact (hs t).1)⟩
  · simp only [(hs 0).2.2]

/-- Two disjoint pieces make a piece with the middles of both. -/
theorem exists_union [CompactSpace X] [T2Space X] [CompactSpace Z] {k k' : ℕ}
    {c : (Fin k × Z) × ℝ → X} {c' : (Fin k' × Z) × ℝ → X} (h : IsCollaredPiece Y c)
    (h' : IsCollaredPiece Y' c') (hd : Disjoint Y Y') :
    ∃ d : (Fin (k + k') × Z) × ℝ → X, IsCollaredPiece (Y ∪ Y') d ∧
      ∀ i, (∃ j, ∀ z, d ((i, z), 0) = c ((j, z), 0)) ∨
        ∃ j, ∀ z, d ((i, z), 0) = c' ((j, z), 0) := by
  obtain ⟨U, V, hU, hV, hYU, hYV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact h.isClosed.isCompact h'.isClosed.isCompact hd
  obtain ⟨a, ha, haU, ha0⟩ := h.exists_squeeze hU hYU
  obtain ⟨b, hb, hbV, hb0⟩ := h'.exists_squeeze hV hYV
  let e : (Fin (k + k') × Z) × ℝ ≃ₜ ((Fin k × Z) × ℝ) ⊕ ((Fin k' × Z) × ℝ) :=
    ((((finSumFinEquiv (m := k) (n := k')).symm.toHomeomorphOfDiscrete).prodCongr
      (Homeomorph.refl Z)).trans Homeomorph.sumProdDistrib).prodCongr (Homeomorph.refl ℝ)
      |>.trans Homeomorph.sumProdDistrib
  have ho : IsOpenEmbedding (Sum.elim a b) := ha.isOpenEmbedding.sumElim hb.isOpenEmbedding
    (ha.isOpenEmbedding.injective.sumElim hb.isOpenEmbedding.injective fun p q hpq =>
      disjoint_left.1 hUV (haU (mem_range_self p)) (hpq ▸ hbV (mem_range_self q)))
  have hl : ∀ i z t, (Sum.elim a b ∘ e) ((Fin.castAdd k' i, z), t) = a ((i, z), t) :=
    fun i z t => by simp [e, Equiv.toHomeomorphOfDiscrete]
  have hr : ∀ i z t, (Sum.elim a b ∘ e) ((Fin.natAdd k i, z), t) = b ((i, z), t) :=
    fun i z t => by simp [e, Equiv.toHomeomorphOfDiscrete]
  have hmem : ∀ q t, (Sum.elim a b ∘ e) (q, t) ∈ Y ∪ Y' ↔ t ≤ 0 := by
    rintro ⟨i, z⟩ t
    induction i using Fin.addCases with
    | left i =>
      rw [hl]
      exact ⟨fun hm => (ha.mem_iff _ _).1 (hm.resolve_right fun hm' =>
        disjoint_left.1 hUV (haU (mem_range_self _)) (hYV hm')),
        fun ht => Or.inl ((ha.mem_iff _ _).2 ht)⟩
    | right i =>
      rw [hr]
      exact ⟨fun hm => (hb.mem_iff _ _).1 (hm.resolve_left fun hm' =>
        disjoint_left.1 hUV (hYU hm') (hbV (mem_range_self _))),
        fun ht => Or.inr ((hb.mem_iff _ _).2 ht)⟩
  refine ⟨Sum.elim a b ∘ e, ⟨h.isClosed.union h'.isClosed, ho.comp e.isOpenEmbedding, ?_, hmem⟩,
    fun i => ?_⟩
  · refine Subset.antisymm ((frontier_union_subset Y Y').trans ?_) ?_
    · refine union_subset (inter_subset_left.trans ?_) (inter_subset_right.trans ?_)
      · rw [ha.frontier_eq]
        rintro _ ⟨⟨i, z⟩, rfl⟩
        exact ⟨(Fin.castAdd k' i, z), hl i z 0⟩
      · rw [hb.frontier_eq]
        rintro _ ⟨⟨i, z⟩, rfl⟩
        exact ⟨(Fin.natAdd k i, z), hr i z 0⟩
    · rintro _ ⟨q, rfl⟩
      refine ⟨subset_closure ((hmem q 0).2 le_rfl), fun hi => ?_⟩
      have hc : Continuous fun t : ℝ => (Sum.elim a b ∘ e) (q, t) :=
        (ho.comp e.isOpenEmbedding).continuous.comp (by fun_prop)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
        (hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi) (x := 0))
      have := (hmem q (ε / 2)).1 (interior_subset (hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)))
      linarith
  · induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, fun z => (hl i z 0).trans (ha0 _)⟩
    | right i => exact Or.inr ⟨i, fun z => (hr i z 0).trans (hb0 _)⟩

/-- **A piece inside another has at least its Euler characteristic**, when both have injective
annuli and every boundary component of the manifold carries a loop of infinite order. -/
theorem eulerCharacteristic_le_of_subset [CompactSpace X] (hX : IsTopologicalManifold 3 X)
    (μ : ROrientation ℤ 3 ↥(boundary 3 X)ᶜ)
    (hloop : ∀ x : boundary 3 X, ∃ y ∈ connectedComponent x,
      ∃ γ : FundamentalGroup (boundary 3 X) y,
        ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ))
    {k k' : ℕ} {c : (Fin k × (Circle × I)) × ℝ → X} {c' : (Fin k' × (Circle × I)) × ℝ → X}
    (h : IsCollaredPiece Y c) (hinj : ∀ i, IsPi1Injective (range fun p => c ((i, p), 0)))
    (h' : IsCollaredPiece Y' c') (hinj' : ∀ i, IsPi1Injective (range fun p => c' ((i, p), 0)))
    (hsub : Y ⊆ Y') : eulerCharacteristic ↥Y' ≤ eulerCharacteristic ↥Y := by
  have := hX.t2Space
  obtain ⟨e, he⟩ := h'.exists_push_out
  have g := h'.image e
  have hginj : ∀ i, IsPi1Injective (range fun p => (e ∘ c') ((i, p), -(0 : ℝ))) := fun i => by
    simpa [← range_comp, Function.comp_def] using (hinj' i).image e
  have hd : Disjoint Y (closure (e '' Y')ᶜ) := by
    rw [closure_compl, disjoint_compl_right_iff_subset]
    exact hsub.trans he
  obtain ⟨d, hu, hmid⟩ := h.exists_union g.flip hd
  have hdinj : ∀ i, IsPi1Injective (range fun p => d ((i, p), -(0 : ℝ))) := fun i => by
    rcases hmid i with ⟨j, hj⟩ | ⟨j, hj⟩
    · simpa [hj] using hinj j
    · simpa [hj] using hginj j
  -- homology of finite type
  have hA : ∀ n, IsTopologicalManifold 2 (Fin n × (Circle × I)) := isTopologicalManifold_fin_prod
    (isTopologicalManifold_circle.prod_one isTopologicalManifold_unitInterval)
  obtain ⟨N₀, fX⟩ := hX.exists_isHomologyFinite
  obtain ⟨N₁, f₁⟩ := (hA k).exists_isHomologyFinite
  obtain ⟨N₂, f₂⟩ := (hA k').exists_isHomologyFinite
  obtain ⟨N₃, f₃⟩ := (hA (k + k')).exists_isHomologyFinite
  let N := max (max N₀ N₁) (max N₂ N₃)
  replace fX := fX.mono (show N₀ ≤ N by omega)
  replace f₁ := f₁.mono (show N₁ ≤ N by omega)
  replace f₂ := f₂.mono (show N₂ ≤ N by omega)
  replace f₃ := f₃.mono (show N₃ ≤ N by omega)
  have haddY := g.eulerCharacteristic_add fX f₂
  have haddU := hu.eulerCharacteristic_add fX f₃
  have hzero : ∀ n, eulerCharacteristic (Fin n × (Circle × I)) = 0 :=
    eulerCharacteristic_fin_prod_circle_prod isTopologicalManifold_unitInterval
  rw [hzero, sub_zero, ← eulerCharacteristic_eq_of_homeomorph (e.image Y')] at haddY
  rw [hzero, sub_zero] at haddU
  -- the Euler characteristic of the disjoint union
  let s : ↥Y ⊕ ↥(closure (e '' Y')ᶜ) → X := Sum.elim Subtype.val Subtype.val
  have hs : IsEmbedding s := ((h.isClosed.isClosedEmbedding_subtypeVal).sumElim
    g.flip.isClosed.isClosedEmbedding_subtypeVal (Subtype.val_injective.sumElim
      Subtype.val_injective fun a b hab => disjoint_left.1 hd a.2 (hab ▸ b.2))).isEmbedding
  have hsum := eulerCharacteristic_eq_of_homeomorph (hs.toHomeomorph.trans (Homeomorph.setCongr
    (show range s = Y ∪ closure (e '' Y')ᶜ by
      rw [Sum.elim_range, Subtype.range_coe, Subtype.range_coe])))
  rw [((h.isHomologyFinite fX f₁).sum (g.flip.isHomologyFinite fX f₂)).2] at hsum
  -- what lies between
  have hW := eulerCharacteristic_nonpos_of_isCollaredPiece hX μ hu.flip hdinj hloop
    (isClopen_univ (X := ↥(closure (Y ∪ closure (e '' Y')ᶜ)ᶜ)))
  rw [eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ _)] at hW
  omega

end IsCollaredPiece

/-- **A characteristic submanifold has the least Euler characteristic of bundle part** among
fibred submanifolds, when every boundary component of the manifold carries a loop of infinite
order. -/
theorem eulerCharacteristic_intervalBundlePart_le {P C C' : Set X}
    (hC : IsCharacteristicSubmanifold P C)
    (hloop : ∀ x : boundary 3 X, ∃ y ∈ connectedComponent x,
      ∃ γ : FundamentalGroup (boundary 3 X) y,
        ¬ IsOfFinOrder (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y γ))
    (hC' : IsFibredSubmanifold P C') :
    eulerCharacteristic ↥(intervalBundlePart P C) ≤
      eulerCharacteristic ↥(intervalBundlePart P C') := by
  obtain ⟨⟨hX, hXc, ⟨o⟩, -⟩, hfib, -, habs⟩ := id hC
  have := hX.t2Space
  obtain ⟨μ⟩ := o.nonempty_rOrientation
  obtain ⟨k, c, hc, hinj⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hfib
  obtain ⟨k', c', hc', hinj'⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC'
  obtain ⟨h, -, -, -, hsub⟩ := habs C' hC'
  rw [eulerCharacteristic_intervalBundlePart_eq hX μ hc hfib.2.2.1,
    eulerCharacteristic_intervalBundlePart_eq hX μ hc' hC'.2.2.1,
    eulerCharacteristic_eq_of_homeomorph ((h 1).image C')]
  refine (hc'.image (h 1)).eulerCharacteristic_le_of_subset hX μ hloop (fun i => ?_) hc hinj hsub
  simpa [← range_comp, Function.comp_def] using (hinj' i).image (h 1)

end SkeinStructure.Guts

end
