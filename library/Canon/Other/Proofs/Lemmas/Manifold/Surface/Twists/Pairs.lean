import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandDisplacements
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.DisjointPair
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement

/-!
# Two curves in an open set

Two curves crossing once leave an open set connected if the first does. A curve which separates
an open connected set cuts it into two connected parts, each adjacent to the whole curve, and
surgery along its arcs turns non-separating curves into ones which miss it. So of two disjoint
curves which separate together, the rests of the one are rests of the other.

## Main results

* `Canon.isPreconnected_diff_diff_of_meetsOnce`
* `Canon.exists_parts_of_not_isPreconnected_diff`
* `Canon.exists_disjoint_of_separating`, `Canon.exists_disjoint_system_of_separating`,
  `Canon.exists_disjoint_system_of_separating_two`,
  `Canon.exists_disjoint_system_of_separating_meetsOnce`
* `Canon.isPreconnected_diff_iUnion_of_separating_pair`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

section Topology

variable {X : Type*} [TopologicalSpace X] {W B N : Set X}

/-- An open part of the complement of a set which stays off a neighbourhood of the set is empty,
the whole being connected and meeting the set. -/
private lemma eq_empty_of_isolated {C D : Set X} (hW : IsPreconnected W) (hC : IsOpen C)
    (hD : IsOpen D) (hN : IsOpen N) (hCW : C ⊆ W) (hcov : W \ B ⊆ C ∪ D) (hCD : Disjoint C D)
    (hBN : W ∩ B ⊆ N) (hCN : Disjoint C N) (hne : (W ∩ B).Nonempty) : C = ∅ := by
  by_contra h
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 h
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, -, hzC, hzD | hzN⟩ := hW C (D ∪ N) hC (hD.union hN)
    (fun p hp => by
      by_cases hpB : p ∈ B
      · exact .inr (.inr (hBN ⟨hp, hpB⟩))
      · exact (hcov ⟨hp, hpB⟩).imp id Or.inl)
    ⟨x, hCW hx, hx⟩ ⟨y, hy.1, .inr (hBN hy)⟩
  · exact disjoint_left.1 hCD hzC hzD
  · exact disjoint_left.1 hCN hzC hzN

/-- A closed set leaves an open connected set connected if the two sides of it lie in one connected
part of the complement. -/
private lemma isPreconnected_diff_of_sides (hW : IsPreconnected W) (hWo : IsOpen W)
    (hB : IsClosed B) (hN : IsOpen N) (hBN : W ∩ B ⊆ N) {P : Set X} (hP : IsPreconnected P)
    (hPW : P ⊆ W \ B) (hNP : (W ∩ N) \ B ⊆ P) : IsPreconnected (W \ B) := by
  rcases (W ∩ B).eq_empty_or_nonempty with h0 | h0
  · rwa [sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 h0)]
  intro u v hu hv hcov hxu hxv
  by_contra hne
  have hex : ∀ p ∈ W \ B, p ∈ u → p ∈ v → False := fun p hp h₁ h₂ => hne ⟨p, hp, h₁, h₂⟩
  have key : ∀ a c : Set X, IsOpen a → IsOpen c → W \ B ⊆ a ∪ c →
      (∀ p ∈ W \ B, p ∈ a → p ∈ c → False) → P ⊆ a → ((W \ B) ∩ c).Nonempty → False := by
    intro a c ha hc hac hex' hPa hxc
    refine hxc.ne_empty (eq_empty_of_isolated hW ((hWo.sdiff hB).inter hc)
      ((hWo.sdiff hB).inter ha) hN (fun p hp => hp.1.1) (fun p hp => ?_) ?_ hBN ?_ h0)
    · exact (hac hp).elim (fun h => .inr ⟨hp, h⟩) fun h => .inl ⟨hp, h⟩
    · exact disjoint_left.2 fun p hp hp' => hex' p hp.1 hp'.2 hp.2
    · exact disjoint_left.2 fun p hp hpN =>
        hex' p hp.1 (hPa (hNP ⟨⟨hp.1.1, hpN⟩, hp.1.2⟩)) hp.2
  by_cases hPv : (P ∩ v).Nonempty
  · refine key v u hv hu (union_comm u v ▸ hcov) (fun p hp h₁ h₂ => hex p hp h₂ h₁) ?_ hxu
    refine fun p hp => (hcov (hPW hp)).resolve_left fun hpu => ?_
    obtain ⟨z, hz, h₁, h₂⟩ := hP u v hu hv (hPW.trans hcov) ⟨p, hp, hpu⟩ hPv
    exact hex z (hPW hz) h₁ h₂
  · exact key u v hu hv hcov hex
      (fun p hp => (hcov (hPW hp)).resolve_right fun h => hPv ⟨p, hp, h⟩) hxv

end Topology

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve without one point is connected. -/
private lemma isPreconnected_range_diff {γ : SimpleClosedCurve (𝓡 2) F} {S : Set F}
    (h : (S ∩ γ.range).ncard = 1) : IsPreconnected (γ.range \ S) := by
  obtain ⟨w, hw⟩ := ncard_eq_one.1 h
  obtain ⟨⟨hwS, s, rfl⟩, -⟩ : w ∈ S ∩ γ.range ∧ True := ⟨hw ▸ mem_singleton w, trivial⟩
  have heq : γ.range \ S = γ.toFun '' Ioo s (s + 1) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨t, rfl⟩, ht⟩
      obtain ⟨u, hu, htu⟩ := γ.periodic.exists_mem_Ico one_pos t s
      exact ⟨u, ⟨hu.1.lt_of_ne fun e => ht (by rw [htu, ← e]; exact hwS), hu.2⟩, htu.symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨⟨t, rfl⟩, fun htS => ht.1.ne' ?_⟩
      exact γ.injOn_Ico s (Ioo_subset_Ico_self ht) ⟨le_rfl, by linarith⟩
        (hw.subset ⟨htS, t, rfl⟩)
  rw [heq]
  exact isPreconnected_Ioo.image _ γ.contMDiff_toFun.continuous.continuousOn

/-- If two curves of an open set cross once and the first does not separate it, neither do both
together. -/
theorem isPreconnected_diff_diff_of_meetsOnce (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (ht : a.IsTransverse b) (h1 : (a.range ∩ b.range).ncard = 1)
    (hna : IsPreconnected (U \ a.range)) : IsPreconnected ((U \ a.range) \ b.range) := by
  obtain ⟨e, he, hcore, heU⟩ := exists_annularBand_subset o hU hb
  subst hcore
  obtain ⟨δ₁, hδ₁, hev⟩ := Metric.eventually_nhds_iff.1 (he.eventually_ncard_eq o ht.symm)
  -- a fibre which misses the first curve
  obtain ⟨t₀, ht₀I, ht₀⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
    (finite_crossings o ht 0 1)
  have ht₀' : e (t₀, 0) ∉ a.range := fun h => ht₀ ⟨Ioo_subset_Icc_self ht₀I, h⟩
  obtain ⟨δ₂, hδ₂, hfib⟩ := Metric.eventually_nhds_iff.1
    ((he.contMDiff.continuous.comp (Continuous.prodMk_right t₀)).continuousAt.eventually_mem
      (a.isCompact_range.isClosed.isOpen_compl.mem_nhds ht₀'))
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- the two sides of the second curve off the first
  set side : Set ℝ → Set F := fun I => e '' (univ ×ˢ I) \ a.range with hside
  have hoff : ∀ I : Set ℝ, (0 : ℝ) ∉ I → side I ⊆ (U \ a.range) \ (he.parallel 0).range := by
    rintro I h0 _ ⟨⟨q, ⟨-, hq⟩, rfl⟩, hqa⟩
    refine ⟨⟨heU (mem_range_self q), hqa⟩, fun h => h0 ?_⟩
    have := (he.mem_range_parallel_iff.1 h).2
    rw [he.bandHeight_apply] at this
    rwa [← this]
  have hmemfib : ∀ I : Set ℝ, I ⊆ Ioo (-δ) δ → ∀ s ∈ I, e (t₀, s) ∈ side I := fun I hI s hs =>
    ⟨⟨(t₀, s), ⟨trivial, hs⟩, rfl⟩, hfib (show dist s 0 < δ₂ by
      rw [Real.dist_eq, sub_zero]
      exact (abs_lt.2 (hI hs)).trans_le (min_le_right _ _))⟩
  have hsideP : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Ioo (-δ) δ → IsPreconnected (side I) := by
    intro I hI hIδ
    rcases I.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simp [hside, isPreconnected_empty]
    refine isPreconnected_of_forall (e (t₀, s₀)) fun y hy => ?_
    obtain ⟨⟨q, ⟨-, hq⟩, rfl⟩, hqa⟩ := hy
    obtain ⟨u, s⟩ := q
    obtain ⟨-, hcard⟩ := hev (show dist s 0 < δ₁ by
      rw [Real.dist_eq, sub_zero]
      exact (abs_lt.2 (hIδ hq)).trans_le (min_le_left _ _))
    have harc := isPreconnected_range_diff (γ := he.parallel s) (S := a.range)
      (by rw [inter_comm, hcard, inter_comm]; exact h1)
    refine ⟨(fun r => e (t₀, r)) '' I ∪ ((he.parallel s).range \ a.range), union_subset ?_ ?_,
      .inl ⟨s₀, hs₀, rfl⟩, .inr ⟨⟨u, rfl⟩, hqa⟩, ?_⟩
    · exact image_subset_iff.2 fun r hr => hmemfib I hIδ r hr
    · exact fun z ⟨⟨v, hv⟩, hza⟩ => ⟨⟨(v, s), ⟨trivial, hq⟩, hv⟩, hza⟩
    · exact (hI.image _ (he.contMDiff.continuous.comp
        (Continuous.prodMk_right t₀)).continuousOn).union (e (t₀, s)) ⟨s, hq, rfl⟩
        ⟨⟨t₀, rfl⟩, (hmemfib I hIδ s hq).2⟩ harc
  -- a parallel of the first curve joins them
  obtain ⟨f, hf, hfa, hfU⟩ := exists_annularBand_subset o hU ha
  obtain ⟨r, ⟨hr₁, hr₂⟩, hr0⟩ : ∃ r, ((hf.parallel r).IsTransverse (he.parallel 0) ∧
      ((hf.parallel r).range ∩ (he.parallel 0).range).ncard = 1) ∧ r ≠ 0 := by
    obtain ⟨ε, hε, hb'⟩ := Metric.eventually_nhds_iff.1
      (hf.eventually_ncard_eq o (g := he.parallel 0) (hfa.symm ▸ ht))
    obtain ⟨hx, hy⟩ := @hb' (ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    exact ⟨ε / 2, ⟨hx, by rw [hy, hfa, h1]⟩, by positivity⟩
  set g := hf.parallel r
  have hga : Disjoint g.range a.range := by
    have := hf.disjoint_parallel hr0
    rwa [hfa] at this
  set C := g.range \ (he.parallel 0).range
  have hC : IsPreconnected C := isPreconnected_range_diff (by rw [inter_comm]; exact hr₂)
  have hCsub : C ⊆ (U \ a.range) \ (he.parallel 0).range := fun z ⟨⟨v, hv⟩, hzb⟩ =>
    ⟨⟨hfU ⟨(v, r), hv⟩, disjoint_left.1 hga ⟨v, hv⟩⟩, hzb⟩
  obtain ⟨w, hw⟩ := ncard_eq_one.1 hr₂
  obtain ⟨⟨τ, hτ⟩, hwb⟩ : w ∈ g.range ∩ (he.parallel 0).range := hw ▸ mem_singleton w
  rw [← hτ] at hwb
  obtain ⟨hτe, hτ0⟩ := he.mem_range_parallel_iff.1 hwb
  set y := fun u => bandHeight e (g u)
  have hyd : deriv y τ ≠ 0 := (he.isTransverse_parallel_iff g 0).1 hr₁.symm τ hτe hτ0
  have hys : ∀ᶠ u in 𝓝[≠] τ, 0 < deriv y τ * (u - τ) * y u ∧ g u ∈ range e ∧ |y u| < δ := by
    have hc := he.contDiffAt_height_comp g hτe
    have hd : HasDerivAt y (deriv y τ) τ := (hc.differentiableAt (by simp)).hasDerivAt
    have hnear : ∀ᶠ u in 𝓝 τ, g u ∈ range e ∧ |y u| < δ :=
      (g.contMDiff_toFun.continuous.continuousAt.eventually (he.isOpen_range.mem_nhds hτe)).and
        (hc.continuousAt.abs.eventually (gt_mem_nhds (by
          change |bandHeight e (g τ)| < δ
          rw [hτ0, abs_zero]
          exact hδ)))
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hd).const_mul (deriv y τ)).eventually
      (lt_mem_nhds (mul_self_pos.2 hyd)), self_mem_nhdsWithin,
      hnear.filter_mono nhdsWithin_le_nhds] with u hu huτ hu'
    rw [slope_def_field, show y τ = 0 from hτ0, sub_zero] at hu
    have h2 := mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.2 huτ))
    refine ⟨?_, hu'⟩
    calc (0 : ℝ) < deriv y τ * (y u / (u - τ)) * (u - τ) ^ 2 := h2
      _ = deriv y τ * (u - τ) * y u := by field_simp [sub_ne_zero.2 huτ]
  obtain ⟨u₁, ⟨h₁, hu₁e, hu₁δ⟩, hu₁⟩ := ((hys.filter_mono
    (nhdsWithin_mono τ (s := Ioi τ) fun u hu => ne_of_gt hu)).and self_mem_nhdsWithin).exists
  obtain ⟨u₂, ⟨h₂, hu₂e, hu₂δ⟩, hu₂⟩ := ((hys.filter_mono
    (nhdsWithin_mono τ (s := Iio τ) fun u hu => ne_of_lt hu)).and self_mem_nhdsWithin).exists
  have hjoin : ∀ u, g u ∈ range e → y u ≠ 0 → ∀ I : Set ℝ, y u ∈ I →
      g u ∈ C ∩ side I := fun u ⟨q, hq⟩ hy0 I hI => by
    refine ⟨⟨⟨u, rfl⟩, fun h => hy0 (he.mem_range_parallel_iff.1 h).2⟩,
      ⟨q, ⟨trivial, ?_⟩, hq⟩, disjoint_left.1 hga ⟨u, rfl⟩⟩
    rwa [show q.2 = y u by change q.2 = bandHeight e (g u); rw [← hq, he.bandHeight_apply]]
  -- the sign of the height at the two parameters
  have hsign : ∃ up un, (g up ∈ range e ∧ y up ∈ Ioo 0 δ) ∧ g un ∈ range e ∧ y un ∈ Ioo (-δ) 0 := by
    obtain ⟨a₁, b₁⟩ := abs_lt.1 hu₁δ
    obtain ⟨a₂, b₂⟩ := abs_lt.1 hu₂δ
    rcases hyd.lt_or_gt with hneg | hpos
    · refine ⟨u₂, u₁, ⟨hu₂e, ?_, b₂⟩, hu₁e, a₁, ?_⟩
      · nlinarith [mul_pos_of_neg_of_neg hneg (sub_neg.2 hu₂)]
      · nlinarith [mul_neg_of_neg_of_pos hneg (sub_pos.2 hu₁)]
    · refine ⟨u₁, u₂, ⟨hu₁e, ?_, b₁⟩, hu₂e, a₂, ?_⟩
      · nlinarith [mul_pos hpos (sub_pos.2 hu₁)]
      · nlinarith [mul_neg_of_pos_of_neg hpos (sub_neg.2 hu₂)]
  obtain ⟨up, un, ⟨hpe, hpy⟩, hne, hny⟩ := hsign
  have hjp := hjoin up hpe hpy.1.ne' _ hpy
  have hjn := hjoin un hne hny.2.ne _ hny
  refine isPreconnected_diff_of_sides hna (hU.sdiff a.isCompact_range.isClosed)
    (he.parallel 0).isCompact_range.isClosed ((he.isBandOn hδ).isOpen_image (isOpen_strip δ) le_rfl)
    ?_ (P := side (Ioo 0 δ) ∪ C ∪ side (Ioo (-δ) 0)) ?_ ?_ ?_
  · rintro _ ⟨-, t, rfl⟩
    exact ⟨(t, 0), mk_zero_mem_strip hδ t, rfl⟩
  · refine ((hsideP _ isPreconnected_Ioo (Ioo_subset_Ioo_left (by linarith))).union (g up)
      hjp.2 hjp.1 hC).union (g un) (.inr hjn.1) hjn.2
        (hsideP _ isPreconnected_Ioo (Ioo_subset_Ioo_right hδ.le))
  · exact union_subset (union_subset (hoff _ (by simp)) hCsub) (hoff _ (by simp))
  · rintro _ ⟨⟨hWz, ⟨⟨u, s⟩, hs, rfl⟩⟩, hzb⟩
    rcases lt_trichotomy s 0 with h | rfl | h
    · exact .inr ⟨⟨(u, s), ⟨trivial, (abs_lt.1 hs).1, h⟩, rfl⟩, hWz.2⟩
    · exact absurd ⟨u, rfl⟩ hzb
    · exact .inl (.inl ⟨⟨(u, s), ⟨trivial, h, (abs_lt.1 hs).2⟩, rfl⟩, hWz.2⟩)

omit [IsManifold (𝓡 2) ∞ F] in
/-- A curve which separates an open connected set cuts it into two connected parts, one holding
each side of any band of the curve in the set, and the curve is in the closure of both. -/
theorem exists_parts_of_not_isPreconnected_diff {V : Set F} (hV : IsOpen V)
    (hVc : IsPreconnected V) {b : SimpleClosedCurve (𝓡 2) F}
    (hsep : ¬ IsPreconnected (V \ b.range)) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hcore : ∀ t, e (t, 0) = b t) (heV : range e ⊆ V) :
    ∃ A B : Set F, IsOpen A ∧ IsOpen B ∧ IsPreconnected A ∧ IsPreconnected B ∧ Disjoint A B ∧
      A ∪ B = V \ b.range ∧ e '' (univ ×ˢ Ioi 0) ⊆ A ∧ e '' (univ ×ˢ Iio 0) ⊆ B ∧
      b.range ⊆ closure A ∧ b.range ⊆ closure B := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  set W := V \ b.range with hW
  have hWo : IsOpen W := hV.sdiff b.isCompact_range.isClosed
  have hbN : V ∩ b.range ⊆ range e := fun z ⟨_, t, ht⟩ => ⟨(t, 0), (hcore t).trans ht⟩
  have hpos : e '' (univ ×ˢ Ioi 0) ⊆ W := fun z hz =>
    ⟨heV (image_subset_range _ _ hz),
      he.image_prod_subset_compl hcore (self_notMem_Ioi (a := (0 : ℝ))) hz⟩
  have hneg : e '' (univ ×ˢ Iio 0) ⊆ W := fun z hz =>
    ⟨heV (image_subset_range _ _ hz),
      he.image_prod_subset_compl hcore (self_notMem_Iio (a := (0 : ℝ))) hz⟩
  have hp := he.isConnected_image_prod (isConnected_Ioi (a := (0 : ℝ)))
  have hn := he.isConnected_image_prod (isConnected_Iio (a := (0 : ℝ)))
  obtain ⟨xp, hxp⟩ := hp.nonempty
  obtain ⟨xn, hxn⟩ := hn.nonempty
  set A := connectedComponentIn W xp
  set B := connectedComponentIn W xn
  have hA : e '' (univ ×ˢ Ioi 0) ⊆ A := hp.isPreconnected.subset_connectedComponentIn hxp hpos
  have hB : e '' (univ ×ˢ Iio 0) ⊆ B := hn.isPreconnected.subset_connectedComponentIn hxn hneg
  have hAW : A ⊆ W := connectedComponentIn_subset _ _
  have hBW : B ⊆ W := connectedComponentIn_subset _ _
  have hside : ∀ z ∈ range e, z ∉ b.range → z ∈ A ∪ B := fun z hz hzb => by
    rcases IsAnnularBand.range_subset_sides hcore hz with (h | h) | h
    exacts [.inl (hA h), absurd h hzb, .inr (hB h)]
  have hAB : Disjoint A B := disjoint_left.2 fun z hzA hzB => hsep <| by
    have heq : A = B := (connectedComponentIn_eq hzA).trans (connectedComponentIn_eq hzB).symm
    exact isPreconnected_diff_of_sides hVc hV b.isCompact_range.isClosed he.isOpen_range hbN
      isPreconnected_connectedComponentIn (P := A) hAW
      fun p hp => (hside p hp.1.2 hp.2).elim id fun h => heq ▸ h
  refine ⟨A, B, hWo.connectedComponentIn, hWo.connectedComponentIn,
    isPreconnected_connectedComponentIn, isPreconnected_connectedComponentIn, hAB,
    subset_antisymm (union_subset hAW hBW) fun z hz => ?_, hA, hB,
    (IsAnnularBand.range_core_subset_closure he hcore (by simp)).trans (closure_mono hA),
    (IsAnnularBand.range_core_subset_closure he hcore (by simp)).trans (closure_mono hB)⟩
  by_contra hzAB
  simp only [mem_union, not_or] at hzAB
  set C := connectedComponentIn W z
  have hdis : ∀ x ∈ W, x ∉ connectedComponentIn W z → Disjoint C (connectedComponentIn W x) :=
    fun x hx hxC => disjoint_left.2 fun p hp hp' => hxC (by
      rw [connectedComponentIn_eq hp, ← connectedComponentIn_eq hp']
      exact mem_connectedComponentIn hx)
  have hC0 : C = ∅ := eq_empty_of_isolated hVc hWo.connectedComponentIn
    (isOpen_biUnion (s := {x | x ∈ W ∧ x ∉ C}) fun _ _ => hWo.connectedComponentIn)
    he.isOpen_range ((connectedComponentIn_subset _ _).trans sdiff_subset)
    (fun x hx => or_iff_not_imp_left.2 fun hxC =>
      mem_biUnion (x := x) ⟨hx, hxC⟩ (mem_connectedComponentIn hx))
    (disjoint_iUnion₂_right.2 fun x hx => hdis x hx.1 hx.2) hbN
    (disjoint_left.2 fun p hp hpe => by
      rcases hside p hpe (connectedComponentIn_subset _ _ hp).2 with h | h
      · exact hzAB.1 (by
          change z ∈ connectedComponentIn W xp
          rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hp]
          exact mem_connectedComponentIn hz)
      · exact hzAB.2 (by
          change z ∈ connectedComponentIn W xn
          rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hp]
          exact mem_connectedComponentIn hz))
    ⟨b 0, heV ⟨(0, 0), hcore 0⟩, 0, rfl⟩
  exact (hC0.subset (mem_connectedComponentIn hz)).elim

/-- If of two disjoint curves the first does not separate an open connected set and the second
does, then the first has a dual missing the second. -/
theorem exists_dual_disjoint_of_separating (o : ManifoldOrientation (𝓡 2) F) {V : Set F}
    (hV : IsOpen V) (hVc : IsPreconnected V) {a b : SimpleClosedCurve (𝓡 2) F}
    (ha : a.range ⊆ V) (hb : b.range ⊆ V) (hab : Disjoint a.range b.range)
    (hna : IsPreconnected (V \ a.range)) (hsep : ¬ IsPreconnected (V \ b.range)) :
    ∃ d : SimpleClosedCurve (𝓡 2) F, d.range ⊆ V ∧ Disjoint d.range b.range ∧ a.IsTransverse d ∧
      (a.range ∩ d.range).ncard = 1 := by
  obtain ⟨e, he, hcore, heV⟩ := b.exists_band_subset o (hV.sdiff a.isCompact_range.isClosed)
    (subset_sdiff.2 ⟨hb, hab.symm⟩)
  obtain ⟨A, B, hA, hB, hAc, hBc, hAB, hU, hpA, hnB, -, -⟩ :=
    exists_parts_of_not_isPreconnected_diff hV hVc hsep he hcore (heV.trans sdiff_subset)
  have hbN : (V \ a.range) ∩ b.range ⊆ range e := fun z ⟨_, t, ht⟩ => ⟨(t, 0), (hcore t).trans ht⟩
  have hside : ∀ z ∈ range e, z ∉ b.range →
      z ∈ e '' (univ ×ˢ Ioi 0) ∨ z ∈ e '' (univ ×ˢ Iio 0) := fun z hz hzb => by
    rcases IsAnnularBand.range_subset_sides hcore hz with (h | h) | h
    exacts [.inl h, absurd h hzb, .inr h]
  -- the part holding the first curve stays connected without it
  have key : ∀ (P Q : Set F) (sP sQ : Set F), IsOpen P → IsOpen Q → IsPreconnected P →
      Disjoint P Q → P ∪ Q = V \ b.range → (∀ z ∈ range e, z ∉ b.range → z ∈ sP ∨ z ∈ sQ) →
      sP ⊆ P → sQ ⊆ Q → IsPreconnected sP → sP ⊆ range e → a.range ⊆ P →
      IsPreconnected (P \ a.range) := by
    intro P Q sP sQ hP hQ hPc hPQ hPU hs hsP hsQ hsPc hsPe haP u v hu hv hcov hxu hxv
    by_contra hne
    have hex : ∀ p ∈ P \ a.range, p ∈ u → p ∈ v → False := fun p hp h₁ h₂ => hne ⟨p, hp, h₁, h₂⟩
    have hPa : IsOpen (P \ a.range) := hP.sdiff a.isCompact_range.isClosed
    have hsP' : sP ⊆ P \ a.range := fun z hz => ⟨hsP hz, (heV (hsPe hz)).2⟩
    have main : ∀ c d : Set F, IsOpen c → IsOpen d → P \ a.range ⊆ c ∪ d →
        (∀ p ∈ P \ a.range, p ∈ c → p ∈ d → False) → sP ⊆ c → ((P \ a.range) ∩ d).Nonempty →
        False := by
      intro c d hc hd hcd hex' hsc hxd
      refine hxd.ne_empty (eq_empty_of_isolated hna (hPa.inter hd) ((hPa.inter hc).union hQ)
        he.isOpen_range (fun p hp => ⟨(hPU.subset (.inl hp.1.1)).1, hp.1.2⟩) (fun p hp => ?_) ?_
        hbN ?_ ⟨b 0, ⟨hb ⟨0, rfl⟩, disjoint_right.1 hab ⟨0, rfl⟩⟩, 0, rfl⟩)
      · rcases hPU.symm.subset ⟨hp.1.1, hp.2⟩ with h | h
        · exact (hcd ⟨h, hp.1.2⟩).elim (fun h' => .inr (.inl ⟨⟨h, hp.1.2⟩, h'⟩))
            fun h' => .inl ⟨⟨h, hp.1.2⟩, h'⟩
        · exact .inr (.inr h)
      · refine disjoint_left.2 fun p hp hp' => hp'.elim (fun h => hex' p hp.1 h.2 hp.2)
          fun h => disjoint_left.1 hPQ hp.1.1 h
      · refine disjoint_left.2 fun p hp hpe => ?_
        rcases hs p hpe (hPU.subset (.inl hp.1.1)).2 with h | h
        · exact hex' p hp.1 (hsc h) hp.2
        · exact disjoint_left.1 hPQ hp.1.1 (hsQ h)
    by_cases hv' : (sP ∩ v).Nonempty
    · refine main v u hv hu (union_comm u v ▸ hcov) (fun p hp h₁ h₂ => hex p hp h₂ h₁) ?_ hxu
      refine fun p hp => (hcov (hsP' hp)).resolve_left fun hpu => ?_
      obtain ⟨z, hz, h₁, h₂⟩ := hsPc u v hu hv (hsP'.trans hcov) ⟨p, hp, hpu⟩ hv'
      exact hex z (hsP' hz) h₁ h₂
    · exact main u v hu hv hcov hex
        (fun p hp => (hcov (hsP' hp)).resolve_right fun h => hv' ⟨p, hp, h⟩) hxv
  have haU : a.range ⊆ A ∪ B := hU ▸ subset_sdiff.2 ⟨ha, hab⟩
  have hac : IsPreconnected a.range := isPreconnected_range a.contMDiff_toFun.continuous
  obtain ⟨P, hPo, hP, hPa, hPb⟩ : ∃ P, IsOpen P ∧ a.range ⊆ P ∧ IsPreconnected (P \ a.range) ∧
      P ⊆ V \ b.range := by
    rcases hac.subset_or_subset hA hB hAB haU with h | h
    · exact ⟨A, hA, h, key A B _ _ hA hB hAc hAB hU hside hpA hnB
        (he.isConnected_image_prod isConnected_Ioi).isPreconnected (image_subset_range _ _) h,
        hU ▸ subset_union_left⟩
    · exact ⟨B, hB, h, key B A _ _ hB hA hBc hAB.symm (by rw [union_comm, hU])
        (fun z hz hzb => (hside z hz hzb).symm) hnB hpA
        (he.isConnected_image_prod isConnected_Iio).isPreconnected (image_subset_range _ _) h,
        hU ▸ subset_union_right⟩
  obtain ⟨d, hd, hdt, hd1⟩ := exists_dual o hPo hP hPa
  exact ⟨d, (hd.trans hPb).trans sdiff_subset,
    disjoint_left.2 fun z hz => (hPb (hd hz)).2, hdt, hd1⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- A parallel near the core of a band is moved to the core inside a thin strip along the
fibres. -/
private lemma exists_push {E : ℝ × ℝ → F} (hE : IsAnnularBand (𝓡 2) E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ s, |s| < δ → ∃ h, IsIsotopicToIdIn (𝓡 2) (E '' strip ρ) h ∧
      (∀ x, h (E (x, s)) = E (x, 0)) ∧
      ∀ q ∈ strip ρ, ∃ t, |t| < ρ ∧ h (E q) = E (q.1, t) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨ρ / 3, 2 * ρ / 3, by positivity, by linarith⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := (⊤ : ℕ∞))).continuous_deriv
    (by simp)).bounded_above_of_compact_support χ.hasCompactSupport.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨min (ρ / 3) (1 / (C + 1)), lt_min (by positivity) (by positivity), fun s hs => ?_⟩
  obtain ⟨hsρ, hsC⟩ := lt_min_iff.1 hs
  set w : ℝ × ℝ → ℝ := fun q => -s * χ q.2
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul (χ.contDiff.comp contDiff_snd)
  have hwB : ∀ q, |w q| ≤ |s| := fun q => by
    rw [abs_mul, abs_neg, abs_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) χ.le_one
  have hpos : ∀ q, 0 < 1 + fderiv ℝ w q (0, 1) := fun q => by
    have hd : HasFDerivAt w ((-s * deriv χ q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      (((χ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) q.2).hasDerivAt.const_mul
        (-s)).comp_hasFDerivAt q hasFDerivAt_snd
    have hb : |s * deriv χ q.2| < 1 := by
      rw [abs_mul]
      calc |s| * |deriv χ q.2| ≤ |s| * (C + 1) :=
            mul_le_mul_of_nonneg_left ((hC q.2).trans (by linarith)) (abs_nonneg _)
        _ < 1 := (lt_div_iff₀ (by linarith)).1 hsC
    rw [hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
    linarith [(abs_lt.1 hb).2]
  have hout : ∀ q : ℝ × ℝ, 2 * ρ / 3 ≤ |q.2| → w q = 0 := fun q hq => by
    rw [show w q = -s * χ q.2 from rfl, χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]),
      mul_zero]
  obtain ⟨h, hh, hhE⟩ := hE.exists_isIsotopicToIdIn_apply_eq_add
    (X := fun q => w q • ((0, 1) : ℝ × ℝ)) (r := 2 * ρ / 3) (V := E '' strip ρ)
    (fun q => by simp [w]) (fun q hq => by rw [hout q hq, zero_smul])
    (exists_isotopy_along hw hwB _ hpos)
    fun x t ht => ⟨(x, t), lt_of_le_of_lt ht (by linarith), rfl⟩
  have hhE' : ∀ q, h (E q) = E (q.1, q.2 + w q) := fun q => by
    rw [hhE]
    congr 1
    ext <;> simp
  refine ⟨h, hh, fun x => ?_, fun q hq => ⟨_, ?_, hhE' q⟩⟩
  · rw [hhE', show w (x, s) = -s * χ s from rfl, χ.one_of_mem_closedBall
      (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hsρ.le), mul_one, add_neg_cancel]
  · by_contra hle
    -- the image would be fixed
    have h0 : w (q.1, q.2 + w q) = 0 := hout (q.1, q.2 + w q) (by
      linarith [not_lt.1 hle])
    have he' : h (E (q.1, q.2 + w q)) = h (E q) := by
      rw [hhE', hhE', h0, add_zero]
    obtain ⟨h₂, -⟩ := hE.injective_mod _ _ (hh.bijective.1 he')
    exact hle (lt_of_eq_of_lt (congrArg abs h₂) hq)

/-- If a curve separates an open connected set and meets a closed set at most once, a curve which
does not separate it and misses the closed set gives one which misses both. -/
theorem exists_disjoint_of_separating (o : ManifoldOrientation (𝓡 2) F) {V : Set F}
    (hV : IsOpen V) (hVc : IsPreconnected V) {b e : SimpleClosedCurve (𝓡 2) F}
    (hb : b.range ⊆ V) (hsep : ¬ IsPreconnected (V \ b.range)) {Z : Set F} (hZ : IsClosed Z)
    (hbZ : (b.range ∩ Z).Subsingleton) (he : e.range ⊆ V) (heZ : Disjoint e.range Z)
    (hne : IsPreconnected (V \ e.range)) :
    ∃ e' : SimpleClosedCurve (𝓡 2) F, e'.range ⊆ V ∧ Disjoint e'.range Z ∧
      Disjoint e'.range b.range ∧ IsPreconnected (V \ e'.range) := by
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, b.range ∩ Z ⊆ {b u₀} := by
    rcases (b.range ∩ Z).eq_empty_or_nonempty with h | ⟨z, ⟨u, rfl⟩, hz⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨u, fun x hx => hbZ hx ⟨⟨u, rfl⟩, hz⟩⟩
  obtain ⟨E, hE, rfl, hEV⟩ := exists_annularBand_subset o hV hb
  -- a curve transverse to `b` which misses the point
  obtain ⟨f, hf, hfe, hfW⟩ :=
    exists_annularBand_subset o (hV.sdiff hZ) (subset_sdiff.2 ⟨he, heZ⟩)
  obtain ⟨r, -, hrS, hrb⟩ := hf.exists_isTransverse_parallel (fun _ : Unit => hE.parallel 0)
    one_pos (finite_singleton (bandHeight f (hE.parallel 0 u₀)))
  have hr : (hf.parallel r).range ⊆ V \ Z :=
    (range_subset_iff.2 fun t => ⟨(t, r), rfl⟩ : (hf.parallel r).range ⊆ range f).trans hfW
  have hr₀ : hE.parallel 0 u₀ ∉ (hf.parallel r).range := fun h =>
    hrS (hf.mem_range_parallel_iff.1 h).2.symm
  have hrn : IsPreconnected (V \ (hf.parallel r).range) :=
    (IsCrossingChainIn.parallel o hV hf (hfW.trans sdiff_subset) 0 r).isPreconnected_diff o hV
      (by rwa [hfe])
  -- a box at the point
  obtain ⟨η, hη, hηb⟩ := Metric.isOpen_iff.1
    (((hf.parallel r).isCompact_range.isClosed.isOpen_compl).preimage hE.contMDiff.continuous)
    (u₀, 0) hr₀
  obtain ⟨η', hη', hη'η⟩ : ∃ η', 0 < η' ∧ η' < η := exists_between hη
  set box := E '' (Icc (u₀ - η') (u₀ + η') ×ˢ Icc (-η') η') with hbox
  have hboxc : IsClosed box :=
    ((isCompact_Icc.prod isCompact_Icc).image hE.contMDiff.continuous).isClosed
  have hboxr : Disjoint (hf.parallel r).range box := disjoint_right.2 <| by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    refine hηb (Metric.mem_ball.2 ?_)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt, abs_lt]
    constructor <;> constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
  obtain ⟨w, hw, hwO⟩ : ∃ w, 0 < w ∧ E '' strip w ⊆
      Zᶜ ∪ E '' (Ioo (u₀ - η') (u₀ + η') ×ˢ Ioo (-η') η') := by
    obtain ⟨w, hw, -, hwO⟩ := (hE.isBandOn hη').exists_image_subset
      (hZ.isOpen_compl.union ((hE.isBandOn hη').isOpen_image (isOpen_Ioo.prod isOpen_Ioo)
        fun q hq => abs_lt.2 hq.2)) fun x => by
      by_cases hx : E (x, 0) ∈ Z
      · refine .inr ?_
        rw [show E (x, 0) = E (u₀, 0) from hu₀ ⟨⟨x, rfl⟩, hx⟩]
        exact ⟨(u₀, 0), ⟨⟨sub_lt_self _ hη', lt_add_of_pos_right _ hη'⟩,
          ⟨neg_lt_zero.2 hη', hη'⟩⟩, rfl⟩
      · exact .inl hx
    exact ⟨w, hw, hwO⟩
  have hρ : 0 < min w η' := lt_min hw hη'
  obtain ⟨δ, hδ, hpush⟩ := exists_push hE hρ
  suffices key : ∀ (n : ℕ) (e : SimpleClosedCurve (𝓡 2) F), e.range ⊆ V →
      e.IsTransverse (hE.parallel 0) → Disjoint e.range (Z ∪ box) →
      IsPreconnected (V \ e.range) → (e.range ∩ (hE.parallel 0).range).ncard = n →
      ∃ e' : SimpleClosedCurve (𝓡 2) F, e'.range ⊆ V ∧ Disjoint e'.range (Z ∪ box) ∧
        Disjoint e'.range (hE.parallel 0).range ∧ IsPreconnected (V \ e'.range) by
    obtain ⟨e', h₁, h₂, h₃, h₄⟩ := key _ _ (hr.trans sdiff_subset) (hrb ())
      (disjoint_union_right.2 ⟨(subset_sdiff.1 hr).2, hboxr⟩) hrn rfl
    exact ⟨e', h₁, (disjoint_union_right.1 h₂).1, h₃, h₄⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro e he ht heK hne hn
    set b := hE.parallel 0 with hbdef
    have hfin := finite_inter_range o ht
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n
      · exact ⟨e, he, heK, disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero hfin).1 hn), hne⟩
      · exact absurd (isPreconnected_diff_of_odd o hV hVc hb he ht.symm
          (by rw [inter_comm, hn]; exact odd_one)) hsep
    -- two crossings consecutive along `b` with no point of the closed sets between
    have hmem : ∀ t, b t ∈ box → ∃ m : ℤ, |t - u₀ - m| ≤ η' := fun t ht => by
      obtain ⟨q, ⟨hq, -⟩, hqt⟩ := ht
      obtain ⟨-, m, hm⟩ := hE.injective_mod _ _ hqt
      change t = q.1 + m at hm
      exact ⟨m, by rw [hm, abs_le]; constructor <;> linarith [hq.1, hq.2]⟩
    have hseg : ∀ (m : ℤ) t, |t - u₀ - m| ≤ η' → b t ∉ e.range := fun m t ht h =>
      disjoint_left.1 heK h (.inr ⟨(t - m, 0), ⟨by
        obtain ⟨h₁, h₂⟩ := abs_le.1 ht
        constructor <;> linarith, by simp [hη'.le]⟩, by
        have := hE.apply_add_int (t - m) 0 m
        rw [sub_add_cancel] at this
        exact this.symm⟩)
    obtain ⟨φ₀, φ₁, h₀, h₁, hφlt, hφp, hφq, hφfree⟩ := exists_consecutive o ht (hn ▸ h2)
      (φ := u₀) (hseg 0 u₀ (by simp [hη'.le]))
    obtain ⟨φ, hφI, hφ⟩ := (Ioo_infinite hφlt).exists_notMem_finite
      (finite_crossings o ht φ₁ (φ₀ + 1))
    obtain ⟨ψ₀, ψ₁, hψ₀, hψ₁, hψlt, hp, hq, hfree⟩ := exists_consecutive o ht (hn ▸ h2)
      (φ := φ) fun h => hφ ⟨Ioo_subset_Icc_self hφI, h⟩
    have hlt : ψ₀ < ψ₁ := hψ₀.trans hψ₁
    have hgap : ∀ m : ℤ, u₀ + m ∉ Ioo ψ₀ ψ₁ := fun m ⟨hm₀, hm₁⟩ => by
      have hp₀ : b (φ₀ + m) ∈ e.range := by rwa [show b (φ₀ + m) = b φ₀ from hE.apply_add_int _ _ _]
      have hp₁ : b (φ₁ + m) ∈ e.range := by rwa [show b (φ₁ + m) = b φ₁ from hE.apply_add_int _ _ _]
      have hl : φ₀ + m < φ := lt_of_not_ge fun hle =>
        hfree _ ⟨by linarith, by linarith⟩ hp₀
      have hu : φ < φ₁ + m := lt_of_not_ge fun hle =>
        hfree _ ⟨by linarith, by linarith⟩ hp₁
      have h1 : (m : ℝ) < 1 := by linarith [hφI.2]
      have h2 : (0 : ℝ) < m := by linarith [hφI.1]
      norm_cast at h1 h2
      omega
    have hclear : ∀ t ∈ Ioo ψ₀ ψ₁, b t ∉ Z ∪ box := by
      intro t ht hK
      rcases hK with hK | hK
      · obtain ⟨-, m, hm⟩ :=
          hE.injective_mod (u₀, 0) (t, 0) (hu₀ ⟨⟨t, rfl⟩, hK⟩ : b t = b u₀).symm
        exact hgap m ((show t = u₀ + m from hm) ▸ ht)
      · obtain ⟨m, hm⟩ := hmem t hK
        refine hgap m ⟨lt_of_not_ge fun hle => hseg m ψ₀ ?_ hp,
          lt_of_not_ge fun hle => hseg m ψ₁ ?_ hq⟩
        · rw [abs_le] at hm ⊢
          constructor <;> linarith [ht.1]
        · rw [abs_le] at hm ⊢
          constructor <;> linarith [ht.2]
    have hpq : b ψ₀ ≠ b ψ₁ := fun h => hlt.ne
      (b.injOn_Ico ψ₀ ⟨le_rfl, by linarith⟩ ⟨hlt.le, hψlt⟩ h)
    -- the arc of the curve is chosen by parity with a dual
    obtain ⟨d₀, hd₀, htd, hd1⟩ := exists_dual o hV he hne
    obtain ⟨g, hg, hgd, hgV⟩ := exists_annularBand_subset o hV hd₀
    obtain ⟨δ₁, hδ₁, hev⟩ := Metric.eventually_nhds_iff.1
      (hg.eventually_ncard_eq o (g := e) (hgd.symm ▸ htd.symm))
    obtain ⟨s, hsI, hsS, hsb⟩ := hg.exists_isTransverse_parallel (fun _ : Unit => b) hδ₁
      (toFinite ({bandHeight g (b ψ₀), bandHeight g (b ψ₁)} : Set ℝ))
    obtain ⟨hse, hcard⟩ := hev (show dist s 0 < δ₁ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hsI.1]; exact hsI.2)
    set d := hg.parallel s
    rw [hgd, inter_comm d.range, inter_comm d₀.range, hd1] at hcard
    obtain ⟨z, hz⟩ := ncard_eq_one.1 hcard
    have hdn : b ψ₀ ∉ d.range ∧ b ψ₁ ∉ d.range := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hsS
      exact ⟨fun h => hsS.1 (hg.mem_range_parallel_iff.1 h).2.symm,
        fun h => hsS.2 (hg.mem_range_parallel_iff.1 h).2.symm⟩
    have hzd : z ∈ d.range := (hz ▸ mem_singleton z : z ∈ e.range ∩ d.range).2
    obtain ⟨x₀, x₁, hx, hx', hends, hodd⟩ := exists_arc_odd hz hp hq hpq
      (fun h => hdn.1 (h ▸ hzd)) (fun h => hdn.2 (h ▸ hzd)) (S := b.toFun '' Ioo ψ₀ ψ₁)
      ((finite_inter_range o (hsb ()).symm).subset
        (inter_subset_inter_left _ (image_subset_range _ _)))
      (disjoint_left.2 fun y ⟨t, htI, hy⟩ hye => hfree t htI (hy ▸ hye))
    have hxb : e x₀ ∈ b.range ∧ e x₁ ∈ b.range := by
      rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> exact ⟨⟨_, e₀.symm⟩, ⟨_, e₁.symm⟩⟩
    obtain ⟨σ, hσ, hσδ, hσt, hσle⟩ := hE.exists_parallel_arc o (g := e) ht.symm hx hx' hxb.1 hδ
    set b' := hE.parallel σ
    have hb'V : b'.range ⊆ V :=
      (range_subset_iff.2 fun t => ⟨(t, σ), rfl⟩ : b'.range ⊆ range E).trans hEV
    have hbb' : Disjoint b.range b'.range := hE.disjoint_parallel hσ.symm
    have hend : ∀ p ∈ e.range, p ∈ b.range → (p = b ψ₀ ∨ p = b ψ₁) →
        p ∉ Z ∪ box ∪ d.range ∪ b'.range := by
      rintro p hpe hpb hp' (⟨h | h⟩ | h)
      exacts [disjoint_left.1 heK hpe h, hp'.elim (fun e' => hdn.1 (e' ▸ h))
        (fun e' => hdn.2 (e' ▸ h)), disjoint_left.1 hbb' hpb h]
    obtain ⟨γ, hγV, hγK, hγt⟩ := exists_surgery_inter o hV he hb ht hx hx' hlt hψlt hends hfree
      (K := Z ∪ box ∪ d.range ∪ b'.range) (((hZ.union hboxc).union d.isCompact_range.isClosed).union
        b'.isCompact_range.isClosed)
      (hend _ ⟨x₀, rfl⟩ hxb.1 (hends.imp And.left And.left))
      (hend _ ⟨x₁, rfl⟩ hxb.2 (hends.symm.imp And.right And.right))
    have hres : ∀ S ⊆ Z ∪ box ∪ d.range ∪ b'.range, γ.range ∩ S =
        (e.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo ψ₀ ψ₁) ∩ S := fun S hS => by
      have hk := congrArg (· ∩ S) hγK
      simpa only [inter_assoc, inter_eq_right.2 hS] using hk
    have hγZ : Disjoint γ.range (Z ∪ box) := by
      rw [disjoint_iff_inter_eq_empty, hres _ (subset_union_left.trans subset_union_left),
        eq_empty_iff_forall_notMem]
      rintro y ⟨⟨t, -, rfl⟩ | ⟨t, htI, rfl⟩, hy⟩
      · exact disjoint_left.1 heK ⟨t, rfl⟩ hy
      · exact hclear t htI hy
    have hdK : d.range ⊆ Z ∪ box ∪ d.range ∪ b'.range :=
      subset_union_right.trans subset_union_left
    have hnγ : IsPreconnected (V \ γ.range) :=
      isPreconnected_diff_of_odd o hV hVc hγV
        ((range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : d.range ⊆ range g).trans hgV)
        (hγt d hdK hse.symm (hsb ()).symm) (by rwa [hres _ hdK])
    have htγ : b'.IsTransverse γ := (hγt b' subset_union_right hσt.symm
      (SimpleClosedCurve.isTransverse_of_disjoint hbb')).symm
    have hlt' : (b'.range ∩ γ.range).ncard < n := by
      rw [inter_comm, hres _ subset_union_right, union_inter_distrib_right,
        (hbb'.mono_left (image_subset_range b.toFun _)).inter_eq, union_empty, inter_comm, ← hn]
      refine hσle.trans_lt ?_
      refine ncard_lt_ncard ⟨fun y hy => ⟨image_subset_range _ _ hy.2, hy.1⟩, fun h => ?_⟩ hfin
      obtain ⟨t, htI, hte⟩ := (h ⟨⟨x₀, rfl⟩, hxb.1⟩).2
      obtain ⟨m, hm⟩ := e.injective_mod x₀ t hte.symm
      rw [int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith [htI.1], by linarith [htI.2]⟩),
        Int.cast_zero, add_zero] at hm
      linarith [htI.1]
    -- the parallel is pushed back
    obtain ⟨h, hh, hmove, hcol⟩ := hpush σ hσδ
    have hstrip : E '' strip (min w η') ⊆ V := (image_subset_range _ _).trans hEV
    obtain ⟨e', he', he'V, hkey⟩ := exists_map_of_isIsotopicToIdIn hh hstrip hγV
    obtain ⟨hb₁, hb₂⟩ := hkey b' b (funext fun t => (hmove t).symm)
    have him : h '' γ.range = e'.range := by
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, he', range_comp]
    have hpre : IsPreconnected (V \ e'.range) :=
      IsCrossingChainIn.isPreconnected_diff o hV
        (Relation.EqvGen.rel γ e' (.inl ⟨h, hh.mono hstrip, him⟩)) hnγ
    have he'K : Disjoint e'.range (Z ∪ box) := by
      rw [← him, disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hK
      refine disjoint_left.1 hγZ hp ?_
      by_cases hps : p ∈ E '' strip (min w η')
      · obtain ⟨q, hq, rfl⟩ := hps
        obtain ⟨t, htρ, hqt⟩ := hcol q hq
        have hbx : E (q.1, t) ∈ box := by
          rw [hqt] at hK
          refine hK.elim (fun hz => ?_) id
          rcases hwO ⟨(q.1, t), htρ.trans_le (min_le_left _ _), rfl⟩ with h' | h'
          · exact absurd hz h'
          · exact image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) h'
        obtain ⟨x, ⟨hxI, -⟩, hxq⟩ := hbx
        obtain ⟨-, m, hm⟩ := hE.injective_mod _ _ hxq
        change q.1 = x.1 + m at hm
        refine .inr ⟨(x.1, q.2), ⟨hxI, abs_le.1 (hq.trans_le (min_le_right _ _)).le⟩, ?_⟩
        rw [← hE.apply_add_int x.1 q.2 m, ← hm]
      · rwa [hh.apply_of_notMem hps] at hK
    exact ih _ hlt' e' he'V (hb₁ htγ).symm he'K hpre (by rw [inter_comm, hb₂])

/-- If, off any curves of an open connected set which miss `K` and do not separate it, a curve
can be replaced by one missing `K`, then so can any system of curves. -/
theorem exists_disjoint_system_of_step (o : ManifoldOrientation (𝓡 2) F) {V : Set F}
    (hV : IsOpen V) (K : Set F)
    (hstep : ∀ (k : ℕ) (u : Fin k → SimpleClosedCurve (𝓡 2) F), (∀ i, (u i).range ⊆ V) →
      (∀ i, Disjoint K (u i).range) → IsPreconnected (V \ ⋃ i, (u i).range) →
      ∀ x : SimpleClosedCurve (𝓡 2) F, x.range ⊆ V \ ⋃ i, (u i).range →
        IsPreconnected ((V \ ⋃ i, (u i).range) \ x.range) →
        ∃ e : SimpleClosedCurve (𝓡 2) F, e.range ⊆ V \ ⋃ i, (u i).range ∧
          Disjoint K e.range ∧ IsPreconnected ((V \ ⋃ i, (u i).range) \ e.range))
    {m : ℕ} (x : Fin m → SimpleClosedCurve (𝓡 2) F) (hx : ∀ i, (x i).range ⊆ V)
    (hpw : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hn : IsPreconnected (V \ ⋃ i, (x i).range)) :
    ∃ w : Fin m → SimpleClosedCurve (𝓡 2) F, (∀ i, (w i).range ⊆ V) ∧
      (∀ i, Disjoint K (w i).range) ∧ (Pairwise fun i j => Disjoint (w i).range (w j).range) ∧
      IsPreconnected (V \ ⋃ i, (w i).range) := by
  suffices key : ∀ (m : ℕ) (k : ℕ) (u : Fin k → SimpleClosedCurve (𝓡 2) F),
      (∀ i, (u i).range ⊆ V) → (∀ i, Disjoint K (u i).range) →
      ∀ x : Fin m → SimpleClosedCurve (𝓡 2) F, (∀ i, (x i).range ⊆ V \ ⋃ i, (u i).range) →
      (Pairwise fun i j => Disjoint (x i).range (x j).range) →
      IsPreconnected ((V \ ⋃ i, (u i).range) \ ⋃ i, (x i).range) →
      ∃ w : Fin m → SimpleClosedCurve (𝓡 2) F, (∀ i, (w i).range ⊆ V \ ⋃ i, (u i).range) ∧
        (∀ i, Disjoint K (w i).range) ∧ (Pairwise fun i j => Disjoint (w i).range (w j).range) ∧
        IsPreconnected ((V \ ⋃ i, (u i).range) \ ⋃ i, (w i).range) by
    simpa using key m 0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) x (by simpa using hx) hpw
      (by simpa using hn)
  intro m
  induction m with
  | zero => exact fun _ _ _ _ x hx hpw hn => ⟨x, hx, fun i => i.elim0, hpw, hn⟩
  | succ m ih =>
    intro k u hu huK x hx hpw hn
    set W := V \ ⋃ i, (u i).range with hW
    have hWo : IsOpen W :=
      hV.sdiff (isClosed_iUnion_of_finite fun i => (u i).isCompact_range.isClosed)
    have hWc : IsPreconnected W := by
      simpa using isPreconnected_diff_of_subset_curves hWo x hn (empty_subset _)
    have hn0 : IsPreconnected (W \ (x 0).range) :=
      isPreconnected_diff_of_subset_curves hWo x hn (subset_iUnion (fun i => (x i).range) 0)
    obtain ⟨e, he, heK, hne⟩ := hstep k u hu huK hWc (x 0) (hx 0) hn0
    obtain ⟨T, hT, hfix, him⟩ :=
      isTwistEquivalentIn_of_isPreconnected_diff o hWo hWc (hx 0) he hn0 hne
    choose y hy _ using fun i : Fin m => (x i.succ).exists_map hT
    have hyr : ∀ i, (y i).range = T '' (x i.succ).range := fun i => by
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hy i, range_comp]
    have hTW : T '' W = W := image_eq_of_eqOn_compl hT.bijective hfix
    have hcons : (⋃ i, ((Fin.cons e u : Fin (k + 1) → SimpleClosedCurve (𝓡 2) F) i).range) =
        e.range ∪ ⋃ i, (u i).range := by
      ext z
      simp [Fin.exists_fin_succ]
    have heq : V \ ⋃ i, ((Fin.cons e u : Fin (k + 1) → SimpleClosedCurve (𝓡 2) F) i).range =
        W \ e.range := by
      rw [hcons, hW, Set.sdiff_sdiff, union_comm]
    obtain ⟨w, hwV, hwK, hwpw, hwn⟩ := ih (k + 1) (Fin.cons e u)
      (Fin.cases (he.trans sdiff_subset) hu) (Fin.cases heK huK) y
      (fun i => by
        rw [heq, hyr, ← hTW, ← him, ← image_sdiff hT.bijective.1]
        exact image_mono (subset_sdiff.2 ⟨hx _, hpw (Fin.succ_ne_zero i)⟩))
      (fun i j hij => by
        change Disjoint (y i).range (y j).range
        rw [hyr, hyr]
        exact (disjoint_image_iff hT.bijective.1).2 (hpw fun h => hij (Fin.succ_injective _ h)))
      (by
        have himg : (W \ e.range) \ ⋃ i, (y i).range = T '' (W \ ⋃ i, (x i).range) := by
          rw [image_sdiff hT.bijective.1, hTW, image_iUnion, Set.sdiff_sdiff]
          congr 1
          ext z
          simp only [mem_union, mem_iUnion, ← him, hyr, Fin.exists_fin_succ]
        rw [heq, himg]
        exact hn.image T hT.contMDiff.continuous.continuousOn)
    simp only [heq] at hwV hwn
    refine ⟨Fin.cons e w, Fin.cases he fun i => (hwV i).trans sdiff_subset,
      Fin.cases heK hwK, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact (subset_sdiff.1 (hwV j)).2.symm
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (subset_sdiff.1 (hwV i)).2
        | succ j => exact hwpw fun h => hij (congrArg Fin.succ h)
    · have hcons' : (⋃ i, ((Fin.cons e w : Fin (m + 1) → SimpleClosedCurve (𝓡 2) F) i).range) =
          e.range ∪ ⋃ i, (w i).range := by
        ext z
        simp [Fin.exists_fin_succ]
      rwa [hcons', ← Set.sdiff_sdiff]

omit [T2Space F] in
/-- A curve which separates an open set separates what some curves leave of it. -/
private lemma not_isPreconnected_diff_diff {V : Set F} (hV : IsOpen V)
    {b : SimpleClosedCurve (𝓡 2) F} (hsep : ¬ IsPreconnected (V \ b.range)) {k : ℕ}
    (u : Fin k → SimpleClosedCurve (𝓡 2) F) :
    ¬ IsPreconnected ((V \ ⋃ i, (u i).range) \ b.range) := fun h => hsep <| by
  have hcons : (⋃ i, ((Fin.cons b u : Fin (k + 1) → SimpleClosedCurve (𝓡 2) F) i).range) =
      b.range ∪ ⋃ i, (u i).range := by
    ext z
    simp [Fin.exists_fin_succ]
  refine isPreconnected_diff_of_subset_curves hV (Fin.cons b u) ?_ (hcons ▸ subset_union_left)
  rwa [hcons, union_comm, ← Set.sdiff_sdiff]

/-- If a curve separates an open connected set, as many curves as do not separate it together
can be found missing that curve. -/
theorem exists_disjoint_system_of_separating (o : ManifoldOrientation (𝓡 2) F) {m : ℕ} {V : Set F}
    (hV : IsOpen V) {b : SimpleClosedCurve (𝓡 2) F} (hb : b.range ⊆ V)
    (hsep : ¬ IsPreconnected (V \ b.range)) (x : Fin m → SimpleClosedCurve (𝓡 2) F)
    (hx : ∀ i, (x i).range ⊆ V) (hpw : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hn : IsPreconnected (V \ ⋃ i, (x i).range)) :
    ∃ w : Fin m → SimpleClosedCurve (𝓡 2) F, (∀ i, (w i).range ⊆ V) ∧
      (∀ i, Disjoint b.range (w i).range) ∧
      (Pairwise fun i j => Disjoint (w i).range (w j).range) ∧
      IsPreconnected (V \ ⋃ i, (w i).range) := by
  refine exists_disjoint_system_of_step o hV b.range (fun k u _ hub hWc x hx hxn => ?_) x hx hpw hn
  obtain ⟨e, he, -, heb, hne⟩ := exists_disjoint_of_separating o
    (hV.sdiff (isClosed_iUnion_of_finite fun i => (u i).isCompact_range.isClosed)) hWc
    (subset_sdiff.2 ⟨hb, disjoint_iUnion_right.2 hub⟩) (not_isPreconnected_diff_diff hV hsep u)
    isClosed_empty (by simp) hx (disjoint_empty _) hxn
  exact ⟨e, he, heb.symm, hne⟩

/-- If two disjoint curves each separate an open set, as many curves as do not separate it
together can be found missing both. -/
theorem exists_disjoint_system_of_separating_two (o : ManifoldOrientation (𝓡 2) F) {m : ℕ}
    {V : Set F} (hV : IsOpen V) {b b' : SimpleClosedCurve (𝓡 2) F} (hb : b.range ⊆ V)
    (hb' : b'.range ⊆ V) (hbb' : Disjoint b.range b'.range)
    (hsep : ¬ IsPreconnected (V \ b.range)) (hsep' : ¬ IsPreconnected (V \ b'.range))
    (x : Fin m → SimpleClosedCurve (𝓡 2) F)
    (hx : ∀ i, (x i).range ⊆ V) (hpw : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hn : IsPreconnected (V \ ⋃ i, (x i).range)) :
    ∃ w : Fin m → SimpleClosedCurve (𝓡 2) F, (∀ i, (w i).range ⊆ V) ∧
      (∀ i, Disjoint b.range (w i).range) ∧ (∀ i, Disjoint b'.range (w i).range) ∧
      (Pairwise fun i j => Disjoint (w i).range (w j).range) ∧
      IsPreconnected (V \ ⋃ i, (w i).range) := by
  obtain ⟨w, hwV, hwK, hwpw, hwn⟩ := exists_disjoint_system_of_step o hV (b.range ∪ b'.range)
    (fun k u _ hub hWc x hx hxn => by
      have hWo : IsOpen (V \ ⋃ i, (u i).range) :=
        hV.sdiff (isClosed_iUnion_of_finite fun i => (u i).isCompact_range.isClosed)
      obtain ⟨e, he, -, heb, hne⟩ := exists_disjoint_of_separating o hWo hWc
        (subset_sdiff.2 ⟨hb, disjoint_iUnion_right.2 fun i => (hub i).mono_left subset_union_left⟩)
        (not_isPreconnected_diff_diff hV hsep u) isClosed_empty (by simp) hx (disjoint_empty _) hxn
      obtain ⟨e', he', heb', heb'', hne'⟩ := exists_disjoint_of_separating o hWo hWc
        (subset_sdiff.2
          ⟨hb', disjoint_iUnion_right.2 fun i => (hub i).mono_left subset_union_right⟩)
        (not_isPreconnected_diff_diff hV hsep' u) b.isCompact_range.isClosed
        (by rw [inter_comm, hbb'.inter_eq]; exact subsingleton_empty) he heb hne
      exact ⟨e', he', (disjoint_union_left.2 ⟨heb'.symm, heb''.symm⟩), hne'⟩) x hx hpw hn
  exact ⟨w, hwV, fun i => (hwK i).mono_left subset_union_left,
    fun i => (hwK i).mono_left subset_union_right, hwpw, hwn⟩

/-- Let `d` cross `a` once and `c` miss `a`, separate with it and meet `d` at most once. Then as
many curves as do not separate together with `a` can be found missing `c` and `d` as well. -/
theorem exists_disjoint_system_of_separating_meetsOnce (o : ManifoldOrientation (𝓡 2) F) {m : ℕ}
    {U : Set F} (hU : IsOpen U) {a c d : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U)
    (hc : c.range ⊆ U \ a.range) (hd : d.range ⊆ U) (had : a.IsTransverse d)
    (h1 : (a.range ∩ d.range).ncard = 1) (hcd : (c.range ∩ d.range).Subsingleton)
    (hsep : ¬ IsPreconnected ((U \ a.range) \ c.range))
    (x : Fin m → SimpleClosedCurve (𝓡 2) F) (hx : ∀ i, (x i).range ⊆ U \ a.range)
    (hpw : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hn : IsPreconnected ((U \ a.range) \ ⋃ i, (x i).range)) :
    ∃ w : Fin m → SimpleClosedCurve (𝓡 2) F, (∀ i, (w i).range ⊆ U \ a.range) ∧
      (∀ i, Disjoint c.range (w i).range) ∧ (∀ i, Disjoint d.range (w i).range) ∧
      (Pairwise fun i j => Disjoint (w i).range (w j).range) ∧
      IsPreconnected ((U \ a.range) \ ⋃ i, (w i).range) := by
  have hVo : IsOpen (U \ a.range) := hU.sdiff a.isCompact_range.isClosed
  obtain ⟨w, hwV, hwK, hwpw, hwn⟩ := exists_disjoint_system_of_step o hVo (c.range ∪ d.range)
    (fun k u huV hub hWc x hx hxn => by
      have hcl : IsClosed (⋃ i, (u i).range) :=
        isClosed_iUnion_of_finite fun i => (u i).isCompact_range.isClosed
      have hcomm : (U \ a.range) \ ⋃ i, (u i).range = (U \ ⋃ i, (u i).range) \ a.range := by
        simp only [Set.sdiff_sdiff, union_comm]
      rw [hcomm] at hx hWc hxn
      obtain ⟨e, he, hae, hde, hne⟩ := exists_disjoint_of_meetsOnce o (hU.sdiff hcl)
        (subset_sdiff.2 ⟨ha, disjoint_iUnion_right.2 fun i => (subset_sdiff.1 (huV i)).2.symm⟩)
        (subset_sdiff.2 ⟨hd, disjoint_iUnion_right.2 fun i => (hub i).mono_left subset_union_right⟩)
        (hx.trans sdiff_subset) had h1 (subset_sdiff.1 hx).2.symm hWc hxn
      obtain ⟨e', he', hed', hec', hne'⟩ := exists_disjoint_of_separating o
        ((hU.sdiff hcl).sdiff a.isCompact_range.isClosed) hWc
        (hcomm ▸ subset_sdiff.2
          ⟨hc, disjoint_iUnion_right.2 fun i => (hub i).mono_left subset_union_left⟩)
        (hcomm ▸ not_isPreconnected_diff_diff hVo hsep u) d.isCompact_range.isClosed hcd
        (subset_sdiff.2 ⟨he, hae.symm⟩) hde.symm hne
      rw [hcomm]
      exact ⟨e', he', disjoint_union_left.2 ⟨hec'.symm, hed'.symm⟩, hne'⟩) x hx hpw hn
  exact ⟨w, hwV, fun i => (hwK i).mono_left subset_union_left,
    fun i => (hwK i).mono_left subset_union_right, hwpw, hwn⟩

/-- If two disjoint curves do not separate an open set alone but do together, curves missing both
which leave it connected with the one leave it connected with the other. -/
theorem isPreconnected_diff_iUnion_of_separating_pair (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (hab : Disjoint a.range b.range) (hnb : IsPreconnected (U \ b.range))
    (hsep : ¬ IsPreconnected ((U \ a.range) \ b.range)) {m : ℕ}
    (w : Fin m → SimpleClosedCurve (𝓡 2) F) (haw : ∀ i, Disjoint a.range (w i).range)
    (hbw : ∀ i, Disjoint b.range (w i).range)
    (hn : IsPreconnected ((U \ a.range) \ ⋃ i, (w i).range)) :
    IsPreconnected ((U \ b.range) \ ⋃ i, (w i).range) := by
  set V := U \ ⋃ i, (w i).range
  have hV : IsOpen V := hU.sdiff (isClosed_iUnion_of_finite fun i => (w i).isCompact_range.isClosed)
  have hswap : ∀ c : SimpleClosedCurve (𝓡 2) F,
      (U \ c.range) \ ⋃ i, (w i).range = V \ c.range := fun c => by
    simp only [V, Set.sdiff_sdiff, union_comm]
  rw [hswap] at hn ⊢
  by_contra hc
  have hVc : IsPreconnected V := by
    simpa using isPreconnected_diff_of_subset_curves hV (fun _ : Unit => a)
      (by rwa [iUnion_const]) (empty_subset _)
  obtain ⟨d, hdV, hdb, hdt, hd1⟩ := exists_dual_disjoint_of_separating o hV hVc
    (subset_sdiff.2 ⟨ha, disjoint_iUnion_right.2 haw⟩)
    (subset_sdiff.2 ⟨hb, disjoint_iUnion_right.2 hbw⟩) hab hn hc
  refine hsep ?_
  rw [Set.sdiff_sdiff, union_comm, ← Set.sdiff_sdiff]
  exact isPreconnected_diff_of_odd o (hU.sdiff b.isCompact_range.isClosed) hnb
    (subset_sdiff.2 ⟨ha, hab⟩) (subset_sdiff.2 ⟨hdV.trans sdiff_subset, hdb⟩) hdt
    (by rw [hd1]; exact odd_one)

end Canon
