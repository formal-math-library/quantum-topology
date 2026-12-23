/-
An embedded closed disc does not separate a surface.
-/
import Canon.Lemmas.Jordan.Arc
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Closed discs do not separate surfaces

A piece of a chart that does not separate the plane and meets a closed set in a connected set can
be added to that set without separating more; this is Janiszewski's theorem in the chart.  A
continuous injective image of a closed disc, cut into small squares that are added row by row,
therefore does not separate an open connected subset of a surface around it.

## Main results

* `Manifold.isPreconnected_sdiff_union`: one piece.
* `Manifold.isPreconnected_sdiff_image_closedBall`: the disc.
-/

open Set Metric Topology

noncomputable section

namespace Manifold

variable {X : Type*} [TopologicalSpace X]

/-- A compact piece of a chart that does not separate the plane, meets the closed set `K` in a
connected set and has connected rest outside it can be added to `K` without separating more. -/
theorem isPreconnected_sdiff_union [T2Space X] {W K Q : Set X} (hW : IsOpen W) (hK : IsClosed K)
    (hQ : IsCompact Q) (hQW : Q ⊆ W) (e : OpenPartialHomeomorph X ℂ) (hQe : Q ⊆ e.source)
    (hsep : IsPreconnected (e '' Q)ᶜ) (hKQ : IsPreconnected (K ∩ Q))
    (hQK : IsPreconnected (Q \ K)) (h : IsPreconnected (W \ K)) :
    IsPreconnected (W \ (K ∪ Q)) := by
  rcases (Q \ K).eq_empty_or_nonempty with h0 | ⟨q, hq⟩
  · rwa [union_eq_left.2 (sdiff_eq_empty.1 h0)]
  set O := e '' (e.source ∩ (W \ K))
  have hO : IsOpen O := e.isOpen_image_of_subset_source
    (e.open_source.inter (hW.sdiff hK)) inter_subset_left
  set Q' := e '' Q
  have hQ' : IsCompact Q' := hQ.image_of_continuousOn (e.continuousOn.mono hQe)
  obtain ⟨r, hr⟩ := hQ'.isBounded.subset_ball (0 : ℂ)
  set K' := (Oᶜ ∩ closedBall 0 r) ∪ sphere 0 r
  have hK' : IsCompact K' :=
    ((isCompact_closedBall 0 r).inter_left hO.isClosed_compl).union (isCompact_sphere 0 r)
  have hint : K' ∩ Q' = e '' (K ∩ Q) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hz, x, hx, rfl⟩
      refine ⟨x, ⟨by_contra fun hxK => ?_, hx⟩, rfl⟩
      rcases hz with hz | hz
      · exact hz.1 ⟨x, ⟨hQe hx, hQW hx, hxK⟩, rfl⟩
      · exact (mem_ball.1 (hr ⟨x, hx, rfl⟩)).ne (mem_sphere.1 hz)
    · rintro _ ⟨x, ⟨hxK, hx⟩, rfl⟩
      refine ⟨Or.inl ⟨?_, ball_subset_closedBall (hr ⟨x, hx, rfl⟩)⟩, x, hx, rfl⟩
      rintro ⟨y, ⟨hy, -, hyK⟩, hyx⟩
      exact hyK (e.injOn hy (hQe hx) hyx ▸ hxK)
  have hP : e '' (Q \ K) ⊆ K'ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hmem
    obtain ⟨y, hy, hyx⟩ := hint.subset ⟨hmem, x, hx.1, rfl⟩
    exact hx.2 (e.injOn (hQe hy.2) (hQe hx.1) hyx ▸ hy.1)
  set N₀ := connectedComponentIn K'ᶜ (e q)
  have hPN : e '' (Q \ K) ⊆ N₀ :=
    (hQK.image e (e.continuousOn.mono fun x hx => hQe hx.1)).subset_connectedComponentIn
      ⟨q, hq, rfl⟩ hP
  have hNO : N₀ ⊆ O := by
    have hball : N₀ ⊆ ball (0 : ℂ) r := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
        isClosed_closedBall.isOpen_compl
        (disjoint_compl_right.mono_left ball_subset_closedBall) (fun z hz => ?_)
        ⟨e q, hPN ⟨q, hq, rfl⟩, hr ⟨q, hq.1, rfl⟩⟩
      by_cases hzr : z ∈ closedBall (0 : ℂ) r
      · rw [← ball_union_sphere] at hzr
        exact Or.inl (hzr.resolve_right fun h => connectedComponentIn_subset _ _ hz (Or.inr h))
      · exact Or.inr hzr
    exact fun z hz => by_contra fun hzO =>
      connectedComponentIn_subset _ _ hz (Or.inl ⟨hzO, ball_subset_closedBall (hball hz)⟩)
  have hNt : N₀ ⊆ e.target := hNO.trans <| by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source hx.1
  set N := e.symm '' N₀
  have hNo : IsOpen N := e.symm.isOpen_image_of_subset_source
    (hK'.isClosed.isOpen_compl.connectedComponentIn) (by rwa [e.symm_source])
  have hNW : N ⊆ W \ K := by
    rintro _ ⟨_, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hNO hz
    rw [e.left_inv hx.1]
    exact hx.2
  have hQN : Q \ K ⊆ N := fun x hx => ⟨e x, hPN ⟨x, hx, rfl⟩, e.left_inv (hQe hx.1)⟩
  -- the neighbourhood stays connected without the piece
  have hN₀ : IsPreconnected (N₀ \ Q') := by
    refine isPreconnected_of_forall_pair fun a ha b hb =>
      ⟨connectedComponentIn (K' ∪ Q')ᶜ a, fun z hz => ⟨?_, fun hzQ => ?_⟩, ?_, ?_,
        isPreconnected_connectedComponentIn⟩
    · rw [show N₀ = connectedComponentIn K'ᶜ a from connectedComponentIn_eq ha.1]
      exact connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_left) hz
    · exact connectedComponentIn_subset _ _ hz (Or.inr hzQ)
    · exact mem_connectedComponentIn fun hm =>
        hm.elim (connectedComponentIn_subset _ _ ha.1) ha.2
    · refine Jordan.mem_connectedComponentIn_union hK' hQ' ?_ ?_ ?_
      · rw [hint]
        exact hKQ.image e (e.continuousOn.mono fun x hx => hQe hx.2)
      · rw [← show N₀ = connectedComponentIn K'ᶜ a from connectedComponentIn_eq ha.1]
        exact hb.1
      · exact hsep.subset_connectedComponentIn ha.2 subset_rfl hb.2
  have hNQ : N \ Q = e.symm '' (N₀ \ Q') := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hzQ⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      rintro ⟨x, hx, rfl⟩
      rw [e.left_inv (hQe hx)] at hzQ
      exact hzQ hx
    · rintro _ ⟨z, ⟨hz, hzQ⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun hx => hzQ ⟨_, hx, e.right_inv (hNt hz)⟩⟩
  have hNQc : IsPreconnected (N \ Q) :=
    hNQ ▸ hN₀.image e.symm (e.continuousOn_symm.mono fun z hz => hNt hz.1)
  intro u v hu hv huv hneu hnev
  by_contra hcon
  have hd : W \ (K ∪ Q) ∩ (u ∩ v) = ∅ := not_nonempty_iff_eq_empty.1 hcon
  have hsub : W \ (K ∪ Q) ⊆ W \ K := sdiff_subset_sdiff_right subset_union_left
  have hoff : ∀ {x}, x ∈ N → x ∉ Q → x ∈ W \ (K ∪ Q) := fun hx hxQ =>
    ⟨(hNW hx).1, fun h => h.elim (hNW hx).2 hxQ⟩
  -- the side that receives the piece
  have key : ∀ s t : Set X, IsOpen s → IsOpen t → W \ (K ∪ Q) ⊆ s ∪ t →
      (W \ (K ∪ Q) ∩ s).Nonempty → (W \ (K ∪ Q) ∩ t).Nonempty →
      W \ (K ∪ Q) ∩ (s ∩ t) = ∅ → N \ Q ⊆ s → False := by
    intro s t hs ht hst hnes hnet hd hN
    have hcov : W \ K ⊆ (s ∩ (K ∪ Q)ᶜ ∪ N) ∪ t ∩ (K ∪ Q)ᶜ := fun x hx => by
      by_cases hxQ : x ∈ Q
      · exact Or.inl (Or.inr (hQN ⟨hxQ, hx.2⟩))
      · have hx' : x ∈ W \ (K ∪ Q) := ⟨hx.1, fun h => h.elim hx.2 hxQ⟩
        exact (hst hx').imp (fun hs => Or.inl ⟨hs, hx'.2⟩) fun ht => ⟨ht, hx'.2⟩
    obtain ⟨x, hx, hxs, hxt⟩ := h (s ∩ (K ∪ Q)ᶜ ∪ N) (t ∩ (K ∪ Q)ᶜ)
      ((hs.inter (hK.union hQ.isClosed).isOpen_compl).union hNo)
      (ht.inter (hK.union hQ.isClosed).isOpen_compl) hcov
      (hnes.mono fun x hx => ⟨hsub hx.1, Or.inl ⟨hx.2, hx.1.2⟩⟩)
      (hnet.mono fun x hx => ⟨hsub hx.1, hx.2, hx.1.2⟩)
    refine (eq_empty_iff_forall_notMem.1 hd) x ⟨⟨hx.1, hxt.2⟩, ?_, hxt.1⟩
    rcases hxs with hxs | hxN
    · exact hxs.1
    · exact hN ⟨hxN, fun hxQ => hxt.2 (Or.inr hxQ)⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hNQc u v hu hv
      (fun x hx => huv (hoff hx.1 hx.2))
      (eq_empty_iff_forall_notMem.2 fun x hx =>
        eq_empty_iff_forall_notMem.1 hd x ⟨hoff hx.1.1 hx.1.2, hx.2⟩) with hN | hN
  · exact key u v hu hv huv hneu hnev hd hN
  · exact key v u hv hu (union_comm u v ▸ huv) hnev hneu (inter_comm u v ▸ hd) hN

/-- **A closed disc does not separate a surface**: an open connected subset of a surface stays
connected without a continuous injective image of a closed disc in it. -/
theorem isPreconnected_sdiff_image_closedBall [T2Space X] [ChartedSpace ℂ X] {W : Set X}
    (hWo : IsOpen W) (hW : IsPreconnected W) {φ : ℂ → X}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hi : InjOn φ (closedBall 0 1))
    (hsub : φ '' closedBall 0 1 ⊆ W) : IsPreconnected (W \ φ '' closedBall 0 1) := by
  classical
  set s : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1
  have hsc : IsCompact s := isCompact_Icc.reProdIm isCompact_Icc
  have hsv : Convex ℝ s := ((convex_Icc 0 1).linear_preimage Complex.reLm).inter
    ((convex_Icc 0 1).linear_preimage Complex.imLm)
  obtain ⟨h, -, hcl, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hsv
    ⟨⟨1 / 2, 1 / 2⟩, by rw [Complex.interior_reProdIm, interior_Icc]
                        constructor <;> constructor <;> norm_num⟩ hsc.isBounded
  rw [hsc.isClosed.closure_eq] at hcl
  set ψ : ℂ → X := φ ∘ h
  have hψ : ψ '' s = φ '' closedBall 0 1 := by rw [image_comp, hcl]
  have hψc : ContinuousOn ψ s :=
    hφ.comp h.continuous.continuousOn fun z hz => hcl ▸ mem_image_of_mem h hz
  have hψi : InjOn ψ s := fun a ha b hb hab =>
    h.injective (hi (hcl ▸ mem_image_of_mem h ha) (hcl ▸ mem_image_of_mem h hb) hab)
  rw [← hψ] at hsub ⊢
  -- squares that lie in charts
  choose u hu hus using fun x : X => continuousOn_iff'.1 hψc _ (chartAt ℂ x).open_source
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hsc hu (fun z hz =>
    mem_iUnion.2 ⟨ψ z, ((hus (ψ z)).subset ⟨mem_chart_source ℂ (ψ z), hz⟩).1⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN' : (2 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hN0, ← div_lt_iff₀' hδ]
    exact hN
  set t : ℕ → ℝ := fun k => (k : ℝ) / N
  have htmono : Monotone t := fun a b hab => by
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    show (a : ℝ) / N ≤ b / N
    gcongr
  have ht0 : ∀ k, 0 ≤ t k := fun k => by positivity
  have htN : t N = 1 := div_self hN0.ne'
  have ht1 : ∀ k, k ≤ N → t k ≤ 1 := fun k hk => htN ▸ htmono hk
  set S : ℕ → ℕ → Set ℂ := fun j i =>
    {p | p ∈ s ∧ ((0 < j ∧ p.im ≤ t j) ∨ (0 < i ∧ p.im ≤ t (j + 1) ∧ p.re ≤ t i))} with hS
  have hScl : ∀ j i, IsCompact (S j i) := fun j i => by
    refine hsc.of_isClosed_subset ?_ fun p hp => hp.1
    show IsClosed (s ∩ (({p | 0 < j} ∩ {p | p.im ≤ t j}) ∪
      ({p | 0 < i} ∩ ({p | p.im ≤ t (j + 1)} ∩ {p | p.re ≤ t i}))))
    exact hsc.isClosed.inter (IsClosed.union
      (isClosed_const.inter (isClosed_le Complex.continuous_im continuous_const))
      (isClosed_const.inter ((isClosed_le Complex.continuous_im continuous_const).inter
        (isClosed_le Complex.continuous_re continuous_const))))
  have hSclosed : ∀ j i, IsClosed (ψ '' S j i) := fun j i =>
    ((hScl j i).image_of_continuousOn (hψc.mono fun p hp => hp.1)).isClosed
  -- one square
  have step : ∀ j i, j < N → i < N → IsPreconnected (W \ ψ '' S j i) →
      IsPreconnected (W \ ψ '' S j (i + 1)) := by
    intro j i hj hii hpre
    set Q : Set ℂ := Icc (t i) (t (i + 1)) ×ℂ Icc (t j) (t (j + 1))
    have hQc : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
    have hQv : Convex ℝ Q := ((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)
    have hQs : Q ⊆ s := fun p hp => ⟨⟨(ht0 i).trans hp.1.1, hp.1.2.trans (ht1 _ hii)⟩,
      ⟨(ht0 j).trans hp.2.1, hp.2.2.trans (ht1 _ hj)⟩⟩
    have hcorner : (⟨t i, t j⟩ : ℂ) ∈ Q :=
      ⟨⟨le_rfl, htmono i.le_succ⟩, ⟨le_rfl, htmono j.le_succ⟩⟩
    obtain ⟨x, hx⟩ := hball _ (hQs hcorner)
    have hstep : ∀ k : ℕ, t (k + 1) - t k = 1 / N := fun k => by
      simp only [t]; push_cast; ring
    have hQx : ψ '' Q ⊆ (chartAt ℂ x).source := by
      rintro _ ⟨p, hp, rfl⟩
      refine ((hus x).symm.subset ⟨hx ?_, hQs hp⟩).1
      rw [mem_ball, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [Complex.sub_re, Complex.sub_im]
      rw [abs_of_nonneg (by linarith [hp.1.1]), abs_of_nonneg (by linarith [hp.2.1])]
      have h2 : (2 : ℝ) / N = 1 / N + 1 / N := by ring
      linarith [hp.1.2, hp.2.2, hstep i, hstep j]
    have hsub' : S j i ⊆ s := fun p hp => hp.1
    have hint : S j i ∩ Q = {p | p ∈ Q ∧ 0 < j ∧ p.im = t j} ∪
        {p | p ∈ Q ∧ 0 < i ∧ p.re = t i} := by
      ext p
      constructor
      · rintro ⟨⟨-, ⟨h0, hb⟩ | ⟨h0, -, hl⟩⟩, hp⟩
        exacts [Or.inl ⟨hp, h0, le_antisymm hb hp.2.1⟩, Or.inr ⟨hp, h0, le_antisymm hl hp.1.1⟩]
      · rintro (⟨hp, h0, hb⟩ | ⟨hp, h0, hl⟩)
        · exact ⟨⟨hQs hp, Or.inl ⟨h0, hb.le⟩⟩, hp⟩
        · exact ⟨⟨hQs hp, Or.inr ⟨h0, hp.2.2, hl.le⟩⟩, hp⟩
    have hA : IsPreconnected {p | p ∈ Q ∧ 0 < j ∧ p.im = t j} := by
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · convert isPreconnected_empty using 1
        exact eq_empty_of_forall_notMem fun p hp => hp.2.1.ne' hj0
      · have heq : {p | p ∈ Q ∧ 0 < j ∧ p.im = t j} = Q ∩ Complex.imLm ⁻¹' {t j} := by
          ext p
          simp [hj0]
        rw [heq]
        exact (hQv.inter ((convex_singleton (t j)).linear_preimage Complex.imLm)).isPreconnected
    have hB : IsPreconnected {p | p ∈ Q ∧ 0 < i ∧ p.re = t i} := by
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · convert isPreconnected_empty using 1
        exact eq_empty_of_forall_notMem fun p hp => hp.2.1.ne' hi0
      · have heq : {p | p ∈ Q ∧ 0 < i ∧ p.re = t i} = Q ∩ Complex.reLm ⁻¹' {t i} := by
          ext p
          simp [hi0]
        rw [heq]
        exact (hQv.inter ((convex_singleton (t i)).linear_preimage Complex.reLm)).isPreconnected
    have hAB : IsPreconnected ({p | p ∈ Q ∧ 0 < j ∧ p.im = t j} ∪
        {p | p ∈ Q ∧ 0 < i ∧ p.re = t i}) := by
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · convert hB using 1
        exact union_eq_right.2 fun p hp => absurd hj0 hp.2.1.ne'
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · convert hA using 1
        exact union_eq_left.2 fun p hp => absurd hi0 hp.2.1.ne'
      exact hA.union ⟨t i, t j⟩ ⟨hcorner, hj0, rfl⟩ ⟨hcorner, hi0, rfl⟩ hB
    have hdiff : IsPreconnected (Q \ S j i) := by
      refine Convex.isPreconnected fun a ha b hb u v hu hv huv => ⟨hQv ha.1 hb.1 hu hv huv, ?_⟩
      rintro ⟨-, ⟨h0, hb'⟩ | ⟨h0, -, hb'⟩⟩
      · have h1 : t j < a.im := not_le.1 fun h => ha.2 ⟨hQs ha.1, Or.inl ⟨h0, h⟩⟩
        have h2 : t j < b.im := not_le.1 fun h => hb.2 ⟨hQs hb.1, Or.inl ⟨h0, h⟩⟩
        exact absurd hb' (not_le.2 ((convex_Ioi (t j)).linear_preimage Complex.imLm h1 h2 hu hv huv))
      · have h1 : t i < a.re := not_le.1 fun h => ha.2 ⟨hQs ha.1, Or.inr ⟨h0, ha.1.2.2, h⟩⟩
        have h2 : t i < b.re := not_le.1 fun h => hb.2 ⟨hQs hb.1, Or.inr ⟨h0, hb.1.2.2, h⟩⟩
        exact absurd hb' (not_le.2 ((convex_Ioi (t i)).linear_preimage Complex.reLm h1 h2 hu hv huv))
    have hnext : S j i ∪ Q = S j (i + 1) := by
      ext p
      constructor
      · rintro (⟨hp, h1 | ⟨h0, h1, h2⟩⟩ | hp)
        · exact ⟨hp, Or.inl h1⟩
        · exact ⟨hp, Or.inr ⟨i.succ_pos, h1, h2.trans (htmono i.le_succ)⟩⟩
        · exact ⟨hQs hp, Or.inr ⟨i.succ_pos, hp.2.2, hp.1.2⟩⟩
      · rintro ⟨hp, h1 | ⟨-, h1, h2⟩⟩
        · exact Or.inl ⟨hp, Or.inl h1⟩
        by_cases hb : 0 < j ∧ p.im ≤ t j
        · exact Or.inl ⟨hp, Or.inl hb⟩
        by_cases hl : 0 < i ∧ p.re ≤ t i
        · exact Or.inl ⟨hp, Or.inr ⟨hl.1, h1, hl.2⟩⟩
        refine Or.inr ⟨⟨?_, h2⟩, ⟨?_, h1⟩⟩
        · rcases Nat.eq_zero_or_pos i with hi0 | hi0
          · simpa [hi0, t] using hp.1.1
          · exact (not_le.1 fun h => hl ⟨hi0, h⟩).le
        · rcases Nat.eq_zero_or_pos j with hj0 | hj0
          · simpa [hj0, t] using hp.2.1
          · exact (not_le.1 fun h => hb ⟨hj0, h⟩).le
    rw [← hnext, image_union]
    refine isPreconnected_sdiff_union hWo (hSclosed j i)
      (hQc.image_of_continuousOn (hψc.mono hQs)) ((image_mono hQs).trans hsub)
      (chartAt ℂ x) hQx ?_ ?_ ?_ hpre
    · have hcQ : ContinuousOn (chartAt ℂ x ∘ ψ) Q :=
        (chartAt ℂ x).continuousOn.comp (hψc.mono hQs) fun p hp => hQx (mem_image_of_mem _ hp)
      rw [← image_comp]
      exact (Jordan.isLogTrivial_image hQc hQv hcQ fun a ha b hb hab =>
        hψi (hQs ha) (hQs hb) ((chartAt ℂ x).injOn (hQx (mem_image_of_mem _ ha))
          (hQx (mem_image_of_mem _ hb)) hab)).isPreconnected_compl
        (hQc.image_of_continuousOn hcQ)
    · rw [← hψi.image_inter hsub' hQs, hint]
      exact hAB.image ψ (hψc.mono fun p hp => hp.elim (fun h => hQs h.1) fun h => hQs h.1)
    · convert hdiff.image ψ (hψc.mono fun p hp => hQs hp.1) using 1
      ext y
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hy⟩
        exact ⟨p, ⟨hp, fun h => hy (mem_image_of_mem ψ h)⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpS⟩, rfl⟩
        refine ⟨mem_image_of_mem ψ hp, ?_⟩
        rintro ⟨q, hq, hqp⟩
        exact hpS (hψi (hsub' hq) (hQs hp) hqp ▸ hq)
  have hrow : ∀ j, j < N → IsPreconnected (W \ ψ '' S j 0) →
      ∀ i, i ≤ N → IsPreconnected (W \ ψ '' S j i) := by
    intro j hj h0 i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih => exact fun hi => step j i hj hi (ih (Nat.le_of_succ_le hi))
  have hNpos : 0 < N := Nat.cast_pos.1 hN0
  have hrows : ∀ j, j < N → IsPreconnected (W \ ψ '' S j 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      convert hW using 1
      simp [hS]
    | succ j ih =>
      intro hj
      have hj' : j < N := Nat.lt_of_succ_lt hj
      convert hrow j hj' (ih hj') N le_rfl using 3
      ext p
      constructor
      · rintro ⟨hp, ⟨-, h1⟩ | ⟨h0, -⟩⟩
        · exact ⟨hp, Or.inr ⟨hNpos, h1, htN ▸ hp.1.2⟩⟩
        · exact absurd h0 (lt_irrefl 0)
      · rintro ⟨hp, ⟨-, h1⟩ | ⟨-, h1, -⟩⟩
        · exact ⟨hp, Or.inl ⟨j.succ_pos, h1.trans (htmono j.le_succ)⟩⟩
        · exact ⟨hp, Or.inl ⟨j.succ_pos, h1⟩⟩
  convert hrow (N - 1) (by omega) (hrows _ (by omega)) N le_rfl using 3
  refine Subset.antisymm (fun p hp => ⟨hp, Or.inr ⟨hNpos, ?_, htN ▸ hp.1.2⟩⟩) fun p hp => hp.1
  rw [Nat.sub_add_cancel hNpos, htN]
  exact hp.2.2

end Manifold
