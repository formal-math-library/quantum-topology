import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CrossingChain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Dual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides

/-!
# Two disjoint non-separating curves

Two disjoint curves neither of which separates an open set are joined by a chain of
curves crossing once. A dual of the one is improved by surgery until
it crosses the other at most once; if duals of both miss the other curve, a parallel of the one
dual and an arc of the other give a curve crossing both once.

## Main results

* `Canon.isCrossingChainIn_of_disjoint`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- An isotopy inside an open part of a set carries a curve of the set to one, and keeps
transversality and the numbers of crossings. -/
lemma exists_map_of_isIsotopicToIdIn {U V : Set F} {h : F → F} (hh : IsIsotopicToIdIn (𝓡 2) V h)
    (hVU : V ⊆ U)
    {d : SimpleClosedCurve (𝓡 2) F} (hd : d.range ⊆ U) :
    ∃ d' : SimpleClosedCurve (𝓡 2) F, d'.toFun = h ∘ d.toFun ∧ d'.range ⊆ U ∧
      ∀ γ γ' : SimpleClosedCurve (𝓡 2) F, γ'.toFun = h ∘ γ.toFun →
        (γ.IsTransverse d → γ'.IsTransverse d') ∧
        (γ'.range ∩ d'.range).ncard = (γ.range ∩ d.range).ncard := by
  have hT : IsTwistGenerated (𝓡 2) h := .of_isotopy hh.isCompactlyIsotopicToId
  obtain ⟨d', hd', -⟩ := d.exists_map hT
  have hr : ∀ γ γ' : SimpleClosedCurve (𝓡 2) F, γ'.toFun = h ∘ γ.toFun →
      γ'.range = h '' γ.range := fun γ γ' hγ => by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hγ, range_comp]
  refine ⟨d', hd', ?_, fun γ γ' hγ => ⟨fun ht => ht.map hT hγ hd', ?_⟩⟩
  · rw [hr d d' hd', ← image_eq_of_eqOn_compl hT.bijective (U := U)
      fun x hx => hh.apply_of_notMem fun hxV => hx (hVU hxV)]
    exact image_mono hd
  · rw [hr γ γ' hγ, hr d d' hd', ← image_inter hT.bijective.1,
      ncard_image_of_injective _ hT.bijective.1]

/-- A dual of a curve may be taken to cross a second, disjoint curve at most once. -/
theorem exists_dual_ncard_le_one (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (hab : Disjoint a.range b.range) (hna : IsPreconnected (U \ a.range)) :
    ∃ d : SimpleClosedCurve (𝓡 2) F, d.range ⊆ U ∧ a.IsTransverse d ∧ b.IsTransverse d ∧
      (a.range ∩ d.range).ncard = 1 ∧ (b.range ∩ d.range).ncard ≤ 1 := by
  obtain ⟨e, he, hcore, heV⟩ := exists_annularBand_subset o
    (hU.sdiff a.isCompact_range.isClosed) (subset_sdiff.2 ⟨hb, hab.symm⟩)
  -- a curve transverse to a parallel of `b` gives one transverse to `b`
  have hback : ∀ (s : ℝ) (c : SimpleClosedCurve (𝓡 2) F), c.range ⊆ U → a.IsTransverse c →
      (he.parallel s).IsTransverse c → ∃ c' : SimpleClosedCurve (𝓡 2) F, c'.range ⊆ U ∧
        a.IsTransverse c' ∧ b.IsTransverse c' ∧
        (a.range ∩ c'.range).ncard = (a.range ∩ c.range).ncard ∧
        (b.range ∩ c'.range).ncard = ((he.parallel s).range ∩ c.range).ncard := by
    intro s c hc hac hsc
    obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o
      (hU.sdiff a.isCompact_range.isClosed) he heV s 0
    obtain ⟨c', -, hc'U, hkey⟩ := exists_map_of_isIsotopicToIdIn hh sdiff_subset hc
    obtain ⟨ha₁, ha₂⟩ := hkey a a (funext fun t =>
      (hh.apply_of_notMem fun h' => h'.2 ⟨t, rfl⟩).symm)
    obtain ⟨hb₁, hb₂⟩ := hkey (he.parallel s) b (by
      rw [← hcore]
      exact funext fun t => (hmove t).symm)
    exact ⟨c', hc'U, ha₁ hac, hb₁ hsc, ha₂, hb₂⟩
  obtain ⟨d₀, hd₀U, had₀, hd₀1⟩ := exists_dual o hU ha hna
  obtain ⟨s, -, -, hs⟩ := he.exists_isTransverse_parallel (fun _ : Unit => d₀) zero_lt_one
    finite_empty
  obtain ⟨d, hdU, had, hbd, hd1, -⟩ := hback s d₀ hd₀U had₀ (hs ())
  rw [hd₀1] at hd1
  -- surgery lowers the number of crossings with `b`
  suffices key : ∀ m, ∀ d : SimpleClosedCurve (𝓡 2) F, d.range ⊆ U → a.IsTransverse d →
      b.IsTransverse d → (a.range ∩ d.range).ncard = 1 → (b.range ∩ d.range).ncard = m →
      ∃ d : SimpleClosedCurve (𝓡 2) F, d.range ⊆ U ∧ a.IsTransverse d ∧ b.IsTransverse d ∧
        (a.range ∩ d.range).ncard = 1 ∧ (b.range ∩ d.range).ncard ≤ 1 from
    key _ d hdU had hbd hd1 rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d hdU had hbd hd1 hm
    rcases le_or_gt m 1 with hle | hgt
    · exact ⟨d, hdU, had, hbd, hd1, hm ▸ hle⟩
    obtain ⟨φ, hφI, hφ⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
      (finite_crossings o hbd.symm 0 1)
    have hφd : b φ ∉ d.range := fun h => hφ ⟨Ioo_subset_Icc_self hφI, h⟩
    obtain ⟨φ₀, φ₁, h₀, h₁, h₁₀, hd₀', hd₁', hfree⟩ := exists_consecutive o hbd.symm
      (by rw [inter_comm, hm]; omega) hφd
    obtain ⟨w, hw⟩ := ncard_eq_one.1 hd1
    have hwmem : w ∈ a.range ∩ d.range := by rw [hw]; exact mem_singleton w
    have hnb : w ∉ b.range := disjoint_left.1 hab hwmem.1
    obtain ⟨x₀, x, x₁, hx₀, hx₁, hx₁₀, hxw, hends⟩ := d.exists_arc hd₀' hd₁' hwmem.2
      (fun h => by
        obtain ⟨n, hn⟩ := b.injective_mod _ _ h
        rw [int_eq_zero_of_abs_lt (m := n) (abs_lt.2 ⟨by linarith, by linarith⟩)] at hn
        push_cast at hn
        linarith)
      (fun h => hnb ⟨φ₀, h.symm⟩) (fun h => hnb ⟨φ₁, h.symm⟩)
    have hx₀b : d x₀ ∈ b.range := by
      rcases hends with ⟨h, -⟩ | ⟨h, -⟩ <;> exact ⟨_, h.symm⟩
    have hx₁b : d x₁ ∈ b.range := by
      rcases hends with ⟨-, h⟩ | ⟨-, h⟩ <;> exact ⟨_, h.symm⟩
    -- a parallel of `b` which meets the arc less often
    have hbd' : (he.parallel 0).IsTransverse d := by rwa [hcore]
    obtain ⟨r, hr0, -, hrd, hrle⟩ := he.exists_parallel_arc o hbd' (hx₀.trans hx₁) hx₁₀
      (by rw [hcore]; exact hx₀b) zero_lt_one
    have hbr : Disjoint b.range (he.parallel r).range := by
      rw [← hcore]
      exact he.disjoint_parallel hr0.symm
    obtain ⟨c, hcU, hcK, hctr⟩ := exists_surgery_inter o hU hdU hb hbd.symm (hx₀.trans hx₁) hx₁₀
      (h₀.trans h₁) h₁₀ hends hfree
      (a.isCompact_range.isClosed.union (he.parallel r).isCompact_range.isClosed)
      (K := a.range ∪ (he.parallel r).range)
      (fun h => h.elim (disjoint_right.1 hab hx₀b) (disjoint_left.1 hbr hx₀b))
      (fun h => h.elim (disjoint_right.1 hab hx₁b) (disjoint_left.1 hbr hx₁b))
    have hcS : ∀ S ⊆ a.range ∪ (he.parallel r).range, Disjoint b.range S →
        S ∩ c.range = S ∩ d.toFun '' Ioo x₀ x₁ := fun S hS hbS => by
      ext z
      refine ⟨fun ⟨hzS, hzc⟩ => ⟨hzS, ?_⟩, fun ⟨hzS, hzd⟩ => ⟨hzS, ?_⟩⟩
      · rcases (hcK.subset ⟨hzc, hS hzS⟩).1 with h | ⟨t, -, rfl⟩
        · exact h
        · exact absurd hzS (disjoint_left.1 hbS ⟨t, rfl⟩)
      · exact (hcK.superset ⟨.inl hzd, hS hzS⟩).1
    have hac : a.IsTransverse c := (hctr a subset_union_left had.symm
      (SimpleClosedCurve.isTransverse_of_disjoint hab.symm)).symm
    have hrc : (he.parallel r).IsTransverse c := (hctr _ subset_union_right hrd.symm
      (SimpleClosedCurve.isTransverse_of_disjoint hbr)).symm
    have hc1 : (a.range ∩ c.range).ncard = 1 := by
      rw [hcS _ subset_union_left hab.symm]
      refine ncard_eq_one.2 ⟨w, subset_antisymm ?_ ?_⟩
      · exact (inter_subset_inter_right _ (image_subset_range _ _)).trans_eq hw
      · exact singleton_subset_iff.2 ⟨hwmem.1, x, ⟨hx₀, hx₁⟩, hxw⟩
    obtain ⟨d', hd'U, had', hbd'', hd'1, hd'm⟩ := hback r c hcU hac hrc
    refine ih _ ?_ d' hd'U had' hbd'' (hd'1.trans hc1) rfl
    rw [hd'm, hcS _ subset_union_right hbr, ← hm]
    refine hrle.trans_lt ?_
    rw [hcore]
    refine ncard_lt_ncard ⟨inter_subset_inter_right _ (image_subset_range _ _), fun hsub => ?_⟩
      (finite_inter_range o hbd)
    obtain ⟨y, hy, hyx⟩ := (hsub ⟨hx₀b, x₀, rfl⟩).2
    obtain ⟨n, hn⟩ := d.injective_mod _ _ hyx
    rw [int_eq_zero_of_abs_lt (m := n)
      (abs_lt.2 ⟨by linarith [hy.2], by linarith [hy.1, hy.2]⟩)] at hn
    push_cast at hn
    linarith [hy.1]

/-- Two disjoint curves, neither of which separates an open set, are chained inside it. -/
theorem isCrossingChainIn_of_disjoint (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U)
    (hb : b.range ⊆ U) (hab : Disjoint a.range b.range) (hna : IsPreconnected (U \ a.range))
    (hnb : IsPreconnected (U \ b.range)) : IsCrossingChainIn U a b := by
  have hone : ∀ {γ δ : SimpleClosedCurve (𝓡 2) F}, γ.range ⊆ U → δ.range ⊆ U → γ.IsTransverse δ →
      (γ.range ∩ δ.range).ncard = 1 → IsCrossingChainIn U γ δ :=
    IsCrossingChainIn.of_ncard_eq_one
  obtain ⟨d, hdU, had, hbd, hd1, hdb⟩ := exists_dual_ncard_le_one o hU ha hb hab hna
  rcases hdb.eq_or_lt with h | h
  · exact (hone ha hdU had hd1).trans (hone hb hdU hbd h).symm
  obtain ⟨e, heU, hbe, hae, he1, hea⟩ := exists_dual_ncard_le_one o hU hb ha hab.symm hnb
  rcases hea.eq_or_lt with h' | h'
  · exact (hone ha heU hae h').trans (hone hb heU hbe he1).symm
  have hdb0 : b.range ∩ d.range = ∅ :=
    (ncard_eq_zero (finite_inter_range o hbd)).1 (Nat.lt_one_iff.1 h)
  have hea0 : a.range ∩ e.range = ∅ :=
    (ncard_eq_zero (finite_inter_range o hae)).1 (Nat.lt_one_iff.1 h')
  -- the dual of `b` leaves the complement of both connected
  set W := U \ a.range with hW
  have hWo : IsOpen W := hU.sdiff a.isCompact_range.isClosed
  have hbW : b.range ⊆ W := subset_sdiff.2 ⟨hb, hab.symm⟩
  have heW : e.range ⊆ W := subset_sdiff.2 ⟨heU, (disjoint_iff_inter_eq_empty.2 hea0).symm⟩
  have hWb : IsPreconnected (W \ b.range) :=
    isPreconnected_diff_of_odd o hWo hna hbW heW hbe (by rw [he1]; exact odd_one)
  obtain ⟨ε, hε, hεcore, hεW⟩ := exists_annularBand_subset o hWo heW
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1
    (hε.eventually_ncard_eq o (g := b) (by rw [hεcore]; exact hbe.symm))
  have hnear' : ∀ s, |s| < δ → (hε.parallel s).IsTransverse b ∧
      (b.range ∩ (hε.parallel s).range).ncard = 1 := fun s hs => by
    obtain ⟨h₁, h₂⟩ := hnear (show dist s 0 < δ by simpa [Real.dist_eq] using hs)
    refine ⟨h₁, ?_⟩
    rw [inter_comm, h₂, hεcore, inter_comm]
    exact he1
  -- push a point of the dual of `a` into the band
  have hη : |δ / 2| < δ := by rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨φ, hφI, hφ⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
    (finite_crossings o (hnear' _ hη).1.symm 0 1)
  have hq : hε.parallel (δ / 2) φ ∈ W \ b.range :=
    ⟨hεW (mem_range_self _), fun h => hφ ⟨Ioo_subset_Icc_self hφI, h⟩⟩
  obtain ⟨t₀, ht₀I, ht₀⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
    (finite_crossings o had 0 1)
  have hp : d t₀ ∈ W \ b.range :=
    ⟨⟨hdU ⟨t₀, rfl⟩, fun h => ht₀ ⟨Ioo_subset_Icc_self ht₀I, h⟩⟩,
      fun h => (eq_empty_iff_forall_notMem.1 hdb0) _ ⟨h, t₀, rfl⟩⟩
  obtain ⟨g, hg, hgx⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2)
    (hWo.sdiff b.isCompact_range.isClosed) hWb hp hq
  obtain ⟨d', hd'g, hd'U, hkey⟩ := exists_map_of_isIsotopicToIdIn hg
    (sdiff_subset.trans sdiff_subset) hdU
  obtain ⟨had', hd'1⟩ := hkey a a (funext fun t =>
    (hg.apply_of_notMem fun h' => h'.1.2 ⟨t, rfl⟩).symm)
  obtain ⟨hbd', hd'b⟩ := hkey b b (funext fun t =>
    (hg.apply_of_notMem fun h' => h'.2 ⟨t, rfl⟩).symm)
  rw [hd1] at hd'1
  have hd'b0 : ∀ x ∈ d'.range, x ∉ b.range := fun x hx hxb => by
    rw [hdb0, ncard_empty] at hd'b
    exact (eq_empty_iff_forall_notMem.1
      ((ncard_eq_zero (finite_inter_range o (hbd' hbd))).1 hd'b)) x ⟨hxb, hx⟩
  -- somewhere on it the height changes
  set y : ℝ → ℝ := fun t => bandHeight ε (d' t) with hy
  obtain ⟨w, hw⟩ := ncard_eq_one.1 hd'1
  have hwmem : w ∈ a.range ∩ d'.range := by rw [hw]; exact mem_singleton w
  have hchange : ∃ t t', d' t ∈ range ε ∧ y t = δ / 2 ∧ y t' ≠ δ / 2 ∧ |y t'| < δ ∧
      ∀ u ∈ uIcc t t', d' u ∈ range ε := by
    by_contra hcon
    push Not at hcon
    set T : Set ℝ := d'.toFun ⁻¹' (hε.parallel (δ / 2)).range
    have hmem : ∀ t, t ∈ T ↔ d' t ∈ range ε ∧ y t = δ / 2 := fun t => hε.mem_range_parallel_iff
    have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨hr, hyt⟩ := (hmem t).1 ht
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
        ((d'.contMDiff_toFun.continuous.continuousAt.eventually (hε.isOpen_range.mem_nhds hr)).and
          ((hε.contDiffAt_height_comp d' hr).continuousAt.abs.eventually
            (gt_mem_nhds (show |y t| < δ by rw [hyt]; exact hη))))
      refine mem_of_superset (Metric.ball_mem_nhds t hρ) fun t' ht' => (hmem t').2 ?_
      obtain ⟨hr', hyt'⟩ := hball (Metric.mem_ball.1 ht')
      refine ⟨hr', by_contra fun hne => ?_⟩
      obtain ⟨u, hu, hu'⟩ := hcon t t' hr hyt hne hyt'
      refine hu' (hball (lt_of_le_of_lt ?_ (Metric.mem_ball.1 ht'))).1
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc hu
    have hTc : IsClosed T :=
      (hε.parallel _).isCompact_range.isClosed.preimage d'.contMDiff_toFun.continuous
    have hT : T = univ := IsClopen.eq_univ ⟨hTc, hTo⟩
      ⟨t₀, φ, ((congrFun hd'g t₀).trans hgx).symm⟩
    obtain ⟨u, hu⟩ := hwmem.2
    have huT : u ∈ T := hT ▸ trivial
    exact (hεW ((hmem u).1 huT).1).2 (hu ▸ hwmem.1)
  obtain ⟨t, t', htr, hyt, hne, hyt', hseg⟩ := hchange
  obtain ⟨s, hsI, -, hs⟩ := hε.exists_isTransverse_parallel (fun i : Bool => if i then d' else b)
    (min_lt_max.2 hne) finite_empty
  have hsd' : (hε.parallel s).IsTransverse d' := hs true
  have hsδ : |s| < δ := by
    rw [abs_lt]
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hyt'
    constructor <;>
      rcases le_total (y t') (δ / 2) with hle | hle <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hle] at hsI <;>
      linarith [hsI.1, hsI.2]
  obtain ⟨u, hu, hus⟩ : ∃ u ∈ uIcc t t', y u = s :=
    intermediate_value_uIcc (fun u hu =>
      (hε.contDiffAt_height_comp d' (hseg u hu)).continuousAt.continuousWithinAt)
      (by
      change s ∈ uIcc (y t) (y t')
      rw [hyt, uIcc, inf_comm, sup_comm]
      exact Ioo_subset_Icc_self hsI)
  set e' := hε.parallel s
  have hue' : d' u ∈ e'.range := hε.mem_range_parallel_iff.2 ⟨hseg u hu, hus⟩
  obtain ⟨hbe', he'1⟩ := hnear' s hsδ
  have he'U : e'.range ⊆ U := fun x ⟨r, hr⟩ => hr ▸ (hεW (mem_range_self _)).1
  have he'a : ∀ x ∈ e'.range, x ∉ a.range := fun x ⟨r, hr⟩ => hr ▸ (hεW (mem_range_self _)).2
  have hfin := finite_inter_range o hsd'.symm
  have hpos : 0 < (d'.range ∩ e'.range).ncard :=
    (ncard_pos hfin).2 ⟨d' u, ⟨u, rfl⟩, hue'⟩
  rcases (Nat.succ_le_of_lt hpos).eq_or_lt with h2 | h2
  · -- the two duals cross once
    exact ((hone ha hd'U (had' had) hd'1).trans (hone hd'U he'U hsd'.symm h2.symm)).trans
      (hone hb he'U hbe'.symm he'1).symm
  -- surgery gives a curve crossing both once
  obtain ⟨z, hz⟩ := ncard_eq_one.1 he'1
  have hzmem : z ∈ b.range ∩ e'.range := by rw [hz]; exact mem_singleton z
  obtain ⟨ψ, hψ⟩ := hzmem.2
  obtain ⟨ψ₀, ψ₁, hψ₀, hψ₁, hψ₁₀, hd₀', hd₁', hfree⟩ := exists_consecutive o hsd'.symm h2
    (φ := ψ) fun h => hd'b0 _ h (hψ ▸ hzmem.1)
  obtain ⟨x₀, x, x₁, hx₀, hx₁, hx₁₀, hxw, hends⟩ := d'.exists_arc hd₀' hd₁' hwmem.2
    (fun h => by
      obtain ⟨n, hn⟩ := e'.injective_mod _ _ h
      rw [int_eq_zero_of_abs_lt (m := n) (abs_lt.2 ⟨by linarith, by linarith⟩)] at hn
      push_cast at hn
      linarith)
    (fun h => he'a _ ⟨ψ₀, h.symm⟩ hwmem.1) (fun h => he'a _ ⟨ψ₁, h.symm⟩ hwmem.1)
  have hend : d' x₀ ∈ e'.range ∧ d' x₁ ∈ e'.range := by
    rcases hends with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact ⟨⟨_, h.symm⟩, ⟨_, h'.symm⟩⟩
  obtain ⟨c, hcU, hcK, hctr⟩ := exists_surgery_inter o hU hd'U he'U hsd'.symm (hx₀.trans hx₁) hx₁₀
    (hψ₀.trans hψ₁) hψ₁₀ hends hfree (a.isCompact_range.isClosed.union b.isCompact_range.isClosed)
    (K := a.range ∪ b.range)
    (fun h => h.elim (he'a _ hend.1) (hd'b0 _ ⟨x₀, rfl⟩))
    (fun h => h.elim (he'a _ hend.2) (hd'b0 _ ⟨x₁, rfl⟩))
  have hac : (a.range ∩ c.range).ncard = 1 := by
    refine ncard_eq_one.2 ⟨w, subset_antisymm ?_ ?_⟩
    · rintro v ⟨hva, hvc⟩
      rcases (hcK.subset ⟨hvc, .inl hva⟩).1 with h | ⟨r, -, hr⟩
      · exact hw.subset ⟨hva, image_subset_range _ _ h⟩
      · exact absurd hva (he'a v ⟨r, hr⟩)
    · refine singleton_subset_iff.2 ⟨hwmem.1, ?_⟩
      exact (hcK.superset ⟨.inl ⟨x, ⟨hx₀, hx₁⟩, hxw⟩, .inl hwmem.1⟩).1
  have hbc : (b.range ∩ c.range).ncard = 1 := by
    refine ncard_eq_one.2 ⟨z, subset_antisymm ?_ ?_⟩
    · rintro v ⟨hvb, hvc⟩
      rcases (hcK.subset ⟨hvc, .inr hvb⟩).1 with h | h
      · exact absurd hvb (hd'b0 v (image_subset_range _ _ h))
      · exact hz.subset ⟨hvb, image_subset_range _ _ h⟩
    · refine singleton_subset_iff.2 ⟨hzmem.1, ?_⟩
      exact (hcK.superset ⟨.inr ⟨ψ, ⟨hψ₀, hψ₁⟩, hψ⟩, .inr hzmem.1⟩).1
  have htr_a : c.IsTransverse a := hctr a subset_union_left (had' had).symm
    (SimpleClosedCurve.isTransverse_of_disjoint (disjoint_left.2 he'a))
  have htr_b : c.IsTransverse b := hctr b subset_union_right (hbd' hbd).symm hbe'
  exact (hone ha hcU htr_a.symm hac).trans (hone hb hcU htr_b.symm hbc).symm

end Canon
