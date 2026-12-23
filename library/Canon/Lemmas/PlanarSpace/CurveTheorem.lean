/-
The Jordan curve theorem in planar spaces.
-/
import Canon.Lemmas.PlanarSpace.ArcParts
import Canon.Lemmas.PlanarSpace.Basic
import Canon.Lemmas.Jordan.CurveInDisc
import Canon.Lemmas.Jordan.CircleArcs

/-!
# The Jordan curve theorem in planar spaces

In a connected, locally path connected, locally compact metric space which is planar, every Jordan
curve `J` has a connected inside and a connected outside with respect to each base point off it,
and `J` is the frontier of both.  A third component of the complement would contain a crosscut `L`
of `J`.  It forms with the two arcs of `J` two Jordan curves that meet in `L` and do not separate
the two other components, while their union does.

## Main results

* `Jordan.IsPlanar.dense_compl`, `Jordan.IsPlanar.dense_compl_of_isJordanCurve`: points, arcs and
  Jordan curves have no inner points.
* `Jordan.IsPlanar.closure_connectedComponentIn`: every component of the complement of a Jordan
  curve has the whole curve in its closure.
* `Jordan.IsPlanar.isConnected_insideFrom`: the inside is connected.
* `Jordan.IsPlanar.frontier_insideFrom`, `Jordan.IsPlanar.frontier_outsideFrom`: the frontiers.
* `Jordan.IsPlanar.insideFrom_eq_outsideFrom`: a base point inside the curve exchanges the sides.
-/

open Set Metric Topology Function

namespace Jordan

section Components

variable {X : Type*} [TopologicalSpace X]

/-- A component of the complement of a closed set `K` is closed up to points of `K`. -/
theorem closure_connectedComponentIn_subset_union [LocallyConnectedSpace X] {K : Set X}
    (hK : IsClosed K) (a : X) :
    closure (connectedComponentIn Kᶜ a) ⊆ connectedComponentIn Kᶜ a ∪ K := by
  intro z hz
  by_contra h
  rw [mem_union, not_or] at h
  obtain ⟨w, hwz, hwa⟩ := mem_closure_iff.1 hz _ hK.isOpen_compl.connectedComponentIn
    (mem_connectedComponentIn (x := z) (F := Kᶜ) h.2)
  refine h.1 ?_
  rw [connectedComponentIn_eq hwa, ← connectedComponentIn_eq hwz]
  exact mem_connectedComponentIn h.2

/-- A Jordan curve is compact. -/
theorem isCompact_of_isJordanCurve {C : Set X} (hC : IsJordanCurve C) : IsCompact C := by
  obtain ⟨γ, hγ, -, rfl⟩ := hC
  exact isCompact_range hγ

/-- A Jordan curve has two points off each of its points. -/
theorem IsJordanCurve.nontrivial_sdiff_singleton {J : Set X} (hJ : IsJordanCurve J) (c : X) :
    (J \ {c}).Nontrivial := by
  obtain ⟨γ, -, hinj, rfl⟩ := hJ
  have h3 : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 2 → t ∈ Icc (0 : ℝ) 2 → s ≠ t →
      γ (Circle.exp s) ≠ γ (Circle.exp t) := fun s t hs ht hst h =>
    hst (Circle.exp_injOn_Icc (a := 0) (b := 2) (by linarith [Real.pi_gt_three]) hs ht (hinj h))
  have h01 := h3 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h02 := h3 0 2 (by norm_num) (by norm_num) (by norm_num)
  have h12 := h3 1 2 (by norm_num) (by norm_num) (by norm_num)
  by_cases h0 : γ (Circle.exp 0) = c
  · exact ⟨_, ⟨mem_range_self _, fun h => h01 (h0.trans h.symm)⟩, _,
      ⟨mem_range_self _, fun h => h02 (h0.trans h.symm)⟩, h12⟩
  · by_cases h1 : γ (Circle.exp 1) = c
    · exact ⟨_, ⟨mem_range_self _, h0⟩, _,
        ⟨mem_range_self _, fun h => h12 (h1.trans h.symm)⟩, h02⟩
    · exact ⟨_, ⟨mem_range_self _, h0⟩, _, ⟨mem_range_self _, h1⟩, h01⟩

/-- Around each of its points, the rest of a Jordan curve lies on an arc of it that does not pass
through the point. -/
theorem IsJordanCurve.exists_isArc_subset_union_ball {Y : Type*} [MetricSpace Y] {J : Set Y}
    (hJ : IsJordanCurve J) {c : Y} (hc : c ∈ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ A a b, IsArc A a b ∧ A ⊆ J ∧ c ∉ A ∧ J ⊆ A ∪ ball c ε := by
  obtain ⟨y, hy, z, hz, hyz⟩ := hJ.nontrivial_sdiff_singleton c
  have hr : 0 < min ε (min (dist y c) (dist z c)) :=
    lt_min hε (lt_min (dist_pos.2 hy.2) (dist_pos.2 hz.2))
  have hcpt : IsCompact (J \ ball c (min ε (min (dist y c) (dist z c)))) :=
    (isCompact_of_isJordanCurve hJ).diff isOpen_ball
  obtain ⟨A, a, b, hA, hsub, hAJ, hd⟩ := hJ.exists_isArc_disjoint hcpt
    ⟨y, ⟨hy.1, fun h => (mem_ball.1 h).not_ge ((min_le_right _ _).trans (min_le_left _ _))⟩, z,
      ⟨hz.1, fun h => (mem_ball.1 h).not_ge ((min_le_right _ _).trans (min_le_right _ _))⟩, hyz⟩
    sdiff_subset isPreconnected_singleton (singleton_nonempty c) (singleton_subset_iff.2 hc)
    (disjoint_singleton_right.2 fun h => h.2 (mem_ball_self hr))
  refine ⟨A, a, b, hA, hAJ, disjoint_singleton_right.1 hd, fun x hx => ?_⟩
  by_cases h : x ∈ ball c (min ε (min (dist y c) (dist z c)))
  exacts [Or.inr (ball_subset_ball (min_le_left _ _) h), Or.inl (hsub ⟨hx, h⟩)]

end Components

section Crosscut

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyPathConnectedSpace X] {J W : Set X}

/-- Near each point of `J` in the closure of `W` there is a point of `J` that is the end point of an
arc that otherwise runs in `W`, when `W` is open and becomes closed with the points of `J`. -/
theorem exists_isArc_subset_inter (hW : IsOpen W) (hWJ : Disjoint W J) (hJ : IsClosed J)
    (hcl : IsClosed (W ∪ J)) {c : X} (hc : c ∈ closure W) (hcJ : c ∈ J) {N : Set X}
    (hN : N ∈ 𝓝 c) :
    ∃ p ∈ J ∩ N, ∃ x ∈ W, ∃ A, IsArc A x p ∧ A ⊆ (W ∪ {p}) ∩ N := by
  obtain ⟨V, ⟨hV, hVc⟩, hVN⟩ := (path_connected_basis c).mem_iff.1 hN
  obtain ⟨x, hxV, hxW⟩ := mem_closure_iff_nhds.1 hc V hV
  have hxJ : x ∉ J := disjoint_left.1 hWJ hxW
  obtain ⟨A, hAV, hA⟩ := exists_isArc_of_isPathConnected hVc hxV (mem_of_mem_nhds hV)
    (fun h => hxJ (h ▸ hcJ))
  obtain ⟨p, hp, rfl | ⟨A', hA'A, hA', hA'J⟩⟩ := hA.exists_first_mem hJ ⟨c, hA.right_mem, hcJ⟩
  · exact absurd hp.2 hxJ
  refine ⟨p, ⟨hp.2, hVN (hAV hp.1)⟩, x, hxW, A', hA', fun z hz => ⟨?_, hVN (hAV (hA'A hz))⟩⟩
  by_cases hzp : z = p
  · exact Or.inr hzp
  refine Or.inl (subset_of_isClosed_union hW hcl hA'.isPreconnected_sdiff_singleton ?_
    ⟨x, ⟨hA'.left_mem, hA'.ne⟩, hxW⟩ ⟨hz, hzp⟩)
  refine disjoint_left.2 fun y hy hyJ => hy.2 ?_
  rw [← hA'J]
  exact ⟨hy.1, hyJ⟩

/-- Two points off a connected open set, each the end point of an arc that otherwise runs in the
set, are the end points of an arc that otherwise runs in the set. -/
theorem exists_isArc_subset_union_pair_of_isArc (hW : IsOpen W) (hc : IsPreconnected W) {p q : X}
    (hpq : p ≠ q) (hp : p ∉ W) (hpa : ∃ x ∈ W, ∃ A, IsArc A x p ∧ A ⊆ W ∪ {p})
    (hqa : ∃ x ∈ W, ∃ A, IsArc A x q ∧ A ⊆ W ∪ {q}) : ∃ L, IsArc L p q ∧ L ⊆ W ∪ {p, q} := by
  obtain ⟨x, hx, A, hA, hAW⟩ := hpa
  obtain ⟨y, hy, B, hB, hBW⟩ := hqa
  have hpy : p ≠ y := fun h => hp (h ▸ hy)
  obtain ⟨N, hNW, hN⟩ : ∃ N ⊆ W ∪ {p}, IsArc N p y := by
    by_cases hxy : x = y
    · exact ⟨A, hAW, hxy ▸ hA.symm⟩
    · obtain ⟨M, hMW, hM⟩ := exists_isArc_subset hW hc hx hy hxy
      obtain ⟨N, hNsub, hN⟩ := hA.symm.exists_subset_union hM hpy
      exact ⟨N, hNsub.trans (union_subset hAW (hMW.trans subset_union_left)), hN⟩
  obtain ⟨L, hLsub, hL⟩ := hN.exists_subset_union hB hpq
  refine ⟨L, hL, hLsub.trans (union_subset (hNW.trans ?_) (hBW.trans ?_))⟩
  · exact union_subset_union_right _ (singleton_subset_iff.2 (mem_insert _ _))
  · exact union_subset_union_right _ (singleton_subset_iff.2 (mem_insert_of_mem _ rfl))

end Crosscut

section Planar

variable {Z : Type*} [MetricSpace Z] [ConnectedSpace Z]

/-- A point or an arc does not separate a connected planar space. -/
theorem IsPlanar.isPreconnected_compl (hZ : IsPlanar Z) {A : Set Z} (hA : IsPointOrArc A) :
    IsPreconnected Aᶜ := by
  rw [compl_eq_univ_sdiff]
  exact hZ.isPreconnected_sdiff isOpen_univ isPreconnected_univ hA (subset_univ _)

variable [LocallyPathConnectedSpace Z] {J : Set Z} {o : Z}

/-- Every component of the complement of a Jordan curve has the whole curve in its closure. -/
theorem IsPlanar.closure_connectedComponentIn (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (x : Z)
    (hx : x ∉ J) : closure (connectedComponentIn Jᶜ x) = connectedComponentIn Jᶜ x ∪ J := by
  have hJc : IsClosed J := (isCompact_of_isJordanCurve hJ).isClosed
  have hV : IsOpen (connectedComponentIn Jᶜ x) := hJc.isOpen_compl.connectedComponentIn
  have hcl := closure_connectedComponentIn_subset_union hJc x
  refine Subset.antisymm hcl (union_subset subset_closure fun c hc => by_contra fun hcx => ?_)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl c hcx
  obtain ⟨A, a, b, hA, hAJ, -, hJA⟩ := hJ.exists_isArc_subset_union_ball hc hε
  have hVA : IsClosed (connectedComponentIn Jᶜ x ∪ A) := by
    refine closure_subset_iff_isClosed.1 fun y hy => ?_
    rw [closure_union, hA.isClosed.closure_eq] at hy
    refine hy.elim (fun h => ?_) Or.inr
    exact (hcl h).imp_right fun hyJ => (hJA hyJ).resolve_right fun hyb => hball hyb h
  have hsub : Aᶜ ⊆ connectedComponentIn Jᶜ x := subset_of_isClosed_union hV hVA
    (hZ.isPreconnected_compl (Or.inr ⟨a, b, hA⟩)) disjoint_compl_left
    ⟨x, fun h => hx (hAJ h), mem_connectedComponentIn hx⟩
  refine hZ.not_isPreconnected_compl hJ ?_
  rw [Subset.antisymm ((compl_subset_compl.2 hAJ).trans hsub) (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

/-- The complement of a Jordan curve does not have three components. -/
theorem IsPlanar.mem_connectedComponentIn_of_notMem (hZ : IsPlanar Z) (hJ : IsJordanCurve J)
    {a b c : Z} (ha : a ∉ J) (hb : b ∉ J) (hc : c ∉ J) (hac : a ∉ connectedComponentIn Jᶜ c)
    (hbc : b ∉ connectedComponentIn Jᶜ c) : b ∈ connectedComponentIn Jᶜ a := by
  have hJc : IsClosed J := (isCompact_of_isJordanCurve hJ).isClosed
  have hW : IsOpen (connectedComponentIn Jᶜ c) := hJc.isOpen_compl.connectedComponentIn
  have hWJ : Disjoint (connectedComponentIn Jᶜ c) J :=
    disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz
  have hclW := hZ.closure_connectedComponentIn hJ c hc
  have hcl : IsClosed (connectedComponentIn Jᶜ c ∪ J) := hclW ▸ isClosed_closure
  -- a crosscut in the component of `c`
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hJ.nontrivial_sdiff_singleton c
  obtain ⟨N, M, hN, hM, hpN, hqM, hNM⟩ := t2_separation hpq₀
  obtain ⟨p, hp, x, hx, A, hA, hAsub⟩ := exists_isArc_subset_inter hW hWJ hJc hcl
    (hclW ▸ Or.inr hp₀.1) hp₀.1 (hN.mem_nhds hpN)
  obtain ⟨q, hq, y, hy, B, hB, hBsub⟩ := exists_isArc_subset_inter hW hWJ hJc hcl
    (hclW ▸ Or.inr hq₀.1) hq₀.1 (hM.mem_nhds hqM)
  have hpq : p ≠ q := fun h => disjoint_left.1 hNM hp.2 (h ▸ hq.2)
  obtain ⟨L, hL, hLW⟩ := exists_isArc_subset_union_pair_of_isArc hW
    isPreconnected_connectedComponentIn hpq (fun h => disjoint_left.1 hWJ h hp.1)
    ⟨x, hx, A, hA, hAsub.trans inter_subset_left⟩ ⟨y, hy, B, hB, hBsub.trans inter_subset_left⟩
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hun, hint⟩ := hJ.exists_isArc_union_eq hp.1 hq.1 hpq
  have hpL : ({p, q} : Set Z) ⊆ L := pair_subset hL.left_mem hL.right_mem
  -- the crosscut meets the curve in its end points only
  have hLJ : ∀ z ∈ L, z ∈ J → z ∈ ({p, q} : Set Z) := fun z hz hzJ =>
    (hLW hz).resolve_left fun h => disjoint_left.1 hWJ h hzJ
  have key : ∀ A B : Set Z, IsArc B p q → A ∪ B = J → A ∩ B = {p, q} →
      b ∈ connectedComponentIn (A ∪ L)ᶜ a := by
    intro A B hB hAB hABint
    obtain ⟨w, hwB, hwp, hwq⟩ := hB.exists_mem_ne
    have hwJ : w ∈ J := hAB ▸ Or.inr hwB
    have hwpq : w ∉ ({p, q} : Set Z) := fun h => h.elim hwp hwq
    have hside : ∀ d, d ∉ J → d ∉ connectedComponentIn Jᶜ c →
        IsPreconnected (insert w (connectedComponentIn Jᶜ d)) ∧
          insert w (connectedComponentIn Jᶜ d) ⊆ (A ∪ L)ᶜ := by
      intro d hd hdc
      refine ⟨isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) ?_, ?_⟩
      · rw [hZ.closure_connectedComponentIn hJ d hd]
        exact insert_subset (Or.inr hwJ) subset_union_left
      · rintro z (rfl | hz) (hzA | hzL)
        · exact hwpq (hABint ▸ ⟨hzA, hwB⟩)
        · exact hwpq (hLJ z hzL hwJ)
        · exact connectedComponentIn_subset _ _ hz (hAB ▸ Or.inl hzA)
        · rcases hLW hzL with h | h
          · refine hdc ?_
            rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hz]
            exact mem_connectedComponentIn hd
          · exact connectedComponentIn_subset _ _ hz (h.elim (· ▸ hp.1) (· ▸ hq.1))
    have h1 := hside a ha hac
    have h2 := hside b hb hbc
    exact (h1.1.union w (mem_insert _ _) (mem_insert _ _) h2.1).subset_connectedComponentIn
      (Or.inl (Or.inr (mem_connectedComponentIn ha))) (union_subset h1.2 h2.2)
      (Or.inr (Or.inr (mem_connectedComponentIn hb)))
  have hinter : (J₁ ∪ L) ∩ (J₂ ∪ L) = L := by
    rw [← inter_union_distrib_right, hint, union_eq_self_of_subset_left hpL]
  have h := hZ.mem_connectedComponentIn_union (hJ₁.isCompact.union hL.isCompact)
    (hJ₂.isCompact.union hL.isCompact) (by rw [hinter]; exact Or.inr ⟨p, q, hL⟩)
    (key J₁ J₂ hJ₂ hun hint) (key J₂ J₁ hJ₁ (by rw [union_comm, hun]) (by rw [inter_comm, hint]))
  refine connectedComponentIn_mono a (compl_subset_compl.2 ?_) h
  rw [← hun]
  exact union_subset_union subset_union_left subset_union_left

/-- The inside of a Jordan curve is one component of the complement. -/
theorem IsPlanar.insideFrom_eq_connectedComponentIn (hZ : IsPlanar Z) (hJ : IsJordanCurve J)
    (ho : o ∉ J) {a : Z} (ha : a ∈ insideFrom o J) :
    insideFrom o J = connectedComponentIn Jᶜ a := by
  have ha' := not_or.1 ha
  refine Subset.antisymm (fun b hb => ?_) fun b hb => ?_
  · have hb' := not_or.1 hb
    exact hZ.mem_connectedComponentIn_of_notMem hJ ha'.1 hb'.1 ho ha'.2 hb'.2
  · refine fun h => h.elim (connectedComponentIn_subset _ _ hb) fun hbo => ha'.2 ?_
    rw [outsideFrom, connectedComponentIn_eq hbo, ← connectedComponentIn_eq hb]
    exact mem_connectedComponentIn ha'.1

/-- **The Jordan curve theorem**: the inside of a Jordan curve is connected. -/
theorem IsPlanar.isConnected_insideFrom (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J) :
    IsConnected (insideFrom o J) := by
  obtain ⟨a, ha⟩ : (insideFrom o J).Nonempty := by
    by_contra h
    refine hZ.not_isPreconnected_compl hJ ?_
    have h1 : Jᶜ = outsideFrom o J := by
      refine Subset.antisymm (fun a ha => by_contra fun h' => h ⟨a, fun h'' => ?_⟩)
        (connectedComponentIn_subset _ _)
      exact h''.elim ha h'
    rw [h1]
    exact isPreconnected_connectedComponentIn
  refine ⟨⟨a, ha⟩, ?_⟩
  rw [hZ.insideFrom_eq_connectedComponentIn hJ ho ha]
  exact isPreconnected_connectedComponentIn

/-- A base point inside the curve exchanges the inside and the outside. -/
theorem IsPlanar.insideFrom_eq_outsideFrom (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J)
    {o' : Z} (ho' : o' ∈ insideFrom o J) :
    insideFrom o' J = outsideFrom o J ∧ outsideFrom o' J = insideFrom o J := by
  have h : outsideFrom o' J = insideFrom o J :=
    (hZ.insideFrom_eq_connectedComponentIn hJ ho ho').symm
  refine ⟨?_, h⟩
  rw [insideFrom, h, insideFrom, compl_union, compl_compl, inter_union_distrib_left,
    compl_inter_self, empty_union]
  exact inter_eq_right.2 (connectedComponentIn_subset _ _)

/-- The curve is the frontier of its outside. -/
theorem IsPlanar.frontier_outsideFrom (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J) :
    frontier (outsideFrom o J) = J := by
  have hV : IsOpen (outsideFrom o J) :=
    (isCompact_of_isJordanCurve hJ).isClosed.isOpen_compl.connectedComponentIn
  rw [hV.frontier_eq, outsideFrom, hZ.closure_connectedComponentIn hJ o ho, union_sdiff_left]
  exact sdiff_eq_left.2 (disjoint_left.2 fun z hz hzo => connectedComponentIn_subset _ _ hzo hz)

/-- The curve is the frontier of its inside. -/
theorem IsPlanar.frontier_insideFrom (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J) :
    frontier (insideFrom o J) = J := by
  obtain ⟨a, ha⟩ := (hZ.isConnected_insideFrom hJ ho).nonempty
  rw [← (hZ.insideFrom_eq_outsideFrom hJ ho ha).2]
  exact hZ.frontier_outsideFrom hJ (not_or.1 ha).1

variable [Nontrivial Z]

/-- Points and arcs have no inner points. -/
theorem IsPlanar.dense_compl (hZ : IsPlanar Z) {A : Set Z} (hA : IsPointOrArc A) : Dense Aᶜ := by
  rcases hA with ⟨p, rfl⟩ | ⟨p, q, hA⟩
  · exact dense_compl_singleton p
  rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨γ, hγ, hinj, rfl, -, -⟩ := hA
  set W := connectedComponentIn (interior (γ '' Icc 0 1)) x with hWdef
  have hW : IsOpen W := isOpen_interior.connectedComponentIn
  have hWA : W ⊆ γ '' Icc 0 1 := (connectedComponentIn_subset _ _).trans interior_subset
  have hxW : x ∈ W := mem_connectedComponentIn hx
  obtain ⟨y, hy, hyx⟩ := (dense_compl_singleton x).inter_open_nonempty W hW ⟨x, hxW⟩
  have hg := continuousOn_invFunOn isCompact_Icc hγ hinj
  have hgi : InjOn (invFunOn γ (Icc 0 1)) (γ '' Icc 0 1) := invFunOn_injOn_image _ _
  have key : ∀ s ∈ W, ∀ t ∈ W, invFunOn γ (Icc 0 1) s < invFunOn γ (Icc 0 1) t → False := by
    intro s hs t ht hst
    obtain ⟨z, hz, hzeq⟩ := (isPreconnected_connectedComponentIn.image _
      (hg.mono hWA)).ordConnected.out ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
      ⟨left_lt_add_div_two.2 hst |>.le, add_div_two_lt_right.2 hst |>.le⟩
    have h2 := (hZ.isPreconnected_sdiff hW isPreconnected_connectedComponentIn (Or.inl ⟨z, rfl⟩)
      (singleton_subset_iff.2 hz)).image _ (hg.mono (sdiff_subset.trans hWA))
    obtain ⟨z', hz', hz'eq⟩ := h2.ordConnected.out
      ⟨s, ⟨hs, fun h => (left_lt_add_div_two.2 hst).ne (by rw [← hzeq, ← h])⟩, rfl⟩
      ⟨t, ⟨ht, fun h => (add_div_two_lt_right.2 hst).ne' (by rw [← hzeq, ← h])⟩, rfl⟩
      ⟨left_lt_add_div_two.2 hst |>.le, add_div_two_lt_right.2 hst |>.le⟩
    exact hz'.2 (hgi (hWA hz'.1) (hWA hz) (hz'eq.trans hzeq.symm))
  rcases lt_trichotomy (invFunOn γ (Icc 0 1) x) (invFunOn γ (Icc 0 1) y) with h | h | h
  exacts [key x hxW y hy h, hyx (hgi (hWA hxW) (hWA hy) h).symm, key y hy x hxW h]

/-- Jordan curves have no inner points. -/
theorem IsPlanar.dense_compl_of_isJordanCurve (hZ : IsPlanar Z) (hJ : IsJordanCurve J) :
    Dense Jᶜ := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hJ.nontrivial_sdiff_singleton (Classical.arbitrary Z)
  obtain ⟨A, B, hA, hB, rfl, -⟩ := hJ.exists_isArc_union_eq hp.1 hq.1 hpq
  rw [compl_union]
  exact (hZ.dense_compl (Or.inr ⟨p, q, hA⟩)).inter_of_isOpen_left
    (hZ.dense_compl (Or.inr ⟨p, q, hB⟩)) hA.isClosed.isOpen_compl

end Planar

end Jordan
