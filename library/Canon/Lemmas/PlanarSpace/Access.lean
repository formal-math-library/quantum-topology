/-
Access to the points of a Jordan curve, and to the end of an arc, in planar spaces.
-/
import Canon.Lemmas.PlanarSpace.CurveTheorem

/-!
# Accessible points and crosscuts in planar spaces

The complement of a Jordan curve in a planar space is uniformly locally connected at every point of
the curve, and the complement of an arc at the ends of the arc: two points of one component that
are close to the point are joined close to it.  This follows from Janiszewski's theorem, applied to
the curve and to the union of a sphere about the point with an arc that contains the part of the
curve outside the sphere.  Hence the points are accessible, and nearby points of the curve are the
ends of short crosscuts.

## Main results

* `Jordan.IsPlanar.exists_forall_mem_connectedComponentIn`: uniform local connectedness of the
  inside at the points of the curve.
* `Jordan.IsPlanar.exists_isArc_crosscut`: crosscuts with prescribed end points.
* `Jordan.IsPlanar.exists_isArc_crosscut_ball`: short crosscuts between nearby points.
* `Jordan.IsPlanar.exists_isArc_inter_eq`: an arc can be prolonged at its end.
-/

open Set Metric Topology

namespace Jordan

variable {Z : Type*} [MetricSpace Z] [LocallyPathConnectedSpace Z]

/-- **Accessible boundary points.** Let `p` be a point of the closure of the open set `W`, outside
`W`, at which `W` is uniformly locally connected.  Then there are arcs that end at `p` and
otherwise run in `W`, as close to `p` as we please. -/
theorem exists_isArc_of_uniformlyLocallyConnected {W : Set Z} (hW : IsOpen W) {p : Z}
    (hpW : p ∉ W) (hpcl : p ∈ closure W)
    (hloc : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ W ∩ ball p δ, ∀ y ∈ W ∩ ball p δ,
      y ∈ connectedComponentIn (W ∩ ball p ε) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ W, ∃ A, IsArc A x p ∧ A ⊆ (W ∪ {p}) ∩ ball p ε := by
  choose! δ hδpos hδ using hloc
  -- a sequence of radii, points and distances from `p` to the previous arc
  obtain ⟨f, hfP, hfR⟩ := exists_seq_of_forall_exists_succ (α := ℝ × Z × ℝ)
    (fun n s => 0 < s.1 ∧ s.1 ≤ ε / 2 ^ n ∧ 0 < s.2.2 ∧ s.2.1 ∈ W ∧ dist s.2.1 p < δ s.1)
    (fun _ s s' => s'.1 ≤ s.1 ∧ s'.1 ≤ s.2.2 ∧
      ∃ B, IsArc B s.2.1 s'.2.1 ∧ B ⊆ W ∩ ball p s.1 ∧ s'.2.2 ≤ infDist p B)
    (by
      obtain ⟨b, hb, hbδ⟩ := Metric.mem_closure_iff.1 hpcl (δ ε) (hδpos ε hε)
      exact ⟨(ε, b, 1), hε, by simp, one_pos, hb, by rwa [dist_comm]⟩)
    (by
      rintro n ⟨R, x, d⟩ ⟨hR, hRle, hd, hx, hxδ⟩
      simp only at hR hRle hd hx hxδ
      have hR' : 0 < min (R / 2) d := lt_min (half_pos hR) hd
      have hxp : 0 < dist x p := dist_pos.2 fun h => hpW (h ▸ hx)
      obtain ⟨x', hx'W, hx'ρ⟩ := Metric.mem_closure_iff.1 hpcl
        (min (min (δ R) (δ (min (R / 2) d))) (dist x p))
        (lt_min (lt_min (hδpos R hR) (hδpos _ hR')) hxp)
      rw [dist_comm, lt_min_iff, lt_min_iff] at hx'ρ
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx'ρ
      have hmem := hδ R hR x ⟨hx, mem_ball.2 hxδ⟩ x' ⟨hx'W, mem_ball.2 h1⟩
      obtain ⟨B, hBsub, hBarc⟩ := exists_isArc_subset (hW.inter isOpen_ball).connectedComponentIn
        isPreconnected_connectedComponentIn
        (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x', hmem⟩)) hmem
        fun h => (h ▸ h3).false
      have hBW : B ⊆ W ∩ ball p R := hBsub.trans (connectedComponentIn_subset _ _)
      have hd' : 0 < infDist p B :=
        (hBarc.isClosed.notMem_iff_infDist_pos ⟨x, hBarc.left_mem⟩).1 fun h => hpW (hBW h).1
      refine ⟨(min (R / 2) d, x', infDist p B), ⟨hR', ?_, hd', hx'W, h2⟩,
        (min_le_left _ _).trans (half_le_self hR.le), min_le_right _ _, B, hBarc, hBW, le_rfl⟩
      calc min (R / 2) d ≤ R / 2 := min_le_left _ _
        _ ≤ ε / 2 ^ n / 2 := by linarith
        _ = ε / 2 ^ (n + 1) := by rw [pow_succ, div_div])
  choose B hBarc hBsub hBd using fun k => (hfR k).2.2
  have hanti : Antitone fun k => (f k).1 := antitone_nat_of_succ_le fun k => (hfR k).1
  have hdisj : ∀ k m, k + 2 ≤ m → Disjoint (B k) (B m) := by
    refine fun k m hkm => disjoint_left.2 fun z hzk hzm => (mem_ball.1 (hBsub m hzm).2).not_ge ?_
    calc (f m).1 ≤ (f (k + 2)).1 := hanti hkm
      _ ≤ infDist p (B k) := (hfR (k + 1)).2.1.trans (hBd k)
      _ ≤ dist z p := dist_comm z p ▸ infDist_le_dist_of_mem hzk
  -- trim the chain of arcs from the second arc on, and add the point `p`
  obtain ⟨D, a, ha0, hDB, hDarc, hDadj⟩ := exists_chain_of_arcs (B := fun k => B (k + 1))
    (x := fun k => (f (k + 1)).2.1) (fun k => hBarc (k + 1))
    (fun k m h => hdisj (k + 1) (m + 1) (by omega))
    (fun h => (hdisj 0 2 le_rfl).le_bot ⟨(hBarc 0).right_mem, h⟩)
  have hDball : ∀ k, D k ⊆ W ∩ ball p (f (k + 1)).1 := fun k => (hDB k).trans (hBsub (k + 1))
  have harc := isArc_iUnion_union_singleton hDarc hDadj
    (fun k m h => (hdisj (k + 1) (m + 1) (by omega)).mono (hDB k) (hDB m))
    (fun k h => hpW (hDball k h).1) (by
      intro N hN
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hr hε) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨K, fun k hk => (hDball k).trans (inter_subset_right.trans
        ((ball_subset_ball ?_).trans hball))⟩
      calc (f (k + 1)).1 ≤ (f K).1 := hanti (by omega)
        _ ≤ (1 / 2) ^ K * ε := (hfP K).2.1.trans_eq (by rw [div_pow, one_pow]; ring)
        _ ≤ r := ((lt_div_iff₀ hε).1 hK).le)
  refine ⟨a 0, ha0 ▸ (hfP 1).2.2.2.1, _, harc, union_subset (iUnion_subset fun k => ?_) ?_⟩
  · refine (hDball k).trans (inter_subset_inter subset_union_left (ball_subset_ball ?_))
    exact (hanti (Nat.zero_le _)).trans ((hfP 0).2.1.trans_eq (by simp))
  · exact singleton_subset_iff.2 ⟨Or.inr rfl, mem_ball_self hε⟩

variable [LocallyCompactSpace Z]

/-- **Uniform local connectedness.** Let `c` be a point of the compact set `K` such that outside any
ball about `c` the set `K` is contained in a point or an arc of `K` that misses `c`.  Then two
points of one component of the complement of `K` that are close to `c` lie in one component of the
part of the complement close to `c`. -/
theorem IsPlanar.exists_forall_mem_connectedComponentIn_compl (hZ : IsPlanar Z) {K : Set Z}
    (hK : IsCompact K) {c : Z}
    (hKc : ∀ r > 0, ∃ A ⊆ K, IsPointOrArc A ∧ c ∉ A ∧ K ⊆ A ∪ ball c r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ ball c δ, ∀ y ∈ ball c δ, y ∈ connectedComponentIn Kᶜ x →
      y ∈ connectedComponentIn (Kᶜ ∩ ball c ε) x := by
  obtain ⟨r, hr, hrε, hrc⟩ : ∃ r > 0, r ≤ ε ∧ IsCompact (sphere c r) := by
    obtain ⟨r, hr, hrc⟩ := exists_isCompact_closedBall c
    refine ⟨min r ε, lt_min hr hε, min_le_right _ _, hrc.of_isClosed_subset isClosed_sphere ?_⟩
    exact sphere_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))
  obtain ⟨A, hAK, hA, hcA, hKA⟩ := hKc r hr
  have hAc : IsClosed A := by
    rcases hA with ⟨p, rfl⟩ | ⟨p, q, hA⟩
    exacts [isClosed_singleton, hA.isClosed]
  obtain ⟨V, ⟨hV, hVc⟩, hVsub⟩ := (path_connected_basis c).mem_iff.1
    (Filter.inter_mem (ball_mem_nhds c hr) (hAc.isOpen_compl.mem_nhds hcA))
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  -- Janiszewski's theorem for `K` and the union of `A` with a sphere
  have hint : K ∩ (A ∪ sphere c r) = A := by
    refine Subset.antisymm (fun z hz => hz.2.elim id fun hzS => ?_) fun z hz => ⟨hAK hz, Or.inl hz⟩
    exact (hKA hz.1).resolve_right fun h => (mem_ball.1 h).ne (mem_sphere.1 hzS)
  have hVA : V ⊆ (A ∪ sphere c r)ᶜ := fun z hz h =>
    h.elim (hVsub hz).2 fun h => (mem_ball.1 (hVsub hz).1).ne (mem_sphere.1 h)
  have h := hZ.mem_connectedComponentIn_union hK ((hK.of_isClosed_subset hAc hAK).union hrc)
    (hint.symm ▸ hA) hxy
    (hVc.isConnected.isPreconnected.subset_connectedComponentIn (hδV hx) hVA (hδV hy))
  -- the component of `x` in the complement of the union lies in the ball
  have hsub := connectedComponentIn_subset (K ∪ (A ∪ sphere c r))ᶜ x
  have hxF : x ∈ (K ∪ (A ∪ sphere c r))ᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, h⟩
  have hxC := mem_connectedComponentIn hxF
  have hball : connectedComponentIn (K ∪ (A ∪ sphere c r))ᶜ x ⊆ ball c r := by
    refine IsPreconnected.subset_left_of_subset_union (v := (closedBall c r)ᶜ) isOpen_ball
      isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) (fun z hz => ?_)
      ⟨x, hxC, (hVsub (hδV hx)).1⟩ isPreconnected_connectedComponentIn
    rcases lt_trichotomy (dist z c) r with h' | h' | h'
    · exact Or.inl h'
    · exact absurd (Or.inr (Or.inr h')) (hsub hz)
    · exact Or.inr fun h'' => h'.not_ge h''
  have hsub' : connectedComponentIn (K ∪ (A ∪ sphere c r))ᶜ x ⊆ Kᶜ ∩ ball c ε := fun z hz =>
    ⟨fun hzK => hsub hz (Or.inl hzK), ball_subset_ball hrε (hball hz)⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hsub' h

variable [ConnectedSpace Z] {J : Set Z} {o : Z}

/-- The inside of a Jordan curve is uniformly locally connected at the points of the curve. -/
theorem IsPlanar.exists_forall_mem_connectedComponentIn (hZ : IsPlanar Z) (hJ : IsJordanCurve J)
    (ho : o ∉ J) {c : Z} (hc : c ∈ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ insideFrom o J ∩ ball c δ, ∀ y ∈ insideFrom o J ∩ ball c δ,
      y ∈ connectedComponentIn (insideFrom o J ∩ ball c ε) x := by
  obtain ⟨δ, hδ, h⟩ := hZ.exists_forall_mem_connectedComponentIn_compl
    (isCompact_of_isJordanCurve hJ) (c := c) (fun r hr => by
      obtain ⟨A, a, b, hA, hAJ, hcA, hJA⟩ := hJ.exists_isArc_subset_union_ball hc hr
      exact ⟨A, hAJ, Or.inr ⟨a, b, hA⟩, hcA, hJA⟩) hε
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  have hxJ := hZ.insideFrom_eq_connectedComponentIn hJ ho hx.1
  have h1 := h x hx.2 y hy.2 (hxJ ▸ hy.1)
  have hxF : x ∈ Jᶜ ∩ ball c ε := connectedComponentIn_nonempty_iff.1 ⟨y, h1⟩
  have hsub : connectedComponentIn (Jᶜ ∩ ball c ε) x ⊆ insideFrom o J ∩ ball c ε := fun z hz =>
    ⟨hxJ ▸ connectedComponentIn_mono x inter_subset_left hz, (connectedComponentIn_subset _ _ hz).2⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxF) hsub h1

omit [LocallyCompactSpace Z] [ConnectedSpace Z] in
/-- The inside of a closed set is open. -/
theorem isOpen_insideFrom {K : Set Z} (hK : IsClosed K) : IsOpen (insideFrom o K) := by
  rw [insideFrom, isOpen_compl_iff, ← closure_subset_iff_isClosed, closure_union, hK.closure_eq]
  exact union_subset subset_union_left
    ((closure_connectedComponentIn_subset_union hK o).trans (union_comm _ _).subset)

/-- **Every point of a Jordan curve is accessible from the inside**, by short arcs. -/
theorem IsPlanar.exists_isArc_of_mem (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J) {p : Z}
    (hp : p ∈ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ insideFrom o J, ∃ A, IsArc A x p ∧ A ⊆ (insideFrom o J ∪ {p}) ∩ ball p ε :=
  exists_isArc_of_uniformlyLocallyConnected
    (isOpen_insideFrom (isCompact_of_isJordanCurve hJ).isClosed) (fun h => h (Or.inl hp))
    (frontier_subset_closure (by rwa [hZ.frontier_insideFrom hJ ho]))
    (fun _ hr => hZ.exists_forall_mem_connectedComponentIn hJ ho hp hr) hε

/-- **Crosscuts with prescribed end points.** -/
theorem IsPlanar.exists_isArc_crosscut (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J)
    {p q : Z} (hp : p ∈ J) (hq : q ∈ J) (hpq : p ≠ q) :
    ∃ L, IsArc L p q ∧ L ⊆ insideFrom o J ∪ {p, q} := by
  obtain ⟨x, hx, A, hA, hAsub⟩ := hZ.exists_isArc_of_mem hJ ho hp one_pos
  obtain ⟨y, hy, B, hB, hBsub⟩ := hZ.exists_isArc_of_mem hJ ho hq one_pos
  exact exists_isArc_subset_union_pair_of_isArc
    (isOpen_insideFrom (isCompact_of_isJordanCurve hJ).isClosed)
    (hZ.isConnected_insideFrom hJ ho).isPreconnected hpq (fun h => h (Or.inl hp))
    ⟨x, hx, A, hA, hAsub.trans inter_subset_left⟩ ⟨y, hy, B, hB, hBsub.trans inter_subset_left⟩

/-- **Short crosscuts.** Points of a Jordan curve that are close to a point `p` of the curve are
joined to `p` by a crosscut that stays close to `p`. -/
theorem IsPlanar.exists_isArc_crosscut_ball (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J)
    {p : Z} (hp : p ∈ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ J ∩ ball p δ, p ≠ q →
      ∃ L, IsArc L p q ∧ L ⊆ (insideFrom o J ∪ {p, q}) ∩ ball p ε := by
  obtain ⟨δ, hδ, hloc⟩ := hZ.exists_forall_mem_connectedComponentIn hJ ho hp hε
  refine ⟨min δ ε, lt_min hδ hε, fun q hq hpq => ?_⟩
  have hq' := mem_ball.1 hq.2
  obtain ⟨x, hx, A, hA, hAsub⟩ := hZ.exists_isArc_of_mem hJ ho hp (lt_min hδ hε)
  obtain ⟨y, hy, B, hB, hBsub⟩ := hZ.exists_isArc_of_mem hJ ho hq.1 (sub_pos.2 hq')
  have hBp : ball q (min δ ε - dist q p) ⊆ ball p (min δ ε) :=
    ball_subset_ball' (by linarith)
  -- the component of the small part of the inside in which the two arcs start
  have hW := (isOpen_insideFrom (o := o) (isCompact_of_isJordanCurve hJ).isClosed).inter
    (isOpen_ball (x := p) (ε := ε))
  have hcomp : ∀ C, ∀ z ∈ insideFrom o J, ∀ r, IsArc C z r →
      C ⊆ (insideFrom o J ∪ {r}) ∩ ball p (min δ ε) →
      z ∈ connectedComponentIn (insideFrom o J ∩ ball p ε) x ∧
        C ⊆ connectedComponentIn (insideFrom o J ∩ ball p ε) x ∪ {r} := by
    intro C z hz r hC hCsub
    have hzx := hloc x ⟨hx, ball_subset_ball (min_le_left _ _) (hAsub hA.left_mem).2⟩ z
      ⟨hz, ball_subset_ball (min_le_left _ _) (hCsub hC.left_mem).2⟩
    refine ⟨hzx, fun w hw => or_iff_not_imp_right.2 fun hwr => ?_⟩
    have hC' : C \ {r} ⊆ insideFrom o J ∩ ball p ε := fun v hv =>
      ⟨(hCsub hv.1).1.resolve_right hv.2, ball_subset_ball (min_le_right _ _) (hCsub hv.1).2⟩
    rw [connectedComponentIn_eq hzx]
    exact hC.isPreconnected_sdiff_singleton.subset_connectedComponentIn ⟨hC.left_mem, hC.ne⟩ hC'
      ⟨hw, hwr⟩
  obtain ⟨hxC, hAC⟩ := hcomp A x hx p hA hAsub
  obtain ⟨hyC, hBC⟩ := hcomp B y hy q hB fun z hz => ⟨(hBsub hz).1, hBp (hBsub hz).2⟩
  obtain ⟨L, hL, hLsub⟩ := exists_isArc_subset_union_pair_of_isArc hW.connectedComponentIn
    isPreconnected_connectedComponentIn hpq
    (fun h => (connectedComponentIn_subset _ _ h).1 (Or.inl hp)) ⟨x, hxC, A, hA, hAC⟩
    ⟨y, hyC, B, hB, hBC⟩
  refine ⟨L, hL, fun z hz => (hLsub hz).elim (fun h => ?_) fun h => ⟨Or.inr h, ?_⟩⟩
  · exact ⟨Or.inl (connectedComponentIn_subset _ _ h).1, (connectedComponentIn_subset _ _ h).2⟩
  · rcases h with rfl | rfl
    exacts [mem_ball_self hε, hq'.trans_le (min_le_right _ _)]

omit [LocallyPathConnectedSpace Z] [LocallyCompactSpace Z] [ConnectedSpace Z] in
/-- Outside any ball about its end an arc is contained in an arc that misses the end. -/
theorem IsArc.exists_isArc_subset_union_ball {A : Set Z} {p q : Z} (hA : IsArc A p q) {r : ℝ}
    (hr : 0 < r) : ∃ A₁ ⊆ A, IsPointOrArc A₁ ∧ q ∉ A₁ ∧ A ⊆ A₁ ∪ ball q r := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := hA
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hγ 1 h1) r hr
  have ht : 0 < max (1 - δ / 2) (1 / 2) ∧ max (1 - δ / 2) (1 / 2) < 1 :=
    ⟨lt_max_of_lt_right (by norm_num), max_lt (by linarith) (by norm_num)⟩
  have hsub : Icc 0 (max (1 - δ / 2) (1 / 2)) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2.le
  refine ⟨γ '' Icc 0 (max (1 - δ / 2) (1 / 2)), image_mono hsub,
    Or.inr ⟨_, _, IsArc.of_Icc ht.1 (hγ.mono hsub) (hinj.mono hsub)⟩, ?_, ?_⟩
  · rintro ⟨s, hs, hs1⟩
    linarith [hinj (hsub hs) h1 hs1, hs.2, ht.2]
  · rintro _ ⟨s, hs, rfl⟩
    refine (le_or_gt s (max (1 - δ / 2) (1 / 2))).imp (fun h' => ⟨s, ⟨hs.1, h'⟩, rfl⟩) fun h' => ?_
    refine mem_ball.2 (h hs ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (1 - δ / 2) (1 / 2), hs.2]

/-- **An arc can be prolonged at its end.** -/
theorem IsPlanar.exists_isArc_inter_eq [Nontrivial Z] (hZ : IsPlanar Z) {A : Set Z} {p q : Z}
    (hA : IsArc A p q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : Set Z) (r : Z), IsArc B q r ∧ A ∩ B = {q} ∧ B ⊆ ball q ε := by
  have hAA : IsPointOrArc A := Or.inr ⟨p, q, hA⟩
  obtain ⟨r, -, B, hB, hBsub⟩ := exists_isArc_of_uniformlyLocallyConnected
    hA.isClosed.isOpen_compl (fun h => h hA.right_mem) (hZ.dense_compl hAA q) (fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := hZ.exists_forall_mem_connectedComponentIn_compl hA.isCompact
        (fun _ hr => hA.exists_isArc_subset_union_ball hr) hε
      exact ⟨δ, hδ, fun x hx y hy => h x hx.2 y hy.2
        ((hZ.isPreconnected_compl hAA).subset_connectedComponentIn hx.1 Subset.rfl hy.1)⟩) hε
  refine ⟨B, r, hB.symm, ?_, hBsub.trans inter_subset_right⟩
  refine Subset.antisymm (fun z hz => (hBsub hz.2).1.resolve_left fun h => h hz.1) ?_
  exact singleton_subset_iff.2 ⟨hA.right_mem, hB.right_mem⟩

end Jordan
