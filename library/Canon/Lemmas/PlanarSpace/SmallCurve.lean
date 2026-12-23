/-
Small Jordan curves around the points of a planar space.
-/
import Canon.Lemmas.Jordan.ArcAccess
import Canon.Lemmas.PlanarSpace.Access
import Canon.Lemmas.PlanarSpace.Theta

/-!
# Small Jordan curves around a point

In a planar space every point `x` lies on a Jordan curve `J`.  Two short crosscuts with the same
end points near `x`, one on each side of `J`, form a small Jordan curve `C` that separates `x` from
the far points of `J`.  As the point `x` alone does not separate, all far points lie on one side of
`C`, and so the inside of `C` is a small neighbourhood of `x`.

## Main results

* `Jordan.IsPlanar.exists_isJordanCurve_cellFrom_subset`: every point has small Jordan curves
  around it.
-/

open Set Metric Topology

namespace Jordan

/-- Around each of its points, a Jordan curve has a short arc, and the rest of it is an arc. -/
theorem IsJordanCurve.exists_isArc_subset_ball {Y : Type*} [MetricSpace Y] {J : Set Y}
    (hJ : IsJordanCurve J) {c : Y} (hc : c ∈ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ A A' a b, IsArc A a b ∧ IsArc A' a b ∧ A ∪ A' = J ∧ A ∩ A' = {a, b} ∧ c ∈ A ∧ c ≠ a ∧
      c ≠ b ∧ A ⊆ ball c ε := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
  obtain ⟨z, rfl⟩ := hc
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  let f : ℝ → Y := fun t => γ (Circle.exp t)
  have hf : Continuous f := by fun_prop
  have hfi : ∀ {a b : ℝ}, b - a < 2 * Real.pi → InjOn f (Icc a b) := fun {a b} hab s hs t ht h =>
    Circle.exp_injOn_Icc (by linarith) hs ht (hγi h)
  have hper : ∀ t, f (t + 2 * Real.pi) = f t := fun t => by
    show γ (Circle.exp (t + 2 * Real.pi)) = _
    rw [Circle.periodic_exp]
  have hpi := Real.pi_gt_three
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf θ ε hε
  obtain ⟨w, hw, hw1, hwδ⟩ : ∃ w > 0, w ≤ 1 ∧ w < δ :=
    ⟨min 1 (δ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have hA' := IsArc.of_Icc (γ := f) (show θ + w < θ - w + 2 * Real.pi by linarith) hf.continuousOn
    (hfi (by linarith))
  rw [hper] at hA'
  refine ⟨f '' Icc (θ - w) (θ + w), f '' Icc (θ + w) (θ - w + 2 * Real.pi), f (θ - w), f (θ + w),
    IsArc.of_Icc (by linarith) hf.continuousOn (hfi (by linarith)), hA'.symm, ?_, ?_,
    ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩, fun h => ?_, fun h => ?_, ?_⟩
  · rw [← image_union, Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
    refine Subset.antisymm (by rintro _ ⟨t, -, rfl⟩; exact mem_range_self _) ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, ht, hst⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos s (θ - w)
    exact ⟨t, Ico_subset_Icc_self ht, congrArg γ hst.symm⟩
  · refine Subset.antisymm ?_ (pair_subset ⟨⟨_, ⟨le_rfl, by linarith⟩, rfl⟩,
      θ - w + 2 * Real.pi, ⟨by linarith, le_rfl⟩, hper _⟩
      ⟨⟨_, ⟨by linarith, le_rfl⟩, rfl⟩, _, ⟨le_rfl, by linarith⟩, rfl⟩)
    rintro _ ⟨⟨s, hs, rfl⟩, t, ht, hst⟩
    rcases ht.2.eq_or_lt with rfl | ht2
    · exact Or.inl (hst.symm.trans (hper _))
    · have h : t = s := hfi (a := θ - w) (b := max t (θ + w))
        (by rcases max_choice t (θ + w) with h | h <;> rw [h] <;> linarith)
        ⟨by linarith [ht.1], le_max_left _ _⟩ ⟨hs.1, hs.2.trans (le_max_right _ _)⟩ hst
      exact Or.inr (congrArg f (le_antisymm hs.2 (h ▸ ht.1)))
  · have := hfi (a := θ - w) (b := θ + w) (by linarith) ⟨by linarith, by linarith⟩
      ⟨le_rfl, by linarith⟩ h
    linarith
  · have := hfi (a := θ - w) (b := θ + w) (by linarith) ⟨by linarith, by linarith⟩
      ⟨by linarith, le_rfl⟩ h
    linarith
  · rintro _ ⟨t, ht, rfl⟩
    refine hball t ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

variable {Z : Type*} [MetricSpace Z] [ConnectedSpace Z] [LocallyPathConnectedSpace Z]

/-- The points of a sphere about `x` lie in one component of the complement of a small ball about
`x`, since the point `x` does not separate. -/
theorem IsPlanar.exists_sphere_subset_connectedComponentIn (hZ : IsPlanar Z) {o x : Z}
    (hxo : x ≠ o) {r : ℝ} (hr : 0 < r) (hs : IsCompact (sphere x r)) :
    ∃ δ > 0, sphere x r ⊆ connectedComponentIn (closedBall x δ)ᶜ o := by
  have hcov : sphere x r ⊆
      ⋃ n : ℕ, connectedComponentIn (closedBall x (1 / ((n : ℝ) + 1)))ᶜ o := by
    intro z hz
    have hzx : z ≠ x := by
      rintro rfl
      rw [mem_sphere, dist_self] at hz
      exact hr.ne hz
    have hjoin : ∃ K : Set Z, IsPreconnected K ∧ IsClosed K ∧ o ∈ K ∧ z ∈ K ∧ x ∉ K := by
      by_cases hoz : o = z
      · exact ⟨{o}, isPreconnected_singleton, isClosed_singleton, rfl, hoz.symm, hxo⟩
      · obtain ⟨A, hAx, hA⟩ := exists_isArc_subset isOpen_compl_singleton
          (hZ.isPreconnected_compl (Or.inl ⟨x, rfl⟩)) hxo.symm hzx hoz
        exact ⟨A, hA.isPreconnected, hA.isClosed, hA.left_mem, hA.right_mem, fun h => hAx h rfl⟩
    obtain ⟨K, hK, hKc, hoK, hzK, hxK⟩ := hjoin
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl x hxK
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact mem_iUnion.2 ⟨n, hK.subset_connectedComponentIn hoK (fun y hy hyx =>
      hball (mem_ball.2 ((mem_closedBall.1 hyx).trans_lt hn)) hy) hzK⟩
  obtain ⟨n, hn⟩ := hs.elim_directed_cover _
    (fun n => isClosed_closedBall.isOpen_compl.connectedComponentIn) hcov
    (directed_of_isDirected_le fun m n hmn => connectedComponentIn_mono o
      (compl_subset_compl.2 (closedBall_subset_closedBall (one_div_le_one_div_of_le
        (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)))))
  exact ⟨_, by positivity, hn⟩

variable {J : Set Z} {o : Z}

/-- A crosscut `L` of `J`, together with a set `M` on the other side, separates the inside of `J`
into points on the side of `x` and points on the side of `y`, where `x` and `y` lie on the two arcs
of `J` between the ends of the crosscut. -/
theorem IsPlanar.mem_connectedComponentIn_or (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J)
    {A A' L M : Set Z} {a b x y : Z} (hA : IsArc A a b) (hA' : IsArc A' a b) (hun : A ∪ A' = J)
    (hint : A ∩ A' = {a, b}) (hL : IsArc L a b) (hLs : L ⊆ insideFrom o J ∪ {a, b})
    (hM : Disjoint M (insideFrom o J)) (hx : x ∈ A) (hxC : x ∉ L ∪ M) (hy : y ∈ A')
    (hyC : y ∉ L ∪ M) {z : Z} (hz : z ∈ insideFrom o J) (hzL : z ∉ L) :
    z ∈ connectedComponentIn (L ∪ M)ᶜ x ∨ z ∈ connectedComponentIn (L ∪ M)ᶜ y := by
  obtain ⟨h₁, h₂, -, hin⟩ := hZ.insideFrom_eq_union_of_crosscut hJ ho hA hA' hun hint hL hLs
  have hoL : o ∉ L := fun h => (hLs h).elim
    (fun h => h (Or.inr (mem_connectedComponentIn ho))) fun h => ho (hun ▸ h.elim
      (fun h => h ▸ Or.inl hA.left_mem) fun h => (mem_singleton_iff.1 h) ▸ Or.inl hA.right_mem)
  have key : ∀ B : Set Z, IsJordanCurve (B ∪ L) → B ⊆ J →
      insideFrom o (B ∪ L) ⊆ insideFrom o J → ∀ w ∈ B, w ∉ L ∪ M → z ∈ insideFrom o (B ∪ L) →
      z ∈ connectedComponentIn (L ∪ M)ᶜ w := by
    intro B hB hBJ hBin w hw hwC hzB
    have hoB : o ∉ B ∪ L := fun h => h.elim (fun h => ho (hBJ h)) hoL
    have hsub : insert w (insideFrom o (B ∪ L)) ⊆ (L ∪ M)ᶜ := by
      refine insert_subset hwC fun u hu huC => ?_
      exact huC.elim (fun h => hu (Or.inl (Or.inr h))) fun h => disjoint_left.1 hM h (hBin hu)
    have hconn : IsPreconnected (insert w (insideFrom o (B ∪ L))) := by
      refine (hZ.isConnected_insideFrom hB hoB).isPreconnected.subset_closure (subset_insert _ _)
        (insert_subset (frontier_subset_closure ?_) subset_closure)
      rw [hZ.frontier_insideFrom hB hoB]
      exact Or.inl hw
    exact hconn.subset_connectedComponentIn (mem_insert _ _) hsub (mem_insert_of_mem _ hzB)
  rw [hin] at hz
  rcases hz with (hz | hz) | hz
  · exact Or.inl (key A h₁ (hun ▸ subset_union_left)
      (hin ▸ subset_union_left.trans subset_union_left) x hx hxC hz)
  · exact Or.inr (key A' h₂ (hun ▸ subset_union_right)
      (hin ▸ subset_union_right.trans subset_union_left) y hy hyC hz)
  · exact absurd hz.1 hzL

variable [LocallyCompactSpace Z]

/-- Two points of a Jordan curve near its point `x` are the ends of a crosscut near `x`. -/
theorem IsPlanar.exists_isArc_subset_inter_ball (hZ : IsPlanar Z) (hJ : IsJordanCurve J)
    (ho : o ∉ J) {x : Z} (hx : x ∈ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ J ∩ ball x δ, ∀ b ∈ J ∩ ball x δ, a ≠ b →
      ∃ L, IsArc L a b ∧ L ⊆ (insideFrom o J ∪ {a, b}) ∩ ball x ε := by
  obtain ⟨δ₀, hδ₀, hloc⟩ := hZ.exists_forall_mem_connectedComponentIn hJ ho hx hε
  refine ⟨min δ₀ ε, lt_min hδ₀ hε, fun a ha b hb hab => ?_⟩
  have hIo : IsOpen (insideFrom o J) := isOpen_insideFrom (isCompact_of_isJordanCurve hJ).isClosed
  -- short arcs to the two points
  have hacc : ∀ c ∈ J ∩ ball x (min δ₀ ε), ∃ u ∈ insideFrom o J ∩ ball x (min δ₀ ε), ∃ A,
      IsArc A u c ∧ A ⊆ (insideFrom o J ∪ {c}) ∩ ball x (min δ₀ ε) := by
    intro c hc
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_ball c hc.2
    obtain ⟨u, hu, A, hA, hAsub⟩ := hZ.exists_isArc_of_mem hJ ho hc.1 hr
    have hA' := hAsub.trans (inter_subset_inter_right _ hball)
    exact ⟨u, ⟨hu, (hA' hA.left_mem).2⟩, A, hA, hA'⟩
  obtain ⟨u, hu, A, hA, hAsub⟩ := hacc a ha
  obtain ⟨v, hv, B, hB, hBsub⟩ := hacc b hb
  have hW : ∀ z ∈ insideFrom o J ∩ ball x (min δ₀ ε),
      z ∈ connectedComponentIn (insideFrom o J ∩ ball x ε) u := fun z hz =>
    hloc u ⟨hu.1, ball_subset_ball (min_le_left _ _) hu.2⟩ z
      ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩
  have hsub : ∀ {c : Z} {A : Set Z}, A ⊆ (insideFrom o J ∪ {c}) ∩ ball x (min δ₀ ε) →
      A ⊆ connectedComponentIn (insideFrom o J ∩ ball x ε) u ∪ {c} := fun h z hz =>
    (h hz).1.imp_left fun h' => hW z ⟨h', (h hz).2⟩
  obtain ⟨L, hL, hLW⟩ := exists_isArc_subset_union_pair_of_isArc
    (hIo.inter isOpen_ball).connectedComponentIn isPreconnected_connectedComponentIn hab
    (fun h => (connectedComponentIn_subset _ _ h).1 (Or.inl ha.1))
    ⟨u, hW u hu, A, hA, hsub hAsub⟩ ⟨v, hW v hv, B, hB, hsub hBsub⟩
  refine ⟨L, hL, fun z hz => ?_⟩
  rcases hLW hz with h | h
  · exact ⟨Or.inl (connectedComponentIn_subset _ _ h).1, (connectedComponentIn_subset _ _ h).2⟩
  · refine ⟨Or.inr h, ball_subset_ball (min_le_right δ₀ ε) ?_⟩
    rcases h with rfl | rfl
    exacts [ha.2, hb.2]

variable [Nontrivial Z]

/-- Every point lies on a Jordan curve that avoids a given other point. -/
theorem IsPlanar.exists_isJordanCurve_mem (hZ : IsPlanar Z) {x : Z} (hxo : x ≠ o) :
    ∃ J, IsJordanCurve J ∧ x ∈ J ∧ o ∉ J := by
  -- an arc with `x` in its interior
  obtain ⟨y, hyo, hyx⟩ := (dense_compl_singleton x).inter_open_nonempty _
    (isOpen_compl_singleton (x := o)) ⟨x, hxo⟩
  obtain ⟨A₀, hA₀o, hA₀⟩ := exists_isArc_subset isOpen_compl_singleton
    (hZ.isPreconnected_compl (Or.inl ⟨o, rfl⟩)) hyo hxo hyx
  obtain ⟨B, r, hB, hAB, hBo⟩ := hZ.exists_isArc_inter_eq hA₀ (dist_pos.2 hxo.symm)
  have hA := hA₀.union hB hAB
  have hoA : o ∉ A₀ ∪ B := fun h => h.elim (fun h => hA₀o h rfl) fun h =>
    (mem_ball.1 (hBo h)).ne rfl
  -- its ends are accessible from the complement
  have hW : IsOpen ((A₀ ∪ B)ᶜ \ {o}) := hA.isClosed.isOpen_compl.sdiff isClosed_singleton
  have hWc : IsPreconnected ((A₀ ∪ B)ᶜ \ {o}) := hZ.isPreconnected_sdiff
    hA.isClosed.isOpen_compl (hZ.isPreconnected_compl (Or.inr ⟨y, r, hA⟩)) (Or.inl ⟨o, rfl⟩)
    (singleton_subset_iff.2 hoA)
  have hend : ∀ u v, IsArc (A₀ ∪ B) u v →
      ∃ s ∈ (A₀ ∪ B)ᶜ \ {o}, ∃ D, IsArc D s v ∧ D ⊆ (A₀ ∪ B)ᶜ \ {o} ∪ {v} := by
    intro u v huv
    have hvo : o ≠ v := fun h => hoA (h ▸ huv.right_mem)
    obtain ⟨D, s, hD, hAD, hDo⟩ := hZ.exists_isArc_inter_eq huv (dist_pos.2 hvo)
    have hDs : ∀ z ∈ D, z ≠ v → z ∈ (A₀ ∪ B)ᶜ \ {o} := fun z hz hzv =>
      ⟨fun h => hzv (by rw [← mem_singleton_iff, ← hAD]; exact ⟨h, hz⟩), fun h => by
        rw [mem_singleton_iff.1 h] at hz
        exact (mem_ball.1 (hDo hz)).ne rfl⟩
    exact ⟨s, hDs s hD.right_mem hD.ne.symm, D, hD.symm, fun z hz =>
      (eq_or_ne z v).elim Or.inr fun h => Or.inl (hDs z hz h)⟩
  obtain ⟨L, hL, hLW⟩ := exists_isArc_subset_union_pair_of_isArc hW hWc hA.ne
    (fun h => h.1 hA.left_mem) (hend r y hA.symm) (hend y r hA)
  refine ⟨A₀ ∪ B ∪ L, hA.isJordanCurve_union hL.symm ?_, Or.inl (Or.inl hA₀.right_mem), ?_⟩
  · refine Subset.antisymm (fun z hz => (hLW hz.2).resolve_left fun h => h.1 hz.1)
      (pair_subset ⟨hA.left_mem, hL.left_mem⟩ ⟨hA.right_mem, hL.right_mem⟩)
  · rintro (h | h)
    · exact hoA h
    · exact (hLW h).elim (fun h => h.2 rfl) fun h => hoA
        (h.elim (fun h => h ▸ hA.left_mem) fun h => (mem_singleton_iff.1 h) ▸ hA.right_mem)

/-- **Every point of a planar space has small Jordan curves around it.** -/
theorem IsPlanar.exists_isJordanCurve_cellFrom_subset (hZ : IsPlanar Z) {x : Z} (hxo : x ≠ o)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C, IsJordanCurve C ∧ o ∉ C ∧ x ∈ insideFrom o C ∧ cellFrom o C ⊆ ball x ε := by
  obtain ⟨J, hJ, hxJ, hoJ⟩ := hZ.exists_isJordanCurve_mem hxo
  obtain ⟨y, ⟨hyJ, hyx⟩, -⟩ := hJ.nontrivial_sdiff_singleton x
  -- a small compact ball about `x`, with `o` and `y` outside
  obtain ⟨r, hr, hrε, hro, hry, hrc⟩ : ∃ r > 0, r ≤ ε ∧ r < dist o x ∧ r < dist y x ∧
      IsCompact (closedBall x r) := by
    obtain ⟨r₀, hr₀, hc⟩ := exists_isCompact_closedBall x
    have h1 := dist_pos.2 hxo.symm
    have h2 := dist_pos.2 hyx
    refine ⟨min (min r₀ ε) (min (dist o x) (dist y x) / 2), by positivity,
      (min_le_left _ _).trans (min_le_right _ _), ?_, ?_,
      hc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall
        ((min_le_left _ _).trans (min_le_left _ _)))⟩
    · refine (min_le_right _ _).trans_lt ?_
      linarith [min_le_left (dist o x) (dist y x)]
    · refine (min_le_right _ _).trans_lt ?_
      linarith [min_le_right (dist o x) (dist y x)]
  obtain ⟨δ, hδ, hsph⟩ := hZ.exists_sphere_subset_connectedComponentIn hxo hr
    (hrc.of_isClosed_subset isClosed_sphere sphere_subset_closedBall)
  -- short crosscuts on both sides
  obtain ⟨o', ho'⟩ := (hZ.isConnected_insideFrom hJ hoJ).nonempty
  have ho'J : o' ∉ J := (not_or.1 ho').1
  have hswap := (hZ.insideFrom_eq_outsideFrom hJ hoJ ho').1
  have hε₁ : 0 < min δ r := lt_min hδ hr
  obtain ⟨δ₁, hδ₁, h₁⟩ := hZ.exists_isArc_subset_inter_ball hJ hoJ hxJ hε₁
  obtain ⟨δ₂, hδ₂, h₂⟩ := hZ.exists_isArc_subset_inter_ball hJ ho'J hxJ hε₁
  obtain ⟨A, A', a, b, hA, hA', hun, hint, hxA, hxa, hxb, hAball⟩ :=
    hJ.exists_isArc_subset_ball hxJ (lt_min (lt_min hδ₁ hδ₂) hr)
  have hAJ : A ⊆ J := hun ▸ subset_union_left
  have hab₁ : ball x (min (min δ₁ δ₂) r) ⊆ ball x δ₁ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hab₂ : ball x (min (min δ₁ δ₂) r) ⊆ ball x δ₂ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨L, hL, hLs⟩ := h₁ a ⟨hAJ hA.left_mem, hab₁ (hAball hA.left_mem)⟩ b
    ⟨hAJ hA.right_mem, hab₁ (hAball hA.right_mem)⟩ hA.ne
  obtain ⟨M, hM, hMs⟩ := h₂ a ⟨hAJ hA.left_mem, hab₂ (hAball hA.left_mem)⟩ b
    ⟨hAJ hA.right_mem, hab₂ (hAball hA.right_mem)⟩ hA.ne
  have hin : ∀ {o : Z}, o ∉ J → insideFrom o J ⊆ Jᶜ := fun _ z hz hzJ => hz (Or.inl hzJ)
  have habJ : ({a, b} : Set Z) ⊆ J := pair_subset (hAJ hA.left_mem) (hAJ hA.right_mem)
  have hdisj : Disjoint (insideFrom o J) (insideFrom o' J) := by
    rw [hswap]
    exact disjoint_left.2 fun z hz hz' => hz (Or.inr hz')
  have hLM : L ∩ M = {a, b} := by
    refine Subset.antisymm (fun z hz => ?_)
      (pair_subset ⟨hL.left_mem, hM.left_mem⟩ ⟨hL.right_mem, hM.right_mem⟩)
    rcases (hLs hz.1).1 with h | h
    · exact (hMs hz.2).1.resolve_left fun h' => disjoint_left.1 hdisj h h'
    · exact h
  have hC : IsJordanCurve (L ∪ M) := hL.isJordanCurve_union hM.symm hLM
  have hCball : L ∪ M ⊆ ball x (min δ r) :=
    union_subset (hLs.trans inter_subset_right) (hMs.trans inter_subset_right)
  have hCr : L ∪ M ⊆ ball x r := hCball.trans (ball_subset_ball (min_le_right _ _))
  have hCJ : ∀ z ∈ J, z ∈ L ∪ M → z ∈ ({a, b} : Set Z) := fun z hz h => h.elim
    (fun h => (hLs h).1.resolve_left fun h => hin hoJ h hz)
    fun h => (hMs h).1.resolve_left fun h => hin ho'J h hz
  have hxC : x ∉ L ∪ M := fun h => (hCJ x hxJ h).elim hxa hxb
  have hyr : y ∉ ball x r := fun h => (mem_ball.1 h).not_gt hry
  have hyC : y ∉ L ∪ M := fun h => hyr (hCr h)
  have hoC : o ∉ L ∪ M := fun h => (mem_ball.1 (hCr h)).not_gt hro
  have hyA : y ∉ A := fun h => hyr (ball_subset_ball (min_le_right _ _) (hAball h))
  have hyA' : y ∈ A' := (hun ▸ hyJ : y ∈ A ∪ A').resolve_left hyA
  -- the points off the curve lie on the side of `x` or on the side of `y`
  have harc : ∀ {B : Set Z} {u z : Z}, IsArc B a b → B ⊆ J → u ∈ B → u ∉ L ∪ M → z ∈ B →
      z ∉ L ∪ M → z ∈ connectedComponentIn (L ∪ M)ᶜ u := by
    intro B u z hB hBJ hu huC hz hzC
    have hends : ∀ w, w ∉ L ∪ M → w ∉ ({a, b} : Set Z) := fun w hw h => hw (Or.inl
      (h.elim (fun h => h ▸ hL.left_mem) fun h => (mem_singleton_iff.1 h) ▸ hL.right_mem))
    exact hB.isPreconnected_sdiff_pair.1.subset_connectedComponentIn ⟨hu, hends u huC⟩
      (fun w hw h => hw.2 (hCJ w (hBJ hw.1) h)) ⟨hz, hends z hzC⟩
  have hside : ∀ z, z ∉ L ∪ M →
      z ∈ connectedComponentIn (L ∪ M)ᶜ x ∨ z ∈ connectedComponentIn (L ∪ M)ᶜ y := by
    intro z hz
    by_cases hzJ : z ∈ J
    · rw [← hun] at hzJ
      exact hzJ.imp (fun h => harc hA hAJ hxA hxC h hz)
        fun h => harc hA' (hun ▸ subset_union_right) hyA' hyC h hz
    have hMd : Disjoint M (insideFrom o J) := disjoint_left.2 fun w hw hw' =>
      (hMs hw).1.elim (disjoint_left.1 hdisj hw') fun h => hin hoJ hw' (habJ h)
    have hLd : Disjoint L (insideFrom o' J) := disjoint_left.2 fun w hw hw' =>
      (hLs hw).1.elim (fun h => disjoint_left.1 hdisj h hw') fun h => hin ho'J hw' (habJ h)
    by_cases hzo : z ∈ outsideFrom o J
    · rw [union_comm] at hxC hyC hz ⊢
      exact hZ.mem_connectedComponentIn_or hJ ho'J hA hA' hun hint hM (hMs.trans inter_subset_left)
        hLd hxA hxC hyA' hyC (hswap ▸ hzo) fun h => hz (Or.inl h)
    · exact hZ.mem_connectedComponentIn_or hJ hoJ hA hA' hun hint hL (hLs.trans inter_subset_left)
        hMd hxA hxC hyA' hyC (not_or.2 ⟨hzJ, hzo⟩) fun h => hz (Or.inl h)
  have hxy : y ∉ connectedComponentIn (L ∪ M)ᶜ x := by
    intro h
    refine hZ.not_isPreconnected_compl hC ?_
    have h1 : (L ∪ M)ᶜ = connectedComponentIn (L ∪ M)ᶜ x := by
      refine Subset.antisymm (fun z hz => ?_) (connectedComponentIn_subset _ _)
      refine (hside z hz).elim id fun h' => ?_
      rwa [connectedComponentIn_eq h]
    rw [h1]
    exact isPreconnected_connectedComponentIn
  -- a component that does not contain `o` is small
  have hsmall : ∀ z, z ∉ L ∪ M → z ∉ outsideFrom o (L ∪ M) → z ∈ ball x r := by
    intro z hz hzo
    have hS : sphere x r ⊆ outsideFrom o (L ∪ M) := hsph.trans (connectedComponentIn_mono o
      (compl_subset_compl.2 (hCball.trans ((ball_subset_ball (min_le_left _ _)).trans
        ball_subset_closedBall))))
    have hd : Disjoint (connectedComponentIn (L ∪ M)ᶜ z) (sphere x r) := by
      refine disjoint_left.2 fun w hw hwS => hzo ?_
      rw [outsideFrom, connectedComponentIn_eq (hS hwS), ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hz
    obtain ⟨w, hwr, hw⟩ := mem_closure_iff.1 ((hZ.closure_connectedComponentIn hC z hz).symm ▸
      Or.inr (Or.inl hL.left_mem) : a ∈ closure (connectedComponentIn (L ∪ M)ᶜ z)) _
      isOpen_ball (hCr (Or.inl hL.left_mem))
    exact subset_ball_of_isPreconnected isPreconnected_connectedComponentIn hd hw hwr
      (mem_connectedComponentIn hz)
  have hyo : y ∈ outsideFrom o (L ∪ M) := by_contra fun h => hyr (hsmall y hyC h)
  refine ⟨L ∪ M, hC, hoC, not_or.2 ⟨hxC, fun h => hxy ?_⟩, fun z hz => ?_⟩
  · rwa [← connectedComponentIn_eq h]
  · refine ball_subset_ball hrε (hz.elim (fun h => ?_) fun h => hCr h)
    exact hsmall z (not_or.1 h).1 (not_or.1 h).2

end Jordan
