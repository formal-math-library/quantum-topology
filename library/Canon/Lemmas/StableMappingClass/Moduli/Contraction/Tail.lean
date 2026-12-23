/-
A sphere with one special point may be left out.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Body
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Plug
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Step

/-!
# A sphere with one special point

The data have a component of genus zero with one branch and no mark.  In a curve nearly within
them by a map `h` the neck of that node and the image of the sphere make a disc free of special
points.  When `h` is holomorphic on the collar at the other branch `a`, this disc with the collar
has a plug, so `h` may be changed on the disc at `a` into a map by which the curve is nearly
within the data without the sphere and the node.

## Main results

* `StableMappingClass.Moduli.eventually_restrict_tail`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] {U : TopologicalSpace.Opens X} {ι ι' : Type*} [Finite ι]
  {q : (ι × Bool) ⊕ Fin n → X} {w : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ}
  {z' : (ι' × Bool) ⊕ Fin n → OpenPartialHomeomorph U ℂ}
  {φ : ι' → ι} {e : (ι' × Bool) ⊕ Fin n → (ι × Bool) ⊕ Fin n}
  {D : StableNodalCurve g n} {h h' : X → D.carrier} {V : Set X} {H : ℂ → D.carrier}
  {r ε : ℝ} {k : ι} {bk : Bool} {neck : ι → Set D.carrier} {cap : Fin n → Set D.carrier}
  {d : C(closedBall (0 : ℂ) 1, D.carrier)}

omit [RiemannSurface X] in
/-- **The neck of the node and the image of the sphere make a disc**, free of special points and
meeting the rest of the curve in the circle at the other branch. -/
theorem exists_disc_tail (hw : IsCoordinateSystem q w) (hUc : IsClopen (U : Set X))
    (hU : ∀ s, q s ∈ U ↔ s ≠ .inl (k, bk)) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hKV : core w r ⊆ V)
    (hh : ContinuousOn h V) (hinj : InjOn h V) {b : C(closedBall (0 : ℂ) 1, X)} (hb0 : Injective b)
    (hbr : range b = core w r \ U) (hb1 : b '' {u | ‖(u : ℂ)‖ = 1} = rim (w (.inl (k, bk))) r)
    (hfree : Disjoint (h '' core w r) (D.branchSet ∪ range D.mark))
    (hneck : ∀ j, IsNeck D (h '' rim (w (.inl (j, false))) r) (h '' rim (w (.inl (j, true))) r)
        (neck j) ∧
      neck j ∩ h '' core w r =
        h '' rim (w (.inl (j, false))) r ∪ h '' rim (w (.inl (j, true))) r)
    (hcap : ∀ i, IsMarkedDisc D (h '' rim (w (.inr i)) r) (D.mark i) (cap i) ∧
      cap i ∩ h '' core w r = h '' rim (w (.inr i)) r)
    (hdisj : Pairwise (Disjoint on Sum.elim neck cap))
    (hcov : h '' core w r ∪ (⋃ j, neck j) ∪ (⋃ i, cap i) = univ) :
    ∃ d : C(closedBall (0 : ℂ) 1, D.carrier), Injective d ∧
      d '' {u | ‖(u : ℂ)‖ = 1} = h '' rim (w (.inl (k, !bk))) r ∧
      range d ∩ h '' (core w r ∩ U) = h '' rim (w (.inl (k, !bk))) r ∧
      Disjoint (range d) (D.branchSet ∪ range D.mark) ∧
      (∀ j, j ≠ k → Disjoint (neck j) (range d)) ∧ (∀ i, Disjoint (cap i) (range d)) ∧
      ∀ y, y ∈ range d ∨ y ∈ h '' (core w r ∩ U) ∨ (∃ j, j ≠ k ∧ y ∈ neck j) ∨ ∃ i, y ∈ cap i := by
  obtain ⟨hKin, hKdisj, hrimin, hrimout⟩ := image_core_split hw hUc hr hr1 hKV hh hinj
  have hb : q (.inl (k, bk)) ∉ U := fun h => (hU _).1 h rfl
  have haU : q (.inl (k, !bk)) ∈ U := (hU _).2 (by simp)
  set A := h '' rim (w (.inl (k, !bk))) r
  set B := h '' rim (w (.inl (k, bk))) r
  have hNk : IsNeck D A B (neck k) ∧ neck k ∩ h '' core w r = A ∪ B := by
    obtain ⟨h1, h2⟩ := hneck k
    cases bk
    · exact ⟨h1.symm, h2.trans (union_comm _ _)⟩
    · exact ⟨h1, h2⟩
  have hbV : ∀ u, b u ∈ V := fun u => hKV (hbr.subset (mem_range_self u)).1
  let c : C(closedBall (0 : ℂ) 1, D.carrier) :=
    ⟨h ∘ b, hh.comp_continuous b.continuous hbV⟩
  have hc : Injective c := fun u v he => hb0 (hinj (hbV u) (hbV v) he)
  have hcr : range c = h '' (core w r \ U) := by
    change range (h ∘ b) = _
    rw [range_comp, hbr]
  have hc1 : c '' {u | ‖(u : ℂ)‖ = 1} = B := by
    change (h ∘ b) '' _ = _
    rw [image_comp, hb1]
  have hAin : A ⊆ h '' (core w r ∩ U) := hrimin _ haU
  have hBout : B ⊆ range c := hcr ▸ hrimout _ hb
  have hNkc : neck k ∩ range c ⊆ B := fun y ⟨hy, hyc⟩ => by
    rw [hcr] at hyc
    exact (hNk.2.subset ⟨hy, image_mono sdiff_subset hyc⟩).resolve_left fun hyA =>
      Set.disjoint_left.1 hKdisj (hAin hyA) hyc
  have hothers : ∀ j, j ≠ k → Disjoint (neck j) (range c) := fun j hjk =>
    Set.disjoint_left.2 fun y hy hyc => by
      rw [hcr] at hyc
      rcases (hneck j).2.subset ⟨hy, image_mono sdiff_subset hyc⟩ with hy' | hy' <;>
        exact Set.disjoint_left.1 hKdisj (hrimin _ ((hU _).2 (by simp [hjk])) hy') hyc
  have hcaps : ∀ i, Disjoint (cap i) (range c) := fun i =>
    Set.disjoint_left.2 fun y hy hyc => by
      rw [hcr] at hyc
      exact Set.disjoint_left.1 hKdisj (hrimin _ ((hU _).2 (by simp))
        ((hcap i).2.subset ⟨hy, image_mono sdiff_subset hyc⟩)) hyc
  have hcovY : ∀ y, (y ∈ range c ∨ y ∈ neck k) ∨ y ∈ h '' (core w r ∩ U) ∨
      (∃ j, j ≠ k ∧ y ∈ neck j) ∨ ∃ i, y ∈ cap i := fun y => by
    rcases hcov.symm.subset (mem_univ y) with (⟨x, hx, rfl⟩ | hy) | hy
    · by_cases hxU : x ∈ (U : Set X)
      · exact .inr (.inl ⟨x, ⟨hx, hxU⟩, rfl⟩)
      · exact .inl (.inl (hcr ▸ ⟨x, ⟨hx, hxU⟩, rfl⟩))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      by_cases hjk : j = k
      · exact .inl (.inr (hjk ▸ hj))
      · exact .inr (.inr (.inl ⟨j, hjk, hj⟩))
    · exact .inr (.inr (.inr (mem_iUnion.1 hy)))
  have hrest : IsClosed ((⋃ j : {j // j ≠ k}, neck j) ∪ ⋃ i, cap i) :=
    (isClosed_iUnion_of_finite fun j : {j // j ≠ k} => (hneck j).1.isCompact.isClosed).union
      (isClosed_iUnion_of_finite fun i => (hcap i).1.isCompact.isClosed)
  obtain ⟨d, hd, hdr, hd1, hdfree⟩ := exists_disc_join hNk.1 hc hc1
    (hfree.mono_left (hcr ▸ image_mono sdiff_subset)) hNkc (by
    intro P Q hPQu hPQ hAP hBQ hP
    refine isOpen_of_union_eq_univ ((hKin.union hP).union hrest) ?_ ?_
    · refine eq_univ_of_forall fun y => ?_
      rcases hcovY y with (hy | hy) | hy | ⟨j, hjk, hy⟩ | ⟨i, hy⟩
      · exact .inl (.inr hy)
      · rcases hPQu.symm.subset hy with hy | hy
        · exact .inr (.inl (.inr hy))
        · exact .inl (.inl hy)
      · exact .inr (.inl (.inl hy))
      · exact .inr (.inr (.inl (mem_iUnion.2 ⟨⟨j, hjk⟩, hy⟩)))
      · exact .inr (.inr (.inr (mem_iUnion.2 ⟨i, hy⟩)))
    · have hQk : Q ⊆ neck k := hPQu ▸ subset_union_right
      have hPk : P ⊆ neck k := hPQu ▸ subset_union_left
      simp only [disjoint_union_left, disjoint_union_right, disjoint_iUnion_right]
      refine ⟨⟨⟨?_, hcr ▸ hKdisj.symm⟩, hPQ.symm, ?_⟩, fun j => ⟨?_, ?_⟩,
        fun i => ⟨?_, ?_⟩⟩
      · refine Set.disjoint_left.2 fun y hy hyK => ?_
        rcases hNk.2.subset ⟨hQk hy, image_mono inter_subset_left hyK⟩ with hy' | hy'
        · exact Set.disjoint_left.1 hPQ (hAP hy') hy
        · exact Set.disjoint_left.1 hKdisj hyK (hcr ▸ hBout hy')
      · exact Set.disjoint_left.2 fun y hy hyP =>
          Set.disjoint_left.1 hPQ hyP (hBQ (hNkc ⟨hPk hyP, hy⟩))
      · exact (hdisj (show Sum.inl k ≠ Sum.inl (j : ι) by simp [Ne.symm j.2])).mono_left hQk
      · exact (hothers j j.2).symm
      · exact (hdisj (show Sum.inl k ≠ Sum.inr i by simp)).mono_left hQk
      · exact (hcaps i).symm)
  refine ⟨d, hd, hd1, Subset.antisymm ?_ fun y hy => ⟨hdr.symm.subset
    (.inl (hNk.2.symm.subset (.inl hy)).1), hAin hy⟩, hdfree, fun j hj => ?_, fun i => ?_,
    fun y => ?_⟩
  · rintro y ⟨hy, hyK⟩
    rcases hdr.subset hy with hy | hy
    · exact (hNk.2.subset ⟨hy, image_mono inter_subset_left hyK⟩).resolve_right fun h' =>
        Set.disjoint_left.1 hKdisj hyK (hcr ▸ hBout h')
    · exact absurd (hcr ▸ hy) (Set.disjoint_left.1 hKdisj hyK)
  · rw [hdr]
    exact (hdisj (show Sum.inl j ≠ Sum.inl k by simp [hj])).union_right (hothers j hj)
  · rw [hdr]
    exact (hdisj (show Sum.inr i ≠ Sum.inl k by simp)).union_right (hcaps i)
  · exact (hcovY y).imp_left fun hy => hdr.symm.subset hy.symm

omit [RiemannSurface X] [CompactSpace X] [Finite ι] in
/-- The points of the closed unit disc outside the small one lie in the core, inside `U`. -/
theorem symm_mem_core_inter (hw : IsCoordinateSystem q w) (hUc : IsClopen (U : Set X)) (hr1 : r ≤ 1)
    {s : (ι × Bool) ⊕ Fin n} (hs : q s ∈ U) {v : ℂ} (h1 : r ≤ ‖v‖) (h2 : ‖v‖ ≤ 1) :
    (w s).symm v ∈ core w r ∩ U :=
  ⟨(hw.symm_mem_core_iff hr1 h2).2 h1,
    hw.disc_subset hUc le_rfl zero_le_one hs ⟨v, mem_closedBall_zero_iff.2 h2, rfl⟩⟩

omit [RiemannSurface X] in
/-- **The disc with the collar at the other branch is open.** -/
theorem isOpen_disc_collar (hw : IsCoordinateSystem q w) (hUc : IsClopen (U : Set X))
    (hU : ∀ s, q s ∈ U ↔ s ≠ .inl (k, bk)) (hr : r < 1 / 2) (hKV : core w r ⊆ V)
    (hh : ContinuousOn h V) (hinj : InjOn h V)
    (hneck : ∀ j, IsNeck D (h '' rim (w (.inl (j, false))) r) (h '' rim (w (.inl (j, true))) r)
        (neck j) ∧
      neck j ∩ h '' core w r =
        h '' rim (w (.inl (j, false))) r ∪ h '' rim (w (.inl (j, true))) r)
    (hcap : ∀ i, IsMarkedDisc D (h '' rim (w (.inr i)) r) (D.mark i) (cap i) ∧
      cap i ∩ h '' core w r = h '' rim (w (.inr i)) r)
    (hdK : range d ∩ h '' (core w r ∩ U) = h '' rim (w (.inl (k, !bk))) r)
    (hothers : ∀ j, j ≠ k → Disjoint (neck j) (range d)) (hcaps : ∀ i, Disjoint (cap i) (range d))
    (hcov : ∀ y, y ∈ range d ∨ y ∈ h '' (core w r ∩ U) ∨ (∃ j, j ≠ k ∧ y ∈ neck j) ∨
      ∃ i, y ∈ cap i) :
    IsOpen (range d ∪ (fun v => h ((w (.inl (k, !bk))).symm v)) '' ring r (1 / 2)) := by
  set a : (ι × Bool) ⊕ Fin n := .inl (k, !bk) with ha
  have haU : q a ∈ U := (hU _).2 (by simp [ha])
  have hr1 : r ≤ 1 := by linarith
  have htgt : closedBall (0 : ℂ) 1 ⊆ (w a).target := (hw.1 a).2.2.2
  have hrest : IsClosed ((⋃ j : {j // j ≠ k}, neck j) ∪ ⋃ i, cap i) :=
    (isClosed_iUnion_of_finite fun j : {j // j ≠ k} => (hneck j).1.isCompact.isClosed).union
      (isClosed_iUnion_of_finite fun i => (hcap i).1.isCompact.isClosed)
  have hcl : IsClosed (h '' ((core w r ∩ U) \ (w a).symm '' ball 0 (1 / 2))) := by
    refine IsCompact.isClosed ?_
    refine ((((hw.isClosed_core hr1).inter hUc.1).sdiff
        ((w a).isOpen_image_symm_of_subset_target isOpen_ball
          ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans
            htgt))).isCompact.image_of_continuousOn
      (hh.mono (sdiff_subset.trans (inter_subset_left.trans hKV))))
  refine isOpen_of_union_eq_univ (hcl.union hrest) ?_ ?_
  · refine eq_univ_of_forall fun y => ?_
    rcases hcov y with hy | hy | ⟨j, hjk, hy⟩ | ⟨i, hy⟩
    · exact .inl (.inl hy)
    · obtain ⟨x, hx, rfl⟩ := hy
      by_cases hxb : x ∈ (w a).symm '' ball 0 (1 / 2)
      · obtain ⟨v, hv, rfl⟩ := hxb
        rw [mem_ball_zero_iff] at hv
        rcases ((hw.symm_mem_core_iff hr1 (by linarith)).1 hx.1).eq_or_lt with h1 | h1
        · exact .inl (.inl (hdK.symm.subset
            ⟨_, ⟨v, mem_sphere_zero_iff_norm.2 h1.symm, rfl⟩, rfl⟩).1)
        · exact .inl (.inr ⟨v, ⟨h1, hv⟩, rfl⟩)
      · exact .inr (.inl ⟨x, ⟨hx, hxb⟩, rfl⟩)
    · exact .inr (.inr (.inl (mem_iUnion.2 ⟨⟨j, hjk⟩, hy⟩)))
    · exact .inr (.inr (.inr (mem_iUnion.2 ⟨i, hy⟩)))
  · refine Set.disjoint_left.2 fun y hy hyR => ?_
    rcases hy with hy | ⟨v, hv, rfl⟩
    · rcases hyR with ⟨x, hx, rfl⟩ | hyR | hyR
      · obtain ⟨_, ⟨v, hv, rfl⟩, hvx⟩ := hdK.subset ⟨hy, mem_image_of_mem h hx.1⟩
        rw [mem_sphere_zero_iff_norm] at hv
        exact hx.2 ⟨v, mem_ball_zero_iff.2 (by linarith),
          hinj (hKV (symm_mem_core_inter hw hUc hr1 haU hv.ge (hv.le.trans hr1)).1)
            (hKV hx.1.1) hvx⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hyR
        exact Set.disjoint_left.1 (hothers j j.2) hj hy
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hyR
        exact Set.disjoint_left.1 (hcaps i) hi hy
    · have h1 : ‖v‖ ≤ 1 := hv.2.le.trans (by norm_num)
      have hvK := symm_mem_core_inter hw hUc hr1 haU hv.1.le h1
      have hnotin : ∀ s, h ((w a).symm v) ∉ h '' rim (w s) r := by
        rintro s ⟨_, ⟨u, hu, rfl⟩, hue⟩
        rw [mem_sphere_zero_iff_norm] at hu
        obtain ⟨-, rfl⟩ := hw.eq_of_symm_eq (hu.le.trans hr1) h1
          (hinj (hKV ((hw.symm_mem_core_iff hr1 (hu.le.trans hr1)).2 hu.ge)) (hKV hvK.1) hue)
        exact hv.1.ne hu.symm
      rcases hyR with ⟨x, hx, hxv⟩ | hyR | hyR
      · exact hx.2 ⟨v, mem_ball_zero_iff.2 hv.2, (hinj (hKV hx.1.1) (hKV hvK.1) hxv).symm⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hyR
        rcases (hneck j).2.subset ⟨hj, mem_image_of_mem h hvK.1⟩ with h' | h'
        exacts [hnotin _ h', hnotin _ h']
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hyR
        exact hnotin _ ((hcap i).2.subset ⟨hi, mem_image_of_mem h hvK.1⟩)

omit [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [Finite ι] in
/-- The remaining branches and marks are the others, without the branch `a` and the one outside. -/
theorem apply_ne_and_apply_mem (hU : ∀ s, q s ∈ U ↔ s ≠ .inl (k, bk)) (hrange : range φ = {k}ᶜ)
    (hei : ∀ j β, e (.inl (j, β)) = .inl (φ j, β)) (her : ∀ i, e (.inr i) = .inr i)
    (s : (ι' × Bool) ⊕ Fin n) : e s ≠ .inl (k, !bk) ∧ q (e s) ∈ U := by
  rcases s with ⟨j, β⟩ | i
  · rw [hei]
    exact ⟨fun h' => hrange.subset (mem_range_self j) (congrArg Prod.fst (Sum.inl.inj h')),
      (hU _).2 fun h' => hrange.subset (mem_range_self j) (congrArg Prod.fst (Sum.inl.inj h'))⟩
  · rw [her]
    exact ⟨Sum.inr_ne_inl, (hU _).2 Sum.inr_ne_inl⟩

omit [RiemannSurface X] [CompactSpace X] [Finite ι] in
/-- Off the disc at the other branch the new core lies in the old one. -/
theorem mem_core_of_mem_core_comp (hw : IsCoordinateSystem q w) (hUc : IsClopen (U : Set X))
    (hU : ∀ s, q s ∈ U ↔ s ≠ .inl (k, bk)) (hrange : range φ = {k}ᶜ)
    (hei : ∀ j β, e (.inl (j, β)) = .inl (φ j, β)) (her : ∀ i, e (.inr i) = .inr i) (hr : 0 ≤ r)
    (hr' : r ≤ 1 / 4) {x : X} (hx : x ∈ core (fun s => w (e s)) r ∩ U)
    (hxO : x ∉ (w (.inl (k, !bk))).symm '' ball 0 (1 / 4)) : x ∈ core w r := by
  intro s hxs
  rcases s with ⟨j, β⟩ | i
  · by_cases hj : j = k
    · subst hj
      rcases Bool.eq_or_eq_not β bk with rfl | rfl
      · exact Set.disjoint_left.1 (hw.disc_disjoint hUc (by linarith) hr fun h => (hU _).1 h rfl)
          (image_mono ball_subset_closedBall hxs) hx.2
      · exact hxO (image_mono (ball_subset_ball hr') hxs)
    · obtain ⟨j', rfl⟩ : j ∈ range φ := hrange.symm.subset hj
      exact hx.1 (.inl (j', β)) (show x ∈ (w (e _)).symm '' _ by rwa [hei])
  · exact hx.1 (.inr i) (show x ∈ (w (e _)).symm '' _ by rwa [her])

omit [RiemannSurface X] [CompactSpace X] [Finite ι] in
/-- **The image of the changed map**: the image of the old core in `U` and the disc. -/
theorem image_core_plug (hw : IsCoordinateSystem q w) (hUc : IsClopen (U : Set X))
    (hU : ∀ s, q s ∈ U ↔ s ≠ .inl (k, bk)) (hrange : range φ = {k}ᶜ)
    (hei : ∀ j β, e (.inl (j, β)) = .inl (φ j, β)) (her : ∀ i, e (.inr i) = .inr i)
    (hr : 0 ≤ r) (hr' : r < 3 / 16)
    (hdK : range d ∩ h '' (core w r ∩ U) = h '' rim (w (.inl (k, !bk))) r)
    (hHout : ∀ v : ℂ, 3 / 16 ≤ ‖v‖ → ‖v‖ ≤ 1 / 4 → H v = h ((w (.inl (k, !bk))).symm v))
    (hHin : H '' ball 0 (3 / 16) =
      range d ∪ (fun v => h ((w (.inl (k, !bk))).symm v)) '' ring r (3 / 16))
    (hh'O : ∀ v : ℂ, ‖v‖ < 1 / 4 → h' ((w (.inl (k, !bk))).symm v) = H v)
    (hout : ∀ x, x ∉ (w (.inl (k, !bk))).symm '' ball 0 (1 / 4) → h' x = h x) :
    h' '' (core (fun s => w (e s)) r ∩ U) = h '' (core w r ∩ U) ∪ range d := by
  set a : (ι × Bool) ⊕ Fin n := .inl (k, !bk) with ha
  set O := (w a).symm '' ball 0 (1 / 4)
  have hr1 : r ≤ 1 := by linarith
  have haU : q a ∈ U := (hU _).2 (by simp [ha])
  have hne := fun s => (apply_ne_and_apply_mem hU hrange hei her s).1
  have hSe : ∀ x ∈ U, x ∉ O → (x ∈ core (fun s => w (e s)) r ∩ U ↔ x ∈ core w r) :=
    fun x hxU hxO => ⟨fun hx =>
      mem_core_of_mem_core_comp hw hUc hU hrange hei her hr (by linarith) hx hxO,
      fun hx => ⟨fun s => hx (e s), hxU⟩⟩
  have hOS : O ⊆ core (fun s => w (e s)) r ∩ U := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    refine ⟨fun s ⟨u, hu, he⟩ => ?_, hw.disc_subset hUc le_rfl zero_le_one haU
      ⟨v, mem_closedBall_zero_iff.2 (by linarith), rfl⟩⟩
    rw [mem_ball_zero_iff] at hu
    exact hne s (hw.eq_of_symm_eq (hu.le.trans hr1) (by linarith) he).1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hxO : x ∈ O
    · obtain ⟨v, hv, rfl⟩ := hxO
      rw [mem_ball_zero_iff] at hv
      rw [hh'O v hv]
      rcases lt_or_ge ‖v‖ (3 / 16) with h1 | h1
      · rcases hHin.subset (mem_image_of_mem H (mem_ball_zero_iff.2 h1)) with h2 | ⟨u, hu, hue⟩
        · exact .inr h2
        · exact .inl (hue ▸ mem_image_of_mem h
            (symm_mem_core_inter hw hUc hr1 haU hu.1.le (by linarith [hu.2])))
      · exact .inl (hHout v h1 hv.le ▸ mem_image_of_mem h
          (symm_mem_core_inter hw hUc hr1 haU (by linarith) (by linarith)))
    · exact .inl ⟨x, ⟨(hSe x hx.2 hxO).1 hx, hx.2⟩, (hout x hxO).symm⟩
  · have hJS : range d ∪ (fun v => h ((w a).symm v)) '' ring r (3 / 16) ⊆
        h' '' (core (fun s => w (e s)) r ∩ U) := fun y hy => by
      obtain ⟨v, hv, rfl⟩ := hHin.symm.subset hy
      rw [mem_ball_zero_iff] at hv
      exact ⟨_, hOS ⟨v, mem_ball_zero_iff.2 (by linarith), rfl⟩, hh'O v (by linarith)⟩
    refine union_subset ?_ (fun y hy => hJS (.inl hy))
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxO : x ∈ O
    · obtain ⟨v, hv, rfl⟩ := hxO
      rw [mem_ball_zero_iff] at hv
      rcases lt_or_ge ‖v‖ (3 / 16) with h1 | h1
      · rcases ((hw.symm_mem_core_iff hr1 (by linarith)).1 hx.1).eq_or_lt with h2 | h2
        · exact hJS (.inl (hdK.symm.subset
            ⟨_, ⟨v, mem_sphere_zero_iff_norm.2 h2.symm, rfl⟩, rfl⟩).1)
        · exact hJS (.inr ⟨v, ⟨h2, h1⟩, rfl⟩)
      · exact ⟨_, hOS ⟨v, mem_ball_zero_iff.2 hv, rfl⟩, (hh'O v hv).trans (hHout v h1 hv.le)⟩
    · exact ⟨x, (hSe x hx.2 hxO).2 hx.1, hout x hxO⟩

omit [RiemannSurface X] [CompactSpace X] [Finite ι] in
/-- **The changed map is injective** near the new core. -/
theorem injOn_plug (hw : IsCoordinateSystem q w) (hUc : IsClopen (U : Set X))
    (haU : q (.inl (k, !bk)) ∈ U) (hr : r < 3 / 16) (hKV : core w r ⊆ V) (hinj : InjOn h V)
    (hdK : range d ∩ h '' (core w r ∩ U) = h '' rim (w (.inl (k, !bk))) r)
    (hHi : InjOn H (ball 0 (1 / 4)))
    (hHout : ∀ v : ℂ, 3 / 16 ≤ ‖v‖ → ‖v‖ ≤ 1 / 4 → H v = h ((w (.inl (k, !bk))).symm v))
    (hHin : H '' ball 0 (3 / 16) =
      range d ∪ (fun v => h ((w (.inl (k, !bk))).symm v)) '' ring r (3 / 16))
    (hh'O : ∀ v : ℂ, ‖v‖ < 1 / 4 → h' ((w (.inl (k, !bk))).symm v) = H v)
    (hout : ∀ x, x ∉ (w (.inl (k, !bk))).symm '' ball 0 (1 / 4) → h' x = h x) :
    InjOn h' ((((V ∩ U) \ (w (.inl (k, !bk))).symm '' closedBall 0 (3 / 16)) ∩ h ⁻¹' (range d)ᶜ) ∪
      (w (.inl (k, !bk))).symm '' ball 0 (1 / 4)) := by
  set a : (ι × Bool) ⊕ Fin n := .inl (k, !bk)
  set J := range d ∪ (fun v => h ((w a).symm v)) '' ring r (3 / 16) with hJ
  set S := (((V ∩ U) \ (w a).symm '' closedBall 0 (3 / 16)) ∩ h ⁻¹' (range d)ᶜ) ∪
    (w a).symm '' ball 0 (1 / 4) with hS
  have hV : ∀ v : ℂ, r ≤ ‖v‖ → ‖v‖ ≤ 1 → (w a).symm v ∈ V := fun v h1 h2 =>
    hKV (symm_mem_core_inter hw hUc (by linarith) haU h1 h2).1
  have hnotJ : ∀ v : ℂ, 3 / 16 ≤ ‖v‖ → ‖v‖ ≤ 1 → h ((w a).symm v) ∉ J := by
    rintro v h1 h2 (h3 | ⟨u, hu, huv⟩)
    · obtain ⟨_, ⟨u, hu, rfl⟩, hue⟩ := hdK.subset ⟨h3, mem_image_of_mem h
        (symm_mem_core_inter hw hUc (by linarith) haU (by linarith) h2)⟩
      rw [mem_sphere_zero_iff_norm] at hu
      obtain ⟨-, rfl⟩ := hw.eq_of_symm_eq (by linarith) h2
        (hinj (hV u hu.ge (by linarith)) (hV v (by linarith) h2) hue)
      linarith
    · obtain ⟨-, rfl⟩ := hw.eq_of_symm_eq (by linarith [hu.2]) h2
        (hinj (hV u hu.1.le (by linarith [hu.2])) (hV v (by linarith) h2) huv)
      linarith [hu.2]
  have hside : ∀ x ∈ S, (∃ v, ‖v‖ < 3 / 16 ∧ x = (w a).symm v) ∨
      (x ∈ V ∧ h' x = h x ∧ h x ∉ J) := by
    intro x hx
    by_cases hxO : x ∈ (w a).symm '' ball 0 (1 / 4)
    · obtain ⟨v, hv, rfl⟩ := hxO
      rw [mem_ball_zero_iff] at hv
      rcases lt_or_ge ‖v‖ (3 / 16) with h1 | h1
      · exact .inl ⟨v, h1, rfl⟩
      · exact .inr ⟨hV v (by linarith) (by linarith), (hh'O v hv).trans (hHout v h1 hv.le),
          hnotJ v h1 (by linarith)⟩
    · have hx1 := hx.resolve_right hxO
      refine .inr ⟨hx1.1.1.1, hout x hxO, ?_⟩
      rintro (h2 | ⟨v, hv, he⟩)
      · exact hx1.2 h2
      · exact hx1.1.2 ⟨v, mem_closedBall_zero_iff.2 hv.2.le,
          hinj (hV v hv.1.le (by linarith [hv.2])) hx1.1.1.1 he⟩
  intro x hx y hy he
  rcases hside x hx with ⟨u, hu, rfl⟩ | ⟨hxV, hxe, hxJ⟩ <;>
    rcases hside y hy with ⟨v, hv, rfl⟩ | ⟨hyV, hye, hyJ⟩
  · rw [hh'O u (by linarith), hh'O v (by linarith)] at he
    exact congrArg (w a).symm (hHi (mem_ball_zero_iff.2 (by linarith))
      (mem_ball_zero_iff.2 (by linarith)) he)
  · rw [hh'O u (by linarith), hye] at he
    exact absurd (hHin.subset ⟨u, mem_ball_zero_iff.2 hu, he⟩) hyJ
  · rw [hh'O v (by linarith), hxe] at he
    exact absurd (hHin.subset ⟨v, mem_ball_zero_iff.2 hv, he.symm⟩) hxJ
  · rw [hxe, hye] at he
    exact hinj hxV hyV he

omit [Finite ι] in
/-- **Changing the map on the disc at the other branch by a plug** gives a map by which the curve
is nearly within the data without the sphere. -/
theorem isNearlyWithinBy_plug (hw : IsCoordinateSystem q w) (hUc : IsClopen (U : Set X))
    (hU : ∀ s, q s ∈ U ↔ s ≠ .inl (k, bk)) (hφ : Injective φ) (hrange : range φ = {k}ᶜ)
    (hsymm : ∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z' s).symm v : X) = (w (e s)).symm v)
    (hei : ∀ j β, e (.inl (j, β)) = .inl (φ j, β)) (her : ∀ i, e (.inr i) = .inr i)
    (hr : 0 < r) (hr' : r < 3 / 16) (hV : IsOpen V) (hKV : core w r ⊆ V)
    (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h V) (hinj : InjOn h V)
    (hdil : HasDilatationLE h (core w r) ε)
    (hfree : Disjoint (h '' core w r) (D.branchSet ∪ range D.mark))
    (hneck : ∀ j, IsNeck D (h '' rim (w (.inl (j, false))) r) (h '' rim (w (.inl (j, true))) r)
        (neck j) ∧
      neck j ∩ h '' core w r =
        h '' rim (w (.inl (j, false))) r ∪ h '' rim (w (.inl (j, true))) r)
    (hcap : ∀ i, IsMarkedDisc D (h '' rim (w (.inr i)) r) (D.mark i) (cap i) ∧
      cap i ∩ h '' core w r = h '' rim (w (.inr i)) r)
    (hdisj : Pairwise (Disjoint on Sum.elim neck cap))
    (hdK : range d ∩ h '' (core w r ∩ U) = h '' rim (w (.inl (k, !bk))) r)
    (hdfree : Disjoint (range d) (D.branchSet ∪ range D.mark))
    (hothers : ∀ j, j ≠ k → Disjoint (neck j) (range d)) (hcaps : ∀ i, Disjoint (cap i) (range d))
    (hcov : ∀ y, y ∈ range d ∨ y ∈ h '' (core w r ∩ U) ∨ (∃ j, j ≠ k ∧ y ∈ neck j) ∨
      ∃ i, y ∈ cap i)
    (hH : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H (ball 0 (1 / 4)))
    (hHd : HasDilatationLE H (ball 0 (1 / 4)) ε) (hHi : InjOn H (ball 0 (1 / 4)))
    (hHout : ∀ v : ℂ, 3 / 16 ≤ ‖v‖ → ‖v‖ ≤ 1 / 4 → H v = h ((w (.inl (k, !bk))).symm v))
    (hHin : H '' ball 0 (3 / 16) =
      range d ∪ (fun v => h ((w (.inl (k, !bk))).symm v)) '' ring r (3 / 16)) :
    ∃ h' : X → D.carrier, EqOn h' h ((w (.inl (k, !bk))).symm '' closedBall 0 1)ᶜ ∧
      IsNearlyWithinBy z' r ε D (h' ∘ Subtype.val) := by
  classical
  set a : (ι × Bool) ⊕ Fin n := .inl (k, !bk) with ha
  have hr1 : r ≤ 1 := by linarith
  have haU : q a ∈ U := (hU _).2 (by simp [ha])
  have htgt : closedBall (0 : ℂ) 1 ⊆ (w a).target := (hw.1 a).2.2.2
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set O := (w a).symm '' ball 0 (1 / 4) with hO
  set h' : X → D.carrier := fun x => if x ∈ O then H (w a x) else h x with hh'
  have hOsub : O ⊆ (w a).symm '' closedBall 0 1 :=
    image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hOo : IsOpen O := (w a).isOpen_image_symm_of_subset_target isOpen_ball
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans htgt)
  have hwa : ∀ v : ℂ, ‖v‖ ≤ 1 → w a ((w a).symm v) = v := fun v hv =>
    (w a).right_inv (htgt (mem_closedBall_zero_iff.2 hv))
  have hh'O : ∀ v, ‖v‖ < 1 / 4 → h' ((w a).symm v) = H v := fun v hv => by
    change ite _ _ _ = _
    rw [if_pos ⟨v, mem_ball_zero_iff.2 hv, rfl⟩, hwa v (by linarith)]
  have hout : ∀ x, x ∉ O → h' x = h x := fun x hx => if_neg hx
  set F := (w a).symm '' closedBall 0 (3 / 16) with hF
  have hFc : IsClosed F := ((isCompact_closedBall _ _).image_of_continuousOn
    ((w a).continuousOn_symm.mono ((closedBall_subset_closedBall (by norm_num)).trans htgt))
      ).isClosed
  set V₁ := ((V ∩ U) \ F) ∩ h ⁻¹' (range d)ᶜ
  have hV₁o : IsOpen V₁ := (hh.continuousOn.mono
    (sdiff_subset.trans inter_subset_left)).isOpen_inter_preimage ((hV.inter hUc.2).sdiff hFc)
      (isCompact_range d.continuous).isClosed.isOpen_compl
  have hev : ∀ x ∈ O, h' =ᶠ[𝓝 x] (H ∘ w a) := fun x hx =>
    eventually_of_mem (hOo.mem_nhds hx) fun y hy => if_pos hy
  have hev₁ : ∀ x ∈ V₁, h' =ᶠ[𝓝 x] h := fun x hx =>
    eventually_of_mem (hV₁o.mem_nhds hx) fun y hy => by
      by_cases hyO : y ∈ O
      · obtain ⟨v, hv, rfl⟩ := hyO
        rw [mem_ball_zero_iff] at hv
        rw [hh'O v hv, hHout v (not_lt.1 fun h1 =>
          hy.1.2 ⟨v, mem_closedBall_zero_iff.2 h1.le, rfl⟩) hv.le]
      · exact hout y hyO
  have hmem : ∀ x ∈ core (fun s => w (e s)) r ∩ U, x ∉ O → x ∈ core w r ∩ U ∧ x ∈ V₁ := by
    intro x hx hxO
    have hxK := mem_core_of_mem_core_comp hw hUc hU hrange hei her hr.le (by linarith) hx hxO
    have hxF : x ∉ F := fun h'' => hxO (image_mono (closedBall_subset_ball (by norm_num)) h'')
    refine ⟨⟨hxK, hx.2⟩, ⟨⟨hKV hxK, hx.2⟩, hxF⟩, fun hxd => hxF ?_⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hvx⟩ := hdK.subset ⟨hxd, mem_image_of_mem h ⟨hxK, hx.2⟩⟩
    rw [mem_sphere_zero_iff_norm] at hv
    exact ⟨v, mem_closedBall_zero_iff.2 (by linarith),
      hinj (hKV (symm_mem_core_inter hw hUc hr1 haU hv.ge (by linarith)).1) (hKV hxK) hvx⟩
  have hwO : O ⊆ (w a).source := by
    rintro _ ⟨v, hv, rfl⟩
    exact (w a).map_target (htgt (closedBall_subset_closedBall (by norm_num)
      (ball_subset_closedBall hv)))
  have hOv : MapsTo (w a) O (ball 0 (1 / 4)) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hwa v ((mem_ball_zero_iff.1 hv).le.trans (by norm_num))]
    exact hv
  have hwr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (w a) (w a).source :=
    (contMDiffOn_real_of_mdifferentiableOn (w a).open_source
      ((contMDiffOn_of_mem_maximalAtlas (hw.1 a).1).mdifferentiableOn (n := ω) (by simp))).of_le
        (by exact_mod_cast le_top)
  have himage := image_core_plug (h' := h') hw hUc hU hrange hei her hr.le hr' hdK hHout hHin
    hh'O hout
  have hin := fun s => (apply_ne_and_apply_mem hU hrange hei her s)
  have hrim : ∀ s, h' '' rim (w (e s)) r = h '' rim (w (e s)) r := fun s => by
    refine image_congr ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hv
    refine hout _ fun h'' => ?_
    obtain ⟨u, hu, he⟩ := hOsub h''
    exact (hin s).1 (hw.eq_of_symm_eq (mem_closedBall_zero_iff.1 hu) (hv.le.trans hr1) he).1.symm
  obtain ⟨-, -, hrimin, -⟩ := image_core_split hw hUc hr.le hr1 hKV hh.continuousOn hinj
  refine ⟨h', fun x hx => hout x fun hxO => hx (hOsub hxO),
    isNearlyWithinBy_restrict hsymm hr1 (hV₁o.union hOo) rfl (fun x hx => ?_) ?_
      (injOn_plug hw hUc haU hr' hKV hinj hdK hHi hHout hHin hh'O hout) ?_ ?_
      (fun j => neck (φ j)) cap (fun j => ?_) (fun i => ?_) ?_ ?_⟩
  · by_cases hxO : x ∈ O
    · exact .inr hxO
    · exact .inl (hmem x hx hxO).2
  · rintro x (hx | hx)
    · exact ((hh.contMDiffAt (hV.mem_nhds hx.1.1.1)).congr_of_eventuallyEq
        (hev₁ x hx)).contMDiffWithinAt
    · exact (((hH.contMDiffAt (isOpen_ball.mem_nhds (hOv hx))).comp x (hwr.contMDiffAt
        ((w a).open_source.mem_nhds (hwO hx)))).congr_of_eventuallyEq (hev x hx)).contMDiffWithinAt
  · intro x hx L hL
    by_cases hxO : x ∈ O
    · rw [(hev x hxO).mfderiv_eq] at hL
      have hd₁ : HasDilatationLE (w a) {x} 0 := hasDilatationLE_of_isLocalDiffeomorphAt
        (isLocalDiffeomorphAt_of_mem_maximalAtlas (hw.1 a).1 (hwO hxO))
      have hall := HasDilatationLE.comp (k := H) (h := w a) (K := {x})
        (hHd.mono (by rw [image_singleton]; exact singleton_subset_iff.2 (hOv hxO)) le_rfl) hd₁
        (by rintro _ rfl; exact (hwr.contMDiffAt
          ((w a).open_source.mem_nhds (hwO hxO))).mdifferentiableAt one_ne_zero)
        (by rintro _ rfl; exact (hH.contMDiffAt
          (isOpen_ball.mem_nhds (hOv hxO))).mdifferentiableAt one_ne_zero) (by simp)
      obtain ⟨h1, h2⟩ := hall x rfl L hL
      exact ⟨h1, by simpa using h2⟩
    · obtain ⟨hxK, hxV₁⟩ := hmem x hx hxO
      rw [(hev₁ x hxV₁).mfderiv_eq] at hL
      exact hdil x hxK.1 L hL
  · rw [himage]
    exact (hfree.mono_left (image_mono inter_subset_left)).union_left hdfree
  · rw [himage, hrim, hrim, hei, hei, inter_union_distrib_left,
      (hothers _ (hrange.subset (mem_range_self j))).inter_eq, union_empty]
    refine ⟨(hneck _).1, ?_⟩
    refine Subset.antisymm ((inter_subset_inter_right _
      (image_mono inter_subset_left)).trans (hneck _).2.subset) fun y hy =>
      ⟨((hneck _).2.symm.subset hy).1, ?_⟩
    rcases hy with hy | hy
    exacts [hrimin _ (hei j false ▸ (hin _).2) hy, hrimin _ (hei j true ▸ (hin _).2) hy]
  · rw [himage, hrim, her, inter_union_distrib_left, (hcaps i).inter_eq, union_empty]
    exact ⟨(hcap i).1, Subset.antisymm ((inter_subset_inter_right _
      (image_mono inter_subset_left)).trans (hcap i).2.subset) fun y hy =>
      ⟨((hcap i).2.symm.subset hy).1, hrimin _ ((hU _).2 (by simp)) hy⟩⟩
  · refine fun s t hst => ?_
    have := hdisj (show Sum.map φ id s ≠ Sum.map φ id t from
      (hφ.sumMap injective_id).ne hst)
    rcases s with j | i <;> rcases t with j' | i' <;> exact this
  · refine eq_univ_of_forall fun y => ?_
    rw [himage]
    rcases hcov y with hy | hy | ⟨j, hj, hy⟩ | ⟨i, hy⟩
    · exact .inl (.inl (.inr hy))
    · exact .inl (.inl (.inl hy))
    · obtain ⟨j', rfl⟩ : j ∈ range φ := hrange.symm.subset hj
      exact .inl (.inr (mem_iUnion.2 ⟨j', hy⟩))
    · exact .inr (mem_iUnion.2 ⟨i, hy⟩)

/-- **A sphere with one special point is left out for all small radii**, the map being changed on
the disc at the other branch only. -/
theorem eventually_restrict_tail (hw : IsCoordinateSystem q w)
    (hUc : IsClopen (U : Set X)) (hconn : IsConnected (U : Set X)ᶜ)
    (hgen : Surface.genus ↥((U : Set X)ᶜ) = 0) {k : ι} {bk : Bool}
    (hU : ∀ s, q s ∈ U ↔ s ≠ .inl (k, bk)) (hφ : Injective φ) (hrange : range φ = {k}ᶜ)
    (hsymm : ∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z' s).symm v : X) = (w (e s)).symm v)
    (hei : ∀ j β, e (.inl (j, β)) = .inl (φ j, β)) (her : ∀ i, e (.inr i) = .inr i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (D : StableNodalCurve g n) (h : X → D.carrier),
      IsNearlyWithinBy w r ε D h →
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((w (.inl (k, !bk))).symm '' ring r (1 / 2)) →
      ∃ h' : X → D.carrier,
        EqOn h' h ((w (.inl (k, !bk))).symm '' closedBall 0 1)ᶜ ∧
        IsNearlyWithinBy z' r ε D (h' ∘ Subtype.val) := by
  have hs : ∀ t, q t ∉ U ↔ t = .inl (k, bk) := fun t => by rw [hU, not_ne_iff]
  filter_upwards [eventually_exists_disc_core hw hUc hconn hgen hs, eventually_exists_plug hε,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 32 by norm_num)]
    with r ⟨b, hb0, hbr, hb1⟩ hplug ⟨hr, hr32⟩ D h ⟨V, neck, cap, hV, hKV, hh, hinj, hdil, hfree,
      hneck, hcap, hdisj, hcov⟩ hhol
  obtain ⟨d, hd, hd1, hdK, hdfree, hothers, hcaps, hcov'⟩ := exists_disc_tail hw hUc hU hr.le
    (by linarith) hKV hh.continuousOn hinj hb0 hbr hb1 hfree hneck hcap hdisj hcov
  set a : (ι × Bool) ⊕ Fin n := .inl (k, !bk) with ha
  have haU : q a ∈ U := (hU _).2 (by simp [ha])
  have hmem : ∀ v ∈ closedBall (0 : ℂ) (1 / 2) \ ball 0 r,
      r ≤ ‖v‖ ∧ ‖v‖ ≤ 1 ∧ (w a).symm v ∈ core w r ∩ U := fun v hv => by
    obtain ⟨h1, h2⟩ := hv
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_ball_zero_iff, not_lt] at h2
    exact ⟨h2, by linarith, symm_mem_core_inter hw hUc (by linarith) haU h2 (by linarith)⟩
  have htgt : closedBall (0 : ℂ) 1 ⊆ (w a).target := (hw.1 a).2.2.2
  obtain ⟨H, hH, hHd, hHi, hHout, hHin⟩ := hplug D.carrier d (fun v => h ((w a).symm v)) hd
    (hhol.comp (((contMDiffOn_symm_of_mem_maximalAtlas (hw.1 a).1).mdifferentiableOn (n := ω)
      (by simp)).mono fun v hv => htgt (mem_closedBall_zero_iff.2 (hv.2.le.trans (by norm_num))))
      fun v hv => ⟨v, hv, rfl⟩)
    (hh.continuousOn.comp ((w a).continuousOn_symm.mono fun v hv =>
      htgt (mem_closedBall_zero_iff.2 (hmem v hv).2.1)) fun v hv => hKV (hmem v hv).2.2.1)
    (fun u hu v hv he => (hw.eq_of_symm_eq (hmem u hu).2.1 (hmem v hv).2.1
      (hinj (hKV (hmem u hu).2.2.1) (hKV (hmem v hv).2.2.1) he)).2)
    (hd1.trans (image_image _ _ _))
    (by
      rintro _ ⟨hy, v, hv, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hue⟩ := hdK.subset ⟨hy, mem_image_of_mem h (hmem v hv).2.2⟩
      exact ⟨u, hu, hue⟩)
    (isOpen_disc_collar hw hUc hU (by linarith) hKV hh.continuousOn hinj hneck hcap hdK hothers
      hcaps hcov')
  exact isNearlyWithinBy_plug hw hUc hU hφ hrange hsymm hei her hr (by linarith) hV hKV hh hinj
    hdil hfree hneck hcap hdisj hdK hdfree hothers hcaps hcov' hH hHd hHi hHout hHin

end StableMappingClass.Moduli
