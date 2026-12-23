/-
Spheres with two special points may be left out of the data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Merge
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Restrict

/-!
# Leaving out a sphere with two special points

The data have a component whose part of the core is an annulus between two of its rims.  A curve
nearly within them is nearly within the data on the other components by the same map: when the two
points are branches of two nodes, the necks of these and the annulus make one neck, and when one is
a marked point, the neck of the other and the annulus make the disc of that mark larger.

## Main results

* `StableMappingClass.Moduli.IsNearlyWithinBy.restrict_bridge`
* `StableMappingClass.Moduli.IsNearlyWithinBy.restrict_markedSphere`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

omit [RiemannSurface X] in
/-- Omitting coordinates at points outside `U` does not change the core in `U`. -/
theorem core_comp_inter {τ τ' : Type*} {p : τ → X} {z : τ → OpenPartialHomeomorph X ℂ}
    (hz : IsCoordinateSystem p z) {U : Set X} (hU : IsClopen U) {r : ℝ} (hr : r ≤ 1)
    {e : τ' → τ} (he : ∀ s, p s ∈ U → s ∈ range e) :
    core (fun s => z (e s)) r ∩ U = core z r ∩ U := by
  refine Subset.antisymm (fun x hx => ⟨fun s hs => ?_, hx.2⟩) fun x hx =>
    ⟨fun s => hx.1 (e s), hx.2⟩
  by_cases hp : p s ∈ U
  · obtain ⟨t, rfl⟩ := he s hp
    exact hx.1 t hs
  · rcases le_or_gt 0 r with hr0 | hr0
    · exact Set.disjoint_left.1 (hz.disc_disjoint hU hr hr0 hp)
        (image_mono ball_subset_closedBall hs) hx.2
    · rw [ball_eq_empty.2 hr0.le, image_empty] at hs
      exact hs

/-- A set which with a closed set disjoint from it covers the space is open. -/
theorem isOpen_of_union_eq_univ {Y : Type*} [TopologicalSpace Y] {T R : Set Y} (hR : IsClosed R)
    (hcov : T ∪ R = univ) (hdisj : Disjoint T R) : IsOpen T := by
  have : T = Rᶜ := subset_antisymm (fun y hy h => Set.disjoint_left.1 hdisj hy h)
    fun y hy => ((hcov.symm.subset (mem_univ y)).resolve_right hy)
  exact this ▸ hR.isOpen_compl

variable [CompactSpace X] {ι ι' : Type*} [Finite ι] {p : (ι × Bool) ⊕ Fin n → X}
  {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r ε : ℝ} {D : StableNodalCurve g n}
  {h : X → D.carrier} {U : TopologicalSpace.Opens X}
  {z' : (ι' × Bool) ⊕ Fin n → OpenPartialHomeomorph U ℂ}

omit [RiemannSurface X] [Finite ι] in
/-- What the rest of the core leaves apart: the image of the core outside `U` meets that of the
core in `U` nowhere, and each rim goes with the side of its point. -/
theorem image_core_split (hz : IsCoordinateSystem p z) (hUc : IsClopen (U : Set X)) (hr0 : 0 ≤ r)
    (hr : r ≤ 1) {V : Set X} (hKV : core z r ⊆ V) (hh : ContinuousOn h V) (hinj : InjOn h V) :
    IsClosed (h '' (core z r ∩ U)) ∧
      Disjoint (h '' (core z r ∩ U)) (h '' (core z r \ U)) ∧
      (∀ s, p s ∈ U → h '' rim (z s) r ⊆ h '' (core z r ∩ U)) ∧
      ∀ s, p s ∉ U → h '' rim (z s) r ⊆ h '' (core z r \ U) := by
  have hK := hz.isClosed_core hr
  refine ⟨((hK.inter hUc.1).isCompact.image_of_continuousOn
    (hh.mono (inter_subset_left.trans hKV))).isClosed, ?_,
    fun s hs => image_mono fun x hx => ⟨hz.rim_subset_core hr s hx,
      hz.disc_subset hUc hr hr0 hs (image_mono sphere_subset_closedBall hx)⟩,
    fun s hs => image_mono fun x hx => ⟨hz.rim_subset_core hr s hx,
      Set.disjoint_left.1 (hz.disc_disjoint hUc hr hr0 hs)
        (image_mono sphere_subset_closedBall hx)⟩⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  obtain rfl := hinj (hKV hy.1) (hKV hx.1) hyx
  exact hy.2 hx.2

omit [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [Finite ι] in
/-- The part of the core outside `U`, in the form of a cylinder in the curve. -/
private theorem exists_cylinder_image_core {V : Set X} (hKV : core z r ⊆ V)
    (hh : ContinuousOn h V) (hinj : InjOn h V) {b : C(Circle × I, X)} (hb : Injective b)
    (hbr : range b = core z r \ U) :
    ∃ c : C(Circle × I, D.carrier), Injective c ∧ range c = h '' (core z r \ U) ∧
      ∀ t : I, c '' {w | w.2 = t} = h '' (b '' {w | w.2 = t}) := by
  have hbV : ∀ w, b w ∈ V := fun w => hKV (hbr.subset (mem_range_self w)).1
  refine ⟨⟨h ∘ b, hh.comp_continuous b.continuous hbV⟩,
    fun v w he => hb (hinj (hbV v) (hbV w) he), ?_, fun t => image_comp h b _⟩
  change range (h ∘ b) = _
  rw [range_comp, hbr]

/-- **A sphere between two nodes may be left out.** -/
theorem IsNearlyWithinBy.restrict_bridge (hD : IsNearlyWithinBy z r ε D h)
    (hz : IsCoordinateSystem p z) (hr0 : 0 ≤ r) (hr : r ≤ 1) (hUc : IsClopen (U : Set X))
    {k l : ι} {bk bl : Bool} (hkl : k ≠ l)
    (hU : ∀ s, p s ∈ U ↔ s ≠ .inl (k, bk) ∧ s ≠ .inl (l, bl))
    {φ : ι' → ι} (hφ : Injective φ) (hrange : range φ = {l}ᶜ)
    {e : (ι' × Bool) ⊕ Fin n → (ι × Bool) ⊕ Fin n}
    (hsymm : ∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z' s).symm v : X) = (z (e s)).symm v)
    (hek : ∀ j, φ j = k → e (.inl (j, bk)) = .inl (l, !bl))
    (hei : ∀ j β, ¬(φ j = k ∧ β = bk) → e (.inl (j, β)) = .inl (φ j, β))
    (her : ∀ i, e (.inr i) = .inr i) {b : C(Circle × I, X)} (hb : Injective b)
    (hbr : range b = core z r \ U) (hb0 : b '' {w | w.2 = 0} = rim (z (.inl (k, bk))) r)
    (hb1 : b '' {w | w.2 = 1} = rim (z (.inl (l, bl))) r) :
    IsNearlyWithinBy z' r ε D (h ∘ Subtype.val) := by
  classical
  obtain ⟨V, neck, cap, hV, hKV, hh, hinj, hdil, hfree, hneck, hcap, hdisj, hcov⟩ := hD
  obtain ⟨hKin, hKdisj, hrimin, hrimout⟩ := image_core_split hz hUc hr0 hr hKV hh.continuousOn hinj
  obtain ⟨c, hc, hcr, hct⟩ := exists_cylinder_image_core hKV hh.continuousOn hinj hb hbr
  set A := h '' rim (z (.inl (k, !bk))) r
  set B := h '' rim (z (.inl (k, bk))) r
  set A' := h '' rim (z (.inl (l, bl))) r
  set B' := h '' rim (z (.inl (l, !bl))) r
  have hNk : IsNeck D A B (neck k) ∧ neck k ∩ h '' core z r = A ∪ B := by
    obtain ⟨h1, h2⟩ := hneck k
    cases bk
    · exact ⟨h1.symm, h2.trans (union_comm _ _)⟩
    · exact ⟨h1, h2⟩
  have hNl : IsNeck D A' B' (neck l) ∧ neck l ∩ h '' core z r = A' ∪ B' := by
    obtain ⟨h1, h2⟩ := hneck l
    cases bl
    · exact ⟨h1, h2⟩
    · exact ⟨h1.symm, h2.trans (union_comm _ _)⟩
  have hAin : A ⊆ h '' (core z r ∩ U) := hrimin _ ((hU _).2 ⟨by simp, by simp [hkl]⟩)
  have hB'in : B' ⊆ h '' (core z r ∩ U) := hrimin _ ((hU _).2 ⟨by simp [Ne.symm hkl], by simp⟩)
  have hBout : B ⊆ range c := hcr ▸ hrimout _ (fun hp => ((hU _).1 hp).1 rfl)
  have hA'out : A' ⊆ range c := hcr ▸ hrimout _ (fun hp => ((hU _).1 hp).2 rfl)
  have hNkc : neck k ∩ range c ⊆ B := fun y ⟨hy, hyc⟩ => by
    rw [hcr] at hyc
    exact (hNk.2.subset ⟨hy, image_mono sdiff_subset hyc⟩).resolve_left fun hyA =>
      Set.disjoint_left.1 hKdisj (hAin hyA) hyc
  have hNlc : neck l ∩ range c ⊆ A' := fun y ⟨hy, hyc⟩ => by
    rw [hcr] at hyc
    exact (hNl.2.subset ⟨hy, image_mono sdiff_subset hyc⟩).resolve_right fun hyB =>
      Set.disjoint_left.1 hKdisj (hB'in hyB) hyc
  have hothers : ∀ j, j ≠ k → j ≠ l → Disjoint (neck j) (range c) := fun j hjk hjl =>
    Set.disjoint_left.2 fun y hy hyc => by
      rw [hcr] at hyc
      rcases (hneck j).2.subset ⟨hy, image_mono sdiff_subset hyc⟩ with hy' | hy' <;>
        exact Set.disjoint_left.1 hKdisj
          (hrimin _ ((hU _).2 ⟨by simp [hjk], by simp [hjl]⟩) hy') hyc
  have hcaps : ∀ i, Disjoint (cap i) (range c) := fun i =>
    Set.disjoint_left.2 fun y hy hyc => by
      rw [hcr] at hyc
      exact Set.disjoint_left.1 hKdisj (hrimin _ ((hU _).2 ⟨by simp, by simp⟩)
        ((hcap i).2.subset ⟨hy, image_mono sdiff_subset hyc⟩)) hyc
  have hcovY : ∀ y, y ∈ range c ∨ y ∈ h '' (core z r ∩ U) ∨ (∃ j, y ∈ neck j) ∨ ∃ i, y ∈ cap i := by
    intro y
    rcases hcov.symm.subset (mem_univ y) with (⟨x, hx, rfl⟩ | hy) | hy
    · by_cases hxU : x ∈ (U : Set X)
      · exact .inr (.inl ⟨x, ⟨hx, hxU⟩, rfl⟩)
      · exact .inl (hcr ▸ ⟨x, ⟨hx, hxU⟩, rfl⟩)
    · exact .inr (.inr (.inl (mem_iUnion.1 hy)))
    · exact .inr (.inr (.inr (mem_iUnion.1 hy)))
  -- the new neck
  set N₀ := neck k ∪ range c ∪ neck l with hN₀
  have hopen : ∀ P Q P' Q', P ∪ Q = neck k → P' ∪ Q' = neck l → Disjoint P Q → Disjoint P' Q' →
      A ⊆ P → B ⊆ Q → A' ⊆ P' → B' ⊆ Q' → IsClosed P → IsClosed Q' →
      IsOpen (Q ∪ range c ∪ P') := by
    intro P Q P' Q' hPQu hPQu' hPQ hPQ' hAP hBQ hA'P hB'Q hP hQ'
    refine isOpen_of_union_eq_univ (R := h '' (core z r ∩ U) ∪ P ∪ Q' ∪
      (⋃ j : {j // j ≠ k ∧ j ≠ l}, neck j) ∪ ⋃ i, cap i) ?_ ?_ ?_
    · exact (((hKin.union hP).union hQ').union
        (isClosed_iUnion_of_finite fun j : {j // j ≠ k ∧ j ≠ l} =>
          (hneck j).1.isCompact.isClosed)).union
        (isClosed_iUnion_of_finite fun i => (hcap i).1.isCompact.isClosed)
    · refine eq_univ_of_forall fun y => ?_
      rcases hcovY y with hy | hy | ⟨j, hy⟩ | ⟨i, hy⟩
      · exact .inl (.inl (.inr hy))
      · exact .inr (.inl (.inl (.inl (.inl hy))))
      · by_cases hjk : j = k
        · subst hjk
          rcases hPQu.symm.subset hy with hy | hy
          · exact .inr (.inl (.inl (.inl (.inr hy))))
          · exact .inl (.inl (.inl hy))
        by_cases hjl : j = l
        · subst hjl
          rcases hPQu'.symm.subset hy with hy | hy
          · exact .inl (.inr hy)
          · exact .inr (.inl (.inl (.inr hy)))
        exact .inr (.inl (.inr (mem_iUnion.2 ⟨⟨j, hjk, hjl⟩, hy⟩)))
      · exact .inr (.inr (mem_iUnion.2 ⟨i, hy⟩))
    · have hPk : P ⊆ neck k := hPQu ▸ subset_union_left
      have hQk : Q ⊆ neck k := hPQu ▸ subset_union_right
      have hP'l : P' ⊆ neck l := hPQu' ▸ subset_union_left
      have hQ'l : Q' ⊆ neck l := hPQu' ▸ subset_union_right
      simp only [disjoint_union_left]
      simp only [disjoint_union_right, disjoint_iUnion_right]
      refine ⟨⟨⟨⟨⟨⟨?_, hPQ.symm⟩, ?_⟩, fun j => ?_⟩, fun i => ?_⟩,
        ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, fun j => ?_⟩, fun i => ?_⟩⟩,
        ⟨⟨⟨⟨?_, ?_⟩, hPQ'⟩, fun j => ?_⟩, fun i => ?_⟩⟩
      · refine Set.disjoint_left.2 fun y hy hyK => ?_
        rcases hNk.2.subset ⟨hQk hy, image_mono inter_subset_left hyK⟩ with hy' | hy'
        · exact Set.disjoint_left.1 hPQ (hAP hy') hy
        · exact Set.disjoint_left.1 hKdisj hyK (hcr ▸ hBout hy')
      · exact (hdisj (show Sum.inl k ≠ Sum.inl l by simp [hkl])).mono hQk hQ'l
      · exact (hdisj (show Sum.inl k ≠ Sum.inl (j : ι) by simp [Ne.symm j.2.1])).mono_left hQk
      · exact (hdisj (show Sum.inl k ≠ Sum.inr i by simp)).mono_left hQk
      · exact hcr ▸ hKdisj.symm
      · exact Set.disjoint_left.2 fun y hy hyP =>
          Set.disjoint_left.1 hPQ hyP (hBQ (hNkc ⟨hPk hyP, hy⟩))
      · exact Set.disjoint_left.2 fun y hy hyQ =>
          Set.disjoint_left.1 hPQ' (hA'P (hNlc ⟨hQ'l hyQ, hy⟩)) hyQ
      · exact (hothers j j.2.1 j.2.2).symm
      · exact (hcaps i).symm
      · refine Set.disjoint_left.2 fun y hy hyK => ?_
        rcases hNl.2.subset ⟨hP'l hy, image_mono inter_subset_left hyK⟩ with hy' | hy'
        · exact Set.disjoint_left.1 hKdisj hyK (hcr ▸ hA'out hy')
        · exact Set.disjoint_left.1 hPQ' hy (hB'Q hy')
      · exact (hdisj (show Sum.inl l ≠ Sum.inl k by simp [Ne.symm hkl])).mono hP'l hPk
      · exact (hdisj (show Sum.inl l ≠ Sum.inl (j : ι) by simp [Ne.symm j.2.2])).mono_left hP'l
      · exact (hdisj (show Sum.inl l ≠ Sum.inr i by simp)).mono_left hP'l
  have hN₀n : IsNeck D A B' N₀ := by
    refine isNeck_join hNk.1 hNl.1 hc ?_ ?_
      (hfree.mono_left (hcr ▸ image_mono sdiff_subset)) hNkc hNlc
      (hdisj (show Sum.inl k ≠ Sum.inl l by simp [hkl])) hopen
    · rw [hct, hb0]
    · rw [hct, hb1]
  have hN₀K : N₀ ∩ h '' (core z r ∩ U) = A ∪ B' := by
    refine Subset.antisymm ?_ (union_subset
      (fun y hy => ⟨.inl (.inl (hNk.2.symm.subset (.inl hy)).1), hAin hy⟩)
      fun y hy => ⟨.inr (hNl.2.symm.subset (.inr hy)).1, hB'in hy⟩)
    rintro y ⟨(hy | hy) | hy, hyK⟩
    · exact .inl ((hNk.2.subset ⟨hy, image_mono inter_subset_left hyK⟩).resolve_right fun h' =>
        Set.disjoint_left.1 hKdisj hyK (hcr ▸ hBout h'))
    · exact absurd (hcr ▸ hy) (Set.disjoint_left.1 hKdisj hyK)
    · exact .inr ((hNl.2.subset ⟨hy, image_mono inter_subset_left hyK⟩).resolve_left fun h' =>
        Set.disjoint_left.1 hKdisj hyK (hcr ▸ hA'out h'))
  have hjl : ∀ j, φ j ≠ l := fun j => hrange.subset (mem_range_self j)
  have hek' : ∀ j, φ j = k → e (.inl (j, !bk)) = .inl (k, !bk) := fun j hj => by
    rw [hei j _ fun hh => by simp at hh, hj]
  have hrangee : ∀ s, p s ∈ U → s ∈ range e := by
    rintro (⟨j, β⟩ | i) hs
    · obtain ⟨h1, h2⟩ := (hU _).1 hs
      by_cases hj : j = l
      · subst hj
        obtain ⟨j', hj'⟩ : k ∈ range φ := hrange.symm.subset hkl
        refine ⟨.inl (j', bk), (hek j' hj').trans ?_⟩
        have : β = !bl := by cases β <;> cases bl <;> simp_all
        rw [this]
      · obtain ⟨j', rfl⟩ : j ∈ range φ := hrange.symm.subset hj
        exact ⟨.inl (j', β), hei j' β fun hh => h1 (by rw [hh.1, hh.2])⟩
    · exact ⟨.inr i, her i⟩
  have hS := core_comp_inter hz hUc hr hrangee
  refine isNearlyWithinBy_restrict hsymm hr hV hS.symm (inter_subset_left.trans hKV) hh hinj
    (hdil.mono inter_subset_left le_rfl) (hfree.mono_left (image_mono inter_subset_left))
    (fun j => if φ j = k then N₀ else neck (φ j)) cap (fun j => ?_) (fun i => ?_) ?_ ?_
  · by_cases hj : φ j = k
    · rw [if_pos hj]
      cases hbk : bk
      · rw [show e (.inl (j, false)) = .inl (l, !bl) from hbk ▸ hek j hj,
          show e (.inl (j, true)) = .inl (k, !bk) from by
            have := hek' j hj
            rw [hbk] at this ⊢
            exact this]
        exact ⟨hN₀n.symm, hN₀K.trans (union_comm _ _)⟩
      · rw [show e (.inl (j, true)) = .inl (l, !bl) from hbk ▸ hek j hj,
          show e (.inl (j, false)) = .inl (k, !bk) from by
            have := hek' j hj
            rw [hbk] at this ⊢
            exact this]
        exact ⟨hN₀n, hN₀K⟩
    · rw [if_neg hj, hei j false fun hh => hj hh.1, hei j true fun hh => hj hh.1]
      refine ⟨(hneck _).1, ?_⟩
      have h2 := (hneck (φ j)).2
      refine Subset.antisymm ((inter_subset_inter_right _
        (image_mono inter_subset_left)).trans h2.subset) fun y hy => ⟨(h2.symm.subset hy).1, ?_⟩
      have hj' : ∀ β, p (.inl (φ j, β)) ∈ U := fun β => (hU _).2 ⟨by simp [hj], by simp [hjl j]⟩
      rcases hy with hy | hy
      exacts [hrimin _ (hj' _) hy, hrimin _ (hj' _) hy]
  · rw [her]
    refine ⟨(hcap i).1, Subset.antisymm ((inter_subset_inter_right _
      (image_mono inter_subset_left)).trans (hcap i).2.subset) fun y hy =>
      ⟨((hcap i).2.symm.subset hy).1, hrimin _ ((hU _).2 ⟨by simp, by simp⟩) hy⟩⟩
  · have h0 : ∀ j, φ j ≠ k → Disjoint N₀ (neck (φ j)) := fun j hj =>
      ((hdisj (show Sum.inl k ≠ Sum.inl (φ j) by simp [Ne.symm hj])).union_left
        (hothers _ hj (hjl j)).symm).union_left
        (hdisj (show Sum.inl l ≠ Sum.inl (φ j) by simp [Ne.symm (hjl j)]))
    have h0' : ∀ i, Disjoint N₀ (cap i) := fun i =>
      ((hdisj (show Sum.inl k ≠ Sum.inr i by simp)).union_left (hcaps i).symm).union_left
        (hdisj (show Sum.inl l ≠ Sum.inr i by simp))
    rintro (j | i) (j' | i') hne <;> simp only [Function.onFun, Sum.elim_inl, Sum.elim_inr]
    · have hjj : φ j ≠ φ j' := fun he => hne (by rw [hφ he])
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hjj
      · exact h0 j' h2
      · exact (h0 j h1).symm
      · exact hdisj (show Sum.inl (φ j) ≠ Sum.inl (φ j') by simpa using hjj)
    · split_ifs with h1
      · exact h0' i'
      · exact hdisj (show Sum.inl (φ j) ≠ Sum.inr i' by simp)
    · split_ifs with h1
      · exact (h0' i).symm
      · exact hdisj (show Sum.inr i ≠ Sum.inl (φ j') by simp)
    · exact hdisj (show Sum.inr i ≠ Sum.inr i' by simpa using hne)
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨jk, hjk⟩ : k ∈ range φ := hrange.symm.subset hkl
    rcases hcovY y with hy | hy | ⟨j, hy⟩ | ⟨i, hy⟩
    · exact .inl (.inr (mem_iUnion.2 ⟨jk, by rw [if_pos hjk]; exact .inl (.inr hy)⟩))
    · exact .inl (.inl hy)
    · by_cases h1 : j = k ∨ j = l
      · refine .inl (.inr (mem_iUnion.2 ⟨jk, ?_⟩))
        rw [if_pos hjk]
        rcases h1 with rfl | rfl
        exacts [.inl (.inl hy), .inr hy]
      · rw [not_or] at h1
        obtain ⟨j', rfl⟩ : j ∈ range φ := hrange.symm.subset h1.2
        exact .inl (.inr (mem_iUnion.2 ⟨j', by rw [if_neg h1.1]; exact hy⟩))
    · exact .inr (mem_iUnion.2 ⟨i, hy⟩)

/-- **A sphere with a node and a marked point may be left out**, the mark moving to the other
branch of the node. -/
theorem IsNearlyWithinBy.restrict_markedSphere (hD : IsNearlyWithinBy z r ε D h)
    (hz : IsCoordinateSystem p z) (hr0 : 0 ≤ r) (hr : r ≤ 1) (hUc : IsClopen (U : Set X))
    {k : ι} {bk : Bool} {i₀ : Fin n}
    (hU : ∀ s, p s ∈ U ↔ s ≠ .inl (k, bk) ∧ s ≠ .inr i₀)
    {φ : ι' → ι} (hφ : Injective φ) (hrange : range φ = {k}ᶜ)
    {e : (ι' × Bool) ⊕ Fin n → (ι × Bool) ⊕ Fin n}
    (hsymm : ∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z' s).symm v : X) = (z (e s)).symm v)
    (hei : ∀ j β, e (.inl (j, β)) = .inl (φ j, β)) (he₀ : e (.inr i₀) = .inl (k, !bk))
    (her : ∀ i, i ≠ i₀ → e (.inr i) = .inr i) {b : C(Circle × I, X)} (hb : Injective b)
    (hbr : range b = core z r \ U) (hb0 : b '' {w | w.2 = 0} = rim (z (.inr i₀)) r)
    (hb1 : b '' {w | w.2 = 1} = rim (z (.inl (k, bk))) r) :
    IsNearlyWithinBy z' r ε D (h ∘ Subtype.val) := by
  classical
  obtain ⟨V, neck, cap, hV, hKV, hh, hinj, hdil, hfree, hneck, hcap, hdisj, hcov⟩ := hD
  obtain ⟨hKin, hKdisj, hrimin, hrimout⟩ := image_core_split hz hUc hr0 hr hKV hh.continuousOn hinj
  obtain ⟨c, hc, hcr, hct⟩ := exists_cylinder_image_core hKV hh.continuousOn hinj hb hbr
  set A := h '' rim (z (.inl (k, !bk))) r
  set B := h '' rim (z (.inl (k, bk))) r
  set B' := h '' rim (z (.inr i₀)) r
  have hNk : IsNeck D A B (neck k) ∧ neck k ∩ h '' core z r = A ∪ B := by
    obtain ⟨h1, h2⟩ := hneck k
    cases bk
    · exact ⟨h1.symm, h2.trans (union_comm _ _)⟩
    · exact ⟨h1, h2⟩
  have hAin : A ⊆ h '' (core z r ∩ U) := hrimin _ ((hU _).2 ⟨by simp, by simp⟩)
  have hBout : B ⊆ range c := hcr ▸ hrimout _ (fun hp => ((hU _).1 hp).1 rfl)
  have hB'out : B' ⊆ range c := hcr ▸ hrimout _ (fun hp => ((hU _).1 hp).2 rfl)
  have hNkc : neck k ∩ range c ⊆ B := fun y ⟨hy, hyc⟩ => by
    rw [hcr] at hyc
    exact (hNk.2.subset ⟨hy, image_mono sdiff_subset hyc⟩).resolve_left fun hyA =>
      Set.disjoint_left.1 hKdisj (hAin hyA) hyc
  have hothers : ∀ j, j ≠ k → Disjoint (neck j) (range c) := fun j hjk =>
    Set.disjoint_left.2 fun y hy hyc => by
      rw [hcr] at hyc
      rcases (hneck j).2.subset ⟨hy, image_mono sdiff_subset hyc⟩ with hy' | hy' <;>
        exact Set.disjoint_left.1 hKdisj (hrimin _ ((hU _).2 ⟨by simp [hjk], by simp⟩) hy') hyc
  have hcaps : ∀ i, i ≠ i₀ → Disjoint (cap i) (range c) := fun i hi =>
    Set.disjoint_left.2 fun y hy hyc => by
      rw [hcr] at hyc
      exact Set.disjoint_left.1 hKdisj (hrimin _ ((hU _).2 ⟨by simp, by simp [hi]⟩)
        ((hcap i).2.subset ⟨hy, image_mono sdiff_subset hyc⟩)) hyc
  have hcovY : ∀ y, y ∈ range c ∨ y ∈ h '' (core z r ∩ U) ∨ (∃ j, y ∈ neck j) ∨ ∃ i, y ∈ cap i := by
    intro y
    rcases hcov.symm.subset (mem_univ y) with (⟨x, hx, rfl⟩ | hy) | hy
    · by_cases hxU : x ∈ (U : Set X)
      · exact .inr (.inl ⟨x, ⟨hx, hxU⟩, rfl⟩)
      · exact .inl (hcr ▸ ⟨x, ⟨hx, hxU⟩, rfl⟩)
    · exact .inr (.inr (.inl (mem_iUnion.1 hy)))
    · exact .inr (.inr (.inr (mem_iUnion.1 hy)))
  set N₀ := neck k ∪ range c ∪ cap i₀ with hN₀
  have hopen : ∀ P Q, P ∪ Q = neck k → Disjoint P Q → A ⊆ P → B ⊆ Q → IsClosed P →
      IsOpen (Q ∪ range c ∪ cap i₀) := by
    intro P Q hPQu hPQ hAP hBQ hP
    refine isOpen_of_union_eq_univ (R := h '' (core z r ∩ U) ∪ P ∪
      (⋃ j : {j // j ≠ k}, neck j) ∪ ⋃ i : {i // i ≠ i₀}, cap i) ?_ ?_ ?_
    · exact ((hKin.union hP).union
        (isClosed_iUnion_of_finite fun j : {j // j ≠ k} => (hneck j).1.isCompact.isClosed)).union
        (isClosed_iUnion_of_finite fun i : {i // i ≠ i₀} => (hcap i).1.isCompact.isClosed)
    · refine eq_univ_of_forall fun y => ?_
      rcases hcovY y with hy | hy | ⟨j, hy⟩ | ⟨i, hy⟩
      · exact .inl (.inl (.inr hy))
      · exact .inr (.inl (.inl (.inl hy)))
      · by_cases hjk : j = k
        · subst hjk
          rcases hPQu.symm.subset hy with hy | hy
          · exact .inr (.inl (.inl (.inr hy)))
          · exact .inl (.inl (.inl hy))
        exact .inr (.inl (.inr (mem_iUnion.2 ⟨⟨j, hjk⟩, hy⟩)))
      · by_cases hi : i = i₀
        · exact .inl (.inr (hi ▸ hy))
        exact .inr (.inr (mem_iUnion.2 ⟨⟨i, hi⟩, hy⟩))
    · have hPk : P ⊆ neck k := hPQu ▸ subset_union_left
      have hQk : Q ⊆ neck k := hPQu ▸ subset_union_right
      simp only [disjoint_union_left]
      simp only [disjoint_union_right, disjoint_iUnion_right]
      refine ⟨⟨⟨⟨⟨?_, hPQ.symm⟩, fun j => ?_⟩, fun i => ?_⟩,
        ⟨⟨⟨?_, ?_⟩, fun j => ?_⟩, fun i => ?_⟩⟩,
        ⟨⟨⟨?_, ?_⟩, fun j => ?_⟩, fun i => ?_⟩⟩
      · refine Set.disjoint_left.2 fun y hy hyK => ?_
        rcases hNk.2.subset ⟨hQk hy, image_mono inter_subset_left hyK⟩ with hy' | hy'
        · exact Set.disjoint_left.1 hPQ (hAP hy') hy
        · exact Set.disjoint_left.1 hKdisj hyK (hcr ▸ hBout hy')
      · exact (hdisj (show Sum.inl k ≠ Sum.inl (j : ι) by simp [Ne.symm j.2])).mono_left hQk
      · exact (hdisj (show Sum.inl k ≠ Sum.inr (i : Fin n) by simp)).mono_left hQk
      · exact hcr ▸ hKdisj.symm
      · exact Set.disjoint_left.2 fun y hy hyP =>
          Set.disjoint_left.1 hPQ hyP (hBQ (hNkc ⟨hPk hyP, hy⟩))
      · exact (hothers j j.2).symm
      · exact (hcaps i i.2).symm
      · refine Set.disjoint_left.2 fun y hy hyK => ?_
        have hy' := (hcap i₀).2.subset ⟨hy, image_mono inter_subset_left hyK⟩
        exact Set.disjoint_left.1 hKdisj hyK (hcr ▸ hB'out hy')
      · exact (hdisj (show Sum.inr i₀ ≠ Sum.inl k by simp)).mono_right hPk
      · exact hdisj (show Sum.inr i₀ ≠ Sum.inl (j : ι) by simp)
      · exact hdisj (show Sum.inr i₀ ≠ Sum.inr (i : Fin n) by simp [Ne.symm i.2])
  have hN₀m : IsMarkedDisc D A (D.mark i₀) N₀ := by
    refine isMarkedDisc_join hNk.1 (hcap i₀).1 hc ?_ ?_
      (hfree.mono_left (hcr ▸ image_mono sdiff_subset)) hNkc (fun y ⟨hy, hyc⟩ => ?_)
      (hdisj (show Sum.inl k ≠ Sum.inr i₀ by simp)) hopen
    · rw [hct, hb0]
    · rw [hct, hb1]
    · exact (hcap i₀).2.subset ⟨hy, image_mono sdiff_subset (hcr ▸ hyc)⟩
  have hN₀K : N₀ ∩ h '' (core z r ∩ U) = A := by
    refine Subset.antisymm ?_ fun y hy => ⟨.inl (.inl (hNk.2.symm.subset (.inl hy)).1), hAin hy⟩
    rintro y ⟨(hy | hy) | hy, hyK⟩
    · exact (hNk.2.subset ⟨hy, image_mono inter_subset_left hyK⟩).resolve_right fun h' =>
        Set.disjoint_left.1 hKdisj hyK (hcr ▸ hBout h')
    · exact absurd (hcr ▸ hy) (Set.disjoint_left.1 hKdisj hyK)
    · exact absurd ((hcap i₀).2.subset ⟨hy, image_mono inter_subset_left hyK⟩) fun h' =>
        Set.disjoint_left.1 hKdisj hyK (hcr ▸ hB'out h')
  have hjk : ∀ j, φ j ≠ k := fun j => hrange.subset (mem_range_self j)
  have hrangee : ∀ s, p s ∈ U → s ∈ range e := by
    rintro (⟨j, β⟩ | i) hs
    · obtain ⟨h1, -⟩ := (hU _).1 hs
      by_cases hj : j = k
      · subst hj
        refine ⟨.inr i₀, ?_⟩
        have : β = !bk := by cases β <;> cases bk <;> simp_all
        rw [he₀, this]
      · obtain ⟨j', rfl⟩ : j ∈ range φ := hrange.symm.subset hj
        exact ⟨.inl (j', β), hei j' β⟩
    · have hi : i ≠ i₀ := fun hi => ((hU _).1 hs).2 (by rw [hi])
      exact ⟨.inr i, her i hi⟩
  have hS := core_comp_inter hz hUc hr hrangee
  refine isNearlyWithinBy_restrict hsymm hr hV hS.symm (inter_subset_left.trans hKV) hh hinj
    (hdil.mono inter_subset_left le_rfl) (hfree.mono_left (image_mono inter_subset_left))
    (fun j => neck (φ j)) (fun i => if i = i₀ then N₀ else cap i) (fun j => ?_) (fun i => ?_) ?_ ?_
  · rw [hei, hei]
    refine ⟨(hneck _).1, ?_⟩
    have h2 := (hneck (φ j)).2
    refine Subset.antisymm ((inter_subset_inter_right _
      (image_mono inter_subset_left)).trans h2.subset) fun y hy => ⟨(h2.symm.subset hy).1, ?_⟩
    have hj' : ∀ β, p (.inl (φ j, β)) ∈ U := fun β => (hU _).2 ⟨by simp [hjk j], by simp⟩
    rcases hy with hy | hy
    exacts [hrimin _ (hj' _) hy, hrimin _ (hj' _) hy]
  · by_cases hi : i = i₀
    · subst hi
      rw [if_pos rfl, he₀]
      exact ⟨hN₀m, hN₀K⟩
    · rw [if_neg hi, her i hi]
      refine ⟨(hcap i).1, Subset.antisymm ((inter_subset_inter_right _
        (image_mono inter_subset_left)).trans (hcap i).2.subset) fun y hy =>
        ⟨((hcap i).2.symm.subset hy).1, hrimin _ ((hU _).2 ⟨by simp, by simp [hi]⟩) hy⟩⟩
  · have h0 : ∀ j, Disjoint N₀ (neck (φ j)) := fun j =>
      ((hdisj (show Sum.inl k ≠ Sum.inl (φ j) by simp [Ne.symm (hjk j)])).union_left
        (hothers _ (hjk j)).symm).union_left (hdisj (show Sum.inr i₀ ≠ Sum.inl (φ j) by simp))
    have h0' : ∀ i, i ≠ i₀ → Disjoint N₀ (cap i) := fun i hi =>
      ((hdisj (show Sum.inl k ≠ Sum.inr i by simp)).union_left (hcaps i hi).symm).union_left
        (hdisj (show Sum.inr i₀ ≠ Sum.inr i by simp [Ne.symm hi]))
    rintro (j | i) (j' | i') hne <;> simp only [Function.onFun, Sum.elim_inl, Sum.elim_inr]
    · exact hdisj (show Sum.inl (φ j) ≠ Sum.inl (φ j') by simpa [hφ.eq_iff] using hne)
    · split_ifs with h1
      · exact (h0 j).symm
      · exact hdisj (show Sum.inl (φ j) ≠ Sum.inr i' by simp)
    · split_ifs with h1
      · exact h0 j'
      · exact hdisj (show Sum.inr i ≠ Sum.inl (φ j') by simp)
    · have hii : i ≠ i' := fun he => hne (by rw [he])
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hii
      · exact h0' i' h2
      · exact (h0' i h1).symm
      · exact hdisj (show Sum.inr i ≠ Sum.inr i' by simpa using hii)
  · refine eq_univ_of_forall fun y => ?_
    rcases hcovY y with hy | hy | ⟨j, hy⟩ | ⟨i, hy⟩
    · exact .inr (mem_iUnion.2 ⟨i₀, by rw [if_pos rfl]; exact .inl (.inr hy)⟩)
    · exact .inl (.inl hy)
    · by_cases h1 : j = k
      · subst h1
        exact .inr (mem_iUnion.2 ⟨i₀, by rw [if_pos rfl]; exact .inl (.inl hy)⟩)
      · obtain ⟨j', rfl⟩ : j ∈ range φ := hrange.symm.subset h1
        exact .inl (.inr (mem_iUnion.2 ⟨j', hy⟩))
    · by_cases hi : i = i₀
      · exact .inr (mem_iUnion.2 ⟨i₀, by rw [if_pos rfl]; exact .inr (hi ▸ hy)⟩)
      · exact .inr (mem_iUnion.2 ⟨i, by rw [if_neg hi]; exact hy⟩)

end StableMappingClass.Moduli
