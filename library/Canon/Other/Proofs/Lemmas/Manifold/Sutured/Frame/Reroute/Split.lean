import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Count
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Keep

/-!
# Rerouting at a screen

A disc is rerouted along patches in the sheet, some of whose arcs may lie in a screen. Let a set of
components of the discs off the screen contain the body and, near the patches
at which it ends, all that stays. Then with the arcs on the patches taken out of the
screen nothing else reaches a core on a suture, and the ends of those arcs no longer count.

## Main results

* `Canon.Sutured.Frame.IsReroute.isClosed_diff_patches`
* `Canon.Sutured.Frame.IsTransversal.finite_inter_rim`
* `Canon.Sutured.Frame.IsReroute.exists_split`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}
  {b : N → ℝ} {s : ℝ} {D B G X : Set N}

omit [T2Space N] in
/-- The crossings off the patches form a closed set. -/
theorem IsReroute.isClosed_diff_patches (h : F.IsReroute b s D B G X)
    (hb : ∀ x, φ x = 1 → b x = 0) {T : Set N} (hTc : IsClosed T)
    (hT : T ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1}) : IsClosed (T \ G) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxT : x ∈ T := closure_minimal sdiff_subset hTc hx
  refine ⟨hxT, fun hxG => ?_⟩
  have hxB := h.inter_discSet ⟨hxG, (hT hxT).1⟩
  obtain ⟨y, ⟨hyT, hyG⟩, hyD, hkept, hpatch⟩ :=
    ((mem_closure_iff_frequently.1 hx).and_eventually
      ((F.eventually_mem_of_mem_discs h.mem_discs (h.subset_disc hxB)).and
        ((h.eventually_kept_arcs x ⟨hxB, hxG⟩).and
          (h.eventually_patches_arcs x ⟨hxB, hxG⟩)))).exists
  obtain ⟨hyd, hy1⟩ := hT hyT
  refine hyG ((hpatch hyd.1.1).2 ⟨hb y hy1, ?_⟩)
  rw [show F.disc y = 1 from hyd.2]
  simp

/-- The sheet meets the discs of a transversal frame in finitely many points of the edge. -/
theorem IsTransversal.finite_inter_rim (hpos : F.IsTransversal φ) (hφ : P.IsSheet φ) :
    (discSet P F.core F.disc ∩ P.rim φ).Finite := by
  refine (F.finite_discs.biUnion fun D hD => (F.finite_sutures_union_rim hφ hD hpos.off_cores
    (fun x hx => hpos.off_sutures x (F.subset_discSet hD hx.1) hx.2)
    (fun x hx => hpos.transverse_edge x (F.subset_discSet hD hx))).subset
      subset_union_right).subset fun x hx => ?_
  exact mem_biUnion (mem_image_of_mem _ hx.1) ⟨mem_connectedComponentIn hx.1, hx.2⟩

variable [SigmaCompactSpace N]

/-- A rerouting at the screen `T` that misses the compact set `K`. The set `Q` is made of
components of the discs off `T`, contains the body and ends on the patches only in `G₁`, near which
it holds all that stays. Then on an open set about
the sutures and what is kept, a component of the new discs off the rest of the screen that meets
`Q` lies in it, and so does what reaches a core. So the index of the new body and the ends in `Q`
of the arcs that go are at most the index of `Q`. For `Q` the body itself this is the
old index. The new discs are old ones that stay, except in a given neighbourhood of the patches
where `b` is positive. -/
theorem IsReroute.exists_split (h : F.IsReroute b s D B G X) (hφ : P.IsSheet φ)
    (hpos : F.IsTransversal φ) (hb : ∀ x, φ x = 1 → b x = 0) (hG : ∀ x ∈ G, φ x = 1)
    {K T Q G₁ : Set N} (hKc : IsCompact K) (hK : Disjoint K (D \ B ∪ G))
    (hT : T ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1}) (hTc : IsClosed T)
    (hTmoved : Disjoint (T \ G) (D \ B)) (hbody : F.body T ⊆ Q)
    (hQ : Q ⊆ discSet P F.core F.disc \ T)
    (hQcomp : ∀ x ∈ discSet P F.core F.disc \ T, ∀ᶠ y in 𝓝 x,
      y ∈ discSet P F.core F.disc \ T → (y ∈ Q ↔ x ∈ Q))
    (hG₁ : G₁ ⊆ G) (hG₁c : IsClosed G₁)
    (hG₂c : IsClosed (G \ G₁)) (hend : closure Q ∩ G ⊆ G₁)
    (hside : ∀ x ∈ B ∩ G₁, ∀ᶠ y in 𝓝 x, y ∈ B → y ∉ G → y ∈ Q)
    {U₀ : Set N} (hU₀ : IsOpen U₀) (hGU₀ : G ⊆ U₀) :
    ∃ F' : Frame O P,
      (∃ e : Fin F'.card ≃ Fin F.card, ∀ i, F'.core i = F.core (e i) ∧
        F'.label i = F.label (e i)) ∧
      Relation.ReflGen (LeadingLT O) F'.leading F.leading ∧
      (F'.leading = F.leading → F'.IsNullOffBands φ → F.IsNullOffBands φ) ∧
      F'.IsTransversal φ ∧
      discSet P F'.core F'.disc ∩ φ ⁻¹' {1} ⊆
        (discSet P F.core F.disc ∩ φ ⁻¹' {1}) \ (D \ B ∪ G) ∧
      (∀ x ∈ discSet P F'.core F'.disc, x ∈ U₀ ∧ 0 < b x ∨
        x ∈ discSet P F.core F.disc ∧ x ∉ D \ B ∪ G ∧ F'.disc =ᶠ[𝓝 x] F.disc) ∧
      connectedComponentIn (discSet P F'.core F'.disc ∩ φ ⁻¹' {1}) ''
          (discSet P F'.core F'.disc ∩ φ ⁻¹' {1}) ⊂
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) ''
          (discSet P F.core F.disc ∩ φ ⁻¹' {1}) ∧
      F.AgreesNear F' (K ∪ T \ G) ∧
      (∃ V, IsOpen V ∧ K ∪ T \ G ∪ P.sutures ⊆ V ∧
        (∀ x ∈ Q ∩ V, connectedComponentIn (discSet P F'.core F'.disc \ (T \ G)) x ∩ V ⊆ Q) ∧
        F'.body (T \ G) ∩ V ⊆ Q) ∧
      F'.bodyIndex φ (T \ G) + {r ∈ T ∩ G ∩ P.edge | ∃ᶠ z in 𝓝 r,
          z ∈ Q ∧ 0 < P.sign r * (φ z).im}.ncard ≤
        (Q ∩ P.sutures).ncard + {r ∈ T ∩ P.edge | ∃ᶠ z in 𝓝 r,
          z ∈ Q ∧ 0 < P.sign r * (φ z).im}.ncard := by
  have hDd := F.subset_discSet h.mem_discs
  have hTG := h.isClosed_diff_patches hb hTc hT
  have hTGc : IsCompact (T \ G) :=
    F.isCompact_discSet.of_isClosed_subset hTG fun x hx => (hT hx.1).1
  -- what the patches keep clear of
  set C := ⋃ i, {x | 0 ≤ P.height x} ∩ {x | 0 ≤ F.core i x}
  set Z₀ := K ∪ T \ G ∪ P.sutures ∪ C
  have hZ₀ : IsCompact Z₀ := ((hKc.union hTGc).union P.isCompact_sutures).union
    (isCompact_iUnion fun i => P.isCompact_side.inter_right
      (isClosed_le continuous_const (F.continuous_core i)))
  have hGZ₀ : ∀ x ∈ G, x ∉ Z₀ := by
    rintro x hx (((hxK | hxT) | hxs) | hxC)
    · exact disjoint_left.1 hK hxK (.inr hx)
    · exact hxT.2 hx
    · exact disjoint_left.1 h.disjoint_moved_sutures (.inr hx) hxs
    · obtain ⟨i, -, hi⟩ := mem_iUnion.1 hxC
      exact (h.core_neg x (.inr hx) i).not_ge hi
  -- about `G₁` the discs lie in `Q`, in the patches or in the part that goes
  set U := interior {y | y ∈ discSet P F.core F.disc → y ∈ Q ∨ y ∈ D \ B ∪ G}
  have hG₁U : G₁ ⊆ U := fun x hx => mem_interior_iff_mem_nhds.2 <| by
    by_cases hxd : x ∈ discSet P F.core F.disc
    · have hxB := h.inter_discSet ⟨hG₁ hx, hxd⟩
      filter_upwards [F.eventually_mem_of_mem_discs h.mem_discs (h.subset_disc hxB),
        hside x ⟨hxB, hx⟩] with y hyD hyQ hy
      by_cases hyB : y ∈ B
      · exact (em (y ∈ G)).elim (fun hyG => .inr (.inr hyG)) fun hyG => .inl (hyQ hyB hyG)
      · exact .inr (.inl ⟨hyD hy, hyB⟩)
    · exact mem_of_superset (F.isCompact_discSet.isClosed.isOpen_compl.mem_nhds hxd)
        fun y hy hyd => absurd hyd hy
  have hrest : IsCompact (discSet P F.core F.disc \ U) := F.isCompact_discSet.diff isOpen_interior
  have hG₁G₂ : IsCompact (G \ G₁) := h.isCompact_patches.of_isClosed_subset hG₂c sdiff_subset
  obtain ⟨W₁, V₁, hW₁, hV₁, hGW₁, hZV₁, hWV₁⟩ := SeparatedNhds.of_isCompact_isCompact
    (h.isCompact_patches.of_isClosed_subset hG₁c hG₁) ((hZ₀.union hG₁G₂).union hrest)
    (disjoint_left.2 fun x hx hx' => by
      rcases hx' with (hx' | hx') | hx'
      exacts [hGZ₀ x (hG₁ hx) hx', hx'.2 hx, hx'.2 (hG₁U hx)])
  have hQc : IsCompact (closure Q) := F.isCompact_discSet.of_isClosed_subset isClosed_closure
    (closure_minimal (hQ.trans sdiff_subset) F.isCompact_discSet.isClosed)
  obtain ⟨W₂, V₂, hW₂, hV₂, hGW₂, hZV₂, hWV₂⟩ := SeparatedNhds.of_isCompact_isCompact hG₁G₂
    (hZ₀.union hQc) (disjoint_left.2 fun x hx hx' => by
      rcases hx' with hx' | hx'
      exacts [hGZ₀ x hx.1 hx', hx.2 (hend ⟨hx', hx.1⟩)])
  set W₂' := W₂ ∩ V₁
  have hW₁₂ : Disjoint W₁ W₂' := hWV₁.mono_right inter_subset_right
  have hGW : G ⊆ W₁ ∪ W₂' := fun x hx => (em (x ∈ G₁)).elim (fun h1 => .inl (hGW₁ h1))
    fun h1 => .inr ⟨hGW₂ ⟨hx, h1⟩, hZV₁ (.inl (.inr ⟨hx, h1⟩))⟩
  have hZout : ∀ x ∈ V₁ ∩ V₂, x ∉ W₁ ∪ W₂' := fun x hx hxW => hxW.elim
    (fun hxW => disjoint_left.1 hWV₁ hxW hx.1) fun hxW => disjoint_left.1 hWV₂ hxW.1 hx.2
  have hZ₀V : Z₀ ⊆ V₁ ∩ V₂ := fun x hx => ⟨hZV₁ (.inl (.inl hx)), hZV₂ (.inl hx)⟩
  obtain ⟨F', ⟨e, he⟩, hlead, hnull, hpos', hcross, harc, hnew, hoff'⟩ :=
    h.exists_transversal_of_nhds hφ hpos hb hG ((hW₁.union (hW₂.inter hV₁)).inter hU₀)
      (subset_inter hGW hGU₀)
  have hoff := fun y (hy : y ∉ W₁ ∪ W₂') => hoff' y fun hy' => hy hy'.1
  -- what is linked to `Q`
  set S := discSet P F'.core F'.disc \ (T \ G)
  have hout : ∀ y ∈ S, y ∉ W₁ ∪ W₂' → y ∈ discSet P F.core F.disc \ T ∧ y ∉ D \ B ∪ G :=
    fun y hy hyW => ⟨⟨((hoff y hyW).1 hy.1).1, fun hyT => hy.2 ⟨hyT, fun hyG => hyW (hGW hyG)⟩⟩,
      fun hyM => hyM.elim ((hoff y hyW).1 hy.1).2 fun hyG => hyW (hGW hyG)⟩
  have hlink : ∀ c ∈ Q ∩ (V₁ ∩ V₂), connectedComponentIn S c ∩ (V₁ ∩ V₂) ⊆ Q := by
    rintro c ⟨hcQ, hcV⟩ x ⟨hxS, hxV⟩
    have hcS : c ∈ S := connectedComponentIn_nonempty_iff.1 ⟨x, hxS⟩
    set Γ := Q \ (W₁ ∪ W₂') ∪ W₁
    have hloc : ∀ y ∈ S, ∀ᶠ z in 𝓝 y, z ∈ S → (z ∈ Γ ↔ y ∈ Γ) := fun y hy => by
      by_cases hy₁ : y ∈ W₁
      · exact (hW₁.eventually_mem hy₁).mono fun z hz _ => iff_of_true (.inr hz) (.inr hy₁)
      by_cases hy₂ : y ∈ W₂'
      · refine ((hW₂.inter hV₁).eventually_mem hy₂).mono fun z hz _ => iff_of_false ?_ ?_
        exacts [fun h => h.elim (fun h => h.2 (.inr hz)) fun h => disjoint_left.1 hW₁₂ h hz,
          fun h => h.elim (fun h => h.2 (.inr hy₂)) hy₁]
      obtain ⟨hyd, hyM⟩ := hout y hy fun h => h.elim hy₁ hy₂
      by_cases hyQ : y ∈ Q
      · filter_upwards [hV₂.mem_nhds (hZV₂ (.inr (subset_closure hyQ))), hQcomp y hyd]
          with z hzV hz hzS
        refine iff_of_true ?_ (.inl ⟨hyQ, fun h => h.elim hy₁ hy₂⟩)
        by_cases hz₁ : z ∈ W₁
        · exact .inr hz₁
        · have hzW : z ∉ W₁ ∪ W₂' := fun h =>
            h.elim hz₁ fun h => disjoint_left.1 hWV₂ h.1 hzV
          exact .inl ⟨(hz (hout z hzS hzW).1).2 hyQ, hzW⟩
      · have hyU : y ∉ U := fun h =>
          ((interior_subset h) hyd.1).elim hyQ hyM
        filter_upwards [hV₁.mem_nhds (hZV₁ (.inr ⟨hyd.1, hyU⟩)), hQcomp y hyd] with z hzV hz hzS
        refine iff_of_false ?_ (fun h => h.elim (fun h => hyQ h.1) hy₁)
        rintro (⟨hzQ, -⟩ | hz₁)
        exacts [hyQ ((hz (hQ hzQ)).1 hzQ), disjoint_left.1 hWV₁ hz₁ hzV]
    have hxΓ : x ∈ Γ := by
      by_contra hxn
      obtain ⟨z, hz, hzu, hzv⟩ := isPreconnected_connectedComponentIn (F := S) (x := c)
        (interior {z | z ∈ S → z ∈ Γ}) (interior {z | z ∈ S → z ∉ Γ}) isOpen_interior
        isOpen_interior
        (fun z hz => (em (z ∈ Γ)).imp
          (fun hzΓ => mem_interior_iff_mem_nhds.2
            ((hloc z (connectedComponentIn_subset _ _ hz)).mono fun w hw hwS => (hw hwS).2 hzΓ))
          fun hzΓ => mem_interior_iff_mem_nhds.2
            ((hloc z (connectedComponentIn_subset _ _ hz)).mono
              fun w hw hwS h => hzΓ ((hw hwS).1 h)))
        ⟨c, mem_connectedComponentIn hcS, mem_interior_iff_mem_nhds.2
          ((hloc c hcS).mono fun w hw hwS => (hw hwS).2 (.inl ⟨hcQ, hZout c hcV⟩))⟩
        ⟨x, hxS, mem_interior_iff_mem_nhds.2 ((hloc x (connectedComponentIn_subset _ _ hxS)).mono
          fun w hw hwS h => hxn ((hw hwS).1 h))⟩
      exact interior_subset hzv (connectedComponentIn_subset _ _ hz)
        (interior_subset hzu (connectedComponentIn_subset _ _ hz))
    exact hxΓ.elim And.left fun h => absurd (.inl h) (hZout x hxV)
  -- what reaches a core
  have hmain : F'.body (T \ G) ∩ (V₁ ∩ V₂) ⊆ Q := by
    rintro x ⟨⟨hxS, i, c, hc, hc0⟩, hxV⟩
    obtain ⟨hcd', hcT⟩ := connectedComponentIn_subset _ _ hc
    have hcV : c ∈ V₁ ∩ V₂ := hZ₀V (.inr (mem_iUnion.2
      ⟨e i, hcd'.1.1, show 0 ≤ F.core (e i) c from ((he i).1 ▸ hc0).ge⟩))
    have hcd := (hout c ⟨hcd', hcT⟩ (hZout c hcV)).1
    refine hlink c ⟨hbody ⟨hcd, e i, c, mem_connectedComponentIn hcd, (he i).1 ▸ hc0⟩, hcV⟩
      ⟨?_, hxV⟩
    rw [← connectedComponentIn_eq hc]
    exact mem_connectedComponentIn hxS
  refine ⟨F', ⟨e, he⟩, hlead, hnull, hpos', hcross,
    fun x hx => (hnew x hx).imp (fun h' => ⟨h'.1.2, h'.2⟩) id, harc,
    ⟨⟨e, fun i => ⟨by rw [(he i).1], by rw [(he i).1], (he i).2⟩⟩, fun x hx => ?_⟩,
    ⟨V₁ ∩ V₂, hV₁.inter hV₂, fun x hx => hZ₀V (.inl hx), hlink, hmain⟩, ?_⟩
  · have hxM : x ∉ D \ B ∪ G := hx.elim (fun hx => disjoint_left.1 hK hx)
      fun hx hm => hm.elim (fun hm => disjoint_left.1 hTmoved hx hm) hx.2
    filter_upwards [(hV₁.inter hV₂).mem_nhds (hZ₀V (.inl (.inl hx))),
      h.isClosed_moved.isOpen_compl.mem_nhds hxM] with y hyV hy
    rw [hoff y (hZout y hyV)]
    exact ⟨And.left, fun hd => ⟨hd, fun hy' => hy (.inl hy')⟩⟩
  -- the ends on the patches are gone
  set E := {r ∈ T ∩ P.edge | ∃ᶠ z in 𝓝 r, z ∈ Q ∧ 0 < P.sign r * (φ z).im}
  set E₁ := {r ∈ T ∩ G ∩ P.edge | ∃ᶠ z in 𝓝 r, z ∈ Q ∧ 0 < P.sign r * (φ z).im}
  have hEfin : E.Finite := (hpos.finite_inter_rim hφ).subset fun r hr =>
    ⟨(hT hr.1.1).1, hr.1.2, (hT hr.1.1).2⟩
  have hE₁ : E₁ ⊆ E := fun r hr => ⟨⟨hr.1.1.1, hr.1.2⟩, hr.2⟩
  have hE₀ : {r ∈ (T \ G) ∩ P.edge | ∃ᶠ z in 𝓝 r,
      z ∈ F'.body (T \ G) ∧ 0 < P.sign r * (φ z).im} ⊆ E \ E₁ := fun r hr =>
    ⟨⟨⟨hr.1.1.1, hr.1.2⟩, (hr.2.and_eventually ((hV₁.inter hV₂).eventually_mem
        (hZ₀V (.inl (.inl (.inr hr.1.1)))))).mono fun z hz => ⟨hmain ⟨hz.1.1, hz.2⟩, hz.1.2⟩⟩,
      fun hr₁ => hr.1.1.2 hr₁.1.1.2⟩
  have hsut : (F'.body (T \ G) ∩ P.sutures).ncard ≤ (Q ∩ P.sutures).ncard :=
    ncard_le_ncard (fun z hz => ⟨hmain ⟨hz.1, hZ₀V (.inl (.inr hz.2))⟩, hz.2⟩)
      (F.finite_discSet_inter_sutures.subset fun z hz => ⟨(hQ hz.1).1, hz.2⟩)
  have hends := ncard_le_ncard hE₀ hEfin.sdiff
  have hsplit := ncard_sdiff_add_ncard_of_subset hE₁ hEfin
  simp only [bodyIndex]
  omega

end Canon.Sutured.Frame

end
