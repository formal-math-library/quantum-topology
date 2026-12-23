import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Arcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Screen

/-!
# What a rerouting keeps

Let a disc be rerouted along patches in the sheet of a frame that is transversal to it. The frame
that results is transversal too, and its crossings with the sheet are some of the old arcs, not
all. If what moves misses a compact set, the discs near this are kept, and if the part that goes is
connected, then with arcs in the set taken away nothing new reaches a core near the set or on a
suture.

## Main results

* `Canon.Sutured.Frame.eventually_mem_component_discSet`
* `Canon.Sutured.Frame.IsReroute.exists_transversal_of_nhds`
* `Canon.Sutured.Frame.IsReroute.exists_transversal`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

/-- Near a point of the discs off a closed set the discs stay in the component of the point in the
discs less that set. -/
theorem eventually_mem_component_discSet {A : Set N} (hA : IsClosed A) {w : N} (y : N)
    (hw : w ∈ discSet P F.core F.disc \ A) :
    ∀ᶠ z in 𝓝 w, z ∈ discSet P F.core F.disc →
      (z ∈ connectedComponentIn (discSet P F.core F.disc \ A) y ↔
        w ∈ connectedComponentIn (discSet P F.core F.disc \ A) y) := by
  obtain ⟨W, hW, hwW, hWA, hconn, -⟩ := F.exists_disc_box hw.1 (hA.isOpen_compl.mem_nhds hw.2)
  filter_upwards [hW.mem_nhds hwW] with z hz hzd
  have hzw : z ∈ connectedComponentIn (discSet P F.core F.disc \ A) w :=
    hconn.subset_connectedComponentIn (show w ∈ W ∩ discSet P F.core F.disc from ⟨hwW, hw.1⟩)
      (show W ∩ discSet P F.core F.disc ⊆ discSet P F.core F.disc \ A from
        fun v hv => ⟨hv.2, hWA hv.1⟩) (show z ∈ W ∩ discSet P F.core F.disc from ⟨hz, hzd⟩)
  constructor <;> intro h
  · rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hzw]
    exact mem_connectedComponentIn hw
  · rwa [connectedComponentIn_eq h]

variable [T2Space N]

/-- The sheet meets the discs of a transversal frame in finitely many arcs. -/
theorem IsTransversal.finite_crossing_arcs (hpos : F.IsTransversal φ) (hφ : P.IsSheet φ) :
    (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) ''
      (discSet P F.core F.disc ∩ φ ⁻¹' {1})).Finite := by
  refine (F.finite_discs.biUnion fun D hD => F.finite_arcs hφ hD hpos.off_cores
    (fun x hx => hpos.transverse x (F.subset_discSet hD hx))
    fun x hx => hpos.transverse_edge x (F.subset_discSet hD hx)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine mem_biUnion (mem_image_of_mem _ hx.1) ⟨x, ⟨mem_connectedComponentIn hx.1, hx.2⟩, ?_⟩
  refine (connectedComponentIn_mono x
    (inter_subset_inter_left _ (connectedComponentIn_subset _ _))).antisymm ?_
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) fun y hy =>
      ⟨connectedComponentIn_mono x inter_subset_left hy, (connectedComponentIn_subset _ _ hy).2⟩

variable [SigmaCompactSpace N] {b : N → ℝ} {s : ℝ} {D B G X : Set N}

/-- A rerouting along the sheet is transversal to it, crosses it in some of the old arcs that
stay, not in all, and outside a given neighbourhood of the patches only the part that goes is gone.
Inside, its discs are old ones that stay or lie where `b` is positive. -/
theorem IsReroute.exists_transversal_of_nhds (h : F.IsReroute b s D B G X) (hφ : P.IsSheet φ)
    (hpos : F.IsTransversal φ) (hb : ∀ x, φ x = 1 → b x = 0) (hG : ∀ x ∈ G, φ x = 1) {W : Set N}
    (hW : IsOpen W) (hGW : G ⊆ W) :
    ∃ F' : Frame O P,
      (∃ e : Fin F'.card ≃ Fin F.card, ∀ i, F'.core i = F.core (e i) ∧
        F'.label i = F.label (e i)) ∧
      Relation.ReflGen (LeadingLT O) F'.leading F.leading ∧
      (F'.leading = F.leading → F'.IsNullOffBands φ → F.IsNullOffBands φ) ∧
      F'.IsTransversal φ ∧
      discSet P F'.core F'.disc ∩ φ ⁻¹' {1} ⊆
        (discSet P F.core F.disc ∩ φ ⁻¹' {1}) \ (D \ B ∪ G) ∧
      connectedComponentIn (discSet P F'.core F'.disc ∩ φ ⁻¹' {1}) ''
          (discSet P F'.core F'.disc ∩ φ ⁻¹' {1}) ⊂
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) ''
          (discSet P F.core F.disc ∩ φ ⁻¹' {1}) ∧
      (∀ x ∈ discSet P F'.core F'.disc, x ∈ W ∧ 0 < b x ∨
        x ∈ discSet P F.core F.disc ∧ x ∉ D \ B ∪ G ∧ F'.disc =ᶠ[𝓝 x] F.disc) ∧
      ∀ x ∉ W, x ∈ discSet P F'.core F'.disc ↔ x ∈ discSet P F.core F.disc ∧ x ∉ D \ B := by
  have hDd := F.subset_discSet h.mem_discs
  obtain ⟨F', hcount, ⟨e, he⟩, hzero, hoff⟩ := h.exists_frame hW hGW
  have hoffCores : offCores P F'.core = offCores P F.core := Set.ext fun x =>
    ⟨fun hx => ⟨hx.1, fun i => by
      have := hx.2 (e.symm i)
      rwa [(he _).1, e.apply_symm_apply] at this⟩,
      fun hx => ⟨hx.1, fun i => (he i).1 ▸ hx.2 (e i)⟩⟩
  have hlab : Finset.univ.val.map F'.label = Finset.univ.val.map F.label := by
    rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (he i).2
  set Z := discSet P F.core F.disc ∩ φ ⁻¹' {1}
  set Z' := discSet P F'.core F'.disc ∩ φ ⁻¹' {1}
  have hZZ : ∀ x ∈ Z', x ∈ Z ∧ x ∉ D \ B ∪ G ∧ F'.disc =ᶠ[𝓝 x] F.disc := fun x hx =>
    have h' := (hzero x hx.1).resolve_left fun hlt => hlt.ne' (hb x hx.2)
    ⟨⟨h'.1, hx.2⟩, h'.2⟩
  have hcomp : ∀ x ∈ Z', connectedComponentIn Z x ⊆ Z' := by
    intro x hx w hw
    by_contra hwZ
    have hclosed : IsClosed Z' := F'.isCompact_discSet.isClosed.inter
      (isClosed_singleton.preimage hφ.contMDiff.continuous)
    let U := {v | ∀ᶠ y in 𝓝 v, y ∈ Z → y ∈ Z'}
    have hmem : ∀ v ∈ Z', v ∈ U := fun v hv => (hZZ v hv).2.2.mono fun y hy hyZ =>
      ⟨⟨hoffCores ▸ hyZ.1.1, show F'.disc y = 1 by rw [hy]; exact hyZ.1.2⟩, hyZ.2⟩
    obtain ⟨v, hv, hvU, hvZ⟩ := (isPreconnected_connectedComponentIn (F := Z) (x := x)) U Z'ᶜ
      isOpen_setOfPred_eventually_nhds hclosed.isOpen_compl
      (fun v _ => (em (v ∈ Z')).imp (hmem v) id)
      ⟨x, mem_connectedComponentIn (hZZ x hx).1, hmem x hx⟩ ⟨w, hw, hwZ⟩
    exact hvZ (Eventually.self_of_nhds (hvU : ∀ᶠ y in 𝓝 v, y ∈ Z → y ∈ Z')
      (connectedComponentIn_subset _ _ hv))
  have hceq : ∀ x ∈ Z', connectedComponentIn Z' x = connectedComponentIn Z x := fun x hx =>
    (connectedComponentIn_mono x fun y hy => (hZZ y hy).1).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hZZ x hx).1) (hcomp x hx))
  refine ⟨F', ⟨e, he⟩, ?_, fun heq => ?_, ?_, fun x hx => ⟨(hZZ x hx).1, (hZZ x hx).2.1⟩,
    ⟨?_, fun hsub => ?_⟩, fun x hx => ?_, fun x hx => (hoff x hx).1⟩
  · rcases hcount with hlt | ⟨heq, -⟩
    · exact .single hlt
    · simp only [measure, Prod.mk.injEq] at heq
      obtain ⟨e1, e2, e3, e4, e5, -⟩ := heq
      rw [show F'.leading = F.leading by
        simp only [leading, Prod.mk.injEq]; exact ⟨e1, e2, e3, e4, e5⟩]
  · refine hcount.elim (fun hlt => ?_)
      fun hn => hn.2 φ hφ.contMDiff.continuous hφ.norm_eq_one
    rw [heq] at hlt
    simp [LeadingLT, leading, Prod.lex_def, not_coreFamilyLT_self] at hlt
  · refine ⟨fun i x h0 hx => hpos.off_cores (e i) x h0 ((he i).1 ▸ hx), fun x hx h1 => ?_,
      fun x hx h0 h1 => ?_, fun x hx hs h1 => hpos.off_sutures x (hZZ x ⟨hx, h1⟩).1.1 hs h1,
      fun x hx h1 => ?_⟩
    · obtain ⟨⟨hxd, -⟩, -, hev⟩ := hZZ x ⟨hx, h1⟩
      rw [Filter.EventuallyEq.mfderiv_eq
        (hev.mono fun y hy => by simp only [hy] : (fun y => ((φ y).im, (F'.disc y).im)) =ᶠ[𝓝 x]
          fun y => ((φ y).im, (F.disc y).im))]
      exact hpos.transverse x hxd h1
    · obtain ⟨⟨hxd, -⟩, -, hev⟩ := hZZ x ⟨hx, h1⟩
      rw [Filter.EventuallyEq.mfderiv_eq (hev.mono fun y hy => by simp only [hy] :
        (fun y => (P.height y, (φ y).im, (F'.disc y).im)) =ᶠ[𝓝 x]
          fun y => (P.height y, (φ y).im, (F.disc y).im))]
      exact hpos.transverse_edge x hxd h0 h1
    · rw [show connectedComponentIn (discSet P F'.core F'.disc ∩ φ ⁻¹' {1}) x = _ from
        hceq x ⟨hx, h1⟩]
      exact hpos.arcs x (hZZ x ⟨hx, h1⟩).1.1 h1
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, (hZZ x hx).1, (hceq x hx).symm⟩
  · obtain ⟨x, hxB, hxG⟩ := h.arcs_nonempty
    have hxZ : x ∈ Z := ⟨hDd (h.subset_disc hxB), hG x hxG⟩
    obtain ⟨w, hw, hwe⟩ := hsub ⟨x, hxZ, rfl⟩
    exact (hZZ x (connectedComponentIn_subset _ _ (hwe ▸ mem_connectedComponentIn hxZ))).2.1
      (.inr hxG)
  · by_cases hxW : x ∈ W
    · exact (hzero x hx).imp (fun hlt => ⟨hxW, hlt⟩) id
    · obtain ⟨hd, hm⟩ := (hoff x hxW).1.1 hx
      exact .inr ⟨hd, fun h' => h'.elim hm fun hG => hxW (hGW hG), (hoff x hxW).2 hx⟩

/-- A rerouting along the sheet that misses the compact set `K`, with `T` some of the arcs in it. -/
theorem IsReroute.exists_transversal (h : F.IsReroute b s D B G X) (hφ : P.IsSheet φ)
    (hpos : F.IsTransversal φ) (hb : ∀ x, φ x = 1 → b x = 0) (hG : ∀ x ∈ G, φ x = 1)
    {K T : Set N} (hKc : IsCompact K) (hK : Disjoint K (D \ B ∪ G)) (hTK : T ⊆ K)
    (hTc : IsClosed T) (hD : IsPreconnected (D \ B)) {S : Set N} {z : N} (hS : IsPreconnected S)
    (hST : S ⊆ discSet P F.core F.disc \ T) (hzS : z ∈ S) (hz : z ∈ D \ B)
    (harcs : B ∩ G ⊆ closure S) :
    ∃ F' : Frame O P,
      (∃ e : Fin F'.card ≃ Fin F.card, ∀ i, F'.core i = F.core (e i) ∧
        F'.label i = F.label (e i)) ∧
      Relation.ReflGen (LeadingLT O) F'.leading F.leading ∧
      (F'.leading = F.leading → F'.IsNullOffBands φ → F.IsNullOffBands φ) ∧
      F'.IsTransversal φ ∧
      discSet P F'.core F'.disc ∩ φ ⁻¹' {1} ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1} ∧
      connectedComponentIn (discSet P F'.core F'.disc ∩ φ ⁻¹' {1}) ''
          (discSet P F'.core F'.disc ∩ φ ⁻¹' {1}) ⊂
        connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) ''
          (discSet P F.core F.disc ∩ φ ⁻¹' {1}) ∧
      F.AgreesNear F' K ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ F'.body T ∩ (P.sutures ∪ V) ⊆ F.body T := by
  have hDd := F.subset_discSet h.mem_discs
  have hDT : D \ B ⊆ discSet P F.core F.disc \ T := fun x hx =>
    ⟨hDd hx.1, fun hxT => disjoint_left.1 hK (hTK hxT) (.inl hx)⟩
  set Y₀ := connectedComponentIn (discSet P F.core F.disc \ T) z with hY₀
  have hDY : D \ B ⊆ Y₀ := hD.subset_connectedComponentIn hz hDT
  have hGY : G ∩ discSet P F.core F.disc ⊆ Y₀ := fun x hx => by
    have hxB := h.inter_discSet hx
    refine (hS.subset_closure (subset_union_left.trans Subset.rfl) (union_subset subset_closure
      (singleton_subset_iff.2 (harcs ⟨hxB, hx.1⟩)))).subset_connectedComponentIn (.inl hzS) ?_
        (.inr rfl)
    rintro w (hw | rfl)
    exacts [hST hw, ⟨hx.2, fun hwT => disjoint_left.1 hK (hTK hwT) (.inr hx.1)⟩]
  -- the patches are kept off all that matters
  have hrest : IsCompact (discSet P F.core F.disc \ Y₀) := by
    refine F.isCompact_discSet.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_)
      sdiff_subset
    have hxd : x ∈ discSet P F.core F.disc :=
      closure_minimal sdiff_subset F.isCompact_discSet.isClosed hx
    refine ⟨hxd, fun hxY => ?_⟩
    obtain ⟨w, ⟨hwd, hwY⟩, hw⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (eventually_mem_component_discSet hTc z
        (connectedComponentIn_subset _ _ hxY))).exists
    exact hwY ((hw hwd).2 hxY)
  set C := ⋃ i, {x | 0 ≤ P.height x} ∩ {x | 0 ≤ F.core i x}
  have hCc : IsCompact C := isCompact_iUnion fun i =>
    P.isCompact_side.inter_right (isClosed_le continuous_const (F.continuous_core i))
  have hbad : IsCompact (K ∪ P.sutures ∪ C ∪ (discSet P F.core F.disc \ Y₀)) :=
    ((hKc.union P.isCompact_sutures).union hCc).union hrest
  have hGbad : Disjoint G (K ∪ P.sutures ∪ C ∪ (discSet P F.core F.disc \ Y₀)) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    rcases hx' with ((hxK | hxs) | hxC) | ⟨hxd, hxY⟩
    · exact disjoint_left.1 hK hxK (.inr hx)
    · exact disjoint_left.1 h.disjoint_moved_sutures (.inr hx) hxs
    · obtain ⟨i, -, hi⟩ := mem_iUnion.1 hxC
      exact (h.core_neg x (.inr hx) i).not_ge hi
    · exact hxY (hGY ⟨hx, hxd⟩)
  obtain ⟨W, V, hW, hV, hGW, hbadV, hWV⟩ :=
    SeparatedNhds.of_isCompact_isCompact h.isCompact_patches hbad hGbad
  obtain ⟨F', ⟨e, he⟩, hlead, hnull, hpos', hcross, harc, -, hoff⟩ :=
    h.exists_transversal_of_nhds hφ hpos hb hG hW hGW
  refine ⟨F', ⟨e, he⟩, hlead, hnull, hpos', fun x hx => (hcross hx).1, harc,
    ⟨⟨e, fun i => ⟨by rw [(he i).1], by rw [(he i).1], (he i).2⟩⟩, fun x hx => ?_⟩,
    V, hV, fun x hx => hbadV (.inl (.inl (.inl hx))), ?_⟩
  · filter_upwards [hV.mem_nhds (hbadV (.inl (.inl (.inl hx)))),
      h.isClosed_moved.isOpen_compl.mem_nhds (disjoint_left.1 hK hx)] with y hyV hy
    rw [hoff y fun hyW => disjoint_left.1 hWV hyW hyV]
    exact ⟨And.left, fun hd => ⟨hd, fun hy' => hy (.inl hy')⟩⟩
  -- what reaches a core
  rintro x ⟨⟨⟨hxd, hxT⟩, i, c, hc, hc0⟩, hx'⟩
  have hout : ∀ y, y ∈ P.sutures ∪ V → y ∉ W := fun y hy hyW => disjoint_left.1 hWV hyW
    (hy.elim (fun hys => hbadV (.inl (.inl (.inr hys)))) id)
  obtain ⟨hcd', hcT⟩ := connectedComponentIn_subset _ _ hc
  have hcW : c ∉ W := fun hcW => disjoint_left.1 hWV hcW (hbadV (.inl (.inr (mem_iUnion.2
    ⟨e i, hcd'.1.1, show 0 ≤ F.core (e i) c from ((he i).1 ▸ hc0).ge⟩))))
  have hxd₀ := ((hoff x (hout x hx')).1 hxd).1
  have hcd₀ := ((hoff c hcW).1 hcd').1
  -- a component other than that of what goes is a component of the new discs
  have hother : ∀ y ∈ discSet P F.core F.disc \ T, y ∉ Y₀ → y ∈ discSet P F'.core F'.disc →
      connectedComponentIn (discSet P F'.core F'.disc \ T) y ⊆
        connectedComponentIn (discSet P F.core F.disc \ T) y := by
    intro y hy hyY hy' w hw
    set Y := connectedComponentIn (discSet P F.core F.disc \ T) y
    have hYV : Y ⊆ V := fun v hv => hbadV (.inr ⟨(connectedComponentIn_subset _ _ hv).1, fun hvY =>
      hyY (by
        rw [hY₀, connectedComponentIn_eq hvY, ← connectedComponentIn_eq hv]
        exact mem_connectedComponentIn hy)⟩)
    by_contra hwY
    let U := {v | ∀ᶠ u in 𝓝 v, u ∈ discSet P F'.core F'.disc \ T → u ∈ Y}
    have hU : ∀ v ∈ Y, v ∈ U := fun v hv => by
      filter_upwards [hV.mem_nhds (hYV hv), eventually_mem_component_discSet hTc y
        (connectedComponentIn_subset _ _ hv)] with u huV hu hu'
      exact (hu ((hoff u fun huW => disjoint_left.1 hWV huW huV).1 hu'.1).1).2 hv
    have hcl : ∀ v ∈ discSet P F'.core F'.disc \ T, v ∈ closure Y → v ∈ Y := fun v hv hvc => by
      have hvW : v ∉ W := fun hvW => by
        obtain ⟨u, huW, huY⟩ := mem_closure_iff.1 hvc W hW hvW
        exact disjoint_left.1 hWV huW (hYV huY)
      obtain ⟨u, huY, hu⟩ := ((mem_closure_iff_frequently.1 hvc).and_eventually
        (eventually_mem_component_discSet hTc y ⟨((hoff v hvW).1 hv.1).1, hv.2⟩)).exists
      exact (hu (connectedComponentIn_subset _ _ huY).1).1 huY
    obtain ⟨v, hv, hvU, hvY⟩ := isPreconnected_connectedComponentIn
      (F := discSet P F'.core F'.disc \ T) (x := y) U (closure Y)ᶜ isOpen_setOfPred_eventually_nhds
      isClosed_closure.isOpen_compl
      (fun v hv => (em (v ∈ closure Y)).imp
        (fun hvc => hU v (hcl v (connectedComponentIn_subset _ _ hv) hvc)) id)
      ⟨y, mem_connectedComponentIn ⟨hy', hy.2⟩, hU y (mem_connectedComponentIn hy)⟩
      ⟨w, hw, fun hwc => hwY (hcl w (connectedComponentIn_subset _ _ hw) hwc)⟩
    exact hvY (subset_closure (Eventually.self_of_nhds
      (hvU : ∀ᶠ u in 𝓝 v, u ∈ discSet P F'.core F'.disc \ T → u ∈ Y)
      (connectedComponentIn_subset _ _ hv)))
  refine ⟨⟨hxd₀, hxT⟩, e i, c, ?_, (he i).1 ▸ hc0⟩
  by_cases hxY : x ∈ Y₀
  · by_cases hcY : c ∈ Y₀
    · rw [hY₀] at hxY hcY
      rwa [← connectedComponentIn_eq hxY]
    · have hcx : x ∈ connectedComponentIn (discSet P F'.core F'.disc \ T) c := by
        rw [← connectedComponentIn_eq hc]
        exact mem_connectedComponentIn ⟨hxd, hxT⟩
      have := hother c ⟨hcd₀, hcT⟩ hcY hcd' hcx
      rw [← connectedComponentIn_eq this]
      exact mem_connectedComponentIn ⟨hcd₀, hcT⟩
  · exact hother x ⟨hxd₀, hxT⟩ hxY hxd hc

end Canon.Sutured.Frame

end
