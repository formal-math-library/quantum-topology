import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Minimal
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.OuterParts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Basic

/-!
# A negative piece gives a rerouting

If a frame transversal to a sheet is not in position, some pocket meets no disc. The groups of
its patches that meet neither sutures nor cores bound parts of the piece beyond it, which are swept
along with the pocket. The other patches take the place of the piece and of the other groups.

## Main results

* `Canon.Sutured.Frame.IsTransversal.exists_reroute`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N] in
/-- A surjective differential stays so followed by a surjective linear map. -/
private theorem surjective_scale {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {G : N → V} {x : N} (L : V →L[ℝ] V')
    (hL : Surjective L) (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G x)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V') (fun y => L (G y)) x) := by
  rw [show (fun y => L (G y)) = L ∘ G from rfl,
    (L.hasFDerivAt.hasMFDerivAt.comp x hG.hasMFDerivAt).mfderiv]
  exact hL.comp hs

namespace Frame.IsPocket

variable {z : N} {s σ : ℝ} {R : Set N} {n : ℕ} {arc part : Fin n → Set N}
  (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
  (hd : Disjoint R (discSet P F.core F.disc)) (A : F.HasOuterParts φ z arc part)
include h hφ hpos hd A

/-- Groups that meet are groups of one patch. -/
private theorem patch_eq {x x' y : N} (hy : y ∈ patchGroup φ R arc part x)
    (hy' : y ∈ patchGroup φ R arc part x') :
    connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x =
      connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x' := by
  have key : ∀ {a b : N} {j : Fin n}, arc j ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) a →
      ∀ {v}, v ∈ arc j → v ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) b →
      connectedComponentIn (closure R ∩ φ ⁻¹' {1}) a =
        connectedComponentIn (closure R ∩ φ ⁻¹' {1}) b := fun hja _ hv hvb =>
    (connectedComponentIn_eq (hja hv)).trans (connectedComponentIn_eq hvb).symm
  rcases hy with hy | hy
  · rcases hy' with hy' | hy'
    · exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm
    · obtain ⟨j, hjC, hj⟩ := mem_iUnion₂.1 hy'
      exact (key hjC (h.part_inter_patches hφ hpos hd A j
        ⟨hj, connectedComponentIn_subset _ _ hy⟩) hy).symm
  · obtain ⟨j, hjC, hj⟩ := mem_iUnion₂.1 hy
    rcases hy' with hy' | hy'
    · exact key hjC (h.part_inter_patches hφ hpos hd A j
        ⟨hj, connectedComponentIn_subset _ _ hy'⟩) hy'
    · obtain ⟨k, hkC, hk⟩ := mem_iUnion₂.1 hy'
      obtain rfl : j = k := by_contra fun e => disjoint_left.1 (A.disjoint e) hj hk
      obtain ⟨a, ha⟩ := (A.isConnected_arc j).nonempty
      exact key hjC ha (hkC ha)

/-- The groups without sutures and cores bound parts of the piece that together are closed, off
the sutures, away from the pocket and the other parts of the disc, and on one side of each of
these groups. -/
private theorem exists_sweep (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) {e : N → ℝ} (he : Continuous e)
    (heA : ∀ x ∈ discSet P F.core F.disc, e =ᶠ[𝓝 x] fun y => s * (F.disc y).im)
    (hepos : ∀ x ∈ closure R ∩ φ ⁻¹' {1}, x ∉ closure (F.openPiece φ z) → 0 < e x)
    {Tr : Set N}
    (hTr : ∀ x, x ∈ Tr ↔ x ∈ closure R ∩ φ ⁻¹' {1} ∧
      (∀ i, Disjoint (patchGroup φ R arc part x) {y | F.core i y = 0}) ∧
        Disjoint (patchGroup φ R arc part x) P.sutures) :
    ∃ V : Set N, IsClosed V ∧ V ⊆ P.side ∧ Disjoint V P.sutures ∧
      (∀ x ∈ Tr, patchGroup φ R arc part x ⊆ V) ∧
      (∀ y ∈ V ∩ closure R, ∃ x ∈ Tr, y ∈ patchGroup φ R arc part x) ∧
      (∀ j, Disjoint (arc j) Tr → Disjoint (part j) V) ∧
      (∀ y ∈ V, (∀ x ∈ Tr, y ∉ patchGroup φ R arc part x) →
        ∀ᶠ v in 𝓝 y, 0 ≤ P.height v → v ∈ V) ∧
      ∀ x ∈ Tr, ∀ y ∈ patchGroup φ R arc part x, ∀ᶠ v in 𝓝 y, 0 ≤ P.height v →
        v ∉ patchGroup φ R arc part x → (v ∈ V ↔ 0 < e v ∧ v ∉ closure R) := by
  classical
  set Gall := closure R ∩ φ ⁻¹' {1}
  set C : N → Set N := fun x => connectedComponentIn Gall x
  have hGc : IsCompact Gall := h.isCompact_patches hφ
  have hfin : (C '' Tr).Finite := by
    obtain ⟨t, -, ht⟩ := hGc.elim_nhds_subcover (fun x => interior {v | v ∈ Gall → v ∈ C x})
      fun x hx => mem_interior_iff_mem_nhds.2
        (h.eventually_mem_patch hφ hpos (mem_connectedComponentIn hx)) |>
        fun h' => isOpen_interior.mem_nhds h'
    refine (t.finite_toSet.image C).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht ((hTr y).1 hy).1)
    exact ⟨x, hx, connectedComponentIn_eq (interior_subset hyx ((hTr y).1 hy).1)⟩
  have : Finite (C '' Tr) := hfin.to_subtype
  choose r hr hrC using fun c : C '' Tr => c.2
  choose W hWc hWs hTW hWsut _ hWK hWR hWA hWloc using fun c : C '' Tr =>
    h.exists_groupSide hφ hpos hd A hN hP hne hE hm hinc he heA hepos ((hTr _).1 (hr c)).1
      ((hTr _).1 (hr c)).2.1 ((hTr _).1 (hr c)).2.2
  have hrep : ∀ {x}, x ∈ Tr → ∃ c, C (r c) = C x := fun {x} hx =>
    ⟨⟨C x, mem_image_of_mem C hx⟩, hrC _⟩
  have hgroup : ∀ {x x'}, C x = C x' →
      patchGroup φ R arc part x = patchGroup φ R arc part x' := fun {x x'} hxx => by
    simp only [patchGroup]
    rw [show connectedComponentIn Gall x = connectedComponentIn Gall x' from hxx]
  -- outside its group each part keeps off the closure of the pocket and the other parts
  have hclR : ∀ c, W c ∩ closure R ⊆ patchGroup φ R arc part (r c) := fun c y hy => by
    by_contra hyT
    obtain ⟨v, hv, hvR⟩ := mem_closure_iff_nhds.1 hy.2 _ (hWloc c y (hWs c hy.1) hyT)
    exact disjoint_left.1 (hWR c)
      ((hv (Piece.pos_of_mem_openCut (h.subset hvR).1).le).2 hy.1) hvR
  have hparts : ∀ c j, ¬ arc j ⊆ C (r c) → Disjoint (part j) (W c) := fun c j hj => by
    have hjT : Disjoint (part j) (patchGroup φ R arc part (r c)) :=
        disjoint_left.2 fun v hv hvT => by
      rcases hvT with hvC | hvC
      · exact hj (h.arc_subset_patch hφ A (h.part_inter_patches hφ hpos hd A j
          ⟨hv, connectedComponentIn_subset _ _ hvC⟩) hvC)
      · obtain ⟨i, hiC, hi⟩ := mem_iUnion₂.1 hvC
        exact disjoint_left.1 (A.disjoint (show j ≠ i from fun e => hj (e ▸ hiC))) hv hi
    refine disjoint_left.2 fun v hv hvW => ?_
    obtain ⟨a, ha⟩ := (A.isConnected_arc j).nonempty
    have hloc : ∀ u ∈ part j, u ∈ W c → u ∈ interior {w | 0 ≤ P.height w → w ∈ W c} :=
      fun u hu huW => mem_interior_iff_mem_nhds.2 <|
        (hWloc c u (hWs c huW) fun hT => disjoint_left.1 hjT hu hT).mono
          fun w hw hw0 => (hw hw0).2 huW
    obtain ⟨u, hu, hu1, hu2⟩ := A.isPreconnected_part j _ _ isOpen_interior
      (hWc c).isOpen_compl (fun u hu => (em (u ∈ W c)).imp (hloc u hu) id)
      ⟨v, hv, hloc v hv hvW⟩ ⟨a, A.arc_subset_part j ha, fun haW =>
        disjoint_left.1 hjT (A.arc_subset_part j ha)
          (hclR c ⟨haW, (h.arc_subset_patches hφ A j ha).1⟩)⟩
    exact hu2 (interior_subset hu1 (A.part_subset_discSet j hu).1.1)
  -- so no other part comes to a group
  have honly : ∀ c c' y, y ∈ patchGroup φ R arc part (r c) → y ∈ W c' → c = c' := by
    intro c c' y hy hyW
    have heq : ∀ {c c' : C '' Tr}, C (r c) = C (r c') → c = c' := fun {c c'} e =>
      Subtype.ext ((hrC c).symm.trans (e.trans (hrC c')))
    by_cases hyR : y ∈ closure R
    · exact heq (h.patch_eq hφ hpos hd A hy (hclR c' ⟨hyW, hyR⟩))
    · obtain ⟨j, hjC, hj⟩ := mem_iUnion₂.1
        (hy.resolve_left fun hyC => hyR (connectedComponentIn_subset _ _ hyC).1)
      by_contra hcc
      refine disjoint_left.1 (hparts c' j fun hjC' => hcc (heq ?_)) hj hyW
      obtain ⟨a, ha⟩ := (A.isConnected_arc j).nonempty
      exact (connectedComponentIn_eq (hjC ha)).trans (connectedComponentIn_eq (hjC' ha)).symm
  refine ⟨⋃ c, W c, isClosed_iUnion_of_finite hWc, iUnion_subset hWs,
    disjoint_iUnion_left.2 hWsut, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hrep hx
    exact (hgroup hc).ge.trans ((hTW c).trans (subset_iUnion W c))
  · rintro y ⟨hy, hyR⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 hy
    exact ⟨r c, hr c, hclR c ⟨hc, hyR⟩⟩
  · refine fun j hj => disjoint_iUnion_right.2 fun c => hparts c j fun hjC => ?_
    obtain ⟨a, ha⟩ := (A.isConnected_arc j).nonempty
    have hCa : C a = C (r c) := (connectedComponentIn_eq (hjC ha)).symm
    refine disjoint_left.1 hj ha ((hTr a).2 ⟨h.arc_subset_patches hφ A j ha, ?_⟩)
    rw [hgroup hCa]
    exact ((hTr _).1 (hr c)).2
  · intro y hy hyT
    obtain ⟨c, hc⟩ := mem_iUnion.1 hy
    exact (hWloc c y (hWs c hc) (hyT _ (hr c))).mono fun v hv hv0 =>
      mem_iUnion_of_mem c ((hv hv0).2 hc)
  · intro x hx y hy
    obtain ⟨c, hc⟩ := hrep hx
    rw [← hgroup hc] at hy ⊢
    have hoth : ∀ᶠ v in 𝓝 y, ∀ c', c' ≠ c → v ∉ W c' := eventually_all.2 fun c' => by
      by_cases hcc : c' = c
      · exact Eventually.of_forall fun v h' => absurd hcc h'
      · filter_upwards [(hWc c').isOpen_compl.mem_nhds
          fun hyW => hcc (honly c c' y hy hyW).symm] with v hv _
        exact hv
    filter_upwards [hWA c y hy, hoth] with v hv hvo hv0 hvn
    rw [mem_iUnion, ← hv hv0 hvn]
    exact ⟨fun ⟨c', hc'⟩ => by_contra fun hn => hvo c' (fun e => hn (e ▸ hc')) hc',
      fun h' => ⟨c, h'⟩⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  h hφ hpos hd in
/-- What goes of the disc is the closure of the piece and the parts at `S`, without the other
arcs. -/
private theorem disc_sdiff_eq (S : Finset (Fin n)) :
    connectedComponentIn (discSet P F.core F.disc) z \ ⋃ j ∈ (S : Set (Fin n))ᶜ, part j =
      (closure (F.openPiece φ z) ∪ ⋃ j ∈ S, part j) \ ⋃ j ∈ (S : Set (Fin n))ᶜ, arc j := by
  ext y
  constructor
  · rintro ⟨hyD, hyB⟩
    refine ⟨(A.disc_eq.le hyD).imp id fun hy => ?_, fun hy => hyB ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      exact mem_biUnion
        (by_contra fun hjS => hyB (mem_biUnion (show j ∈ (S : Set _)ᶜ from hjS) hj)) hj
    · obtain ⟨j, hjS, hj⟩ := mem_iUnion₂.1 hy
      exact mem_biUnion hjS (A.arc_subset_part j hj)
  · rintro ⟨hy, hya⟩
    have hyD : y ∈ connectedComponentIn (discSet P F.core F.disc) z :=
        A.disc_eq.ge (hy.imp id fun h' => by
      obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 h'
      exact mem_iUnion_of_mem j hj)
    refine ⟨hyD, fun hyB => ?_⟩
    obtain ⟨j, hjS, hj⟩ := mem_iUnion₂.1 hyB
    rcases hy with hy | hy
    · exact hya (mem_biUnion hjS ((A.part_inter j).le ⟨hj, hy⟩))
    · obtain ⟨k, hkS, hk⟩ := mem_iUnion₂.1 hy
      exact disjoint_left.1 (A.disjoint (show j ≠ k from fun e => hjS (e ▸ hkS))) hj hk

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  hφ hpos hd in
/-- What goes is connected. -/
private theorem isPreconnected_disc_sdiff (S : Finset (Fin n)) :
    IsPreconnected ((closure (F.openPiece φ z) ∪ ⋃ j ∈ S, part j) \
      ⋃ j ∈ (S : Set (Fin n))ᶜ, arc j) := by
  set K := F.openPiece φ z
  have hK0 : IsPreconnected (closure K \ ⋃ j ∈ (S : Set (Fin n))ᶜ, arc j) :=
    (F.isPreconnected_openPiece φ z).subset_closure (fun y hy => ⟨subset_closure hy, fun hy' => by
      obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hy'
      exact Piece.ne_one_of_mem_openCut (F.openPiece_subset φ z hy).2 (A.eq_one_of_mem_arc hj)⟩)
      sdiff_subset
  have hoff : ∀ j ∈ S, Disjoint (part j) (⋃ k ∈ (S : Set (Fin n))ᶜ, arc k) := fun j hj =>
    disjoint_left.2 fun v hv hv' => by
      obtain ⟨k, hk, hka⟩ := mem_iUnion₂.1 hv'
      exact disjoint_left.1 (A.disjoint (show j ≠ k from fun e => hk (e ▸ hj))) hv
        (A.arc_subset_part k hka)
  refine isPreconnected_of_forall z fun y hy => ?_
  have hz0 : z ∈ closure K \ ⋃ j ∈ (S : Set (Fin n))ᶜ, arc j :=
    ⟨subset_closure (mem_openPiece h.mem), fun hz => by
      obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hz
      exact Piece.ne_one_of_mem_openCut h.mem.2 (A.eq_one_of_mem_arc hj)⟩
  rcases hy.1 with hyK | hyS
  · exact ⟨_, sdiff_subset_sdiff_left subset_union_left, hz0, ⟨hyK, hy.2⟩, hK0⟩
  · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyS
    obtain ⟨a, ha⟩ := (A.isConnected_arc j).nonempty
    refine ⟨_ ∪ part j, union_subset (sdiff_subset_sdiff_left subset_union_left)
      fun v hv => ⟨.inr (mem_biUnion hj hv), disjoint_left.1 (hoff j hj) hv⟩,
      .inl hz0, .inr hyj, hK0.union a ⟨A.arc_subset_closure j ha,
        disjoint_left.1 (hoff j hj) (A.arc_subset_part j ha)⟩ (A.arc_subset_part j ha)
        (A.isPreconnected_part j)⟩

omit [SigmaCompactSpace N] [SimplyConnectedSpace N] hd A in
/-- Near a point of the piece off the sheet the closure of the pocket is one side of the disc. -/
private theorem eventually_mem_closure_side {x : N} (hxS : x ∈ discSet P F.core F.disc)
    (hxK : x ∈ closure (F.openPiece φ z)) (hx1 : φ x ≠ 1) :
    ∀ᶠ y in 𝓝 x, 0 ≤ P.height y → (y ∈ closure R ↔ 0 ≤ s * (F.disc y).im) := by
  set K := F.openPiece φ z
  have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
  have hφc := hφ.contMDiff.continuous
  rcases (show 0 ≤ P.height x from hxS.1.1).eq_or_lt with h0 | h0
  · filter_upwards [h.eventually_mem_closure_edge_piece hφ hpos hxK h0.symm hx1]
      with y hy hy0
    exact hy.trans ⟨fun h' => h'.2, fun h' => ⟨hy0, h'⟩⟩
  · have hxU := Piece.mem_openCut h0 hx1
    have hxK' : x ∈ K := closure_openPiece_inter ⟨hxK, hxU⟩
    filter_upwards [(h.eventually_near hφc hxK').eventually_nhds,
      eventually_mem_openPiece hφc hxK' h.core_free] with y hy hyK _
    refine ⟨fun hyR => not_lt.1 fun hlt => ?_, fun hle => ?_⟩
    · obtain ⟨v, ⟨hv, hv'⟩, hvR⟩ := mem_closure_iff_nhds.1 hyR _ (hy.and
        ((continuous_const.mul (Complex.continuous_im.comp F.contMDiff.continuous)
          ).continuousAt.eventually_lt_const hlt))
      exact lt_asymm (hv.1 hvR) hv'
    · rcases hle.lt_or_eq with hlt | heq
      · exact subset_closure (hy.self_of_nhds.2 hlt)
      · exact h.closure_piece_subset hφ
          (subset_closure (hyK.2 ((mul_eq_zero.1 heq.symm).resolve_left hs)))

/-- A component of patches that are a union of whole patches, with the parts at their arcs, is a
group. -/
private theorem connectedComponentIn_eq_group (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) {G B : Set N}
    (hGc : IsClosed G) (hG : G ⊆ closure R ∩ φ ⁻¹' {1})
    (hsat : ∀ a ∈ G, connectedComponentIn (closure R ∩ φ ⁻¹' {1}) a ⊆ G)
    (hB : ∀ {y}, y ∈ B ↔ ∃ j, arc j ⊆ G ∧ y ∈ part j) {x : N} (hx : x ∈ B ∪ G) :
    ∃ a ∈ G, connectedComponentIn (B ∪ G) x = patchGroup φ R arc part a := by
  set Gall := closure R ∩ φ ⁻¹' {1}
  obtain ⟨a, haG, hxa⟩ : ∃ a ∈ G, x ∈ patchGroup φ R arc part a := by
    rcases hx with hx | hx
    · obtain ⟨j, hjS, hj⟩ := hB.1 hx
      obtain ⟨a, ha⟩ := (A.isConnected_arc j).nonempty
      exact ⟨a, hjS ha, .inr (mem_biUnion (h.arc_subset_patch hφ A ha
        (mem_connectedComponentIn (h.arc_subset_patches hφ A j ha))) hj)⟩
    · exact ⟨x, hx, .inl (mem_connectedComponentIn (hG hx))⟩
  set T := patchGroup φ R arc part a
  set C := connectedComponentIn Gall a
  have hCG : C ⊆ G := hsat a haG
  have hTBG : T ⊆ B ∪ G := fun v hv => hv.elim (fun h' => .inr (hCG h')) fun h' => by
    obtain ⟨j, hjC, hj⟩ := mem_iUnion₂.1 h'
    exact .inl (hB.2 ⟨j, hjC.trans hCG, hj⟩)
  obtain ⟨f, hf, hfi, -⟩ := h.exists_groupDisc hφ hpos hd A hm hinc (hG haG)
  refine ⟨a, haG, Subset.antisymm ?_
    ((hfi ▸ hf.isPreconnected_image).subset_connectedComponentIn hxa hTBG)⟩
  set rest := (G \ C) ∪ ⋃ j ∈ {j | arc j ⊆ G ∧ ¬ arc j ⊆ C}, part j
  have hrest : IsClosed rest := by
    refine (isClosed_of_closure_subset fun v hv => ?_).union
      ((toFinite _).isClosed_biUnion fun j _ => (A.isCompact_part j).isClosed)
    refine ⟨hGc.closure_subset (closure_mono sdiff_subset hv), fun hvC => ?_⟩
    obtain ⟨w, hw, hwG⟩ := mem_closure_iff_nhds.1 hv _ (h.eventually_mem_patch hφ hpos hvC)
    exact hwG.2 (hw (hG hwG.1))
  have hdis : Disjoint T rest := disjoint_left.2 fun v hvT hvr => by
    rcases hvr with ⟨hvG, hvC⟩ | hvp
    · refine hvC ?_
      show v ∈ connectedComponentIn Gall a
      rw [h.patch_eq hφ hpos hd A hvT (.inl (mem_connectedComponentIn (hG hvG)))]
      exact mem_connectedComponentIn (hG hvG)
    · obtain ⟨j, ⟨-, hjC⟩, hj⟩ := mem_iUnion₂.1 hvp
      obtain ⟨b, hb⟩ := (A.isConnected_arc j).nonempty
      refine hjC (h.arc_subset_patch hφ A hb (x := a) ?_)
      rw [h.patch_eq hφ hpos hd A hvT (.inr (mem_biUnion (h.arc_subset_patch hφ A hb
        (mem_connectedComponentIn (h.arc_subset_patches hφ A j hb))) hj))]
      exact mem_connectedComponentIn (h.arc_subset_patches hφ A j hb)
  refine fun v hv => by_contra fun hvT => ?_
  have hcover : B ∪ G ⊆ T ∪ rest := fun w hw => by
    rcases hw with hw | hw
    · obtain ⟨j, hjS, hj⟩ := hB.1 hw
      by_cases hjC : arc j ⊆ C
      exacts [.inl (.inr (mem_biUnion hjC hj)),
        .inr (.inr (mem_biUnion ⟨hjS, hjC⟩ hj))]
    · by_cases hwC : w ∈ C
      exacts [.inl (.inl hwC), .inr (.inl ⟨hw, hwC⟩)]
  obtain ⟨w, -, hwT, hwr⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn T
    rest (show IsClosed (patchGroup φ R arc part a) from hfi ▸ hf.isCompact_image.isClosed)
    hrest
    ((connectedComponentIn_subset _ _).trans hcover) ⟨x, mem_connectedComponentIn hx, hxa⟩
    ⟨v, hv, (hcover (connectedComponentIn_subset _ _ hv)).resolve_left hvT⟩
  exact disjoint_left.1 hdis hwT hwr

/-- A pocket without discs gives a rerouting of the disc of its piece. -/
theorem exists_reroute (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (hsimple : ∀ S : Finset (Fin n), (∀ j ∈ S, ∀ x ∈ part j, ∀ i, F.core i x < 0) →
      SimplyConnectedSpace ↥(((closure (F.openPiece φ z) ∪ ⋃ j ∈ S, part j) \
        ⋃ j ∈ (S : Set (Fin n))ᶜ, arc j) ∩ {x | 0 < P.height x})) :
    ∃ D B G X, F.IsReroute (fun y => σ * (φ y).im) s D B G X ∧ (∀ x ∈ G, φ x = 1) ∧
      IsPreconnected (D \ B) ∧ z ∈ D \ B ∧ B ∩ G ⊆ closure (F.openPiece φ z) ∧
      G ⊆ closure R ∩ φ ⁻¹' {1} := by
  classical
  have hφc := hφ.contMDiff.continuous
  have hσ : σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
  obtain ⟨e, hec, heA, hepos⟩ := h.exists_constraint hφ hpos
    F.isCompact_discSet.isClosed fun _ hx hxG =>
      h.mem_closure_piece_of_mem_discSet hφ hpos hd hxG.1 hx
  set K := F.openPiece φ z
  set Gall := closure R ∩ φ ⁻¹' {1}
  set D := connectedComponentIn (discSet P F.core F.disc) z
  have hD : D ∈ F.discs := mem_image_of_mem _ h.mem.1
  set Tr : Set N := {x ∈ Gall | (∀ i, Disjoint (patchGroup φ R arc part x) {y | F.core i y = 0}) ∧
    Disjoint (patchGroup φ R arc part x) P.sutures}
  obtain ⟨V, hVc, hVs, hVsut, hTrV, hVR, hVpart, hVloc, hVnear⟩ :=
    h.exists_sweep hφ hpos hd A hN hP hne hE hm hinc hec.continuous heA hepos (Tr := Tr)
      fun x => Iff.rfl
  set G := Gall \ Tr
  have hTrEq : ∀ {x y}, y ∈ connectedComponentIn Gall x → (y ∈ Tr ↔ x ∈ Tr) := fun {x y} hy => by
    have hx : x ∈ Gall := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
    have hxy : patchGroup φ R arc part y = patchGroup φ R arc part x := by
      simp only [patchGroup]
      rw [show connectedComponentIn Gall y = connectedComponentIn Gall x from
        (connectedComponentIn_eq hy).symm]
    simp only [Tr, mem_ofPred_eq, hxy]
    exact ⟨fun h' => ⟨hx, h'.2⟩, fun h' => ⟨connectedComponentIn_subset _ _ hy, h'.2⟩⟩
  have hGloc : ∀ x ∈ Gall, ∀ᶠ y in 𝓝 x, y ∈ Gall → (y ∈ G ↔ x ∈ G) := fun x hx => by
    filter_upwards [h.eventually_mem_patch hφ hpos (mem_connectedComponentIn hx)] with y hy hyG
    simp only [G, Set.mem_sdiff, hyG, hx, true_and, hTrEq (hy hyG)]
  have hGc : IsClosed G := isClosed_of_closure_subset fun x hx => by
    have hxG : x ∈ Gall :=
      closure_minimal (fun y hy => hy.1) (h.isCompact_patches hφ).isClosed hx
    obtain ⟨y, hy, hyG⟩ := mem_closure_iff_nhds.1 hx _ (hGloc x hxG)
    exact (hy hyG.1).1 hyG
  -- the parts that stay
  set S : Finset (Fin n) := Finset.univ.filter fun j => ¬ arc j ⊆ G
  set B := ⋃ j ∈ (S : Set (Fin n))ᶜ, part j
  have hkept : ∀ {j}, j ∈ (S : Set (Fin n))ᶜ ↔ arc j ⊆ G := fun {j} => by simp [S]
  have hgone : ∀ {j}, j ∈ S → ∀ a ∈ arc j, a ∈ Tr := fun {j} hj a ha => by
    by_contra haT
    refine (Finset.mem_filter.1 hj).2 fun b hb =>
      ⟨h.arc_subset_patches hφ A j hb, fun hbT => haT ?_⟩
    exact (hTrEq (h.arc_subset_patch hφ A ha
      (mem_connectedComponentIn (h.arc_subset_patches hφ A j ha)) hb)).1 hbT
  have hgonePart : ∀ {j}, j ∈ S → ∃ x ∈ Tr, part j ⊆ patchGroup φ R arc part x ∧
      arc j ⊆ connectedComponentIn Gall x := fun {j} hj => by
    obtain ⟨a, ha⟩ := (A.isConnected_arc j).nonempty
    have hjC := h.arc_subset_patch hφ A ha
      (mem_connectedComponentIn (h.arc_subset_patches hφ A j ha))
    exact ⟨a, hgone hj a ha, fun v hv => .inr (mem_biUnion hjC hv), hjC⟩
  have hKB : ∀ {y}, y ∈ closure K → (y ∈ B ↔ ∃ j, arc j ⊆ G ∧ y ∈ arc j) := fun {y} hy => by
    simp only [B, mem_iUnion₂, hkept]
    exact ⟨fun ⟨j, hjG, hj⟩ => ⟨j, hjG, (A.part_inter j).le ⟨hj, hy⟩⟩,
      fun ⟨j, hjG, hj⟩ => ⟨j, hjG, A.arc_subset_part j hj⟩⟩
  have hBD : B ⊆ D := iUnion₂_subset fun j _ => A.part_subset j
  have hBc : IsClosed B :=
    (toFinite _).isClosed_biUnion fun j _ => (A.isCompact_part j).isClosed
  have hDB : D \ B = (closure K ∪ ⋃ j ∈ S, part j) \ ⋃ j ∈ (S : Set (Fin n))ᶜ, arc j :=
    disc_sdiff_eq A S
  have hSfree : ∀ j ∈ S, ∀ x ∈ part j, ∀ i, F.core i x < 0 := fun j hj x hx i => by
    obtain ⟨a, ha, hjT, -⟩ := hgonePart hj
    exact lt_of_le_of_ne ((A.part_subset_discSet j hx).1.2 i) fun h0 =>
      disjoint_left.1 (ha.2.1 i) (hjT hx) h0
  have hGside : ∀ x ∈ Gall, 0 ≤ P.height x := fun x hx => closure_minimal
    (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
    (isClosed_le continuous_const P.continuous_height) hx.1
  have hmoved : ∀ x ∈ D \ B, x ∈ closure K ∨ ∃ j ∈ S, x ∈ part j ∧ x ∉ arc j := fun x hx => by
    by_cases hxK : x ∈ closure K
    · exact .inl hxK
    · obtain ⟨j, hjS, hj⟩ := mem_iUnion₂.1 ((hDB.le hx).1.resolve_left hxK)
      exact .inr ⟨j, hjS, hj, fun ha => hxK (A.arc_subset_closure j ha)⟩
  have hGK : ∀ x ∈ G, x ∈ closure K → x ∈ B := fun x hxG hxK => by
    obtain ⟨j, hj, hjC⟩ := h.exists_arc_of_mem_patch hφ A (mem_connectedComponentIn hxG.1) hxK
    refine (hKB hxK).2 ⟨j, fun b hb => ⟨h.arc_subset_patches hφ A j hb, fun hbT => ?_⟩, hj⟩
    exact hxG.2 ((hTrEq (hjC hb)).1 hbT)
  have hBG : ∀ x ∈ B ∩ G, ∃ j, arc j ⊆ G ∧ x ∈ arc j := fun x hx => by
    obtain ⟨j, hjS, hj⟩ := mem_iUnion₂.1 hx.1
    exact ⟨j, hkept.1 hjS, h.part_inter_patches hφ hpos hd A j ⟨hj, hx.2.1⟩⟩
  have hGV : ∀ x ∈ G, x ∉ V := fun x hx hxV => by
    obtain ⟨a, haT, hxa⟩ := hVR x ⟨hxV, hx.1.1⟩
    exact hx.2 ((hTrEq (show x ∈ connectedComponentIn Gall a from by
      rw [← h.patch_eq hφ hpos hd A (.inl (mem_connectedComponentIn hx.1)) hxa]
      exact mem_connectedComponentIn hx.1)).2 haT)
  have hBV : ∀ {j}, arc j ⊆ G → Disjoint (part j) V := fun {j} hj =>
    hVpart j (disjoint_left.2 fun a ha => (hj ha).2)
  have hσv : Continuous fun y => σ * (φ y).im :=
    continuous_const.mul (Complex.continuous_im.comp hφc)
  have hv0 : ∀ {y}, σ * (φ y).im = 0 ↔ (φ y).im = 0 := fun {y} =>
    mul_eq_zero.trans (or_iff_right hσ)
  refine ⟨D, B, G, closure R ∪ V, ?_, fun x hx => hx.1.2, ?_,
    ⟨mem_connectedComponentIn h.mem.1, fun hzB => ?_⟩, fun x hx => ?_, fun x hx => hx.1⟩
  rotate_left
  · rw [hDB]
    exact h.isPreconnected_disc_sdiff A S
  · obtain ⟨j, -, hj⟩ := (hKB (subset_closure (mem_openPiece h.mem))).1 hzB
    exact Piece.ne_one_of_mem_openCut h.mem.2 (A.eq_one_of_mem_arc hj)
  · obtain ⟨j, -, hj⟩ := hBG x hx
    exact A.arc_subset_closure j hj
  -- the fields of the rerouting
  have hdiscG : ∀ x ∈ G, ∀ i, F.core i x < 0 := fun x hx =>
    h.core_neg_of_mem_closure hφ hpos hx.1.1
  have hmd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x := fun hg x => (hg x).mdifferentiableAt (by simp)
  have hd' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  let scale : ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ σ
  have hscale : Surjective scale := fun a => ⟨a / σ, mul_div_cancel₀ a hσ⟩
  have hgroup : ∀ x ∈ B ∪ G, ∃ a ∈ G, connectedComponentIn (B ∪ G) x =
      patchGroup φ R arc part a := fun x hx =>
    h.connectedComponentIn_eq_group hφ hpos hd A hm hinc hGc (fun y hy => hy.1)
      (fun a ha v hv => ⟨connectedComponentIn_subset _ _ hv, fun hT => ha.2 ((hTrEq hv).1 hT)⟩)
      (fun {y} => by simp only [B, mem_iUnion₂, hkept, exists_prop]) hx
  refine
    { mem_discs := hD
      sign_eq := h.sign_eq
      contMDiff := contMDiff_const.mul hφ.contMDiff_im
      subset_disc := hBD
      isClosed_kept := hBc
      core_neg := ?_
      isCompact_patches := (h.isCompact_patches hφ).of_isClosed_subset hGc fun x hx => hx.1
      patches_subset := fun x hx => hGside x hx.1
      inter_discSet := fun x hx =>
        hGK x hx.1 (h.mem_closure_piece_of_mem_discSet hφ hpos hd hx.1.1.1 hx.2)
      eventually_kept := ?_
      eventually_kept_arcs := ?_
      eventually_patches := ?_
      eventually_patches_arcs := ?_
      regular := ?_
      transverse := ?_
      transverse_disc := ?_
      transverse_edge := ?_
      isClosed_swept := isClosed_closure.union hVc
      swept_subset := union_subset (closure_minimal
        (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
        (isClosed_le continuous_const P.continuous_height)) hVs
      subset_swept := ?_
      kept_inter_swept := ?_
      swept_off_sutures := disjoint_union_left.2 ⟨disjoint_left.2 fun y hy hys => by
        simpa [hys.2] using h.sign_pos_of_mem_closure hφ hpos hy hys.1, hVsut⟩
      eventually_swept := ?_
      eventually_swept_disc := ?_
      eventually_swept_patches := ?_
      eventually_swept_arcs := ?_
      simplyConnected_removed := by rw [hDB]; exact hsimple S hSfree
      subsingleton_patches := ?_
      simplyConnected := ?_
      two_le_crossings := ?_ }
  · rintro x (hx | hx) i
    · rcases hmoved x hx with hxK | ⟨j, hj, hxj, -⟩
      exacts [h.core_neg_of_mem_closure_piece hpos hφc hxK i, hSfree j hj x hxj i]
    · exact hdiscG x hx i
  · -- the part that stays ends on the patches
    rintro x ⟨hxB, hxG⟩
    obtain ⟨j, hjS, hj⟩ := mem_iUnion₂.1 hxB
    filter_upwards [A.eventually_mem_part hj fun ha => hxG (hkept.1 hjS ha)] with y hy hyD
    exact mem_biUnion hjS (hy.1 (F.subset_discSet hD hyD))
  · rintro x hx
    obtain ⟨j, hjG, hja⟩ := hBG x hx
    have hjS := hkept.2 hjG
    filter_upwards [h.eventually_mem_closure_arc hφ hpos (A.arc_subset_closure j hja) hx.2.1.2,
      A.eventually_mem_discSet (A.arc_subset_part j hja),
      A.eventually_notMem_part (A.arc_subset_part j hja),
      h.eventually_mem_patches_arc hφ hpos (A.arc_subset_closure j hja) hx.2.1.2]
      with y hR hS hne hG' hyD
    have hyS := F.subset_discSet hD hyD
    constructor
    · intro hyB
      obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hyB
      obtain rfl : k = j := by_contra fun hn => hne k hn hk
      by_contra hlt
      have hya := (A.part_inter k).le ⟨hk, h.mem_closure_piece_of_mem_discSet hφ hpos hd
        (hR.2 ⟨hyS.1.1, (not_le.1 hlt).le, by simp [show F.disc y = 1 from hyS.2]⟩) hyS⟩
      simp [A.eq_one_of_mem_arc hya] at hlt
    · intro hle
      rcases hS hyS with hK | hp
      · obtain ⟨h0, hle', hsd⟩ := hR.1 (h.closure_piece_subset hφ hK)
        have hy1 := (hG'.2 ⟨hv0.1 (le_antisymm hle' hle), h0, hsd⟩).2
        obtain ⟨k, hk⟩ := mem_iUnion.1 (A.iUnion_arc.le ⟨hK, hy1⟩)
        obtain rfl : k = j := by_contra fun hn => hne k hn (A.arc_subset_part k hk)
        exact mem_biUnion hjS (A.arc_subset_part k hk)
      · exact mem_biUnion hjS hp
  · rintro x ⟨hxG, hxB⟩
    filter_upwards [h.eventually_mem_patches hφ hpos hxG.1 fun hK => hxB (hGK x hxG hK),
      hGloc x hxG.1] with y hy hyG hys
    exact ⟨fun h' => hv0.2 (hy.1 h'.1).1,
      fun h' => (hyG (hy.2 ⟨hv0.1 h', hys⟩)).2 hxG⟩
  · rintro x hx
    obtain ⟨j, -, hja⟩ := hBG x hx
    filter_upwards [h.eventually_mem_patches_arc hφ hpos (A.arc_subset_closure j hja) hx.2.1.2,
      hGloc x hx.2.1] with y hy hyG hys
    exact ⟨fun h' => ⟨hv0.2 (hy.1 h'.1).1, (hy.1 h'.1).2.2⟩,
      fun h' => (hyG (hy.2 ⟨hv0.1 h'.1, hys, h'.2⟩)).2 hx.2⟩
  · intro x hx
    have := surjective_scale scale hscale (hmd hφ.contMDiff_im x)
      (surjective_mfderiv_of_ne_zero (hφ.regular x (hGside x hx.1) hx.1.2))
    exact fun h0 => by
      obtain ⟨w, hw⟩ := this (1 : ℝ)
      rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => scale ((φ y).im)) x = 0 from h0] at hw
      exact zero_ne_one (α := ℝ) hw
  · intro x hx h0
    exact surjective_scale ((ContinuousLinearMap.id ℝ ℝ).prodMap scale)
      (surjective_id.prodMap hscale)
      ((hmd P.isCompactSide.contMDiff x).prodMk_space (hmd hφ.contMDiff_im x))
      (hφ.transverse x h0 hx.1.2)
  · intro x hx
    exact surjective_scale (scale.prodMap (ContinuousLinearMap.id ℝ ℝ))
      (hscale.prodMap surjective_id)
      ((hmd hφ.contMDiff_im x).prodMk_space (hmd hd' x))
      (hpos.transverse x (F.subset_discSet hD (hBD hx.1)) hx.2.1.2)
  · intro x hx h0
    exact surjective_scale
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (scale.prodMap (ContinuousLinearMap.id ℝ ℝ)))
      (surjective_id.prodMap (hscale.prodMap surjective_id))
      ((hmd P.isCompactSide.contMDiff x).prodMk_space
        ((hmd hφ.contMDiff_im x).prodMk_space (hmd hd' x)))
      (hpos.transverse_edge x (F.subset_discSet hD (hBD hx.1)) h0 hx.2.1.2)
  · rintro x (hx | hx)
    · rcases hmoved x hx with hxK | ⟨j, hj, hxj, -⟩
      · exact .inl (h.closure_piece_subset hφ hxK)
      · obtain ⟨a, ha, hjT, -⟩ := hgonePart hj
        exact .inr (hTrV a ha (hjT hxj))
    · exact .inl hx.1.1
  · rintro x ⟨hxB, hxR | hxV⟩
    · have hxK := h.mem_closure_piece_of_mem_discSet hφ hpos hd hxR (F.subset_discSet hD (hBD hxB))
      obtain ⟨j, hjG, hj⟩ := (hKB hxK).1 hxB
      exact hjG hj
    · obtain ⟨j, hjS, hj⟩ := mem_iUnion₂.1 hxB
      exact absurd hxV (disjoint_left.1 (hBV (hkept.1 hjS)) hj)
  · -- off the discs and patches the swept part is open in the piece
    intro x hxs hxm
    by_cases hxX : x ∈ closure R ∪ V
    swap
    · filter_upwards [(isClosed_closure.union hVc).isOpen_compl.mem_nhds hxX] with y hy _
      exact iff_of_false hy hxX
    suffices key : ∀ᶠ y in 𝓝 x, 0 ≤ P.height y → y ∈ closure R ∪ V from
      key.mono fun y hy hy0 => iff_of_true (hy hy0) hxX
    by_cases hxT : ∃ a ∈ Tr, x ∈ patchGroup φ R arc part a
    · obtain ⟨a, ha, hxa⟩ := hxT
      have hxC : x ∈ connectedComponentIn Gall a := hxa.resolve_right fun h' => by
        obtain ⟨j, hjC, hj⟩ := mem_iUnion₂.1 h'
        obtain ⟨b, hb⟩ := (A.isConnected_arc j).nonempty
        have hjS : j ∈ S := Finset.mem_filter.2
          ⟨Finset.mem_univ _, fun hjG => (hjG hb).2 ((hTrEq (hjC hb)).2 ha)⟩
        refine hxm (.inl ⟨A.part_subset j hj, fun hB => ?_⟩)
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hB
        exact disjoint_left.1 (A.disjoint (show k ≠ j from fun e => hk (e ▸ hjS))) hxk hj
      have hxG := connectedComponentIn_subset _ _ hxC
      have hxK : x ∉ closure K := fun hxK => by
        obtain ⟨j, hj, hjC⟩ := h.exists_arc_of_mem_patch hφ A hxC hxK
        refine hxm (.inl ⟨A.part_subset j (A.arc_subset_part j hj), fun hB => ?_⟩)
        obtain ⟨k, hk, hxk⟩ := (hKB hxK).1 hB
        exact (hk hxk).2 ((hTrEq hxC).2 ha)
      filter_upwards [hVnear a ha x (.inl hxC),
        hec.continuous.continuousAt.eventually_const_lt (hepos x hxG hxK)] with y hy hye hy0
      by_cases hyR : y ∈ closure R
      · exact .inl hyR
      · by_cases hyT : y ∈ patchGroup φ R arc part a
        exacts [.inr (hTrV a ha hyT), .inr ((hy hy0 hyT).2 ⟨hye, hyR⟩)]
    · push Not at hxT
      by_cases hxV : x ∈ V
      · exact (hVloc x hxV hxT).mono fun y hy hy0 => .inr (hy hy0)
      have hxR := hxX.resolve_right hxV
      by_cases hxU : x ∈ P.openCut φ
      · rcases h.closure_inter_openCut hφc ⟨hxR, hxU⟩ with hR' | hK'
        · filter_upwards [(h.isOpen hφc).mem_nhds hR'] with y hy _
          exact .inl (subset_closure hy)
        · refine absurd (Or.inl ⟨A.disc_eq.ge (.inl (subset_closure hK')), fun hB => ?_⟩) hxm
          obtain ⟨j, -, hj⟩ := (hKB (subset_closure hK')).1 hB
          exact Piece.ne_one_of_mem_openCut hxU (A.eq_one_of_mem_arc hj)
      by_cases hx1 : φ x = 1
      · refine absurd ?_ (hxT x ?_)
        · exact .inl (mem_connectedComponentIn ⟨hxR, hx1⟩)
        · by_contra hTr'
          exact hxm (.inr ⟨⟨hxR, hx1⟩, hTr'⟩)
      have h0 : P.height x = 0 :=
        le_antisymm (not_lt.1 fun h' => hxU (Piece.mem_openCut h' hx1)) hxs
      have hxK : x ∉ closure K := fun hxK => hxm (.inl ⟨A.disc_eq.ge (.inl hxK), fun hB => by
        obtain ⟨j, -, hj⟩ := (hKB hxK).1 hB
        exact hx1 (A.eq_one_of_mem_arc hj)⟩)
      filter_upwards [h.eventually_mem_closure_edge hφ hxR h0 hx1 hxK] with y hy hy0
      exact .inl (hy.2 hy0)
  · -- along what goes it is one side of the disc
    intro x hx
    have hxS := F.subset_discSet hD hx.1
    rcases hmoved x hx with hxK | ⟨j, hj, hxj, hxa⟩
    · by_cases hx1 : φ x = 1
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (A.iUnion_arc.le ⟨hxK, hx1⟩)
        have hjS : j ∈ S := by
          by_contra hjS
          exact hx.2 (mem_biUnion (show j ∈ (S : Set _)ᶜ from hjS) (A.arc_subset_part j hj))
        obtain ⟨a, ha, hjT, hjC⟩ := hgonePart hjS
        filter_upwards [hVnear a ha x (hjT (A.arc_subset_part j hj)),
          h.eventually_mem_group_arc hφ hpos hd A hjC hj,
          h.eventually_mem_closure_arc hφ hpos hxK hx1,
          F.eventually_mem_discSet_iff hxS, heA x hxS] with y hy hyT hyR hyS hye hys
        have he' : e y = s * (F.disc y).im := hye
        constructor
        · rintro (hR' | hV')
          · exact (hyR.1 hR').2.2
          · by_cases hyt : y ∈ patchGroup φ R arc part a
            · rcases hyT.1 hyt with h' | h'
              exacts [h'.2.2, by simp [show F.disc y = 1 from h'.1.2]]
            · exact he' ▸ ((hy hys hyt).1 hV').1.le
        · intro hsd
          by_cases hle : σ * (φ y).im ≤ 0
          · exact .inl (hyR.2 ⟨hys, hle, hsd⟩)
          refine .inr ?_
          rcases hsd.lt_or_eq with hlt | heq
          · by_cases hyt : y ∈ patchGroup φ R arc part a
            · exact hTrV a ha hyt
            · exact (hy hys hyt).2 ⟨he'.symm ▸ hlt, fun hR' => hle (hyR.1 hR').2.1⟩
          · exact hTrV a ha (hyT.2 (.inr ⟨hyS.2 ⟨hys, fun i hi =>
              absurd hi (h.core_neg_of_mem_closure_piece hpos hφc hxK i).ne,
              (mul_eq_zero.1 heq.symm).resolve_left hs⟩, (not_le.1 hle).le⟩))
      · have hxV : x ∉ V := fun hV' => by
          obtain ⟨a, -, hxa⟩ := hVR x ⟨hV', h.closure_piece_subset hφ hxK⟩
          rcases hxa with hxC | hxC
          · exact hx1 (connectedComponentIn_subset _ _ hxC).2
          · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hxC
            exact hx1 (A.eq_one_of_mem_arc ((A.part_inter j).le ⟨hj, hxK⟩))
        have hR' := h.eventually_mem_closure_side hφ hpos hxS hxK hx1
        filter_upwards [hR', hVc.isOpen_compl.mem_nhds hxV] with y hy hyV hys
        exact ⟨fun h' => (hy hys).1 (h'.resolve_right hyV), fun h' => .inl ((hy hys).2 h')⟩
    · obtain ⟨a, ha, hjT, hjC⟩ := hgonePart hj
      have hxR : x ∉ closure R := fun hR' => hxa ((A.part_inter j).le
        ⟨hxj, h.mem_closure_piece_of_mem_discSet hφ hpos hd hR' hxS⟩)
      filter_upwards [hVnear a ha x (hjT hxj), h.eventually_mem_group_part hφ hpos hd A hjC hxj hxa,
        F.eventually_mem_discSet_iff hxS, heA x hxS, isClosed_closure.isOpen_compl.mem_nhds hxR]
        with y hy hyT hyS hye hyR hys
      have he' : e y = s * (F.disc y).im := hye
      constructor
      · intro h'
        by_cases hyt : y ∈ patchGroup φ R arc part a
        · simp [show F.disc y = 1 from (hyT.1 hyt).2]
        · exact he' ▸ ((hy hys hyt).1 (h'.resolve_left hyR)).1.le
      · intro hsd
        refine .inr ?_
        rcases hsd.lt_or_eq with hlt | heq
        · by_cases hyt : y ∈ patchGroup φ R arc part a
          · exact hTrV a ha hyt
          · exact (hy hys hyt).2 ⟨he'.symm ▸ hlt, hyR⟩
        · exact hTrV a ha (hyT.2 (hyS.2 ⟨hys, fun i hi => absurd hi (hSfree j hj x hxj i).ne,
            (mul_eq_zero.1 heq.symm).resolve_left hs⟩))
  · rintro x ⟨hxG, hxB⟩
    filter_upwards [h.eventually_mem_closure_sheet hφ hpos hxG.1.1 hxG.1.2
      fun hK => hxB (hGK x hxG hK), hVc.isOpen_compl.mem_nhds (hGV x hxG)] with y hy hyV hys
    exact ⟨fun h' => (hy.1 (h'.resolve_right hyV)).2, fun h' => .inl (hy.2 ⟨hys, h'⟩)⟩
  · rintro x hx
    obtain ⟨j, -, hja⟩ := hBG x hx
    filter_upwards [h.eventually_mem_closure_arc hφ hpos (A.arc_subset_closure j hja) hx.2.1.2,
      hVc.isOpen_compl.mem_nhds (hGV x hx.2)] with y hy hyV hys
    exact ⟨fun h' => (hy.1 (h'.resolve_right hyV)).2, fun h' => .inl (hy.2 ⟨hys, h'⟩)⟩
  · have heq : (G \ B) ∩ {y | 0 < P.height y} = (G \ closure K) ∩ {y | 0 < P.height y} := by
      ext y
      refine ⟨fun hy => ⟨⟨hy.1.1, fun hK => hy.1.2 (hGK y hy.1.1 hK)⟩, hy.2⟩,
        fun hy => ⟨⟨hy.1.1, fun hB => hy.1.2 ?_⟩, hy.2⟩⟩
      obtain ⟨j, -, hj⟩ := hBG y ⟨hB, hy.1.1⟩
      exact A.arc_subset_closure j hj
    rw [heq]
    exact h.subsingleton_fundamentalGroup_openPatches hφ hpos hinc (fun y hy => hy.1) hGc
      fun y hy => (hGloc y hy.1).mono fun v hv hvG => (hv hvG).2 hy
  · intro x hx
    obtain ⟨a, haG, heq⟩ := hgroup x hx
    obtain ⟨f, hf, hfi, -⟩ := h.exists_groupDisc hφ hpos hd A hm hinc haG.1
    rw [heq, ← hfi]
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    let f' : closedBall (0 : ℂ) 1 ≃ₜ f '' closedBall 0 1 := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn f _ hf.injOn)
      ((continuousOn_iff_continuous_domRestrict.1 hf.continuousOn).subtype_mk _)
    exact f'.symm.toHomotopyEquiv.simplyConnectedSpace
  · intro x hx hcore
    obtain ⟨a, haG, heq⟩ := hgroup x hx
    rw [heq] at hcore ⊢
    exact h.two_le_ncard_group hφ hpos hd A hm hinc haG.1 hcore
      (not_disjoint_iff_nonempty_inter.1 fun hs' => haG.2 ⟨haG.1, hcore, hs'⟩)

end Frame.IsPocket

/-- If a transversal frame is not in position, a disc can be rerouted along patches of the sheet
that start in the closure of a negative piece, which is among what goes. -/
theorem Frame.IsTransversal.exists_reroute (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
    (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge)
    (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (hnot : ¬ F.IsPositioned φ) :
    ∃ z b s D B G X, F.IsReroute b s D B G X ∧ (∀ x, φ x = 1 → b x = 0) ∧
      (∀ x ∈ G, φ x = 1) ∧ IsPreconnected (D \ B) ∧ z ∈ D \ B ∧
      z ∈ discSet P F.core F.disc ∩ P.openCut φ ∧
      (∀ i, Disjoint (F.openPiece φ z) {y | F.core i y = 0}) ∧
      (∃ᶠ δ in 𝓝[>] (0 : ℝ),
        ∀ y ∈ F.openPiece φ z, P.cutHeight φ δ y = 0 → P.cutSign φ y ≠ 0) ∧
      B ∩ G ⊆ closure (F.openPiece φ z) := by
  obtain ⟨z, s, σ, R, hR, hd⟩ :=
    hpos.exists_pocket_disjoint_discSet hφ hN hm hE hchild hnot
  obtain ⟨n, arc, part, hcover, hconn, hD, hinter, hdis, hmap, hsimple⟩ :=
    hR.exists_outer_parts hφ hpos
  obtain ⟨D, B, G, X, hX, hG, hpre, hz, hBG, -⟩ := hR.exists_reroute hφ hpos hd
    (show F.HasOuterParts φ z arc part from ⟨hcover, fun j => (hconn j).1,
      fun j => (hconn j).2.1, hD, hinter, hdis, hmap⟩)
    hN hP hne hE hm hinc hsimple
  refine ⟨z, fun y => σ * (φ y).im, s, D, B, G, X, hX, fun x hx => by simp [hx], hG, hpre, hz,
    hR.mem, hR.core_free, hR.frequently_filling.mono fun δ ⟨W, hW, _⟩ y hy h0 hc => ?_, hBG⟩
  simpa [hc] using hW.sign_pos y (hW.subset ⟨hy, h0.ge⟩) h0

end Canon.Sutured

end
