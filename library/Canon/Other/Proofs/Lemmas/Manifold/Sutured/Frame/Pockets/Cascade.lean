import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Persistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Step
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Split

/-!
# A cascade of reroutings

Let pockets of finitely many pieces with disjoint closures come to the discs only in these
closures, and let a screen hold the arcs of the pieces and of a kept screen, and no others. If each
patch at which a counted part `Q` ends meets the discs only where it ends, the pieces are rerouted
one by one, a pocket without discs first. Nothing changes near a kept set, and at the end what
reaches a core off the kept screen meets the sutures and the kept set only in `Q`.

The pieces must not share arcs: a rerouting changes the discs near each arc of its piece.

## Main definitions

* `Canon.Sutured.Frame.IsCascade`

## Main results

* `Canon.Sutured.Frame.IsCascade.exists_frame`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {ι : Type*}

/-- The pockets `R i`, `i ∈ Z`, can be rerouted one by one so that off the screen `T₀` only `Q`
reaches a core at the sutures and beside the kept set `K`. -/
structure Frame.IsCascade (F : Frame O P) (φ : N → ℂ) (Z : Finset ι) (z : ι → N) (s σ : ι → ℝ)
    (R : ι → Set N) (K T₀ T Q : Set N) : Prop where
  isPocket : ∀ i ∈ Z, F.IsPocket φ (z i) (s i) (σ i) (R i)
  disjoint : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j →
    Disjoint (closure (F.openPiece φ (z i))) (closure (F.openPiece φ (z j)))
  /-- The pockets come to the discs only in the closures of the pieces. -/
  closure_inter_discSet : ∀ i ∈ Z, closure (R i) ∩ discSet P F.core F.disc ⊆
    ⋃ j ∈ Z, closure (F.openPiece φ (z j))
  /-- The pieces and their patches are clear of what is kept. -/
  disjoint_kept : ∀ i ∈ Z,
    Disjoint (closure (F.openPiece φ (z i)) ∪ closure (R i) ∩ φ ⁻¹' {1}) K
  /-- What is kept of the discs reaches cores within the kept set. -/
  kept_reach : ∀ y ∈ K ∩ discSet P F.core F.disc, ∃ j,
    (connectedComponentIn (K ∩ discSet P F.core F.disc) y ∩ {x | F.core j x = 0}).Nonempty
  screen_subset : T ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1}
  isClosed_screen : IsClosed T
  /-- The screen is open in the crossings. -/
  screen_open : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc → φ y = 1 → y ∈ T
  kept_screen : T₀ ⊆ T ∩ K
  /-- The screen holds the arcs of the pieces. -/
  rim : ∀ i ∈ Z, closure (F.openPiece φ (z i)) ∩ φ ⁻¹' {1} ⊆ T
  /-- Besides these it holds only the kept screen. -/
  cover : T ⊆ T₀ ∪ ⋃ i ∈ Z, closure (F.openPiece φ (z i))
  body_subset : F.body T ⊆ Q
  subset_discs : Q ⊆ discSet P F.core F.disc \ T
  component_subset : ∀ x ∈ Q, connectedComponentIn (discSet P F.core F.disc \ T) x ⊆ Q
  notMem : ∀ i ∈ Z, z i ∉ Q
  /-- A patch at which `Q` ends meets the discs only where `Q` ends. -/
  separated : ∀ i ∈ Z, ∀ x ∈ closure (R i) ∩ φ ⁻¹' {1},
    (connectedComponentIn (closure (R i) ∩ φ ⁻¹' {1}) x ∩ closure Q).Nonempty →
      connectedComponentIn (closure (R i) ∩ φ ⁻¹' {1}) x ∩ discSet P F.core F.disc ⊆ closure Q

namespace Frame.IsCascade

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {F : Frame O P} {Z : Finset ι} {z : ι → N} {s σ : ι → ℝ} {R : ι → Set N} {K T₀ T Q : Set N}
  (h : F.IsCascade φ Z z s σ R K T₀ T Q)
include h

omit [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N] in
/-- The counted part is closed and open in the discs off the screen. -/
theorem eventually_mem_iff {x : N} (hx : x ∈ discSet P F.core F.disc \ T) :
    ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc \ T → (y ∈ Q ↔ x ∈ Q) := by
  filter_upwards [eventually_mem_component_discSet h.isClosed_screen x hx] with y hy hyd
  have hyx := (hy hyd.1).2 (mem_connectedComponentIn hx)
  refine ⟨fun hyQ => h.component_subset y hyQ ?_, fun hxQ => h.component_subset x hxQ hyx⟩
  rw [← connectedComponentIn_eq hyx]
  exact mem_connectedComponentIn hx

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N] in
/-- A connected part of the discs off the screen that meets `Q` lies in it. -/
theorem subset_of_isPreconnected {C : Set N} (hC : IsPreconnected C)
    (hCd : C ⊆ discSet P F.core F.disc \ T) {x : N} (hx : x ∈ C) (hxQ : x ∈ Q) : C ⊆ Q :=
  (hC.subset_connectedComponentIn hx hCd).trans (h.component_subset x hxQ)

omit [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N] in
/-- The counted part keeps off the pieces and their closures outside the screen. -/
theorem notMem_closure {i : ι} (hi : i ∈ Z) {x : N} (hxQ : x ∈ Q) :
    x ∉ closure (F.openPiece φ (z i)) := fun hxK => by
  have hR := h.isPocket i hi
  obtain ⟨y, hy, hyK⟩ := mem_closure_iff_nhds.1 hxK _ (h.eventually_mem_iff (h.subset_discs hxQ))
  have hsub : F.openPiece φ (z i) ⊆ discSet P F.core F.disc \ T := fun v hv =>
    ⟨(F.openPiece_subset φ _ hv).1, fun hvT =>
      Piece.ne_one_of_mem_openCut (F.openPiece_subset φ _ hv).2 (h.screen_subset hvT).2⟩
  exact h.notMem i hi (h.subset_of_isPreconnected (F.isPreconnected_openPiece φ _) hsub hyK
    ((hy (hsub hyK)).2 hxQ) (mem_openPiece hR.mem))

omit [SimplyConnectedSpace N] in
/-- Some pocket meets no disc. -/
theorem exists_disjoint (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
    (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty) (hne : Z.Nonempty) :
    ∃ i ∈ Z, Disjoint (R i) (discSet P F.core F.disc) := by
  classical
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Z
    (fun i => (Z.filter fun j => z j ∈ R i).card) hne
  have hR := h.isPocket i hi
  refine ⟨i, hi, disjoint_left.2 fun x hxR hxd => ?_⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h.closure_inter_discSet i hi ⟨subset_closure hxR, hxd⟩)
  obtain ⟨y, hyR, hyK⟩ :=
    mem_closure_iff_nhds.1 hxj _ ((hR.isOpen hφ.contMDiff.continuous).mem_nhds hxR)
  have hji : j ≠ i := by
    rintro rfl
    exact (hR.subset hyR).2 hyK
  have hd : Disjoint (F.openPiece φ (z j)) (F.openPiece φ (z i)) :=
    (h.disjoint j hj i hi hji).mono subset_closure subset_closure
  have hzj : z j ∈ R i := hR.subset_of_isPreconnected hφ.contMDiff.continuous
    (F.isPreconnected_openPiece φ _) (fun v hv => (F.openPiece_subset φ _ hv).2) hd
    ⟨y, hyK, hyR⟩ (mem_openPiece (h.isPocket j hj).mem)
  refine (hmin j hj).not_gt (Finset.card_lt_card ?_)
  refine Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.2
    ⟨j, Finset.mem_filter.2 ⟨hj, hzj⟩, fun hjj => ?_⟩
  · obtain ⟨hk, hkR⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2
      ⟨hk, hR.pocket_subset hφ hpos hchild (h.isPocket j hj) hzj hkR⟩
  · exact ((h.isPocket j hj).subset (Finset.mem_filter.1 hjj).2).2
      (mem_openPiece (h.isPocket j hj).mem)

section Step

variable (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ) {i : ι} (hi : i ∈ Z)
  (hd : Disjoint (R i) (discSet P F.core F.disc)) {D B G X : Set N}
  (hX : F.IsReroute (fun y => σ i * (φ y).im) (s i) D B G X) (hzm : z i ∈ D \ B)
  (hBG : B ∩ G ⊆ closure (F.openPiece φ (z i)))
  (hGR : G ⊆ closure (R i) ∩ φ ⁻¹' {1})
include hi hX

omit [SigmaCompactSpace N] [SimplyConnectedSpace N] in
include hzm hGR in
/-- The piece of the pocket goes. -/
private theorem piece_subset_moved : F.openPiece φ (z i) ⊆ D \ B := by
  refine (hX.subset_or_disjoint_moved (F.isPreconnected_openPiece φ _)
    (fun v hv => (F.openPiece_subset φ _ hv).1) (disjoint_left.2 fun v hv hv' =>
      Piece.ne_one_of_mem_openCut (F.openPiece_subset φ _ hv).2 (hGR hv'.2).2)).resolve_right ?_
  exact not_disjoint_iff.2 ⟨z i, mem_openPiece (h.isPocket i hi).mem, hzm⟩

omit [SigmaCompactSpace N] [SimplyConnectedSpace N] in
include hzm hGR in
/-- What stays meets the closure of the piece only in the patches. -/
private theorem kept_inter_closure_subset : B ∩ closure (F.openPiece φ (z i)) ⊆ G := fun y hy => by
  by_contra hyG
  obtain ⟨v, hv, hvK⟩ := mem_closure_iff_nhds.1 hy.2 _ (hX.eventually_kept y ⟨hy.1, hyG⟩)
  have hvm := h.piece_subset_moved hi hX hzm hGR hvK
  exact hvm.2 (hv hvm.1)

omit h [SigmaCompactSpace N] [SimplyConnectedSpace N] hi in
/-- A connected part of the discs off the arcs of the patches that reaches a core or a suture
stays. -/
private theorem disjoint_moved_of_reach {C : Set N} (hC : IsPreconnected C)
    (hCS : C ⊆ discSet P F.core F.disc) (hCG : Disjoint C (B ∩ G))
    (hc : ∃ c ∈ C, c ∈ P.sutures ∨ ∃ j, F.core j c = 0) : Disjoint C (D \ B) := by
  obtain ⟨c, hc, hcc⟩ := hc
  refine (hX.subset_or_disjoint_moved hC hCS hCG).resolve_left fun hsub => ?_
  rcases hcc with hcs | ⟨j, hj⟩
  · exact disjoint_left.1 hX.disjoint_moved_sutures (.inl (hsub hc)) hcs
  · exact (hX.core_neg c (.inl (hsub hc)) j).ne hj

omit [SigmaCompactSpace N] [SimplyConnectedSpace N] in
include hBG in
/-- The closure of a piece that stays keeps off what moves. -/
private theorem disjoint_moved_of_piece {j : ι} (hj : j ∈ Z) (hji : j ≠ i)
    (hnot : ¬ F.openPiece φ (z j) ⊆ D \ B) :
    Disjoint (closure (F.openPiece φ (z j))) (D \ B ∪ G) := by
  have hd₁ : Disjoint (closure (F.openPiece φ (z j))) (B ∩ G) :=
    (h.disjoint j hj i hi hji).mono_right hBG
  have hout := (hX.subset_or_disjoint_moved (F.isPreconnected_openPiece φ _)
    (fun v hv => (F.openPiece_subset φ _ hv).1) (hd₁.mono_left subset_closure)).resolve_left hnot
  have hcl : closure (F.openPiece φ (z j)) ⊆ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (F.openPiece_subset φ _ hy).1) F.isCompact_discSet.isClosed
  refine disjoint_left.2 fun v hv hv' => hv'.elim (fun hvm => ?_) fun hvG =>
    disjoint_left.1 hd₁ hv ⟨hX.inter_discSet ⟨hvG, hcl hv⟩, hvG⟩
  obtain ⟨w, hw, hwK⟩ := mem_closure_iff_nhds.1 hv _
    (hX.eventually_mem_moved_iff (disjoint_left.1 hd₁ hv))
  exact disjoint_left.1 hout hwK ((hw (F.openPiece_subset φ _ hwK).1).2 hvm)

omit [SigmaCompactSpace N] [SimplyConnectedSpace N] in
include hpos hφ hzm hBG hGR in
/-- Near the patches another pocket lies where the level of the rerouting is not positive. -/
private theorem eventually_nonpos {k : ι} (hkZ : k ∈ Z) (hki : k ≠ i)
    (hnot : ¬ F.openPiece φ (z k) ⊆ D \ B) {g : N} (hg : g ∈ G) :
    ∀ᶠ y in 𝓝 g, y ∈ closure (R k) → σ i * (φ y).im ≤ 0 := by
  classical
  by_cases hgk : g ∈ closure (R k)
  swap
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hgk] with y hy hyR
    exact absurd hyR hy
  have hRk := h.isPocket k hkZ
  have hoff : ∀ {v}, v ∈ G → v ∉ closure (F.openPiece φ (z k)) := fun hv hvK =>
    disjoint_left.1 (h.disjoint_moved_of_piece hi hX hBG hkZ hki hnot) hvK (.inr hv)
  suffices hσk : σ k = σ i by
    filter_upwards [hRk.eventually_mem_closure_sheet hφ hpos hgk ((hGR hg).2) (hoff hg)] 
      with y hy hyR
    simpa [hσk] using (hy.1 hyR).2
  by_contra hne'
  have hopp : σ k = -σ i := by
    rcases hRk.sutureSign_eq with e | e <;> rcases (h.isPocket i hi).sutureSign_eq with e' | e' <;>
      rw [e, e'] at hne' ⊢ <;> first | exact absurd rfl hne' | norm_num
  set H := G ∩ closure (R k)
  -- so this part of the patches reaches an arc of the piece
  obtain ⟨x, hxB, hxG, hxk⟩ : ∃ x ∈ B, x ∈ G ∧ x ∈ closure (R k) := by
    by_contra hno
    push Not at hno
    have hsub : connectedComponentIn (B ∪ G) g ⊆ H := fun y hy => by
      refine (isPreconnected_connectedComponentIn.mem_iff_of_eventually (fun v hv => ?_)
        (mem_connectedComponentIn (.inr hg)) hy).1 (⟨hg, hgk⟩ : g ∈ H)
      by_cases hvH : v ∈ H
      · filter_upwards [nhdsWithin_le_nhds (hX.isClosed_kept.isOpen_compl.mem_nhds
            fun hvB => hno v hvB hvH.1 hvH.2),
          nhdsWithin_le_nhds (hRk.eventually_mem_closure_sheet hφ hpos hvH.2 ((hGR hvH.1).2)
            (hoff hvH.1)), self_mem_nhdsWithin] with w hwB hw hw'
        have hwG : w ∈ G := (connectedComponentIn_subset _ _ hw').resolve_left hwB
        exact iff_of_true
          ⟨hwG, hw.2 ⟨hX.patches_subset hwG, by simp [show φ w = 1 from (hGR hwG).2]⟩⟩ hvH
      · filter_upwards [nhdsWithin_le_nhds
          ((hX.isCompact_patches.isClosed.inter isClosed_closure).isOpen_compl.mem_nhds hvH)]
          with w hw
        exact iff_of_false hw hvH
    have hcount := hX.two_le_crossings g (.inr hg) fun l => disjoint_left.2 fun y hy hy0 =>
      (hX.core_neg y (.inr (hsub hy).1) l).ne hy0
    obtain ⟨y, hy⟩ := nonempty_of_ncard_ne_zero (two_pos.trans_le hcount).ne'
    exact disjoint_left.1 hX.disjoint_moved_sutures (.inr (hsub hy.1).1) hy.2
  -- next to it the disc that stays lies in that pocket
  have hxS : x ∈ discSet P F.core F.disc :=
    F.subset_discSet hX.mem_discs (hX.subset_disc hxB)
  obtain ⟨W, -, hcl, -⟩ := hpos.exists_side hφ hxS ((hGR hxG).2)
    (c := σ i) (by rcases (h.isPocket i hi).sutureSign_eq with e | e <;> rw [e] <;> norm_num)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc → 0 < σ i * (φ y).im →
      y ∈ ⋃ l ∈ Z.erase i, closure (F.openPiece φ (z l)) := by
    filter_upwards [hX.eventually_kept_arcs x ⟨hxB, hxG⟩,
      F.eventually_mem_of_mem_discs hX.mem_discs (hX.subset_disc hxB),
      hRk.eventually_mem_closure_sheet hφ hpos hxk ((hGR hxG).2) (hoff hxG)]
      with y hyB hyD hy hyS hpos'
    obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 (h.closure_inter_discSet k hkZ
      ⟨hy.2 ⟨hyS.1.1, by rw [hopp]; linarith⟩, hyS⟩)
    refine mem_biUnion (Finset.mem_erase.2 ⟨fun hli => ?_, hl⟩) hyl
    have hyG : y ∈ G :=
      h.kept_inter_closure_subset hi hX hzm hGR ⟨(hyB (hyD hyS)).2 hpos'.le, hli ▸ hyl⟩
    simp [show φ y = 1 from (hGR hyG).2] at hpos'
  have hx' : x ∈ ⋃ l ∈ Z.erase i, closure (F.openPiece φ (z l)) := by
    have hcls : IsClosed (⋃ l ∈ Z.erase i, closure (F.openPiece φ (z l))) :=
      (Z.erase i).finite_toSet.isClosed_biUnion fun l _ => isClosed_closure
    rw [← hcls.closure_eq]
    refine mem_closure_iff_frequently.2 ?_
    exact ((mem_closure_iff_frequently.1 hcl).and_eventually hev).mono
      fun y hy => hy.2 hy.1.1 hy.1.2
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx'
  exact disjoint_left.1 (h.disjoint l (Finset.mem_of_mem_erase hl) i hi
    (Finset.ne_of_mem_erase hl)) hxl (hBG ⟨hxB, hxG⟩)

include hd hpos hφ hBG hGR in
/-- At a patch at which the counted part ends it holds the side of each arc that stays. -/
private theorem eventually_mem_of_patch {x q : N} (hxB : x ∈ B) (hxG : x ∈ G)
    (hqC : q ∈ connectedComponentIn (closure (R i) ∩ φ ⁻¹' {1}) x) (hqQ : q ∈ closure Q) :
    ∀ᶠ y in 𝓝 x, y ∈ B → y ∉ G → y ∈ Q := by
  have hR := h.isPocket i hi
  have hφc := hφ.contMDiff.continuous
  have hDd := F.subset_discSet hX.mem_discs
  have hxS := hDd (hX.subset_disc hxB)
  have hx1 : φ x = 1 := (hGR hxG).2
  have hxK := hBG ⟨hxB, hxG⟩
  have hxT : x ∈ T := h.rim i hi ⟨hxK, hx1⟩
  have hxQ : x ∈ closure Q :=
    h.separated i hi x (hGR hxG) ⟨q, hqC, hqQ⟩ ⟨mem_connectedComponentIn (hGR hxG), hxS⟩
  obtain ⟨W, hW, -, hside⟩ := hpos.exists_side hφ hxS hx1 (c := σ i)
    (by rcases hR.sutureSign_eq with e | e <;> rw [e] <;> norm_num)
  -- the counted points next to the arc are on the side that stays
  obtain ⟨y, hyQ, hyT, hyarc, hre, hyW⟩ := ((mem_closure_iff_frequently.1 hxQ).and_eventually
    ((h.screen_open x hxT).and ((hR.eventually_mem_closure_arc hφ hpos hxK hx1).and
      ((continuousAt_const.eventually_lt (Complex.continuous_re.comp hφc).continuousAt
        (show (0 : ℝ) < (φ x).re by simp [hx1])).and hW)))).exists
  have hyS := (h.subset_discs hyQ).1
  have hyc : 0 < σ i * (φ y).im := by
    by_contra! hle
    exact h.notMem_closure hi hyQ (hR.mem_closure_piece_of_mem_discSet hφ hpos hd
      (hyarc.2 ⟨hyS.1.1, hle, by simp [show F.disc y = 1 from hyS.2]⟩) hyS)
  filter_upwards [hW, hX.eventually_kept_arcs x ⟨hxB, hxG⟩,
    hX.eventually_patches_arcs x ⟨hxB, hxG⟩] with v hvW hvk hvp hvB hvG
  have hvD := hX.subset_disc hvB
  have hvc : 0 < σ i * (φ v).im := ((hvk hvD).1 hvB).lt_of_ne fun h0 => hvG
    ((hvp (hDd hvD).1.1).2 ⟨h0.symm, by simp [show F.disc v = 1 from (hDd hvD).2]⟩)
  exact h.component_subset y hyQ (connectedComponentIn_mono y
    (sdiff_subset_sdiff_right fun w hw => (h.screen_subset hw).2)
    (hside y ⟨hyW, hyS⟩ v ⟨hvW, hDd hvD⟩ hyc hvc))

end Step

/-- One rerouting makes a cascade with fewer pieces. -/
private theorem exists_step (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ) (hK : IsCompact K)
    (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge)
    (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) (hZ : Z.Nonempty) :
    ∃ (F' : Frame O P) (Z' : Finset ι) (T' Q' : Set N), Z'.card < Z.card ∧
      F'.IsTransversal φ ∧ (∃ e : Fin F'.card ≃ Fin F.card, ∀ i, F'.core i = F.core (e i) ∧
        F'.label i = F.label (e i)) ∧
      F.AgreesNear F' K ∧
      discSet P F'.core F'.disc ∩ φ ⁻¹' {1} ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1} ∧
      (∃ V, IsOpen V ∧ K ∪ P.sutures ⊆ V ∧ Q' ∩ V ⊆ Q) ∧
      F'.IsCascade φ Z' z s σ R K T₀ T' Q' := by
  classical
  obtain ⟨i, hi, hd⟩ := h.exists_disjoint hφ hpos hchild hZ
  have hφc := hφ.contMDiff.continuous
  have hR := h.isPocket i hi
  obtain ⟨n, arc, part, hcover, hconn, hDeq, hinter, hdis, hmap, hsimple⟩ :=
    hR.exists_outer_parts hφ hpos
  obtain ⟨D, B, G, X, hX, hG, -, hzm, hBG, hGR⟩ := hR.exists_reroute hφ hpos hd
    (show F.HasOuterParts φ (z i) arc part from ⟨hcover, fun j => (hconn j).1,
      fun j => (hconn j).2.1, hDeq, hinter, hdis, hmap⟩)
    hN hP hne hE hm hinc hsimple
  set S := discSet P F.core F.disc
  set b := fun y => σ i * (φ y).im
  have hb : ∀ x, φ x = 1 → b x = 0 := fun x hx => by simp [b, hx]
  have hDd := F.subset_discSet hX.mem_discs
  have hclS : ∀ w, closure (F.openPiece φ w) ⊆ S := fun w =>
    closure_minimal (fun y hy => (F.openPiece_subset φ w hy).1) F.isCompact_discSet.isClosed
  -- the pieces that stay
  set Z' := Z.filter fun j => j ≠ i ∧ ¬ F.openPiece φ (z j) ⊆ D \ B
  have hZ' : ∀ {j}, j ∈ Z' ↔ j ∈ Z ∧ j ≠ i ∧ ¬ F.openPiece φ (z j) ⊆ D \ B := fun {j} =>
    Finset.mem_filter
  have hfree : ∀ j ∈ Z', Disjoint (closure (F.openPiece φ (z j))) (D \ B ∪ G) := fun j hj =>
    h.disjoint_moved_of_piece hi hX hBG (hZ'.1 hj).1 (hZ'.1 hj).2.1 (hZ'.1 hj).2.2
  have hpieceM := h.piece_subset_moved hi hX hzm hGR
  have hBGT : ∀ x ∈ B ∩ G, x ∈ T := fun x hx => h.rim i hi ⟨hBG hx, hG x hx.2⟩
  -- the screen and the counted part without what is swept
  set Te := T \ (D \ B)
  have hTec : IsClosed Te := isClosed_of_closure_subset fun x hx => by
    have hxT : x ∈ T := closure_minimal sdiff_subset h.isClosed_screen hx
    refine ⟨hxT, fun hxm => ?_⟩
    obtain ⟨y, hy, hyT, hym⟩ := mem_closure_iff_nhds.1 hx _
      (hX.eventually_mem_moved_iff (x := x) fun hBG' => hxm.2 hBG'.1)
    exact hym ((hy (h.screen_subset hyT).1).2 hxm)
  set Qe := Q \ (D \ B)
  have hbodyE : F.body Te ⊆ Qe := by
    rintro x ⟨hxd, l, c, hc, hc0⟩
    have hsub : connectedComponentIn (S \ Te) x ⊆ S := fun v hv =>
      (connectedComponentIn_subset _ _ hv).1
    have hdis := disjoint_moved_of_reach hX isPreconnected_connectedComponentIn hsub
      (disjoint_left.2 fun v hv hvG => (connectedComponentIn_subset _ _ hv).2
        ⟨hBGT v hvG, fun hm => hm.2 hvG.1⟩) ⟨c, hc, .inr ⟨l, hc0⟩⟩
    have hST : connectedComponentIn (S \ Te) x ⊆ S \ T := fun v hv =>
      ⟨hsub hv, fun hvT => (connectedComponentIn_subset _ _ hv).2
        ⟨hvT, disjoint_left.1 hdis hv⟩⟩
    have hx : x ∈ connectedComponentIn (S \ Te) x := mem_connectedComponentIn hxd
    exact ⟨h.body_subset ⟨hST hx, l, c,
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hx hST hc, hc0⟩,
      disjoint_left.1 hdis hx⟩
  have hQeS : Qe ⊆ S \ Te := fun x hx =>
    ⟨(h.subset_discs hx.1).1, fun hxT => (h.subset_discs hx.1).2 hxT.1⟩
  have hQeloc : ∀ x ∈ S \ Te, ∀ᶠ y in 𝓝 x, y ∈ S \ Te → (y ∈ Qe ↔ x ∈ Qe) := fun x hx => by
    have hmv := hX.eventually_mem_moved_iff (x := x) fun hBG' =>
      hx.2 ⟨hBGT x hBG', fun hm => hm.2 hBG'.1⟩
    by_cases hxm : x ∈ D \ B
    · filter_upwards [hmv] with y hy hyS
      exact iff_of_false (fun hyQ => hyQ.2 ((hy hyS.1).2 hxm)) fun hxQ => hxQ.2 hxm
    · filter_upwards [hmv, h.eventually_mem_iff ⟨hx.1, fun hxT => hx.2 ⟨hxT, hxm⟩⟩]
        with y hy hy' hyS
      have hym : y ∉ D \ B := fun hh => hxm ((hy hyS.1).1 hh)
      exact and_congr (hy' ⟨hyS.1, fun hyT => hyS.2 ⟨hyT, hym⟩⟩) (iff_of_true hym hxm)
  -- what is kept
  let Ccore := ⋃ k, {x | 0 ≤ P.height x} ∩ {x | 0 ≤ F.core k x}
  let Kept := K ∪ Ccore ∪ ⋃ k ∈ Z', closure (F.openPiece φ (z k))
  have hKc : IsCompact Kept := (hK.union (isCompact_iUnion fun k =>
    P.isCompact_side.inter_right (isClosed_le continuous_const (F.continuous_core k)))).union
      (Z'.finite_toSet.isCompact_biUnion fun k _ =>
        F.isCompact_discSet.of_isClosed_subset isClosed_closure (hclS _))
  have hKm : Disjoint Kept (D \ B ∪ G) := by
    refine disjoint_left.2 fun v hv hvm => ?_
    rcases hv with (hvK | hvC) | hvP
    · rcases hvm with hvm | hvG
      · obtain ⟨k, y, hy, hy0⟩ := h.kept_reach v ⟨hvK, hDd hvm.1⟩
        refine disjoint_left.1 (disjoint_moved_of_reach hX
          (C := connectedComponentIn (K ∩ S) v) isPreconnected_connectedComponentIn
          (fun w hw => (connectedComponentIn_subset _ _ hw).2)
          (((h.disjoint_kept i hi).symm.mono_right subset_union_left).mono
            (fun w hw => (connectedComponentIn_subset _ _ hw).1) hBG) ⟨y, hy, .inr ⟨k, hy0⟩⟩)
          (mem_connectedComponentIn (show v ∈ K ∩ S from ⟨hvK, hDd hvm.1⟩)) hvm
      · exact disjoint_left.1 (h.disjoint_kept i hi) (.inr (hGR hvG)) hvK
    · obtain ⟨k, -, hk⟩ := mem_iUnion.1 hvC
      exact (hX.core_neg v hvm k).not_ge hk
    · obtain ⟨k, hk, hvk⟩ := mem_iUnion₂.1 hvP
      exact disjoint_left.1 (hfree k hk) hvk hvm
  let U₀ := (⋃ k ∈ Z', closure (F.openPiece φ (z k)))ᶜ ∩
    interior {y | ∀ k ∈ Z', y ∈ closure (R k) → b y ≤ 0}
  have hU₀ : IsOpen U₀ :=
    (Z'.finite_toSet.isClosed_biUnion fun k _ => isClosed_closure).isOpen_compl.inter
      isOpen_interior
  have hGU₀ : G ⊆ U₀ := fun g hg => by
    refine ⟨fun hgP => ?_, mem_interior_iff_mem_nhds.2
      ((eventually_all_finite Z'.finite_toSet).2 fun k hk => h.eventually_nonpos hφ hpos hi hX
        hzm hBG hGR (hZ'.1 hk).1 (hZ'.1 hk).2.1 (hZ'.1 hk).2.2 hg)⟩
    obtain ⟨k, hk, hgk⟩ := mem_iUnion₂.1 hgP
    exact disjoint_left.1 (hfree k hk) hgk (.inr hg)
  -- the patches at which the counted part ends
  let Gall := closure (R i) ∩ φ ⁻¹' {1}
  let G₁ := {g ∈ G | (connectedComponentIn Gall g ∩ closure Qe).Nonempty}
  have hloc : ∀ g ∈ G, ∀ᶠ v in 𝓝 g, v ∈ G →
      connectedComponentIn Gall v = connectedComponentIn Gall g := fun g hg => by
    filter_upwards [hR.eventually_mem_patch hφ hpos (mem_connectedComponentIn (hGR hg))]
      with v hv hvG
    exact (connectedComponentIn_eq (hv (hGR hvG))).symm
  have hclosedG : ∀ p : Set N → Prop, IsClosed {g ∈ G | p (connectedComponentIn Gall g)} :=
    fun p => isClosed_of_closure_subset fun g hg => by
      have hgG : g ∈ G :=
        closure_minimal (fun v hv => hv.1) hX.isCompact_patches.isClosed hg
      obtain ⟨v, hv, hvG, hvp⟩ := mem_closure_iff_nhds.1 hg _ (hloc g hgG)
      exact ⟨hgG, hv hvG ▸ hvp⟩
  have hG₁c : IsClosed G₁ := hclosedG fun A => (A ∩ closure Qe).Nonempty
  have hG₂c : IsClosed (G \ G₁) := by
    rw [show G \ G₁ = {g ∈ G | ¬ (connectedComponentIn Gall g ∩ closure Qe).Nonempty} by
      ext g; simp +contextual [G₁]]
    exact hclosedG fun A => ¬ (A ∩ closure Qe).Nonempty
  have hside : ∀ x ∈ B ∩ G₁, ∀ᶠ y in 𝓝 x, y ∈ B → y ∉ G → y ∈ Qe := by
    rintro x ⟨hxB, hxG, q, hqC, hqQ⟩
    exact (h.eventually_mem_of_patch hφ hpos hi hd hX hBG hGR hxB hxG hqC
      (closure_mono sdiff_subset hqQ)).mono fun y hy hyB hyG => ⟨hy hyB hyG, fun hm => hm.2 hyB⟩
  obtain ⟨F', ⟨e, he⟩, -, -, hpos', hcross, hnew, -, hag, ⟨V, hV, hKV, hlink, hbodyV⟩, -⟩ :=
    hX.exists_split hφ hpos hb hG hKc hKm (sdiff_subset.trans h.screen_subset) hTec
      (disjoint_left.2 fun x hx => hx.1.2) hbodyE hQeS hQeloc (G₁ := G₁) (fun g hg => hg.1)
      hG₁c hG₂c (fun g hg => ⟨hg.2, g, mem_connectedComponentIn (hGR hg.2), hg.1⟩) hside hU₀ hGU₀
  let S' := discSet P F'.core F'.disc
  have hagree : ∀ x ∈ Kept ∪ Te \ G, ∀ᶠ y in 𝓝 x, y ∈ S' ↔ y ∈ S := hag.2
  have hPK : ∀ k ∈ Z', closure (F.openPiece φ (z k)) ⊆ Kept := fun k hk v hv =>
    .inr (mem_biUnion hk hv)
  have hgerm : ∀ k ∈ Z', ∀ x ∈ F.openPiece φ (z k), F'.disc =ᶠ[𝓝 x] F.disc := fun k hk x hx => by
    have hxS' : x ∈ S' := (hagree x (.inl (hPK k hk (subset_closure hx)))).self_of_nhds.2
      (F.openPiece_subset φ _ hx).1
    rcases hnew x hxS' with hU | ⟨-, -, hg⟩
    · exact absurd (mem_biUnion hk (subset_closure hx)) hU.1.1
    · exact hg
  have hpock : ∀ k ∈ Z', F'.IsPocket φ (z k) (s k) (σ k) (R k) := fun k hk =>
    (h.isPocket k (hZ'.1 hk).1).congr hφc (fun l => (he l).1)
      (fun x hx => hagree x (.inl (hPK k hk hx))) (hgerm k hk)
  have hpiece : ∀ k ∈ Z', F'.openPiece φ (z k) = F.openPiece φ (z k) := fun k hk =>
    openPiece_congr hφc (h.isPocket k (hZ'.1 hk).1).mem (h.isPocket k (hZ'.1 hk).1).core_free
      fun x hx => hagree x (.inl (hPK k hk hx))
  let T' := Te \ G
  let Q' := {x | (connectedComponentIn (S' \ T') x ∩ (Qe ∩ V)).Nonempty}
  have hQ'V : ∀ x ∈ Q' ∩ V, x ∈ Q := by
    suffices hh : ∀ x ∈ Q' ∩ V, x ∈ Qe from fun x hx => (hh x hx).1
    rintro x ⟨⟨c, hc, hcQ⟩, hxV⟩
    refine hlink c hcQ ⟨?_, hxV⟩
    rw [← connectedComponentIn_eq hc]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨c, hc⟩)
  -- the crossings of the other patches are in the screen
  have hpatchT : ∀ k ∈ Z', ∀ w ∈ closure (R k) ∩ φ ⁻¹' {1}, w ∈ S' → w ∈ T' := by
    intro k hk w hw hwS'
    obtain ⟨hwd, hwm⟩ := hcross ⟨hwS', hw.2⟩
    obtain ⟨l, hl, hwl⟩ :=
      mem_iUnion₂.1 (h.closure_inter_discSet k (hZ'.1 hk).1 ⟨hw.1, hwd.1⟩)
    exact ⟨⟨h.rim l hl ⟨hwl, hw.2⟩, fun hm => hwm (.inl hm)⟩, fun hwG => hwm (.inr hwG)⟩
  have hKK : ∀ {v}, v ∈ K → v ∈ Kept := fun hv => .inl (.inl hv)
  refine ⟨F', Z', T', Q', Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, by simp⟩), hpos',
    ⟨e, he⟩, ⟨hag.1, fun x hx => hagree x (.inl (hKK hx))⟩, fun x hx => (hcross hx).1,
    ⟨V, hV, fun x hx => hKV (hx.imp (fun h' => .inl (hKK h')) id), hQ'V⟩, ?_⟩
  refine ⟨hpock, fun k hk l hl hkl => ?_, fun k hk => ?_, fun k hk => ?_, fun y hy => ?_,
    fun x hx => ?_, hX.isClosed_diff_patches hb hTec (sdiff_subset.trans h.screen_subset),
    fun x hx => ?_, fun x hx => ?_, fun k hk x hx => ?_, fun x hx => ?_, ?_, fun x hx => ?_,
    fun x hx y hy => ?_, fun k hk hkQ => ?_, fun k hk x hx hq => ?_⟩
  · rw [hpiece k hk, hpiece l hl]
    exact h.disjoint k (hZ'.1 hk).1 l (hZ'.1 hl).1 hkl
  · -- the other pockets come to the new discs in the pieces that stay
    rintro x ⟨hxR, hxS'⟩
    rcases hnew x hxS' with ⟨hU, hbx⟩ | ⟨hxS, hxm, -⟩
    · exact absurd (interior_subset hU.2 k hk hxR) hbx.not_ge
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 (h.closure_inter_discSet k (hZ'.1 hk).1 ⟨hxR, hxS⟩)
    by_cases hlZ : l ∈ Z'
    · exact mem_biUnion hlZ (by rwa [hpiece l hlZ])
    · refine absurd (closure_minimal ?_ hX.isClosed_moved hxl) hxm
      by_cases hli : l = i
      · exact hli ▸ hpieceM.trans subset_union_left
      · exact (not_not.1 fun hn => hlZ (hZ'.2 ⟨hl, hli, hn⟩)).trans subset_union_left
  · rw [hpiece k hk]
    exact h.disjoint_kept k (hZ'.1 hk).1
  · have heq : K ∩ S' = K ∩ S := Set.ext fun v =>
      and_congr_right fun hv => (hagree v (.inl (hKK hv))).self_of_nhds
    obtain ⟨l, hl⟩ := h.kept_reach y (heq ▸ hy)
    refine ⟨e.symm l, ?_⟩
    rw [(he _).1, e.apply_symm_apply, show K ∩ discSet P F'.core F'.disc = K ∩ S from heq]
    exact hl
  · exact ⟨(hagree x (.inr hx)).self_of_nhds.2 (h.screen_subset hx.1.1).1,
      (h.screen_subset hx.1.1).2⟩
  · filter_upwards [h.screen_open x hx.1.1] with y hy hyS' hy1
    obtain ⟨hyd, hym⟩ := hcross ⟨hyS', hy1⟩
    exact ⟨⟨hy hyd.1 hy1, fun hm => hym (.inl hm)⟩, fun hyG => hym (.inr hyG)⟩
  · have hxm := disjoint_left.1 hKm (hKK (h.kept_screen hx).2)
    exact ⟨⟨⟨(h.kept_screen hx).1, fun hm => hxm (.inl hm)⟩, fun hxG => hxm (.inr hxG)⟩,
      (h.kept_screen hx).2⟩
  · rw [hpiece k hk] at hx
    have hxm := disjoint_left.1 (hfree k hk) hx.1
    exact ⟨⟨h.rim k (hZ'.1 hk).1 hx, fun hm => hxm (.inl hm)⟩, fun hxG => hxm (.inr hxG)⟩
  · rcases h.cover hx.1.1 with hx₀ | hxP
    · exact .inl hx₀
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hxP
    have hki : k ≠ i := by
      rintro rfl
      by_cases hxB : x ∈ B
      · exact hx.2 (h.kept_inter_closure_subset hi hX hzm hGR ⟨hxB, hxk⟩)
      · exact hx.1.2 ⟨closure_minimal (hpieceM.trans sdiff_subset)
          (F.isCompact_of_mem_discs hX.mem_discs).isClosed hxk, hxB⟩
    have hk' : k ∈ Z' := hZ'.2 ⟨hk, hki, fun hsub =>
      (closure_minimal (hsub.trans subset_union_left) hX.isClosed_moved hxk).elim hx.1.2 hx.2⟩
    exact .inr (mem_biUnion hk' (by rwa [hpiece k hk']))
  · rintro x ⟨hxS', l, c, hc, hc0⟩
    have hcV : c ∈ V := hKV (.inl (.inl (.inl (.inr (mem_iUnion.2 ⟨e l,
      (connectedComponentIn_subset _ _ hc).1.1.1,
      show 0 ≤ F.core (e l) c from ((he l).1 ▸ hc0).ge⟩)))))
    exact ⟨c, hc, hbodyV ⟨⟨connectedComponentIn_subset _ _ hc, l, c,
      mem_connectedComponentIn (connectedComponentIn_subset _ _ hc), hc0⟩, hcV⟩, hcV⟩
  · obtain ⟨c, hc, -⟩ := hx
    exact connectedComponentIn_nonempty_iff.1 ⟨c, hc⟩
  · obtain ⟨c, hc, hcQ⟩ := hx
    exact ⟨c, connectedComponentIn_eq hy ▸ hc, hcQ⟩
  · have hkK := hPK k hk (subset_closure (mem_openPiece (h.isPocket k (hZ'.1 hk).1).mem))
    exact h.notMem k (hZ'.1 hk).1 (hQ'V _ ⟨hkQ, hKV (.inl (.inl hkK))⟩)
  · rintro y ⟨hyC, hyS'⟩
    obtain ⟨q, hqC, hqQ⟩ := hq
    have hqR := connectedComponentIn_subset _ _ hqC
    have hQ'S : closure Q' ⊆ S' := closure_minimal
      (fun v ⟨c, hc, _⟩ => (connectedComponentIn_nonempty_iff.1 ⟨c, hc⟩).1)
      F'.isCompact_discSet.isClosed
    have hqT := hpatchT k hk q hqR (hQ'S hqQ)
    have hqQ' : q ∈ closure Q := mem_closure_iff_frequently.2
      (((mem_closure_iff_frequently.1 hqQ).and_eventually
        (hV.eventually_mem (hKV (.inl (.inr hqT))))).mono fun v hv => hQ'V v hv)
    have hyR := connectedComponentIn_subset _ _ hyC
    have hyT := hpatchT k hk y hyR hyS'
    have hyQ : y ∈ closure Q := h.separated k (hZ'.1 hk).1 x hx ⟨q, hqC, hqQ'⟩
      ⟨hyC, (h.screen_subset hyT.1.1).1⟩
    refine mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 hyQ).and_eventually
      ((hagree y (.inr hyT)).and ((hV.eventually_mem (hKV (.inl (.inr hyT)))).and
        (hX.isClosed_moved.isOpen_compl.mem_nhds fun hm => hm.elim hyT.1.2 hyT.2)))).mono ?_)
    rintro v ⟨hvQ, hvS, hvV, hvm⟩
    have hv' : v ∈ S' \ T' :=
      ⟨hvS.2 (h.subset_discs hvQ).1, fun hvT => (h.subset_discs hvQ).2 hvT.1.1⟩
    exact ⟨v, mem_connectedComponentIn hv', ⟨hvQ, fun hm => hvm (.inl hm)⟩, hvV⟩

/-- **A cascade of reroutings.** A frame with the same cores and no new crossings agrees with the
old one near what is kept, and off the kept screen what reaches a core meets the sutures and the
kept set only in the counted part. -/
theorem exists_frame (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ) (hK : IsCompact K)
    (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge)
    (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) :
    ∃ F' : Frame O P, (∃ e : Fin F'.card ≃ Fin F.card, ∀ i, F'.core i = F.core (e i) ∧
        F'.label i = F.label (e i)) ∧
      F'.IsTransversal φ ∧ F.AgreesNear F' K ∧
      discSet P F'.core F'.disc ∩ φ ⁻¹' {1} ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1} ∧
      ∃ U, IsOpen U ∧ K ⊆ U ∧ F'.body T₀ ∩ (P.sutures ∪ U) ⊆ Q := by
  induction hn : Z.card using Nat.strong_induction_on generalizing F Z T Q with
  | _ n ih =>
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · have hT : T = T₀ := Subset.antisymm (fun x hx => by simpa using h.cover hx)
      fun x hx => (h.kept_screen hx).1
    exact ⟨F, ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩, hpos,
      ⟨⟨Equiv.refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ _ => Eventually.of_forall fun _ => Iff.rfl⟩,
      subset_rfl, univ, isOpen_univ, subset_univ K, fun x hx => h.body_subset (hT ▸ hx.1)⟩
  obtain ⟨F₁, Z₁, T₁, Q₁, hlt, hpos₁, ⟨e₁, he₁⟩, hag₁, hsub₁, ⟨V, hV, hKV, hQ₁⟩, h₁⟩ :=
    h.exists_step hφ hpos hK hN hm hP hne hE hchild hinc hZ
  obtain ⟨F', ⟨e, he⟩, hpos', hag, hsub, U, hU, hKU, hQ'⟩ := ih _ (hn ▸ hlt) h₁ hpos₁ rfl
  refine ⟨F', ⟨e.trans e₁, fun i => ⟨(he i).1.trans (he₁ _).1, (he i).2.trans (he₁ _).2⟩⟩, hpos',
    ⟨⟨e.trans e₁, fun i => ⟨?_, ?_, (he i).2.trans (he₁ _).2⟩⟩, fun x hx => ?_⟩,
    hsub.trans hsub₁, U ∩ V, hU.inter hV, subset_inter hKU (subset_union_left.trans hKV),
    fun x hx => hQ₁ ⟨hQ' ⟨hx.1, hx.2.imp id And.left⟩,
      hx.2.elim (fun hs => hKV (.inr hs)) And.right⟩⟩
  · simp only [(he i).1, (he₁ _).1, Equiv.trans_apply]
  · simp only [(he i).1, (he₁ _).1, Equiv.trans_apply]
  · filter_upwards [hag.2 x hx, hag₁.2 x hx] with y hy hy₁
    exact hy.trans hy₁

end Frame.IsCascade

end Canon.Sutured

end
