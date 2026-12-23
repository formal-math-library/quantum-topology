import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.BandPush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Basic

/-!
# Where a pocket comes to the edge and to the sheet

Where a pocket comes to the edge the suture sign is that of the pocket, so it keeps off the
sutures; to the sheet it comes only from one side; and it meets no core, as each core holds a loop
that bounds no disc in the piece.

## Main results

* `Canon.Sutured.Frame.IsPocket.sign_pos_of_mem_closure`
* `Canon.Sutured.Frame.IsPocket.eventually_mem_iff_edge`,
  `Canon.Sutured.Frame.IsPocket.eventually_mem_iff_edge_piece`,
  `Canon.Sutured.Frame.IsPocket.eventually_mem_iff_sheet`,
  `Canon.Sutured.Frame.IsPocket.eventually_mem_iff_arc`
* `Canon.Sutured.Frame.IsPocket.core_neg_of_mem_closure`
* `Canon.Sutured.Piece.exists_sideBox`, `Canon.Sutured.Frame.isPreconnected_core`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} {φ : N → ℂ}

/-- The numbers of one sign are convex, and zero adheres to them. -/
private theorem convex_halfLine {c : ℝ} (hc : c ≠ 0) :
    Convex ℝ {a : ℝ | 0 < c * a} ∧ (0 : ℝ) ∈ closure {a : ℝ | 0 < c * a} := by
  refine ⟨(convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ c), ?_⟩
  refine mem_closure_of_tendsto (f := fun t => t * c) (b := 𝓝[>] (0 : ℝ))
    (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul c)).mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  show 0 < c * (t * c)
  nlinarith [mul_pos ht (mul_self_pos.2 hc)]

/-- Where a map is a submersion, and with the height one on the edge, the open piece over a convex
set of its values is connected in small boxes and comes near each point over the closure. -/
theorem Piece.exists_sideBox {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : N → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {x : N}
    (hx : 0 ≤ P.height x)
    (hsurj : P.height x ≠ 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x))
    (hsurj0 : P.height x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, G y)) x))
    {U : Set N} (hU : U ∈ 𝓝 x) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ C : Set V, Convex ℝ C →
      IsPreconnected {y | y ∈ W ∧ 0 < P.height y ∧ G y ∈ C} ∧
      ∀ y ∈ W, 0 ≤ P.height y → G y ∈ closure C →
        y ∈ closure {v | v ∈ W ∧ 0 < P.height v ∧ G v ∈ C} := by
  rcases hx.eq_or_lt with h0 | hpos
  · obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space hG) (hsurj0 h0.symm) hU
    refine ⟨W, hW, hxW, hWU, fun C hC => ?_⟩
    obtain ⟨h1, h2⟩ := hbox _ ((convex_Ioi (0 : ℝ)).prod hC)
    refine ⟨h1, fun y hy hy0 hyC => h2 y hy ?_⟩
    rw [closure_prod_eq, closure_Ioi]
    exact ⟨hy0, hyC⟩
  · obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box hG (hsurj hpos.ne')
      (inter_mem hU ((isOpen_lt continuous_const P.continuous_height).mem_nhds hpos))
    refine ⟨W, hW, hxW, fun y hy => (hWU hy).1, fun C hC => ?_⟩
    obtain ⟨h1, h2⟩ := hbox C hC
    have heq : {y | y ∈ W ∧ 0 < P.height y ∧ G y ∈ C} = W ∩ G ⁻¹' C :=
      Set.ext fun y => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hWU h.1).2, h.2⟩⟩
    rw [heq]
    exact ⟨h1, fun y hy _ hyC => h2 y hy hyC⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A core in the piece is connected, as the core and its mouth are. -/
theorem Frame.isPreconnected_core (F : Frame O P) (i : Fin F.card) :
    IsPreconnected {v | 0 ≤ P.height v ∧ 0 ≤ F.core i v} := by
  refine isPreconnected_of_union_of_inter (B := {v | P.height v ≤ 0 ∧ 0 ≤ F.core i v})
    ((isClosed_le continuous_const P.continuous_height).inter
      (isClosed_le continuous_const (F.continuous_core i)))
    ((isClosed_le P.continuous_height continuous_const).inter
      (isClosed_le continuous_const (F.continuous_core i))) ?_ ?_
  · convert (F.isStage i).isConnected.isPreconnected using 1
    ext v
    exact ⟨fun h => h.elim (fun h => h.2) (fun h => h.2),
      fun hv => (le_total 0 (P.height v)).imp (fun h => ⟨h, hv⟩) fun h => ⟨h, hv⟩⟩
  · obtain ⟨e⟩ := F.mouth i
    have : PreconnectedSpace {v | P.height v = 0 ∧ 0 ≤ F.core i v} := by
      have := isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
      exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
    convert isPreconnected_iff_preconnectedSpace.2 this using 1
    ext v
    exact ⟨fun h => ⟨le_antisymm h.2.1 h.1.1, h.1.2⟩,
      fun h => ⟨⟨h.1.ge, h.2⟩, ⟨h.1.le, h.2⟩⟩⟩

namespace Frame.IsPocket

variable [T2Space N] [SigmaCompactSpace N] {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N}

omit [SigmaCompactSpace N] in
/-- The piece comes to no core. -/
theorem core_neg_of_mem_closure_piece (h : F.IsPocket φ z s σ R) (hpos : F.IsTransversal φ)
    (hφ : Continuous φ) {x : N} (hx : x ∈ closure (F.openPiece φ z)) (i : Fin F.card) :
    F.core i x < 0 := by
  have hxS : x ∈ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hx
  refine lt_of_le_of_ne (hxS.1.2 i) fun hi => ?_
  by_cases hxU : x ∈ P.openCut φ
  · exact disjoint_left.1 (h.core_free i) (closure_openPiece_inter ⟨hx, hxU⟩) hi
  have hne : φ x ≠ 1 := hpos.off_cores i x hxS.1.1 hi.ge
  have h0 : P.height x = 0 := le_antisymm
    (not_lt.1 fun h0 => hxU (Piece.mem_openCut h0 hne)) hxS.1.1
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  obtain ⟨W, hW, hxW, hWU, himg, -, hbox⟩ := exists_submersion_box
    (P.isCompactSide.contMDiff.prodMk_space ((F.isStage i).isCompactSide.contMDiff.prodMk_space hd))
    (F.transverse_mouth i x hxS h0 hi)
    (inter_mem (F.eventually_mem_discSet_iff hxS) ((hφ.continuousAt.eventually_ne hne)))
  have huniq : ∀ j, F.core j x = 0 → j = i := fun j hj => by
    by_contra hne'
    exact (F.disjoint hne').le_bot ⟨hj.ge, hi.ge⟩
  set T := W ∩ (fun y => (P.height y, F.core i y, (F.disc y).im)) ⁻¹'
    (Ioi (0 : ℝ) ×ˢ Iic (0 : ℝ) ×ˢ ({0} : Set ℝ))
  have hT : T ⊆ discSet P F.core F.disc ∩ P.openCut φ := fun y hy =>
    ⟨(hWU hy.1).1.2 ⟨le_of_lt hy.2.1, fun j hj => huniq j hj ▸ hy.2.2.1, hy.2.2.2⟩,
      Piece.mem_openCut hy.2.1 (hWU hy.1).2⟩
  obtain ⟨k, hkW, hkK⟩ := mem_closure_iff_nhds.1 hx W (hW.mem_nhds hxW)
  have hkT : k ∈ T := by
    obtain ⟨hkS, hkU⟩ := F.openPiece_subset φ z hkK
    obtain ⟨hk0, hkc, hkd⟩ := (hWU hkW).1.1 hkS
    exact ⟨hkW, Piece.pos_of_mem_openCut hkU, hkc i hi, hkd⟩
  have hsub : T ⊆ F.openPiece φ z := by
    rw [← openPiece_eq hkK]
    exact ((hbox _ ((convex_Ioi _).prod ((convex_Iic _).prod (convex_singleton _)))).1
      ).subset_connectedComponentIn hkT hT
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ((t, 0, 0) : ℝ × ℝ × ℝ) ∈
      (fun y => (P.height y, F.core i y, (F.disc y).im)) '' W :=
    ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0, 0, 0) rfl).eventually
      (himg.mem_nhds ⟨x, hxW, by simp [h0, hi, show F.disc x = 1 from hxS.2]⟩)
  obtain ⟨t, ⟨y, hyW, hy⟩, ht : 0 < t⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
  simp only [Prod.mk.injEq] at hy
  exact disjoint_left.1 (h.core_free i)
    (hsub ⟨hyW, show 0 < P.height y from hy.1 ▸ ht, hy.2.1.le, hy.2.2⟩) hy.2.1

variable (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ)
include h hφ

omit [SigmaCompactSpace N] in
/-- Near a point of the edge off the sheet and the piece to which it comes, the pocket is all of
the open piece. -/
theorem eventually_mem_iff_edge {x : N} (hx : x ∈ closure R) (h0 : P.height x = 0)
    (h1 : φ x ≠ 1) (hxK : x ∉ closure (F.openPiece φ z)) :
    ∀ᶠ y in 𝓝 x, y ∈ R ↔ 0 < P.height y := by
  have hφc := hφ.contMDiff.continuous
  obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box P.isCompactSide.contMDiff
    (surjective_mfderiv_of_ne_zero (P.isCompactSide.regular x h0))
    (inter_mem (hφc.continuousAt.eventually_ne h1) (isClosed_closure.isOpen_compl.mem_nhds hxK))
  obtain ⟨k, hkW, hkR⟩ := mem_closure_iff_nhds.1 hx W (hW.mem_nhds hxW)
  have hsub : W ∩ P.height ⁻¹' Ioi 0 ⊆ R := h.subset_of_isPreconnected hφc
    (hbox _ (convex_Ioi 0)).1 (fun y hy => Piece.mem_openCut hy.2 (hWU hy.1).1)
    (disjoint_left.2 fun y hy hyK => (hWU hy.1).2 (subset_closure hyK))
    ⟨k, ⟨hkW, Piece.pos_of_mem_openCut (h.subset hkR).1⟩, hkR⟩
  filter_upwards [hW.mem_nhds hxW] with y hy
  exact ⟨fun hyR => Piece.pos_of_mem_openCut (h.subset hyR).1, fun hy0 => hsub ⟨hy, hy0⟩⟩

variable (hpos : F.IsTransversal φ)
include hpos

omit [SigmaCompactSpace N] in
/-- Near a point of the edge off the sheet to which the piece comes, the pocket is one side of
the disc in the open piece. -/
theorem eventually_mem_iff_edge_piece {x : N} (hxK : x ∈ closure (F.openPiece φ z))
    (h0 : P.height x = 0) (h1 : φ x ≠ 1) :
    ∀ᶠ y in 𝓝 x, y ∈ R ↔ 0 < P.height y ∧ 0 < s * (F.disc y).im := by
  have hφc := hφ.contMDiff.continuous
  have hxS : x ∈ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hxK
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox hd hxS.1.1 (fun h => absurd h0 h)
    (fun _ => F.transverse_edge x hxS h0)
    (inter_mem (hφc.continuousAt.eventually_ne h1) (F.eventually_mem_discSet_iff hxS))
  have hcut : ∀ y ∈ W, 0 < P.height y → y ∈ P.openCut φ := fun y hy hy0 =>
    Piece.mem_openCut hy0 (hWU hy).1
  obtain ⟨k, hkW, hkK⟩ := mem_closure_iff_nhds.1 hxK W (hW.mem_nhds hxW)
  obtain ⟨hkS, hkU⟩ := F.openPiece_subset φ z hkK
  have hk0 := Piece.pos_of_mem_openCut hkU
  have hkd : (F.disc k).im = 0 := by simp [show F.disc k = 1 from hkS.2]
  have hline : {y | y ∈ W ∧ 0 < P.height y ∧ (F.disc y).im ∈ ({0} : Set ℝ)} ⊆ F.openPiece φ z := by
    rw [← openPiece_eq hkK]
    refine ((hbox _ (convex_singleton 0)).1).subset_connectedComponentIn ⟨hkW, hk0, hkd⟩ ?_
    exact fun y hy => ⟨(hWU hy.1).2.2 ⟨hy.2.1.le, fun j hj =>
      absurd hj (core_neg_of_mem_closure_piece h hpos hφc hxK j).ne, hy.2.2⟩, hcut y hy.1 hy.2.1⟩
  have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
  have key : ∀ c : ℝ, c ≠ 0 → ∀ y ∈ W, 0 < P.height y → 0 < c * (F.disc y).im →
      (y ∈ R ↔ 0 < c * s) := by
    intro c hc y hy hy0 hyc
    set Q := {v | v ∈ W ∧ 0 < P.height v ∧ (F.disc v).im ∈ {a : ℝ | 0 < c * a}}
    have hQd : Disjoint Q (F.openPiece φ z) := disjoint_left.2 fun v hv hvK => by
      simpa [show F.disc v = 1 from (F.openPiece_subset φ z hvK).1.2] using hv.2.2
    obtain ⟨hQc, hQcl⟩ := hbox _ (convex_halfLine hc).1
    obtain ⟨v, hv, hvQ⟩ := mem_closure_iff_nhds.1
      (hQcl k hkW hk0.le (hkd ▸ (convex_halfLine hc).2)) _ (h.eventually_near hφc hkK)
    constructor
    · intro hyR
      have hQR : Q ⊆ R := h.subset_of_isPreconnected hφc hQc (fun w hw => hcut w hw.1 hw.2.1) hQd
        ⟨y, ⟨hy, hy0, hyc⟩, hyR⟩
      nlinarith [hv.1 (hQR hvQ), show 0 < c * (F.disc v).im from hvQ.2.2, mul_self_pos.2 hc]
    · intro hcs
      refine h.subset_of_isPreconnected hφc hQc (fun w hw => hcut w hw.1 hw.2.1) hQd
        ⟨v, hvQ, hv.2 ?_⟩ ⟨hy, hy0, hyc⟩
      nlinarith [show 0 < c * (F.disc v).im from hvQ.2.2, mul_self_pos.2 hc, mul_self_pos.2 hs]
  filter_upwards [hW.mem_nhds hxW] with y hy
  constructor
  · intro hyR
    have hy0 := Piece.pos_of_mem_openCut (h.subset hyR).1
    refine ⟨hy0, ?_⟩
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.1 hle) with h' | h'
    · exact (h.subset hyR).2 (hline ⟨hy, hy0, (mul_eq_zero.1 h').resolve_left hs⟩)
    · nlinarith [(key (-s) (neg_ne_zero.2 hs) y hy hy0 (by linarith)).1 hyR, mul_self_pos.2 hs]
  · rintro ⟨hy0, hys⟩
    exact (key s hs y hy hy0 hys).2 (by nlinarith [h.mul_self_sign])

omit hpos [SigmaCompactSpace N] in
/-- A connected side of a box that the pocket enters gives it points of the edge. -/
private theorem exists_edge_point {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : N → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {x : N}
    (h0 : P.height x = 0)
    (hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, G y)) x))
    {U : Set N} (hU : U ∈ 𝓝 x) {C C' : Set V} (hC : Convex ℝ C) (hC' : C' ⊆ C)
    (hGx : G x ∈ closure C')
    (hsep : ∀ y ∈ U, 0 < P.height y → G y ∈ C → y ∈ P.openCut φ ∧ y ∉ F.openPiece φ z)
    (hR : x ∈ closure (R ∩ G ⁻¹' C)) :
    ∃ y ∈ U, y ∈ closure R ∧ P.height y = 0 ∧ G y ∈ C' := by
  obtain ⟨W, hW, hxW, hWU, himg, -, hbox⟩ := exists_submersion_box
    (P.isCompactSide.contMDiff.prodMk_space hG) hsurj hU
  obtain ⟨hpre, hcl⟩ := hbox _ ((convex_Ioi (0 : ℝ)).prod hC)
  obtain ⟨k, hkW, hkR, hkC⟩ := mem_closure_iff_nhds.1 hR W (hW.mem_nhds hxW)
  have hT : W ∩ (fun y => (P.height y, G y)) ⁻¹' (Ioi (0 : ℝ) ×ˢ C) ⊆ R :=
    h.subset_of_isPreconnected hφ.contMDiff.continuous hpre
      (fun y hy => (hsep y (hWU hy.1) hy.2.1 hy.2.2).1)
      (disjoint_left.2 fun y hy => (hsep y (hWU hy.1) hy.2.1 hy.2.2).2)
      ⟨k, ⟨hkW, Piece.pos_of_mem_openCut (h.subset hkR).1, hkC⟩, hkR⟩
  obtain ⟨g, hg, hgC⟩ := mem_closure_iff_nhds.1 hGx
    ((fun v => ((0 : ℝ), v)) ⁻¹' ((fun y => (P.height y, G y)) '' W))
    ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (himg.mem_nhds ⟨x, hxW, by simp [h0]⟩))
  obtain ⟨y, hyW, hy⟩ := hg
  simp only [Prod.mk.injEq] at hy
  refine ⟨y, hWU hyW, closure_mono hT (hcl y hyW ?_), hy.1, hy.2 ▸ hgC⟩
  rw [closure_prod_eq, closure_Ioi]
  exact ⟨hy.1.ge, subset_closure (hC' (hy.2 ▸ hgC))⟩

omit [SigmaCompactSpace N] in
/-- The pocket comes to the edge only where the suture sign is that of the pocket. -/
theorem sign_pos_of_mem_closure {x : N} (hx : x ∈ closure R) (h0 : P.height x = 0) :
    0 < σ * P.sign x := by
  have hφc := hφ.contMDiff.continuous
  have hsc := P.continuous_sign
  have hσ : σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hσC : (0 : ℝ) ∈ closure {a : ℝ | 0 < -σ * a} := (convex_halfLine (neg_ne_zero.2 hσ)).2
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hKS : closure (F.openPiece φ z) ⊆ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed
  have hKd : ∀ y ∈ closure (F.openPiece φ z), (F.disc y).im = 0 := fun y hy => by
    simp [show F.disc y = 1 from (hKS hy).2]
  -- away from the sheet and the piece the sign cannot be the other one
  have hoff : ∀ x ∈ closure R, P.height x = 0 → φ x ≠ 1 → x ∉ closure (F.openPiece φ z) →
      0 ≤ σ * P.sign x := by
    intro x hx h0 h1 hxK
    by_contra! hneg
    have hev : ∀ᶠ y in 𝓝 x, σ * P.cutSign φ y < 0 := by
      refine ((continuous_const.mul
        (Piece.contMDiff_cutSign hφ.contMDiff).continuous).continuousAt).eventually_lt_const ?_
      show σ * P.cutSign φ x < 0
      rw [show P.cutSign φ x = Piece.cutGauge φ x * P.sign x by simp [Piece.cutSign, h0]]
      nlinarith [show 0 < Piece.cutGauge φ x from Complex.normSq_pos.2 (sub_ne_zero.2 h1)]
    obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box P.isCompactSide.contMDiff
      (surjective_mfderiv_of_ne_zero (P.isCompactSide.regular x h0))
      (inter_mem (h.eventually_mem_iff_edge hφ hx h0 h1 hxK) hev)
    refine h.notMem_closure_of_sign hφc (hbox _ (convex_Ioi 0)).1
      (fun y hy => (hWU hy.1).1.2 hy.2) (fun y hy => le_of_lt (hWU hy.1).2) (le_of_eq h0.symm)
      (fun hU => (Piece.pos_of_mem_openCut hU).ne' h0)
      ((hbox _ (convex_Ioi 0)).2 x hxW (by rw [closure_Ioi]; exact h0.ge))
  by_contra! hle
  -- else a point of the edge of the other sign is near, off the sheet and the piece
  suffices hex : ∃ y ∈ closure R, P.height y = 0 ∧ φ y ≠ 1 ∧ y ∉ closure (F.openPiece φ z) ∧
      σ * P.sign y < 0 by
    obtain ⟨y, hy, hy0, hy1, hyK, hyn⟩ := hex
    exact (hoff y hy hy0 hy1 hyK).not_gt hyn
  by_cases hxK : x ∈ closure (F.openPiece φ z)
  · have hxS := hKS hxK
    by_cases h1 : φ x = 1
    · -- the piece reaches the rim of the sheet off the sutures
      have hlt : σ * P.sign x < 0 := lt_of_le_of_ne hle <| mul_ne_zero hσ fun hs =>
        hpos.off_sutures x hxS ⟨h0, hs⟩ h1
      set G : N → ℝ × ℝ := fun y => ((φ y).im, (F.disc y).im)
      have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ G := hφ.contMDiff_im.prodMk_space hd
      have hev : ∀ᶠ y in 𝓝 x, σ * P.sign y < 0 ∧ 0 < (φ y).re :=
        ((continuous_const.mul hsc).continuousAt.eventually_lt_const hlt).and
          (continuousAt_const.eventually_lt (Complex.continuous_re.comp hφc).continuousAt
            (by simp [h1]))
      obtain ⟨c, c', hc, hc', hRc⟩ : ∃ c c' : ℝ, c ≠ 0 ∧ c' ≠ 0 ∧
          x ∈ closure (R ∩ G ⁻¹' ({a | 0 < c * a} ×ˢ {a | 0 < c' * a})) := by
        by_contra! hno
        obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox hG h0.ge (fun h => absurd h0 h)
          (fun _ => hpos.transverse_edge x hxS h0 h1)
          (inter_mem hev (inter_mem (inter_mem
            (isClosed_closure.isOpen_compl.mem_nhds (hno 1 1 one_ne_zero one_ne_zero))
            (isClosed_closure.isOpen_compl.mem_nhds (hno 1 (-1) one_ne_zero (by norm_num))))
            (inter_mem
              (isClosed_closure.isOpen_compl.mem_nhds (hno (-1) 1 (by norm_num) one_ne_zero))
              (isClosed_closure.isOpen_compl.mem_nhds
                (hno (-1) (-1) (by norm_num) (by norm_num))))))
        obtain ⟨k, hkW, hkR⟩ := mem_closure_iff_nhds.1 hx W (hW.mem_nhds hxW)
        have hmem : ∀ c c' : ℝ, c ≠ 0 → c' ≠ 0 → 0 ≤ c * (φ k).im → 0 ≤ c' * (F.disc k).im →
            (φ k).im ≠ 0 → k ∈ closure (R ∩ G ⁻¹' ({a | 0 < c * a} ×ˢ {a | 0 < c' * a})) := by
          intro c c' hc hc' hv hdk hv0
          have hcl : G k ∈ closure ({a : ℝ | 0 < c * a} ×ˢ {a : ℝ | 0 < c' * a}) := by
            rw [closure_prod_eq]
            refine ⟨subset_closure (lt_of_le_of_ne hv (mul_ne_zero hc hv0).symm), ?_⟩
            rcases hdk.eq_or_lt with h' | h'
            · show (F.disc k).im ∈ closure _
              rw [show (F.disc k).im = 0 from (mul_eq_zero.1 h'.symm).resolve_left hc']
              exact (convex_halfLine hc').2
            · exact subset_closure h'
          have hk := (hbox _ ((convex_halfLine hc).1.prod (convex_halfLine hc').1)).2 k hkW
            (Piece.pos_of_mem_openCut (h.subset hkR).1).le hcl
          refine closure_mono ?_ ((h.isOpen hφc).inter_closure ⟨hkR, hk⟩)
          exact fun y hy => ⟨hy.1, hy.2.2.2⟩
        have hk1 : (φ k).im ≠ 0 := fun hv0 => Piece.ne_one_of_mem_openCut (h.subset hkR).1
          (hφ.eq_one_of_im_eq_zero (Piece.pos_of_mem_openCut (h.subset hkR).1).le hv0
            (hWU hkW).1.2.le)
        rcases le_total 0 (φ k).im with hv | hv <;> rcases le_total 0 (F.disc k).im with hk' | hk'
        · exact (hWU hkW).2.1.1 (hmem 1 1 one_ne_zero one_ne_zero (by linarith) (by linarith) hk1)
        · exact (hWU hkW).2.1.2
            (hmem 1 (-1) one_ne_zero (by norm_num) (by linarith) (by linarith) hk1)
        · exact (hWU hkW).2.2.1
            (hmem (-1) 1 (by norm_num) one_ne_zero (by linarith) (by linarith) hk1)
        · exact (hWU hkW).2.2.2
            (hmem (-1) (-1) (by norm_num) (by norm_num) (by linarith) (by linarith) hk1)
      obtain ⟨y, hyU, hy, hy0, hyG⟩ := exists_edge_point h hφ hG h0
        (hpos.transverse_edge x hxS h0 h1) hev
        ((convex_halfLine hc).1.prod (convex_halfLine hc').1) subset_rfl
        (by
          rw [closure_prod_eq]
          simp only [G, h1, Complex.one_im, show F.disc x = 1 from hxS.2]
          exact ⟨(convex_halfLine hc).2, (convex_halfLine hc').2⟩)
        (fun y _ hy0 hyC => ⟨Piece.mem_openCut hy0 fun e => by simpa [G, e] using hyC.1,
          fun hyK => by simpa [G, hKd y (subset_closure hyK)] using hyC.2⟩) hRc
      exact ⟨y, hy, hy0, fun e => by simpa [G, e] using hyG.1,
        fun hyK => by simpa [G, hKd y hyK] using hyG.2, hyU.1⟩
    · -- the piece reaches the edge off the sheet
      have hne : ∀ᶠ y in 𝓝 x, φ y ≠ 1 := hφc.continuousAt.eventually_ne h1
      have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
      have hRs : x ∈ closure (R ∩ (fun y => (F.disc y).im) ⁻¹' {a | 0 < s * a}) := by
        refine mem_closure_iff_nhds.2 fun V hV => ?_
        obtain ⟨y, ⟨hy, hyR⟩, hyR'⟩ := mem_closure_iff_nhds.1 hx _
          (inter_mem hV (h.eventually_mem_iff_edge_piece hφ hpos hxK h0 h1))
        exact ⟨y, hy, hyR', (hyR.1 hyR').2⟩
      rcases hle.lt_or_eq with hlt | heq
      · obtain ⟨y, hyU, hy, hy0, hyd⟩ := exists_edge_point h hφ hd h0
          (F.transverse_edge x hxS h0)
          (inter_mem hne ((continuous_const.mul hsc).continuousAt.eventually_lt_const hlt))
          (convex_halfLine hs).1 subset_rfl
          (by simpa [show F.disc x = 1 from hxS.2] using (convex_halfLine hs).2)
          (fun y hy hy0 hyd => ⟨Piece.mem_openCut hy0 hy.1,
            fun hyK => by simp [hKd y (subset_closure hyK)] at hyd⟩) hRs
        exact ⟨y, hy, hy0, hyU.1, fun hyK => by simp [hKd y hyK] at hyd, hyU.2⟩
      · have hs0 : P.sign x = 0 := (mul_eq_zero.1 heq).resolve_left hσ
        obtain ⟨y, hyU, hy, hy0, hyG⟩ := exists_edge_point h hφ
          (P.contMDiff_sign.prodMk_space hd) h0 (F.transverse_sutures x hxS h0 hs0) hne
          ((convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_halfLine hs).1)
          (prod_mono (subset_univ {a | 0 < -σ * a}) subset_rfl)
          (by simpa [closure_prod_eq, hs0, show F.disc x = 1 from hxS.2] using
            And.intro hσC (convex_halfLine hs).2)
          (fun y hy hy0 hyd => ⟨Piece.mem_openCut hy0 hy,
            fun hyK => by simpa [hKd y (subset_closure hyK)] using hyd.2⟩)
          (by refine closure_mono ?_ hRs; exact fun y hy => ⟨hy.1, mem_univ _, hy.2⟩)
        exact ⟨y, hy, hy0, hyU, fun hyK => by simpa [hKd y hyK] using hyG.2,
          by linarith [show 0 < -σ * P.sign y from hyG.1]⟩
  · have hK : ∀ᶠ y in 𝓝 x, y ∉ closure (F.openPiece φ z) :=
      isClosed_closure.isOpen_compl.mem_nhds hxK
    by_cases h1 : φ x = 1
    · -- the rim of the sheet off the piece
      obtain ⟨c, hc, hRc⟩ : ∃ c : ℝ, c ≠ 0 ∧
          x ∈ closure (R ∩ (fun y => (φ y).im) ⁻¹' {a | 0 < c * a}) := by
        by_contra! hno
        obtain ⟨k, ⟨hk, hk', hre⟩, hkR⟩ := mem_closure_iff_nhds.1 hx _
          (inter_mem (isClosed_closure.isOpen_compl.mem_nhds (hno 1 one_ne_zero))
            (inter_mem (isClosed_closure.isOpen_compl.mem_nhds (hno (-1) (by norm_num)))
              ((isOpen_lt continuous_const (Complex.continuous_re.comp hφc)).mem_nhds
                (show 0 < (φ x).re by simp [h1]))))
        rcases lt_trichotomy (φ k).im 0 with hv | hv | hv
        · exact hk' (subset_closure ⟨hkR, show 0 < (-1 : ℝ) * _ by linarith⟩)
        · exact Piece.ne_one_of_mem_openCut (h.subset hkR).1 (hφ.eq_one_of_im_eq_zero
            (Piece.pos_of_mem_openCut (h.subset hkR).1).le hv (le_of_lt hre))
        · exact hk (subset_closure ⟨hkR, show 0 < (1 : ℝ) * _ by linarith⟩)
      rcases hle.lt_or_eq with hlt | heq
      · obtain ⟨y, hyU, hy, hy0, hyv⟩ := exists_edge_point h hφ hφ.contMDiff_im h0
          (hφ.transverse x h0 h1)
          (inter_mem hK ((continuous_const.mul hsc).continuousAt.eventually_lt_const hlt))
          (convex_halfLine hc).1 subset_rfl (by simpa [h1] using (convex_halfLine hc).2)
          (fun y hy hy0 hyv => ⟨Piece.mem_openCut hy0 fun e => by simp [e] at hyv,
            fun hyK => hy.1 (subset_closure hyK)⟩) hRc
        exact ⟨y, hy, hy0, fun e => by simp [e] at hyv, hyU.1, hyU.2⟩
      · have hs0 : P.sign x = 0 := (mul_eq_zero.1 heq).resolve_left hσ
        obtain ⟨y, hyU, hy, hy0, hyG⟩ := exists_edge_point h hφ
          (P.contMDiff_sign.prodMk_space hφ.contMDiff_im) h0 (hφ.transverse_sutures x h0 hs0 h1) hK
          ((convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_halfLine hc).1)
          (prod_mono (subset_univ {a | 0 < -σ * a}) subset_rfl)
          (by simpa [closure_prod_eq, hs0, h1] using And.intro hσC (convex_halfLine hc).2)
          (fun y hy hy0 hyv => ⟨Piece.mem_openCut hy0 fun e => by simpa [e] using hyv.2,
            fun hyK => hy (subset_closure hyK)⟩)
          (by refine closure_mono ?_ hRc; exact fun y hy => ⟨hy.1, mem_univ _, hy.2⟩)
        exact ⟨y, hy, hy0, fun e => by simpa [e] using hyG.2, hyU,
          by linarith [show 0 < -σ * P.sign y from hyG.1]⟩
    · rcases hle.lt_or_eq with hlt | heq
      · exact ⟨x, hx, h0, h1, hxK, hlt⟩
      · have hs0 : P.sign x = 0 := (mul_eq_zero.1 heq).resolve_left hσ
        obtain ⟨y, hyU, hy, hy0, hyG⟩ := exists_edge_point h hφ P.contMDiff_sign h0
          (P.transverse x h0 (by simp [hs0])) (inter_mem (hφc.continuousAt.eventually_ne h1) hK)
          convex_univ (subset_univ {a | 0 < -σ * a}) (by simpa [hs0] using hσC)
          (fun y hy hy0 _ => ⟨Piece.mem_openCut hy0 hy.1, fun hyK => hy.2 (subset_closure hyK)⟩)
          (by refine closure_mono ?_ hx; exact fun y hy => ⟨hy, mem_univ _⟩)
        exact ⟨y, hy, hy0, hyU.1, hyU.2, by linarith [show 0 < -σ * P.sign y from hyG]⟩

omit hpos [SigmaCompactSpace N] in
/-- A connected part of the open cut on the side of the wrong sign keeps off the sheet. -/
private theorem notMem_closure_sheet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : N → V} (π : V →L[ℝ] ℝ) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G)
    (hπ : ∀ y, π (G y) = σ * (φ y).im) {x : N} (hx : 0 ≤ P.height x) (h1 : φ x = 1)
    (hG0 : G x = 0) (hsurj : P.height x ≠ 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x))
    (hsurj0 : P.height x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun y => (P.height y, G y)) x))
    {U : Set N} (hU : U ∈ 𝓝 x) {C : Set V} (hC : Convex ℝ C) (hpos' : ∀ g ∈ C, 0 < π g)
    {w : V} (hw : ∀ t : ℝ, 0 < t → t • w ∈ C)
    (hsep : ∀ y ∈ U, 0 < P.height y → G y ∈ C → y ∈ P.openCut φ ∧ y ∉ F.openPiece φ z) :
    x ∉ closure (R ∩ G ⁻¹' C) := fun hR => by
  have hφc := hφ.contMDiff.continuous
  set M := |P.sign x| + 1 with hM
  have hMpos : 0 < M := by positivity
  have hv0 : (φ x).im = 0 := by simp [h1]
  have hev : ∀ᶠ y in 𝓝 x, |P.sign y| < M ∧ 0 < (φ y).re ∧
      (0 < P.height x → 2 * M * (σ * (φ y).im) < P.height y) := by
    refine (P.continuous_sign.abs.continuousAt.eventually_lt_const (lt_add_one _)).and
      ((continuousAt_const.eventually_lt (Complex.continuous_re.comp hφc).continuousAt
        (by simp [h1])).and ?_)
    by_cases hh : 0 < P.height x
    · exact ((continuous_const.mul (continuous_const.mul (Complex.continuous_im.comp hφc))
        ).continuousAt.eventually_lt P.continuous_height.continuousAt
          (by simpa [hv0] using hh)).mono fun y hy _ => hy
    · exact .of_forall fun y h => absurd h hh
  have hσ2 : σ * σ = 1 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hsign : ∀ y, |P.sign y| < M → 0 < (φ y).re → 0 < P.height y → 0 < σ * (φ y).im →
      2 * M * (σ * (φ y).im) < P.height y → σ * P.cutSign φ y ≤ 0 := by
    intro y hyM hre hy0 hv hyh
    have hn : (φ y).re * (φ y).re + (φ y).im * (φ y).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one y hy0.le, one_pow]
    have hg : Piece.cutGauge φ y = 2 - 2 * (φ y).re := by
      simp only [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, sub_zero]
      linarith
    have hre1 : (φ y).re ≤ 1 := by nlinarith
    have hg2 : Piece.cutGauge φ y ≤ 2 * ((φ y).im * (φ y).im) := by rw [hg]; nlinarith
    have hg0 : 0 ≤ Piece.cutGauge φ y := Complex.normSq_nonneg _
    have hs : σ * P.sign y ≤ M := by
      rcases h.sutureSign_eq with rfl | rfl <;> nlinarith [abs_lt.1 hyM]
    have h1 : Piece.cutGauge φ y * (σ * P.sign y) ≤ 2 * ((φ y).im * (φ y).im) * M :=
      (mul_le_mul_of_nonneg_left hs hg0).trans (mul_le_mul_of_nonneg_right hg2 hMpos.le)
    have hvv : (φ y).im * (φ y).im = (σ * (φ y).im) * (σ * (φ y).im) := by
      linear_combination -((φ y).im * (φ y).im) * hσ2
    have h2 := mul_le_mul_of_nonneg_right hyh.le hv.le
    simp only [Piece.cutSign]
    nlinarith
  have hxU : x ∉ P.openCut φ := fun hxU => Piece.ne_one_of_mem_openCut hxU h1
  rcases hx.eq_or_lt with h0 | h0
  · obtain ⟨W, hW, hxW, hWU, -, -, hbox⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space hG) (hsurj0 h0.symm) (inter_mem hU hev)
    obtain ⟨hpre, -⟩ := hbox _ ((convex_Ioi (0 : ℝ)).prod hC)
    obtain ⟨k, hkW, hkR, hkC⟩ := mem_closure_iff_nhds.1 hR W (hW.mem_nhds hxW)
    have hT : W ∩ (fun y => (P.height y, G y)) ⁻¹' (Ioi (0 : ℝ) ×ˢ C) ⊆ R :=
      h.subset_of_isPreconnected hφc hpre
        (fun y hy => (hsep y (hWU hy.1).1 hy.2.1 hy.2.2).1)
        (disjoint_left.2 fun y hy => (hsep y (hWU hy.1).1 hy.2.1 hy.2.2).2)
        ⟨k, ⟨hkW, Piece.pos_of_mem_openCut (h.subset hkR).1, hkC⟩, hkR⟩
    let L : ℝ × V →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ V -
      (2 * M) • π.comp (ContinuousLinearMap.snd ℝ ℝ V)
    obtain ⟨hpre', hcl⟩ := hbox _ (((convex_Ioi (0 : ℝ)).prod hC).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage L.toLinearMap))
    refine h.notMem_closure_of_sign hφc hpre' (fun y hy => hT ⟨hy.1, hy.2.1⟩) (fun y hy => ?_)
      hx hxU (hcl x hxW ?_)
    · have hvy : 0 < σ * (φ y).im := hπ y ▸ hpos' _ hy.2.1.2
      have hL : 0 < P.height y - 2 * M * π (G y) := hy.2.2
      rw [hπ] at hL
      exact hsign y (hWU hy.1).2.1 (hWU hy.1).2.2.1 hy.2.1.1 hvy (by linarith)
    · have hw1 : 0 < π w := by simpa using hpos' _ (hw 1 one_pos)
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        (f := fun t => ((t * (2 * M * π w + 1), t • w) : ℝ × V)) ?_ ?_
      · exact (((continuous_id.mul continuous_const).prodMk
          (continuous_id.smul continuous_const)).tendsto' 0 _ (by simp [hG0, ← h0])).mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        refine ⟨⟨mul_pos ht (by positivity), hw t ht⟩, ?_⟩
        simp [L]
        nlinarith
  · obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox hG hx hsurj (fun h => absurd h h0.ne')
      (inter_mem hU hev)
    obtain ⟨hpre, hcl⟩ := hbox C hC
    obtain ⟨k, hkW, hkR, hkC⟩ := mem_closure_iff_nhds.1 hR W (hW.mem_nhds hxW)
    refine h.notMem_closure_of_sign hφc hpre (h.subset_of_isPreconnected hφc hpre
      (fun y hy => (hsep y (hWU hy.1).1 hy.2.1 hy.2.2).1)
      (disjoint_left.2 fun y hy => (hsep y (hWU hy.1).1 hy.2.1 hy.2.2).2)
      ⟨k, ⟨hkW, Piece.pos_of_mem_openCut (h.subset hkR).1, hkC⟩, hkR⟩) (fun y hy => ?_) hx hxU
      (hcl x hxW hx ?_)
    · exact hsign y (hWU hy.1).2.1 (hWU hy.1).2.2.1 hy.2.1 (hπ y ▸ hpos' _ hy.2.2)
        ((hWU hy.1).2.2.2 h0)
    · refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun t => t • w) ?_ ?_
      · exact ((continuous_id.smul continuous_const).tendsto' 0 _ (by simp [hG0])).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact hw t ht

omit [SigmaCompactSpace N] in
/-- The pocket comes to the sheet only from the side where `σ * Im φ` is negative. -/
theorem eventually_im_neg {x : N} (hxs : 0 ≤ P.height x) (h1 : φ x = 1) :
    ∀ᶠ y in 𝓝 x, y ∈ R → σ * (φ y).im < 0 := by
  have hφc := hφ.contMDiff.continuous
  have hσ : σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hre : ∀ᶠ y in 𝓝 x, 0 < (φ y).re :=
    continuousAt_const.eventually_lt (Complex.continuous_re.comp hφc).continuousAt (by simp [h1])
  by_contra hno
  set π := σ • ContinuousLinearMap.id ℝ ℝ
  have hwrong : x ∈ closure (R ∩ {y | 0 < σ * (φ y).im}) := by
    refine mem_closure_iff_frequently.2 (((not_eventually.1 hno).and_eventually hre).mono ?_)
    rintro y ⟨hy, hyre⟩
    push Not at hy
    refine ⟨hy.1, lt_of_le_of_ne hy.2 fun h0 => Piece.ne_one_of_mem_openCut (h.subset hy.1).1 ?_⟩
    exact hφ.eq_one_of_im_eq_zero (Piece.pos_of_mem_openCut (h.subset hy.1).1).le
      ((mul_eq_zero.1 h0.symm).resolve_left hσ) hyre.le
  by_cases hxK : x ∈ closure (F.openPiece φ z)
  · have hxS : x ∈ discSet P F.core F.disc :=
      closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hxK
    have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
      Complex.imCLM.contMDiff.comp F.contMDiff
    obtain ⟨c, hc, hRc⟩ : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
        x ∈ closure (R ∩ {y | 0 < σ * (φ y).im} ∩ {y | 0 < c * (F.disc y).im}) := by
      obtain ⟨W, hW, hxW, -, -, -, hbox⟩ := exists_submersion_box hd
        (surjective_mfderiv_of_ne_zero (F.regular x hxS)) (univ_mem (f := 𝓝 x))
      have hopen : IsOpen (R ∩ {y | 0 < σ * (φ y).im}) := (h.isOpen hφc).inter
        (isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_im.comp hφc)))
      have hsub : W ∩ (R ∩ {y | 0 < σ * (φ y).im}) ⊆
          closure (R ∩ {y | 0 < σ * (φ y).im} ∩ {y | 0 < (1 : ℝ) * (F.disc y).im} ∪
            R ∩ {y | 0 < σ * (φ y).im} ∩ {y | 0 < (-1 : ℝ) * (F.disc y).im}) := by
        rintro y ⟨hyW, hy⟩
        rcases le_total 0 (F.disc y).im with hd0 | hd0
        · refine closure_mono subset_union_left (hopen.inter_closure ⟨hy, ?_⟩)
          exact closure_mono (fun v hv => by simpa using hv.2)
            ((hbox _ (convex_Ioi 0)).2 y hyW (by rw [closure_Ioi]; exact hd0))
        · refine closure_mono subset_union_right (hopen.inter_closure ⟨hy, ?_⟩)
          exact closure_mono (fun v hv => by simpa using hv.2)
            ((hbox _ (convex_Iio 0)).2 y hyW (by rw [closure_Iio]; exact hd0))
      have := closure_mono hsub (hW.inter_closure ⟨hxW, hwrong⟩)
      rw [closure_closure, closure_union] at this
      exact this.elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨-1, .inr rfl, h⟩
    have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
    refine notMem_closure_sheet h hφ (G := fun y => ((φ y).im, (F.disc y).im))
      (π.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (hφ.contMDiff_im.prodMk_space hd)
      (fun y => by simp [π]) hxs h1 (by simp [h1, show F.disc x = 1 from hxS.2])
      (fun _ => hpos.transverse x hxS h1) (fun h0 => hpos.transverse_edge x hxS h0 h1)
      univ_mem (C := {a | 0 < σ * a} ×ˢ {a | 0 < c * a})
      ((convex_halfLine hσ).1.prod (convex_halfLine (by rintro rfl; simp at hcc)).1)
      (fun g hg => by simpa [π] using hg.1) (w := (σ, c))
      (fun t ht => ⟨show 0 < σ * (t * σ) by nlinarith [mul_self_pos.2 hσ],
        show 0 < c * (t * c) by nlinarith⟩)
      (fun y _ hy0 hyC => ⟨Piece.mem_openCut hy0 fun e => by simpa [e] using hyC.1,
        fun hyK => by simpa [show F.disc y = 1 from (F.openPiece_subset φ z hyK).1.2] using hyC.2⟩)
      (closure_mono ?_ hRc)
    exact fun y hy => ⟨hy.1.1, hy.1.2, hy.2⟩
  · refine notMem_closure_sheet h hφ (G := fun y => (φ y).im) π hφ.contMDiff_im
      (fun y => by simp [π]) hxs h1 (by simp [h1])
      (fun _ => surjective_mfderiv_of_ne_zero (hφ.regular x hxs h1))
      (fun h0 => hφ.transverse x h0 h1) (isClosed_closure.isOpen_compl.mem_nhds hxK)
      (C := {a | 0 < σ * a}) (convex_halfLine hσ).1 (fun g hg => by simpa [π] using hg) (w := σ)
      (fun t ht => show 0 < σ * (t * σ) by nlinarith [mul_self_pos.2 hσ])
      (fun y hy hy0 hyC => ⟨Piece.mem_openCut hy0 fun e => by simp [e] at hyC,
        fun hyK => hy (subset_closure hyK)⟩) hwrong

omit [SigmaCompactSpace N] in
/-- Near a point of the sheet off the piece to which it comes, the pocket is one side of the
sheet. -/
theorem eventually_mem_iff_sheet {x : N} (hx : x ∈ closure R) (hxs : 0 ≤ P.height x)
    (h1 : φ x = 1) (hxK : x ∉ closure (F.openPiece φ z)) :
    ∀ᶠ y in 𝓝 x, y ∈ R ↔ 0 < P.height y ∧ σ * (φ y).im < 0 := by
  have hσ : -σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox hφ.contMDiff_im hxs
    (fun _ => surjective_mfderiv_of_ne_zero (hφ.regular x hxs h1))
    (fun h0 => hφ.transverse x h0 h1)
    (inter_mem (h.eventually_im_neg hφ hpos hxs h1) (isClosed_closure.isOpen_compl.mem_nhds hxK))
  obtain ⟨k, hkW, hkR⟩ := mem_closure_iff_nhds.1 hx W (hW.mem_nhds hxW)
  have hsub := h.subset_of_isPreconnected hφ.contMDiff.continuous
    ((hbox _ (convex_halfLine hσ).1)).1
    (fun y hy => Piece.mem_openCut hy.2.1 fun e => by simpa [e] using hy.2.2)
    (disjoint_left.2 fun y hy hyK => (hWU hy.1).2 (subset_closure hyK))
    ⟨k, ⟨hkW, Piece.pos_of_mem_openCut (h.subset hkR).1,
      show 0 < -σ * _ by linarith [(hWU hkW).1 hkR]⟩, hkR⟩
  filter_upwards [hW.mem_nhds hxW] with y hy
  exact ⟨fun hyR => ⟨Piece.pos_of_mem_openCut (h.subset hyR).1, (hWU hy).1 hyR⟩,
    fun hy' => hsub ⟨hy, hy'.1, show 0 < -σ * _ by linarith [hy'.2]⟩⟩

omit [SigmaCompactSpace N] in
/-- Near a point of the sheet to which the piece comes, the pocket is one quarter. -/
theorem eventually_mem_iff_arc {x : N} (hxK : x ∈ closure (F.openPiece φ z)) (h1 : φ x = 1) :
    ∀ᶠ y in 𝓝 x, y ∈ R ↔ 0 < P.height y ∧ σ * (φ y).im < 0 ∧ 0 < s * (F.disc y).im := by
  have hφc := hφ.contMDiff.continuous
  have hxS : x ∈ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hxK
  have hσ : -σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox (hφ.contMDiff_im.prodMk_space hd) hxS.1.1
    (fun _ => hpos.transverse x hxS h1) (fun h0 => hpos.transverse_edge x hxS h0 h1)
    (inter_mem (inter_mem (h.eventually_im_neg hφ hpos hxS.1.1 h1)
      ((isOpen_lt continuous_const (Complex.continuous_re.comp hφc)).mem_nhds
        (show 0 < (φ x).re by simp [h1]))) (F.eventually_mem_discSet_iff hxS))
  obtain ⟨k, hkW, hkK⟩ := mem_closure_iff_nhds.1 hxK W (hW.mem_nhds hxW)
  obtain ⟨hkS, hkU⟩ := F.openPiece_subset φ z hkK
  have hk0 := Piece.pos_of_mem_openCut hkU
  have hkd : (F.disc k).im = 0 := by simp [show F.disc k = 1 from hkS.2]
  -- the piece is on the side of the pocket
  have hkv : 0 < -σ * (φ k).im := by
    have hne : σ * (φ k).im ≠ 0 := mul_ne_zero (neg_ne_zero.1 hσ) fun hv =>
      Piece.ne_one_of_mem_openCut hkU
        (hφ.eq_one_of_im_eq_zero hk0.le hv (le_of_lt (hWU hkW).1.2))
    obtain ⟨V, hV, hkV, hVU, -, -, hboxV⟩ := exists_submersion_box hd
      (surjective_mfderiv_of_ne_zero (F.regular k hkS))
      (inter_mem (h.eventually_near hφc hkK) (hW.mem_nhds hkW))
    have hle : σ * (φ k).im ≤ 0 := closure_minimal
      (fun y hy => show σ * (φ y).im ≤ 0 from ((hWU (hVU hy.1).2).1.1 ((hVU hy.1).1.2 hy.2)).le)
      (isClosed_le (continuous_const.mul (Complex.continuous_im.comp hφc)) continuous_const)
      ((hboxV _ (convex_halfLine hs).1).2 k hkV (by simpa [hkd] using (convex_halfLine hs).2))
    linarith [lt_of_le_of_ne hle hne]
  set T := {y | y ∈ W ∧ 0 < P.height y ∧ ((φ y).im, (F.disc y).im) ∈
    {a : ℝ | 0 < -σ * a} ×ˢ ({0} : Set ℝ)}
  have hline : T ⊆ F.openPiece φ z := by
    rw [← openPiece_eq hkK]
    refine ((hbox _ ((convex_halfLine hσ).1.prod (convex_singleton 0)))).1
      |>.subset_connectedComponentIn ⟨hkW, hk0, hkv, hkd⟩ ?_
    exact fun y hy => ⟨(hWU hy.1).2.2 ⟨hy.2.1.le, fun j hj => absurd hj
      (h.core_neg_of_mem_closure_piece hpos hφc hxK j).ne, hy.2.2.2⟩,
      Piece.mem_openCut hy.2.1 fun e => by simpa [e] using hy.2.2.1⟩
  have key : ∀ c : ℝ, c ≠ 0 → ∀ y ∈ W, 0 < P.height y → 0 < -σ * (φ y).im →
      0 < c * (F.disc y).im → (y ∈ R ↔ 0 < c * s) := by
    intro c hc y hy hy0 hyv hyc
    set Q := {v | v ∈ W ∧ 0 < P.height v ∧ ((φ v).im, (F.disc v).im) ∈
      {a : ℝ | 0 < -σ * a} ×ˢ {a : ℝ | 0 < c * a}}
    have hQU : Q ⊆ P.openCut φ := fun v hv => Piece.mem_openCut hv.2.1
      fun e => by simpa [e] using hv.2.2.1
    have hQd : Disjoint Q (F.openPiece φ z) := disjoint_left.2 fun v hv hvK => by
      simpa [show F.disc v = 1 from (F.openPiece_subset φ z hvK).1.2] using hv.2.2.2
    obtain ⟨hQc, hQcl⟩ := hbox _ ((convex_halfLine hσ).1.prod (convex_halfLine hc).1)
    obtain ⟨v, hv, hvQ⟩ := mem_closure_iff_nhds.1 (hQcl k hkW hk0.le
      (by rw [closure_prod_eq, hkd]; exact ⟨subset_closure hkv, (convex_halfLine hc).2⟩))
      _ (h.eventually_near hφc hkK)
    constructor
    · intro hyR
      have hQR : Q ⊆ R := h.subset_of_isPreconnected hφc hQc hQU hQd
        ⟨y, ⟨hy, hy0, hyv, hyc⟩, hyR⟩
      nlinarith [hv.1 (hQR hvQ), show 0 < c * (F.disc v).im from hvQ.2.2.2, mul_self_pos.2 hc]
    · intro hcs
      refine h.subset_of_isPreconnected hφc hQc hQU hQd ⟨v, hvQ, hv.2 ?_⟩ ⟨hy, hy0, hyv, hyc⟩
      nlinarith [show 0 < c * (F.disc v).im from hvQ.2.2.2, mul_self_pos.2 hc, mul_self_pos.2 hs]
  filter_upwards [hW.mem_nhds hxW] with y hy
  constructor
  · intro hyR
    have hy0 := Piece.pos_of_mem_openCut (h.subset hyR).1
    have hyv := (hWU hy).1.1 hyR
    refine ⟨hy0, hyv, ?_⟩
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.1 hle) with h' | h'
    · exact (h.subset hyR).2 (hline ⟨hy, hy0, show 0 < -σ * (φ y).im by linarith,
        (mul_eq_zero.1 h').resolve_left hs⟩)
    · nlinarith [(key (-s) (neg_ne_zero.2 hs) y hy hy0 (by linarith) (by linarith)).1 hyR,
        mul_self_pos.2 hs]
  · rintro ⟨hy0, hyv, hys⟩
    exact (key s hs y hy hy0 (by linarith) hys).2 (by nlinarith [h.mul_self_sign])

/-- No core meets the pocket. -/
theorem disjoint_core [SimplyConnectedSpace N] (i : Fin F.card) :
    Disjoint R {y | 0 ≤ F.core i y} := by
  refine disjoint_left.2 fun y hyR (hyi : 0 ≤ F.core i y) => ?_
  have hφc := hφ.contMDiff.continuous
  set C := {v | 0 ≤ P.height v ∧ 0 ≤ F.core i v}
  have hC : IsPreconnected C := F.isPreconnected_core i
  obtain ⟨hyU, -⟩ := h.subset hyR
  obtain ⟨η, hH, hη⟩ := ((hpos.eventually_deformation_core hφ).and
    (Ioc_mem_nhdsGT (show 0 < Piece.cutGauge φ y * P.height y from hyU))).exists
  obtain ⟨H, hHc, hH0, hfix, hmove, -⟩ := hH i η hη.1.le le_rfl
  set r : N → N := fun v => H (1, v)
  have hr : Continuous r := hHc.comp (continuous_const.prodMk continuous_id)
  have hrU : r '' C ⊆ P.openCut φ := by
    rintro _ ⟨v, hv, rfl⟩
    exact hη.1.trans_le (hmove v hv.1 hv.2).1
  have hrR : r '' C ⊆ R := by
    refine h.subset_of_isPreconnected hφc (hC.image r hr.continuousOn) hrU ?_
      ⟨y, ⟨y, ⟨(Piece.pos_of_mem_openCut hyU).le, hyi⟩, hfix y hη.2 1⟩, hyR⟩
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hK
    exact disjoint_left.1 (h.core_free i) hK
      (le_antisymm ((F.openPiece_subset φ z hK).1.1.2 i)
        ((hmove v hv.1 hv.2).2 1 ⟨zero_le_one, le_rfl⟩).2.1)
  obtain ⟨f, hf, hfC, hno⟩ := F.exists_loop i
  obtain ⟨g, hg, hgU, hge⟩ := h.exists_disc hφc (hr.comp_continuousOn hf)
    fun v hv => hrR (mem_image_of_mem r (hfC hv))
  have hS : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  have hfc : Continuous fun u : Circle => f u := hf.comp_continuous continuous_subtype_val hS
  let γ : C(Circle, P.side) := ⟨fun u => ⟨f u, (hfC (hS u)).1⟩, hfc.subtype_mk _⟩
  let γ' : C(Circle, P.side) := ⟨fun u => ⟨r (f u),
    ((hmove _ (hfC (hS u)).1 (hfC (hS u)).2).2 1 ⟨zero_le_one, le_rfl⟩).1⟩,
      (hr.comp hfc).subtype_mk _⟩
  have hhom : γ.Homotopic γ' := by
    refine ⟨⟨⟨fun p => ⟨H ((p.1 : ℝ), f p.2),
      ((hmove _ (hfC (hS p.2)).1 (hfC (hS p.2)).2).2 p.1 p.1.2).1⟩, ?_⟩, fun u => ?_, fun u => ?_⟩⟩
    · exact (hHc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (hfc.comp continuous_snd))).subtype_mk _
    · exact Subtype.ext (hH0 _)
    · exact Subtype.ext rfl
  have hnull : γ'.Nullhomotopic := Chartwise.nullhomotopic_of_disc hg
    (fun v hv => (Piece.pos_of_mem_openCut (hgU hv)).le) γ' fun u => (hge (hS u)).symm
  obtain ⟨c, hc⟩ := hnull
  obtain ⟨g', hg', hg'S, hge'⟩ := Chartwise.exists_disc_of_nullhomotopic γ ⟨c, hhom.trans hc⟩
  exact hno ⟨g', hg', hg'S, fun v hv => hge' ⟨v, mem_sphere_zero_iff_norm.2 (by simpa using hv)⟩⟩

/-- The closure of the pocket keeps off the cores. -/
theorem core_neg_of_mem_closure [SimplyConnectedSpace N] {x : N} (hx : x ∈ closure R)
    (i : Fin F.card) : F.core i x < 0 := by
  have hφc := hφ.contMDiff.continuous
  by_contra! hi
  by_cases hxK : x ∈ closure (F.openPiece φ z)
  · exact (h.core_neg_of_mem_closure_piece hpos hφc hxK i).not_ge hi
  by_cases hxU : x ∈ P.openCut φ
  · exact disjoint_left.1 (h.disjoint_core hφ hpos i)
      ((h.closure_inter_openCut hφc ⟨hx, hxU⟩).resolve_right fun hK => hxK (subset_closure hK)) hi
  have hxs : 0 ≤ P.height x := closure_minimal
    (fun y hy => (Piece.pos_of_mem_openCut (h.subset hy).1).le)
    (isClosed_le continuous_const P.continuous_height) hx
  have h1 : φ x ≠ 1 := hpos.off_cores i x hxs hi
  have h0 : P.height x = 0 := le_antisymm (not_lt.1 fun h => hxU (Piece.mem_openCut h h1)) hxs
  have hev := h.eventually_mem_iff_edge hφ hx h0 h1 hxK
  suffices ∃ y, y ∈ R ∧ 0 ≤ F.core i y by
    obtain ⟨y, hy, hyi⟩ := this
    exact disjoint_left.1 (h.disjoint_core hφ hpos i) hy hyi
  rcases hi.lt_or_eq with hlt | heq
  · obtain ⟨y, hy, hyR⟩ := mem_closure_iff_nhds.1 hx _
      ((isOpen_lt continuous_const (F.continuous_core i)).mem_nhds hlt)
    exact ⟨y, hyR, le_of_lt hy⟩
  · obtain ⟨W, hW, hxW, hWU, himg, -, -⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space (F.isStage i).isCompactSide.contMDiff)
      (F.core_transverse i x h0 heq.symm) hev
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ),
        ((t, 0) : ℝ × ℝ) ∈ (fun y => (P.height y, F.core i y)) '' W :=
      ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0, 0) rfl).eventually
        (himg.mem_nhds ⟨x, hxW, by simp [h0, ← heq]⟩)
    obtain ⟨t, ⟨y, hyW, hy⟩, ht : 0 < t⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
    simp only [Prod.mk.injEq] at hy
    exact ⟨y, (hWU hyW).2 (hy.1 ▸ ht), hy.2.ge⟩

end Frame.IsPocket

end Canon.Sutured

end
