/-
Nodes of end balls are nested or apart.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Node
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndComponents
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeastFacts

/-!
# Nodes of end balls

The node of an end ball holds of the surface only the lower copy of the ball, is joined off the
quads under the frontier, and lies on one side of each quad. If the nodes
of two components of end lakes meet and neither lies in the other, then each holds the lakes and
the whole frontier of the other, so the two make up one side of all of the surface, and the
surface separates. So nodes of a least surface are nested or apart.

## Main results

* `PatternedComplex.Pattern.IsEndLakes.eq_of_mem`: components with a common lake are equal.
* `PatternedComplex.Pattern.IsEndNode.subset_or_subset`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- **Components with a common lake are one.** -/
theorem IsEndLakes.eq_of_mem {b b' : Bool} {K K' : Finset (Fin C.size)}
    (hK : P.IsEndLakes s b K) (hK' : P.IsEndLakes s b' K')
    {e : Fin C.size} (he : e ∈ K) (he' : e ∈ K') : b = b' ∧ K = K' := by
  refine ⟨(hK.sign_eq e he (hK.count_rot_pos he)).symm.trans (hK'.sign_eq e he' _), ?_⟩
  suffices key : ∀ {c c' : Bool} {L L' : Finset (Fin C.size)}, P.IsEndLakes s c L →
      P.IsEndLakes s c' L' → e ∈ L → e ∈ L' → L' ⊆ L from
    (key hK' hK he' he).antisymm (key hK hK' he he')
  intro c c' L L' hL hL' h h' x hx
  have hstep : ∀ u v, v ∈ L' → u ∈ L' → IsEndStep u v → (u ∈ L ↔ v ∈ L) := by
    rintro u v hv hu (rfl | ⟨hk, rfl⟩)
    · exact ⟨hL.next_mem u, fun h => hL.mem_of_sameRegion h
        (Perm.SameCycle.refl C.next u).apply_right.symm⟩
    · refine ⟨fun h => hL.closed u h hk (hL'.isEndLake _ hv), fun h => ?_⟩
      have hk' : C.kind (C.glue (C.flip u)) = .glued := (C.kind_glue _).trans hk
      have hback : C.flip (C.glue (C.flip (C.flip (C.glue (C.flip u))))) = u := by
        rw [C.flip_flip, C.glue_glue, C.flip_flip]
      rw [← hback]
      refine hL.closed _ h (by rw [C.flip_flip]; exact hk') ?_
      rw [hback]
      exact hL'.isEndLake _ hu
  have hiff : ∀ u v, Relation.EqvGen (fun a b => a ∈ L' ∧ b ∈ L' ∧ IsEndStep a b) u v →
      (u ∈ L ↔ v ∈ L) := by
    intro u v huv
    induction huv with
    | rel a b hab => exact hstep a b hab.2.1 hab.1 hab.2.2
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (hiff e x (hL'.connected e h' x hx)).1 h

/-- **A closed part that holds one side of every point separates.** -/
theorem isNull_count_of_side {N : Finset (Fin (C.cut P).size)} {b : Bool}
    (hs : P.IsCoorientation s) (hrot : ∀ d, (C.cut P).rot d ∈ N ↔ d ∈ N)
    (hflip : ∀ d, (C.cut P).flip d ∈ N ↔ d ∈ N) (hglue : ∀ d, (C.cut P).glue d ∈ N ↔ d ∈ N)
    (hbeside : ∀ p, cutEquiv P (.beside p) ∈ N ↔ s p = b) :
    C.IsNull fun d => (P.count d : ZMod 2) := by
  classical
  let f : P.CutDart → ZMod 2 := fun u => if cutEquiv P u ∈ N then 1 else 0
  have hn : ∀ u, f (P.cutNext u) = f u := fun u => by
    simp only [f]
    refine if_congr ?_ rfl rfl
    rw [← cut_next, next_apply, hrot, hflip]
  have hf : ∀ u, f (P.cutFlip u) = f u := fun u => by
    simp only [f]
    refine if_congr ?_ rfl rfl
    rw [← cut_flip, hflip]
  have hg : ∀ u, f (P.cutGlue u) = f u := fun u => by
    simp only [f]
    refine if_congr ?_ rfl rfl
    rw [← cut_glue, hglue]
  have hstep : ∀ p : Point P.count, f (.seg p.place) = f (.seg (P.gapBefore p)) + 1 := by
    intro p
    have h₁ : f (.seg (P.gapBefore p)) = f (.beside p) := by
      rw [← hn (.seg (P.gapBefore p)), P.cutNext_seg_eq_along (q := p) rfl rfl]
      exact (hf (.along p)).symm
    have h₂ : f (.seg p.place) = f (.beside (P.flipPoint p)) := by
      have : f (.seg p.place) = f (.along (P.flipPoint p)) := by
        have he : P.cutNext (P.cutFlip (.seg p.place)) = .along (P.flipPoint p) := by
          refine P.cutNext_seg_eq_along (P.fst_flipPoint p) ?_
          show (P.flipPoint p).2.1 = P.count p.1 - (p.2.1 + 1)
          rw [val_flipPoint]
          omega
        rw [← he, hn, hf]
      rw [this]
      exact (hf (.along (P.flipPoint p))).symm
    rw [h₁, h₂]
    simp only [f, hbeside, hs.flip]
    cases s p <;> cases b <;> simp [show (1 : ZMod 2) + 1 = 0 from rfl]
  have hpre : ∀ d i (hi : i < P.count d + 1),
      f (.seg ⟨d, ⟨i, hi⟩⟩) = f (.seg ⟨d, 0⟩) + (i : ZMod 2) := by
    intro d i
    induction i with
    | zero =>
      intro hi
      rw [Nat.cast_zero, add_zero]
      rfl
    | succ i ih =>
      intro hi
      have h : f (.seg ⟨d, ⟨i + 1, hi⟩⟩) = f (.seg ⟨d, ⟨i, by omega⟩⟩) + 1 :=
        hstep ⟨d, ⟨i, by omega⟩⟩
      rw [h, ih, Nat.cast_succ, add_assoc]
  have hlast : ∀ d, f (.seg ⟨C.next d, 0⟩) = f (.seg ⟨d, ⟨P.count d, by omega⟩⟩) := fun d => by
    rw [← hn (.seg ⟨d, ⟨P.count d, by omega⟩⟩),
      P.cutNext_seg_eq_seg (y := ⟨C.next d, 0⟩) rfl rfl rfl]
  refine ⟨fun d => f (.seg ⟨d, 0⟩), fun d e hde => ?_, fun d => (hlast d).trans (hpre d _ _)⟩
  refine eq_of_vertexSetoid (g := fun x => f (.seg ⟨x, 0⟩)) (fun x => ?_) (fun x hx => ?_) hde
  · show f (.seg ⟨C.rot x, 0⟩) = f (.seg ⟨x, 0⟩)
    have he : P.cutNext (P.cutFlip (.seg ⟨x, 0⟩)) = .seg ⟨C.rot x, 0⟩ :=
      P.cutNext_seg_eq_seg (by simp [P.count_flip]) (by simp [next_apply, C.flip_flip]) rfl
    rw [← he, hn, hf]
  · show f (.seg ⟨C.next (C.glue x), 0⟩) = f (.seg ⟨x, 0⟩)
    rw [hlast, ← hg (.seg ⟨x, 0⟩), cutGlue, if_pos hx]
    exact congrArg (fun z => f (CutDart.seg z))
      (Place.ext_val rfl (by simp [P.count_glue]))

/-- An uncrossed edge with a segment on a quad lies on a rim. -/
theorem flip_mem_of_isEndQuadDart {K : Finset (Fin C.size)} {U : Point P.count → Prop}
    {x : Fin C.size} (hx : P.count x = 0) (h : P.IsEndQuadDart K U (.seg ⟨x, 0⟩)) :
    C.flip x ∈ K := by
  obtain ⟨e, he, a, hu | hu | hu | hu⟩ := h
  · obtain rfl : x = C.flip e := congrArg (fun z : Place P.count => z.1) (CutDart.seg.inj hu)
    rw [C.flip_flip]
    exact he.1
  · obtain rfl : x = C.rot e := congrArg (fun z : Place P.count => z.1) (CutDart.seg.inj hu)
    omega
  · cases hu
  · have := congrArg (fun z : Place P.count => (z.2 : ℕ)) (CutDart.seg.inj hu)
    simp [Point.place] at this

namespace IsEndNode

variable {b b' : Bool} {K K' : Finset (Fin C.size)} {U U' : Point P.count → Prop}
  {N N' : Finset (Fin (C.cut P).size)} {hb : P.IsEndBall s K b U}
  {hb' : P.IsEndBall s K' b' U'} (h : P.IsEndNode hb N)
include h

/-- The gluing leaves the node only at the quads. -/
theorem glue_mem_of_notMem {d : Fin (C.cut P).size} (hd : d ∈ N)
    (hW : d ∉ P.frontierRegions K U) : (C.cut P).glue d ∈ N := by
  have := (h.glue_mem d).2 hd
  rwa [glue_unglue, if_neg hW] at this

/-- A node is connected by corners, edges and the gluings off the quads. -/
theorem eqvGen_step {d d' : Fin (C.cut P).size} (hd : d ∈ N) (hd' : d' ∈ N) :
    Relation.EqvGen (fun x y => x ∈ N ∧ y ∈ N ∧ (y = (C.cut P).rot x ∨ y = (C.cut P).flip x ∨
      (x ∉ P.frontierRegions K U ∧ y = (C.cut P).glue x))) d d' := by
  suffices key : ∀ x y, ((C.cut P).unglue hb.isUngluable_frontierRegions).componentSetoid x y →
      (x ∈ N ↔ y ∈ N) ∧ (x ∈ N → Relation.EqvGen (fun x y => x ∈ N ∧ y ∈ N ∧
        (y = (C.cut P).rot x ∨ y = (C.cut P).flip x ∨
          (x ∉ P.frontierRegions K U ∧ y = (C.cut P).glue x))) x y) from
    (key d d' (h.connected d hd d' hd')).2 hd
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    rcases hxy with rfl | rfl | rfl
    · exact ⟨(h.rot_mem x).symm,
        fun hx => Relation.EqvGen.rel _ _ ⟨hx, (h.rot_mem x).2 hx, Or.inl rfl⟩⟩
    · exact ⟨(h.flip_mem x).symm,
        fun hx => Relation.EqvGen.rel _ _ ⟨hx, (h.flip_mem x).2 hx, Or.inr (Or.inl rfl)⟩⟩
    · refine ⟨(h.glue_mem x).symm, fun hx => ?_⟩
      have hg := glue_unglue hb.isUngluable_frontierRegions x
      by_cases hW : x ∈ P.frontierRegions K U
      · exact (hg.trans (if_pos hW)).symm ▸ Relation.EqvGen.refl _
      · exact (hg.trans (if_neg hW)).symm ▸ Relation.EqvGen.rel _ _
          ⟨hx, h.glue_mem_of_notMem hx hW, Or.inr (Or.inr ⟨hW, rfl⟩)⟩
  | refl x => exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl x⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.2 hy)).symm _ _⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hx => (ih.2 hx).trans _ _ _ (ih'.2 (ih.1.1 hx))⟩

/-- The nearest segment at an uncrossed edge, seen from the other region of its cell. -/
theorem seg_flip_mem_iff {e : Fin C.size} (he : P.count e = 0) :
    cutEquiv P (.seg ⟨C.flip e, 0⟩) ∈ N ↔ cutEquiv P (.seg ⟨e, 0⟩) ∈ N := by
  rw [← h.flip_mem (cutEquiv P (.seg ⟨e, 0⟩)), cut_flip]
  refine iff_of_eq (congrArg (fun u => cutEquiv P u ∈ N)
    (congrArg CutDart.seg (Place.ext_val rfl ?_)))
  simp [he]

/-- The node holds the cells over the lakes. -/
theorem seg_mem {e : Fin C.size} (he : e ∈ K) : cutEquiv P (.seg ⟨e, 0⟩) ∈ N := by
  have a := hb.count_rot_pos he
  obtain ⟨q₁, q₂, -, -⟩ := hb.cutNext_quad he a
  rw [← h.seg_flip_mem_iff (hb.count_eq_zero he), ← h.next_mem, cut_next, q₁,
    ← h.next_mem, cut_next, q₂, ← h.flip_mem, cut_flip]
  exact (h.beside_mem _).2 (hb.isLowerPoint_endPoint he a)

/-- The regions glued to the quads are outside. -/
theorem glue_seg_notMem {e : Fin C.size} (he : P.IsExit K U e) :
    (C.cut P).glue (cutEquiv P (.seg ⟨C.flip e, 0⟩)) ∉ N := by
  intro hg
  obtain ⟨he', hk, a, hf⟩ := he
  obtain ⟨q₁, q₂, -, -⟩ := hb.cutNext_quad he' a
  rw [cut_glue] at hg
  set u := P.cutGlue (.seg ⟨C.flip e, 0⟩) with hu
  have huq : P.IsEndQuadDart K U u := (h.quad_mem u (mem_frontierRegions.2 (Or.inr (by
    rw [hu, P.cutGlue_cutGlue]
    exact ⟨e, ⟨he', hk, a, hf⟩, a, Or.inl rfl⟩)))).1 hg
  have k₀ : P.cutKind (.seg ⟨C.flip e, 0⟩) = .glued := hk
  have k₁ : P.cutKind (.seg ⟨C.rot e, 0⟩) = .glued := by rw [← q₁, P.cutKind_cutNext, k₀]
  have h₁ : P.IsEndQuadDart K U (P.cutGlue (.seg ⟨C.rot e, 0⟩)) := by
    rw [← hb.isEndQuadDart_cutNext_iff, ← q₁, P.cutNext_cutGlue_cutNext _ k₀]
    exact huq
  refine hb.not_of_along_cutGlue (p := ⟨C.rot e, ⟨0, a⟩⟩) ?_ (hb.isLowerPoint_endPoint he' a).1
  rw [← hb.isEndQuadDart_cutNext_iff, ← q₂, P.cutNext_cutGlue_cutNext _ k₁]
  exact h₁

variable (h' : P.IsEndNode hb' N')
include h'

/-- Where a node is not in another it runs through one of that one's quads. -/
theorem exists_exit (hmeet : ¬ Disjoint N N') (hsub : ¬ N ⊆ N') :
    ∃ e, P.IsExit K' U' e ∧ cutEquiv P (.seg ⟨C.flip e, 0⟩) ∈ N ∧
      cutEquiv P (.seg ⟨C.flip e, 0⟩) ∉ P.frontierRegions K U := by
  classical
  by_contra hno
  have hW := hb.isUngluable_frontierRegions
  have hW' := hb'.isUngluable_frontierRegions
  have key : ∀ x ∈ N, x ∉ P.frontierRegions K U → x ∉ P.frontierRegions K' U' := by
    intro x hx hxW hxW'
    suffices hq : ∀ u, cutEquiv P u ∈ N → cutEquiv P u ∉ P.frontierRegions K U →
        ¬ P.IsEndQuadDart K' U' u by
      obtain ⟨u, rfl⟩ := (cutEquiv P).surjective x
      rcases mem_frontierRegions.1 hxW' with hu | hu
      · exact hq u hx hxW hu
      · refine hq _ ?_ ?_ hu
        · rw [← cut_glue]
          exact h.glue_mem_of_notMem hx hxW
        · rw [← cut_glue]
          exact fun hg => hxW ((C.cut P).glue_glue (cutEquiv P u) ▸ (hW.glue_mem _ hg))
    intro u hu huW ⟨e, he, a, hue⟩
    obtain ⟨q₁, q₂, q₃, -⟩ := hb'.cutNext_quad he.1 a
    have hnext : ∀ v, cutEquiv P (P.cutNext v) ∈ N ∧
        cutEquiv P (P.cutNext v) ∉ P.frontierRegions K U →
          cutEquiv P v ∈ N ∧ cutEquiv P v ∉ P.frontierRegions K U := fun v ⟨hv, hvW⟩ => by
      rw [← cut_next] at hv hvW
      exact ⟨(h.next_mem _).1 hv, fun hm => hvW (hW.next_mem _ hm)⟩
    refine hno ⟨e, he, ?_⟩
    rcases hue with rfl | rfl | rfl | rfl
    · exact ⟨hu, huW⟩
    · exact hnext _ (by rw [q₁]; exact ⟨hu, huW⟩)
    · exact hnext _ (by rw [q₁]; exact hnext _ (by rw [q₂]; exact ⟨hu, huW⟩))
    · exact hnext _ (by rw [q₁]; exact hnext _ (by rw [q₂]; exact hnext _ (by
        rw [q₃]; exact ⟨hu, huW⟩)))
  obtain ⟨d, hd, hd'⟩ := Finset.not_disjoint_iff.1 hmeet
  refine hsub fun x hx => ?_
  have hiff : ∀ u v, Relation.EqvGen (fun x y => x ∈ N ∧ y ∈ N ∧
      (y = (C.cut P).rot x ∨ y = (C.cut P).flip x ∨
        (x ∉ P.frontierRegions K U ∧ y = (C.cut P).glue x))) u v → (u ∈ N' ↔ v ∈ N') := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv.2.2 with rfl | rfl | ⟨hW₀, rfl⟩
      · exact (h'.rot_mem u).symm
      · exact (h'.flip_mem u).symm
      · have hu : u ∉ P.frontierRegions K' U' := key u huv.1 hW₀
        refine ⟨fun hu' => h'.glue_mem_of_notMem hu' hu, fun hg => ?_⟩
        rw [← (C.cut P).glue_glue u]
        exact h'.glue_mem_of_notMem hg fun hm => hu ((C.cut P).glue_glue u ▸ hW'.glue_mem _ hm)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (hiff d x (h.eqvGen_step hd hx)).1 hd'

omit h h' in
/-- The segments over the lakes of another component are no quads and not glued to any. -/
theorem seg_flip_notMem_frontierRegions (hb : P.IsEndBall s K b U)
    (hlake : P.IsEndLakes s b' K') (hKK : Disjoint K K')
    {e : Fin C.size} (he : e ∈ K') :
    cutEquiv P (.seg ⟨C.flip e, 0⟩) ∉ P.frontierRegions K U := by
  intro hm
  have h0 : ∀ d ∈ K', P.count (C.flip d) = 0 := fun d hd => by
    rw [P.count_flip]
    exact (hlake.isEndLake d hd).count_eq d (Perm.SameCycle.refl _ _)
  have hquad := fun x (hx : P.count x = 0) => flip_mem_of_isEndQuadDart (K := K) (U := U) hx
  rcases mem_frontierRegions.1 hm with hq | hq
  · have := hquad _ (h0 e he) hq
    rw [C.flip_flip] at this
    exact Finset.disjoint_left.1 hKK this he
  · have hk : C.kind (C.flip e) = .glued := by
      have := hb.cutKind_of_isEndQuadDart hq
      rwa [P.cutKind_cutGlue] at this
    rw [cutGlue, if_pos hk] at hq
    have hx : P.count (C.glue (C.flip e)) = 0 := by rw [P.count_glue, h0 e he]
    have hq' : P.IsEndQuadDart K U (.seg ⟨C.glue (C.flip e), 0⟩) := by
      convert hq using 2
      exact Place.ext_val rfl (by simp [h0 e he])
    have := hquad _ hx hq'
    exact Finset.disjoint_left.1 hKK this
      (hlake.closed e he hk (hb.isEndLakes.isEndLake _ this))

/-- A node that meets another and is not in it holds the cells over all of that one's lakes. -/
theorem seg_mem_of_not_subset (hKK : Disjoint K K') (hmeet : ¬ Disjoint N N') (hsub : ¬ N ⊆ N')
    {e : Fin C.size} (he : e ∈ K') : cutEquiv P (.seg ⟨e, 0⟩) ∈ N := by
  obtain ⟨e₀, he₀, hmem, -⟩ := h.exists_exit h' hmeet hsub
  have hlake := hb'.isEndLakes
  have h0 : ∀ d ∈ K', P.count d = 0 := fun d hd =>
    (hlake.isEndLake d hd).count_eq d (Perm.SameCycle.refl _ _)
  rw [h.seg_flip_mem_iff (h0 e₀ he₀.1)] at hmem
  have hiff : ∀ u v, Relation.EqvGen (fun x y => x ∈ K' ∧ y ∈ K' ∧ IsEndStep x y) u v →
      (cutEquiv P (.seg ⟨u, 0⟩) ∈ N ↔ cutEquiv P (.seg ⟨v, 0⟩) ∈ N) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨hu, hv, rfl | ⟨hk, rfl⟩⟩ := huv
      · rw [← h.next_mem (cutEquiv P (.seg ⟨u, 0⟩)), cut_next,
          P.cutNext_seg_eq_seg (y := ⟨C.next u, 0⟩) (by simp [h0 u hu]) rfl rfl]
      · have hW := seg_flip_notMem_frontierRegions hb hlake hKK hu
        have hW' := seg_flip_notMem_frontierRegions hb hlake hKK hv
        have hg : (C.cut P).glue (cutEquiv P (.seg ⟨C.flip u, 0⟩)) =
            cutEquiv P (.seg ⟨C.flip (C.flip (C.glue (C.flip u))), 0⟩) := by
          rw [cut_glue, cutGlue, if_pos hk]
          exact congrArg (cutEquiv P) (congrArg CutDart.seg (Place.ext_val (C.flip_flip _).symm
            (by simp [P.count_flip, h0 u hu])))
        rw [← h.seg_flip_mem_iff (h0 u hu), ← h.seg_flip_mem_iff (h0 _ hv)]
        refine ⟨fun hm => hg ▸ h.glue_mem_of_notMem hm hW, fun hm => ?_⟩
        rw [← (C.cut P).glue_glue (cutEquiv P (.seg ⟨C.flip u, 0⟩)), hg]
        exact h.glue_mem_of_notMem hm hW'
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (hiff e₀ e (hlake.connected e₀ he₀.1 e he)).1 hmem

/-- Such a node holds the frontier of the other ball as inner points. -/
theorem of_isFrontier (hs : P.IsCoorientation s) (hKK : Disjoint K K') (hmeet : ¬ Disjoint N N')
    (hsub : ¬ N ⊆ N') {p : Point P.count} (hp : P.IsFrontier U' p) :
    b' = b ∧ U (P.gluePoint p) := by
  have hball := hb
  obtain ⟨e, he, hk, a, hpe⟩ := hb'.frontier p hp
  have he0 : P.count e = 0 := hb'.count_eq_zero he
  have hm := h.seg_mem_of_not_subset h' hKK hmeet hsub he
  have hW := seg_flip_notMem_frontierRegions hb hb'.isEndLakes hKK he
  obtain ⟨q₁, q₂, -, -⟩ := hb'.cutNext_quad he a
  set q : Point P.count := ⟨C.rot e, ⟨0, a⟩⟩
  -- the side of the quad and the point glued to it are in the node
  have hq : cutEquiv P (.along q) ∈ N := by
    rw [← q₂, ← cut_next, h.next_mem, ← q₁, ← cut_next, h.next_mem,
      h.seg_flip_mem_iff he0]
    exact hm
  have hqW : cutEquiv P (.along q) ∉ P.frontierRegions K U := fun hc => hW <| by
    have hU' := hball.isUngluable_frontierRegions
    rw [← q₂, ← cut_next, ← q₁, ← cut_next] at hc
    set x := cutEquiv P (.seg ⟨C.flip e, 0⟩)
    have hr := hU'.next_mem _ (hU'.next_mem _ hc)
    have h4 : (C.cut P).next ((C.cut P).next ((C.cut P).next ((C.cut P).next x))) = x := by
      obtain ⟨r₁, r₂, r₃, r₄⟩ := hb'.cutNext_quad he a
      simp only [x, cut_next, r₁, r₂, r₃, r₄]
    rwa [h4] at hr
  have hlow : P.IsLowerPoint s b U q := by
    rw [← h.beside_mem, show cutEquiv P (.beside q) = (C.cut P).flip (cutEquiv P (.along q))
      from (cut_flip P (.along q)).symm]
    exact (h.flip_mem _).2 hq
  have hbb : b' = b := (hb'.isEndLakes.sign_eq e he a).symm.trans hlow.2
  refine ⟨hbb, ?_⟩
  have hkq : C.kind q.1 = .glued := by
    show C.kind (C.rot e) = .glued
    rw [kind_rot]
    exact hk
  have hg := (hball.isLowerPoint_gluePoint_arc hs hkq hqW).2 hlow
  rcases hpe with rfl | rfl
  · have := hg.1
    rwa [← P.arc_gluePoint, hball.arc] at this
  · exact hg.1

/-- Where two nodes meet and the second is not in the first, the gluing keeps what is in the first
in their union: at a quad of the first it leads into the second. -/
theorem glue_mem_union (hKK : Disjoint K K') (hmeet : ¬ Disjoint N N') (hsub : ¬ N' ⊆ N)
    {d : Fin (C.cut P).size} (hd : d ∈ N) : (C.cut P).glue d ∈ N ∪ N' := by
  classical
  by_cases hdW : d ∈ P.frontierRegions K U
  swap
  · exact Finset.mem_union_left _ (h.glue_mem_of_notMem hd hdW)
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  -- the quad of `K` and the region glued to it
  obtain ⟨v, hv, hcase⟩ : ∃ v, P.IsEndQuadDart K U v ∧
      (cutEquiv P u = cutEquiv P v ∨ cutEquiv P u = (C.cut P).glue (cutEquiv P v)) := by
    rcases mem_frontierRegions.1 hdW with hu | hu
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨_, hu, Or.inr (by rw [cut_glue, P.cutGlue_cutGlue])⟩
  obtain ⟨e, he, a, hve⟩ := hv
  obtain ⟨r₁, r₂, r₃, r₄⟩ := hb.cutNext_quad he.1 a
  set x := cutEquiv P (.seg ⟨C.flip e, 0⟩) with hx
  have hk : (C.cut P).kind x = .glued := by rw [hx, cut_kind]; exact he.2.1
  have hmeet' : ¬ Disjoint N' N := fun h => hmeet h.symm
  have hxM' : x ∈ N' := (h'.seg_flip_mem_iff (hb.count_eq_zero he.1)).2
    (h'.seg_mem_of_not_subset h hKK.symm hmeet' hsub he.1)
  have hxW' : x ∉ P.frontierRegions K' U' :=
    seg_flip_notMem_frontierRegions hb' hb.isEndLakes hKK.symm he.1
  have hgx : (C.cut P).glue x ∈ N' := h'.glue_mem_of_notMem hxM' hxW'
  have hnglue : ∀ y, (C.cut P).kind y = .glued →
      ((C.cut P).glue ((C.cut P).next y) ∈ N ↔ (C.cut P).glue y ∈ N) ∧
      ((C.cut P).glue ((C.cut P).next y) ∈ N' ↔ (C.cut P).glue y ∈ N') := fun y hy =>
    ⟨(h.next_mem _).symm.trans
        (iff_of_eq (congrArg (· ∈ N) ((C.cut P).next_glue_next y hy))),
      (h'.next_mem _).symm.trans
        (iff_of_eq (congrArg (· ∈ N') ((C.cut P).next_glue_next y hy)))⟩
  -- all four darts of the quad behave as its first
  have hquad : ∃ n, cutEquiv P v = (C.cut P).next^[n] x := by
    rcases hve with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by rw [Function.iterate_one, hx, cut_next, r₁]⟩
    · exact ⟨2, by
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hx, cut_next,
          r₁, r₂]⟩
    · exact ⟨3, by
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hx, cut_next,
          r₁, r₂, r₃]⟩
  obtain ⟨n, hn⟩ := hquad
  have hall : ∀ n, (C.cut P).kind ((C.cut P).next^[n] x) = .glued ∧
      (C.cut P).glue ((C.cut P).next^[n] x) ∉ N ∧
        (C.cut P).glue ((C.cut P).next^[n] x) ∈ N' := fun n => by
    induction n with
    | zero => exact ⟨hk, h.glue_seg_notMem he, hgx⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨i₁, i₂⟩ := hnglue _ ih.1
      exact ⟨((C.cut P).kind_next _).trans ih.1, fun h => ih.2.1 (i₁.1 h), i₂.2 ih.2.2⟩
  rcases hcase with hu | hu
  · rw [hu, hn]
    exact Finset.mem_union_right _ (hall n).2.2
  · exact absurd (hn ▸ hu ▸ hd) (hall n).2.1

/-- When neither of two meeting nodes is in the other, their balls make up the surface. -/
theorem mem_or_mem (hs : P.IsCoorientation s) (hconn : P.IsConnected) (hKK : Disjoint K K')
    (hmeet : ¬ Disjoint N N') (hsub : ¬ N ⊆ N') (hsub' : ¬ N' ⊆ N) (x : Point P.count) :
    U x ∨ U' x := by
  have hmeet' : ¬ Disjoint N' N := fun hd => hmeet hd.symm
  have hinv : ∀ x y : Point P.count, y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x →
      (U x ∨ U' x) → (U y ∨ U' y) := by
    rintro x y (rfl | rfl | rfl) hx
    · exact hx.imp (hb.arc x).2 (hb'.arc x).2
    · exact hx.imp (hb.flip x).2 (hb'.flip x).2
    · by_contra hy
      obtain ⟨hy₁, hy₂⟩ := not_or.1 hy
      rcases hx with hx | hx
      · exact hy₂ (h'.of_isFrontier h hs hKK.symm hmeet' hsub' ⟨hx, hy₁⟩).2
      · exact hy₁ (h.of_isFrontier h' hs hKK hmeet hsub ⟨hx, hy₂⟩).2
  obtain ⟨q, hq, -⟩ := hb'.exists_frontier
  have hiff : ∀ u v, Relation.EqvGen (fun x y : Point P.count =>
      y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) u v →
        (U u ∨ U' u ↔ U v ∨ U' v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      refine ⟨hinv u v huv, hinv v u ?_⟩
      rcases huv with rfl | rfl | rfl
      · exact Or.inl (P.arc_arc u).symm
      · exact Or.inr (Or.inl (P.flipPoint_flipPoint u).symm)
      · exact Or.inr (Or.inr (P.gluePoint_gluePoint u).symm)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (hiff q x (hconn q x)).1 (Or.inr hq)

/-- **Nodes of two components are nested or apart.** -/
theorem subset_or_subset (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    (hsep : ¬ C.IsNull fun d => (P.count d : ZMod 2)) (hKK : Disjoint K K')
    (hmeet : ¬ Disjoint N N') : N ⊆ N' ∨ N' ⊆ N := by
  classical
  by_contra hno
  obtain ⟨hsub, hsub'⟩ := not_or.1 hno
  have hmeet' : ¬ Disjoint N' N := fun hd => hmeet hd.symm
  obtain ⟨p₀, hp₀⟩ := hb'.exists_frontier
  have hbb : b' = b := (h.of_isFrontier h' hs hKK hmeet hsub hp₀).1
  subst hbb
  have hall := h.mem_or_mem h' hs hconn hKK hmeet hsub hsub'
  refine hsep (isNull_count_of_side (N := N ∪ N') (b := b') hs (fun d => ?_) (fun d => ?_)
    (fun d => ?_) fun p => ?_)
  · simp only [Finset.mem_union, h.rot_mem, h'.rot_mem]
  · simp only [Finset.mem_union, h.flip_mem, h'.flip_mem]
  · have key : ∀ d ∈ N ∪ N', (C.cut P).glue d ∈ N ∪ N' := fun d hd => by
      rcases Finset.mem_union.1 hd with hd | hd
      · exact h.glue_mem_union h' hKK hmeet hsub' hd
      · rw [Finset.union_comm]
        exact h'.glue_mem_union h hKK.symm hmeet' hsub hd
    exact ⟨fun hd => (C.cut P).glue_glue d ▸ key _ hd, key d⟩
  · rw [Finset.mem_union, h.beside_mem, h'.beside_mem]
    exact ⟨fun hp => hp.elim (fun hp => hp.2) fun hp => hp.2,
      fun hp => (hall p).imp (fun hU => ⟨hU, hp⟩) fun hU => ⟨hU, hp⟩⟩

end IsEndNode

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
