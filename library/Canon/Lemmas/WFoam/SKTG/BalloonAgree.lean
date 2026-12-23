import Canon.Lemmas.WFoam.SKTG.BalloonSegment
import Canon.Lemmas.WFoam.SKTG.BalloonZigzag
import Canon.Lemmas.WFoam.SKTG.OpenedRelators
import Canon.Lemmas.WFoam.ChordRel.OnSkeleton

/-!
# Two expansions agree on the balloon

The zigzag sends an element on the loop of the balloon to the same element, switched, on the
segment between the two bubbles that are left, where it can be read back. The value of an
expansion and the image under `α` of any combination of chord diagrams on the balloon lie on
the loop, so families that intertwine the operations and agree on the other generators agree on
the balloon.

## Main results

* `WFoamB.SKTG.ActsAlongZigzag`: how `U` and `B` act on the frames of the zigzag.
* `WFoamB.SKTG.zigzagMap_fill_balloonFrame`: the zigzag on the loop.
* `WFoamB.SKTG.eq_balloon`: agreement on the balloon.
* `WFoamB.ArrowSpace.openedValue_balloon_mem_range`,
  `WFoamB.ArrowSpace.openedAlpha_balloon_mem_range`: the two sides lie on the loop.
-/

namespace WFoamB

open Diagram ArrowSpace StrandDiagram ArrowAlgebra
open IsFoamOf (toFoam)

namespace SKTG

/-- The balloon with a slot on its loop. -/
def balloonSlot : Diagram Unit :=
  Diagram.mk 1 [true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [Mark.over 0], End.leg 0 2)] [] [()]

/-- A bubble inserted in the loop of the balloon with its slot. -/
def bubbleSlot : Diagram Unit :=
  glue (Sum.inl (Sum.inl (End.leg 0 1))) balloonSlot bubbleDiagram

/-- The balloon and the noose with their bubbles on a strand, with the slot. -/
def stuckSlot : Diagram Unit :=
  glue (Sum.inr (Sum.inr (Sum.inl (End.leg 3 0), false))) stuckNoose.skeleton
    (switchWith id (End.leg 0 2) bubbleSlot)

/-- The zigzag with its slot, after inserting the right associator. -/
def zigzagSlot₀ : Diagram Unit :=
  glue (Sum.inl (Sum.inl (End.leg 3 0))) stuckSlot associatorDiagram

/-- The zigzag with its slot after one unzip. -/
def zigzagSlot₁ : Diagram Unit :=
  graphUnary (Sum.inr (End.leg 3 0)) zigzagSlot₀

/-- The zigzag with its slot after two unzips. -/
def zigzagSlot₂ : Diagram Unit :=
  graphUnary (Sum.inr (End.leg 9 0)) zigzagSlot₁

/-- The zigzag with its slot after three unzips. -/
def zigzagSlot₃ : Diagram Unit :=
  graphUnary (Sum.inr (End.leg 0 0)) zigzagSlot₂

variable {K : Type*} [Field K]

/-- The operations `U` and `B` act on the frames of the zigzag, with an element in the slot and
the empty diagrams of `G` as the other inputs, as the operations of foams do. -/
structure ActsAlongZigzag (U : Op₁ × Kind → Opened K →ₗ[K] Opened K)
    (B : Sym₂ → Opened K →ₗ[K] Opened K →ₗ[K] Opened K)
    (G : ∀ α, sKTG.Obj α → ℕ → Opened K) : Prop where
  /-- The bubble is inserted in the loop. -/
  bubble : ∀ x : ArrowAlgebra K 1,
    B bubbleSym (toOpened K (fill K true balloonFrame x))
      (G _ (ofDiagram _ isDiagram_bubbleDiagram).2 0) =
      toOpened K (fill K true (toFoam bubbleSlot) x)
  /-- One half of the loop is switched. -/
  switch : ∀ x : ArrowAlgebra K 1,
    U (Sum.inl (Sum.inl (End.leg 0 2)), (ofDiagram _ isDiagram_bubbleAt_balloon).1)
      (toOpened K (fill K true (toFoam bubbleSlot) x)) =
      toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inl (End.leg 0 2)))
        (fill K true (toFoam bubbleSlot) x))
  /-- The balloon is stuck on next to the noose. -/
  stick : ∀ x : ArrowAlgebra K 1,
    B stickSym (G _ (ofDiagram _ isDiagram_stuckNoose).2 0)
      (toOpened K (fill K true (toFoam (switchWith id (End.leg 0 2) bubbleSlot)) x)) =
      toOpened K (fill K true (toFoam stuckSlot) x)
  /-- The right associator is inserted between them. -/
  associator : ∀ x : ArrowAlgebra K 1,
    B associatorSym (toOpened K (fill K true (toFoam stuckSlot) x))
      (G _ (ofDiagram _ isDiagram_associatorDiagram).2 0) =
      toOpened K (fill K true (toFoam zigzagSlot₀) x)
  /-- The first unzip. -/
  unzip₀ : ∀ x : ArrowAlgebra K 1,
    U (Sum.inr (End.leg 3 0), (ofDiagram _ isDiagram_zigzag₀).1)
      (toOpened K (fill K true (toFoam zigzagSlot₀) x)) =
      toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg 3 0))))
        (fill K true (toFoam zigzagSlot₀) x))
  /-- The second unzip. -/
  unzip₁ : ∀ x : ArrowAlgebra K 1,
    U (Sum.inr (End.leg 9 0), (ofDiagram _ isDiagram_zigzag₁).1)
      (toOpened K (fill K true (toFoam zigzagSlot₁) x)) =
      toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg 9 0))))
        (fill K true (toFoam zigzagSlot₁) x))
  /-- The third unzip. -/
  unzip₂ : ∀ x : ArrowAlgebra K 1,
    U (Sum.inr (End.leg 0 0), (ofDiagram _ isDiagram_zigzag₂).1)
      (toOpened K (fill K true (toFoam zigzagSlot₂) x)) =
      toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))))
        (fill K true (toFoam zigzagSlot₂) x))
  /-- The fourth unzip. -/
  unzip₃ : ∀ x : ArrowAlgebra K 1,
    U (Sum.inr (End.leg 5 0), (ofDiagram _ isDiagram_zigzag₃).1)
      (toOpened K (fill K true (toFoam zigzagSlot₃) x)) =
      toOpened K (ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg 5 0))))
        (fill K true (toFoam zigzagSlot₃) x))

variable {U : Op₁ × Kind → Opened K →ₗ[K] Opened K}
  {B : Sym₂ → Opened K →ₗ[K] Opened K →ₗ[K] Opened K}
  {F G : ∀ α, sKTG.Obj α → ℕ → Opened K} {m : ℕ}

/-- An unzip of an edge without slots on a frame of the zigzag. -/
theorem aux_unzip_empty {F F' : Diagram Unit} (hF : F.IsFrame 1) (hF' : F'.IsFrame 1) {v v' : ℕ}
    (hs : F.strandFrom (End.leg v 0) = some (End.leg v 0, [], End.leg v' 0))
    (hu : EdgeUnzippable v v' F)
    (h : (edgeUnzipWith v v' [] [] (F.reword
      (fun u => u.flatMap (renameSlots fun i : Fin 1 => i)) (List.replicate 1 ()))).IsFrame 1)
    (e : Same (edgeUnzipWith v v' [] [] (F.reword
      (fun u => u.flatMap (renameSlots fun i : Fin 1 => i)) (List.replicate 1 ()))) F')
    (x : ArrowAlgebra K 1) :
    ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))) (fill K true F x) =
      fill K true F' x := by
  rw [aux_unzip_fill K true hF hs hu (f := fun i => i) (c₀ := fun i => i) (c₁ := fun i => i)
    (fun i j => by simp) (fun i h => absurd h List.not_mem_nil) (fun i _ => rfl) h, cable_id]
  simp only [List.flatMap_nil]
  exact fill_eq_of_same K true h hF' e x

/-- **The zigzag carries the loop of the balloon to the segment between the bubbles.** -/
theorem zigzagMap_fill_balloonFrame (h : ActsAlongZigzag U B G) (x : ArrowAlgebra K 1) :
    zigzagMap U B G (toOpened K (fill K true balloonFrame x)) =
      toOpened K (fill K true segmentFrame (switchStrands K (fun _ => true) x)) := by
  have hf : ∀ {D : Diagram Unit}, D.HasSkeleton → D.chords.length = 1 →
      (D.marks.filter fun x => x ≠ Mark.wen).Perm ((List.range 1).map Mark.over) →
      D.IsFrame 1 := fun h1 h2 h3 => ⟨h1, h2, h3⟩
  have hB : (toFoam bubbleSlot).IsFrame 1 :=
    hf (by unfold HasSkeleton; decide +kernel) (by decide +kernel) (by decide +kernel)
  have hS : ((toFoam bubbleSlot).switch id (End.leg 0 2)).IsFrame 1 := hB.switch _
  have hL : (toFoam (switchWith id (End.leg 0 2) bubbleSlot)).IsFrame 1 :=
    hf (by unfold HasSkeleton; decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₀ : (toFoam zigzagSlot₀).IsFrame 1 :=
    hf (by unfold HasSkeleton; decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₁ : (toFoam zigzagSlot₁).IsFrame 1 :=
    hf (by unfold HasSkeleton; decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₂ : (toFoam zigzagSlot₂).IsFrame 1 :=
    hf (by unfold HasSkeleton; decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₃ : (toFoam zigzagSlot₃).IsFrame 1 :=
    hf (by unfold HasSkeleton; decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [zigzagMap, LinearMap.comp_apply, LinearMap.flip_apply]
  rw [h.bubble, h.switch,
    aux_switch_fill K true hB (End.leg 0 2) (S := fun _ => true) (by decide +kernel),
    fill_eq_of_same K true hS hL (by decide +kernel), h.stick, h.associator, h.unzip₀,
    aux_unzip_empty (v' := 8) h₀ h₁ (by decide +kernel) (by decide +kernel)
      (hf (by unfold HasSkeleton; decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel),
    h.unzip₁,
    aux_unzip_empty (v' := 6) h₁ h₂ (by decide +kernel) (by decide +kernel)
      (hf (by unfold HasSkeleton; decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel),
    h.unzip₂,
    aux_unzip_empty (v' := 6) h₂ h₃ (by decide +kernel) (by decide +kernel)
      (hf (by unfold HasSkeleton; decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel),
    h.unzip₃,
    aux_unzip_empty (v' := 2) h₃ isFrame_segmentFrame (by decide +kernel) (by decide +kernel)
      (hf (by unfold HasSkeleton; decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel)]

/-- **Agreement on the balloon.** Families that intertwine the operations, agree below a degree
and in it on the strand, the bubble, the noose and the right associator, and take values on the
loop of the balloon, agree on the balloon. -/
theorem eq_balloon (hF : Intertwines U B F m) (hG : Intertwines U B G m)
    (hlt : ∀ l < m, ∀ α x, F α x l = G α x l)
    (hs : gap F G m strandDiagram isDiagram_strandDiagram = 0)
    (hb : gap F G m bubbleDiagram isDiagram_bubbleDiagram = 0)
    (hn : gap F G m nooseDiagram isDiagram_nooseDiagram = 0)
    (ha : gap F G m associatorDiagram isDiagram_associatorDiagram = 0)
    (h : ActsAlongZigzag U B G)
    (hrF : F _ (ofDiagram _ isDiagram_balloonDiagram).2 m ∈
      LinearMap.range ((toOpened K).comp (fill K true (n := 1) balloonFrame)))
    (hrG : G _ (ofDiagram _ isDiagram_balloonDiagram).2 m ∈
      LinearMap.range ((toOpened K).comp (fill K true (n := 1) balloonFrame))) :
    F _ (ofDiagram _ isDiagram_balloonDiagram).2 m =
      G _ (ofDiagram _ isDiagram_balloonDiagram).2 m := by
  obtain ⟨x, hx⟩ := hrF
  obtain ⟨y, hy⟩ := hrG
  have h0 := zigzagMap_sub_balloon hF hG hlt hs hb hn ha
  rw [gap, ← hx, ← hy, ← map_sub, LinearMap.comp_apply, zigzagMap_fill_balloonFrame h] at h0
  have hxy : switchStrands K (fun _ => true) (x - y) = 0 :=
    toOpened_fill_segmentFrame_injective (K := K) (by simpa using h0)
  have h2 := congrArg (switchStrands K fun _ : Fin 1 => true) hxy
  rw [switchStrands_switchStrands, map_zero] at h2
  have h3 : x - y = 0 := by simpa [switchStrands_false] using h2
  rw [← hx, ← hy, sub_eq_zero.1 h3]

end SKTG

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- The value of an expansion on the balloon lies on its loop. -/
theorem openedValue_balloon_mem_range [CharZero K] (V : Series K 2) (C : Series K 1) (m : ℕ) :
    openedValue K (BoxValues.standard (fun _ => V) C) SKTG.balloonDiagram m ∈
      LinearMap.range ((toOpened K).comp (fill K true (n := 1) SKTG.balloonFrame)) := by
  rw [openedValue, openLoops_of_loops_eq_nil (by decide : (toFoam
      (SKTG.balloonDiagram : Diagram Bool)).loops = []),
    value_toFoam_balloonDiagram true V C, fillSeries]
  exact ⟨_, rfl⟩

/-- The image under `α` of a chord diagram on the balloon lies on its loop. -/
theorem openedAlpha_balloon_mem_range {d : ChordRel.Diag}
    (hd : (Quot.mk _ (d.1.skeleton : Diagram Unit) : SKTG.Skeleton) =
      SKTG.skeletonOf SKTG.balloonDiagram) :
    openedAlpha K (Finsupp.single d 1) ∈
      LinearMap.range ((toOpened K).comp (fill K true (n := 1) SKTG.balloonFrame)) := by
  obtain ⟨d, hdd⟩ := d
  obtain ⟨hn, hv, hp, hl⟩ := ChordRel.sameShape_of_quot_eq hd.symm
  rw [show (d.skeleton : Diagram Unit).strands.map (fun s => (s.1, s.2.2)) =
    d.strands.map (fun s => (s.1, s.2.2)) by
      simp [Diagram.skeleton, List.map_map, Function.comp_def]] at hp
  have hloops : d.loops = [] := List.eq_nil_of_length_eq_zero <| by
    rw [show d.loops.length = (d.skeleton : Diagram Unit).loops.length by
      simp [Diagram.skeleton]]
    exact hl
  obtain ⟨u, w, hst⟩ : ∃ u w, d.strands.Perm
      [(End.tangle 0, u, End.leg 0 0), (End.leg 0 1, w, End.leg 0 2)] := by
    rw [show ((SKTG.balloonDiagram : Diagram Bool).proper.skeleton : Diagram Unit).strands.map
        (fun s => (s.1, s.2.2)) =
      [(End.tangle 0, End.leg 0 0), (End.leg 0 1, End.leg 0 2)] by decide] at hp
    have h2 : d.strands.length = 2 := by simpa using hp.length_eq
    obtain ⟨a, b, hab⟩ := List.length_eq_two.1 h2
    rw [hab] at hp
    have hpair : ∀ {α : Type} {x y p q : α}, [x, y].Perm [p, q] →
        (x = p ∧ y = q) ∨ (x = q ∧ y = p) := fun {α x y p q} h => by
      rcases List.mem_cons.1 (h.subset List.mem_cons_self) with rfl | hx
      · exact Or.inl ⟨rfl, List.singleton_perm_singleton.1 h.cons_inv⟩
      · obtain rfl := List.mem_singleton.1 hx
        exact Or.inr ⟨rfl, List.singleton_perm_singleton.1
          (h.trans (List.Perm.swap ..)).cons_inv⟩
    rw [List.map_cons, List.map_cons, List.map_nil] at hp
    rcases hpair hp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      obtain ⟨a1, a2, a3⟩ := a <;> obtain ⟨b1, b2, b3⟩ := b <;>
      simp only [Prod.mk.injEq] at e1 e2 <;> obtain ⟨rfl, rfl⟩ := e1 <;>
      obtain ⟨rfl, rfl⟩ := e2
    exacts [⟨a2, b2, hab ▸ List.Perm.refl _⟩, ⟨b2, a2, hab ▸ List.Perm.swap _ _ _⟩]
  set e : Diagram Unit := Diagram.mk 1 [true] 0
    [(End.tangle 0, u, End.leg 0 0), (End.leg 0 1, w, End.leg 0 2)] [] d.chords with he
  have hr : SKTG.Relisted d e :=
    ⟨hn.symm, hv.symm, hdd.2.1.symm, rfl, hst.symm, by simp [he, hloops]⟩
  have hde : ChordRel.IsChordDiagram e := ChordRel.isChordDiagram_of_relisted hr hdd
  rw [show openedAlpha K (Finsupp.single (⟨d, hdd⟩ : ChordRel.Diag) 1) =
      openedAlpha K (Finsupp.single (⟨e, hde⟩ : ChordRel.Diag) 1) from
    openedAlpha_eq_of_mk_eq ((Submodule.Quotient.eq _).2
      (Submodule.subset_span (Or.inl (Or.inl ⟨_, _, Or.inl hr, rfl⟩))))]
  have hf : toFoam e = Diagram.mk 1 [false] 0
      [(End.tangle 0, u, End.leg 0 0), (End.leg 0 1, w, End.leg 0 2)] [] d.chords := rfl
  rw [openedAlpha, Finsupp.linearCombination_single, one_smul, Orientation.mk_orientSum, map_sum]
  refine Submodule.sum_mem _ fun T _ => ?_
  rw [openLoops_of_loops_eq_nil (show (toFoam e).loops = [] from rfl)]
  have hval := Orientation.valid_flip
    (show (toFoam e).Valid from SKTG.valid_relabel _ hde.1) T
  rw [hf] at hval ⊢
  simp only [Diagram.mapMarks, setStrands, setLoops, strands_mk, loops_mk, ends_mk, vertices_mk,
    caps_mk, chords_mk, List.map_cons, List.map_nil] at hval ⊢
  have hne : ∀ z ∈ u ++ w, SKTG.flipMark T z ≠ Mark.wen := fun z hz =>
    Orientation.flipMark_ne_wen T (hde.ne_wen (by
      simpa [he, Diagram.marks, Diagram.words] using hz))
  obtain ⟨y, hy⟩ := of_mem_range_fill_balloonFrame (K := K) true
    (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact hne z (List.mem_append_left _ hz))
    (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact hne z (List.mem_append_right _ hz)) hval
  exact ⟨y, congrArg (toOpened K) hy⟩

/-- **The image under `α` of the chord diagrams on the balloon lies on its loop.** -/
theorem openedAlpha_mem_range_of_mem_chordSpace {m : ℕ} {c : ChordRel.Diag →₀ K}
    (hc : ChordSpace.mk K c ∈
      ChordSpace K (SKTG.ofDiagram _ SKTG.isDiagram_balloonDiagram).1 m) :
    openedAlpha K c ∈
      LinearMap.range ((toOpened K).comp (fill K true (n := 1) SKTG.balloonFrame)) := by
  suffices key : ∀ x ∈ ChordSpace K (SKTG.ofDiagram _ SKTG.isDiagram_balloonDiagram).1 m,
      ∃ c' : ChordRel.Diag →₀ K, ChordSpace.mk K c' = x ∧ openedAlpha K c' ∈
        LinearMap.range ((toOpened K).comp (fill K true (n := 1) SKTG.balloonFrame)) by
    obtain ⟨c', hc', h⟩ := key _ hc
    rwa [openedAlpha_eq_of_mk_eq hc'.symm]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d, ⟨hd, hs⟩, -, rfl⟩ := hy
    exact ⟨Finsupp.single ⟨d, hd⟩ 1,
      congrArg (ChordSpace.mk K) (ChordRel.chordSum_singleton ⟨d, hd⟩).symm,
      openedAlpha_balloon_mem_range hs⟩
  | zero => exact ⟨0, map_zero _, by rw [map_zero]; exact Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨ca, rfl, h₁⟩ := ha
    obtain ⟨cb, rfl, h₂⟩ := hb
    exact ⟨ca + cb, map_add _ _ _, by rw [map_add]; exact Submodule.add_mem _ h₁ h₂⟩
  | smul r a _ ha =>
    obtain ⟨ca, rfl, h₁⟩ := ha
    exact ⟨r • ca, map_smul _ _ _, by rw [map_smul]; exact Submodule.smul_mem _ _ h₁⟩

end ArrowSpace

end WFoamB
