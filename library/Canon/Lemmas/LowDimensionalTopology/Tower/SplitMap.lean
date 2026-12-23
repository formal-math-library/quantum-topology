/-
Maps of surfaces by walks along a marked surface of the target.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopPairing
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitGraph
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkShortcuts

/-!
# Split maps

A map of a complex of cells to a complex with a marked surface is given by walks.  A split map
of a surface of the source over it takes every point to a marked edge, upper side to upper side,
with a track to the image of the vertex of the point, so that steps along the surface go to walks
in the marked surface and segments to walks off it, all within boundedly many moves of the images.
Split maps compose with trackings.

## Main definitions

* `LowDimensionalTopology.Tower.FlatStep`: the edges off a marked surface.
* `PatternedComplex.Pattern.IsSplitMap`: split maps.

## Main results

* `PatternedComplex.Pattern.IsSplitMap.comp`: split maps compose with trackings.
-/

namespace LowDimensionalTopology.Tower

variable {V : Type*} {F : V → V → V → Prop} {X : V → V → Prop}

/-- An edge off the marked surface. -/
def FlatStep (F : V → V → V → Prop) (X : V → V → Prop) (a b : V) : Prop :=
  F a a b ∧ ¬ X a b

/-- The marking has a face relation below it. -/
theorem IsMarking.isFaceRel (hX : IsMarking F X) : IsFaceRel F :=
  ⟨hX.swap, hX.rot, hX.dup⟩

/-- Faces may be read backwards. -/
theorem IsMarking.face_rev (hX : IsMarking F X) : ∀ a b c, F a b c → F c b a :=
  fun _ _ _ h => hX.swap (hX.rot (hX.swap h))

/-- Edges off the surface go both ways. -/
theorem IsMarking.flatStep_symm (hX : IsMarking F X) {a b : V} (h : FlatStep F X a b) :
    FlatStep F X b a :=
  ⟨hX.dup (hX.swap (hX.rot h.1)), fun e => h.2 (hX.symm e)⟩

/-- A slide moves both sides along edges off the surface. -/
theorem IsMarking.flatStep_of_slide (hX : IsMarking F X) (hrefl : ∀ a, F a a a) {p q : V × V}
    (h : IsSlide F X p q) : FlatStep F X p.1 q.1 ∧ FlatStep F X p.2 q.2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hX.slide_side h
  refine ⟨⟨?_, h₁⟩, ⟨?_, h₂⟩⟩
  · rcases eq_or_ne p.1 q.1 with e | e
    · exact e ▸ hrefl _
    · exact hX.rot (h₃ e)
  · rcases eq_or_ne p.2 q.2 with e | e
    · exact e ▸ hrefl _
    · exact hX.rot (h₄ e)

/-- A walk in the surface runs off it on the second side, between the two second ends. -/
theorem IsShortcut.second_side (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b)
    (hrefl : ∀ a, F a a a) {B : ℕ} {w : List V} {p q : V × V}
    (h : IsShortcut F (IsSlide F X) Prod.fst B w p q) (hp : X p.1 p.2) :
    IsShortcut F (FlatStep F X) id (3 * B + 2) (p.2 :: (w ++ [q.2])) p.2 q.2 := by
  obtain ⟨l, hl₀, hl₁, hl, hlen, hmove⟩ := h
  refine ⟨l.map Prod.snd, by rw [List.head?_map, hl₀]; rfl,
    by rw [List.getLast?_map, hl₁]; rfl,
    (List.isChain_map _).2 (hl.imp fun _ _ hs => (hX.flatStep_of_slide hrefl hs).2),
    by simp only [List.length_map]; omega, ?_⟩
  have h₁ := ((exists_slideWalk_of_chain hl₀ hl₁ hl hp).swap hX).moves_left hX hedge
  have h₂ := hmove.congr [p.2] [q.2]
  simp only [List.map_id_fun, id_eq, Prod.fst_swap, List.cons_append, List.nil_append] at h₁ h₂ ⊢
  exact (h₁.trans h₂).mono (by omega)

/-- A walk in the surface runs off it on the first side. -/
theorem IsShortcut.first_side (hX : IsMarking F X) (hrefl : ∀ a, F a a a) {B : ℕ} {w : List V}
    {p q : V × V} (h : IsShortcut F (IsSlide F X) Prod.fst B w p q) :
    IsShortcut F (FlatStep F X) id B w p.1 q.1 :=
  h.map Prod.fst (fun _ _ hs => (hX.flatStep_of_slide hrefl hs).1) fun _ => rfl

end LowDimensionalTopology.Tower

namespace NormalSurfaces.Knottedness.PatternedComplex

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex}

/-- The faces of the cells are closed under permutations and repetitions. -/
theorem isFaceRel_cellFill : IsFaceRel C.CellFill :=
  ⟨fun ⟨d, ha, hb, hc⟩ => ⟨d, hb, ha, hc⟩, fun ⟨d, ha, hb, hc⟩ => ⟨d, ha, hc, hb⟩,
    fun ⟨d, ha, hb, _⟩ => ⟨d, ha, ha, hb⟩⟩

namespace Pattern

variable {P Q : C.Pattern} {V : Type*}

/-- The value of a node: the end of its marked edge on its side, or the image of the vertex. -/
def sideValue (f : C.Vertex → V) (r : Point P.count → V × V) : P.SplitNode → V :=
  Sum.elim (fun u => if u.2 then (r u.1).2 else (r u.1).1) f

/-- The track of a node from its value to the image of its vertex. -/
def sideTrack (f : C.Vertex → V) (r : Point P.count → V × V) (τ : Point P.count → List V) :
    P.SplitNode → List V :=
  Sum.elim (fun u => if u.2 then (r u.1).2 :: τ u.1 else τ u.1) fun v => [f v]

/-- `r` with the tracks `τ` lies over the map `f`, `π` and takes the surface `P` to the marked
surface, within the bound `B`. -/
structure IsSplitMap (F : V → V → V → Prop) (X : V → V → Prop) (pos : V → V → Prop)
    (f : C.Vertex → V) (π : C.Vertex → C.Vertex → List V) (B : ℕ) (s : Point P.count → Bool)
    (r : Point P.count → V × V) (τ : Point P.count → List V) : Prop where
  /-- A point goes to a marked edge, directed upwards. -/
  cross : ∀ p, X (r p).1 (r p).2 ∧ pos (r p).1 (r p).2
  /-- The lower end has a short track to the image of the vertex of the point. -/
  track : ∀ p, IsTrack F B (τ p) (r p).1 (f (pointVertex p))
  /-- A step along `P` is a short walk in the marked surface. -/
  surface : ∀ p q, P.SurfaceStep p q → IsShortcut F (IsSlide F X) Prod.fst B
    (τ p ++ (π (pointVertex p) (pointVertex q) ++ (τ q).reverse)) (r p) (r q)
  /-- A segment is a short walk off the marked surface. -/
  segment : ∀ x, IsShortcut F (FlatStep F X) id B
    (sideTrack f r τ (segTail s x) ++
      (π (P.nodeVertex (segTail s x)) (P.nodeVertex (segHead s x)) ++
        (sideTrack f r τ (segHead s x)).reverse))
    (sideValue f r (segTail s x)) (sideValue f r (segHead s x))

namespace IsSplitMap

variable {F : V → V → V → Prop} {X : V → V → Prop} {pos : V → V → Prop} {L A B B' : ℕ}
  {f : C.Vertex → V} {π : C.Vertex → C.Vertex → List V} {s : Point P.count → Bool}
  {r : Point P.count → V × V} {τ : Point P.count → List V}
  (h : IsSplitMap F X pos f π B s r τ) (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b)
  (hrefl : ∀ a, F a a a)

include h

/-- More is allowed with a larger bound. -/
theorem mono (hB : B ≤ B') : IsSplitMap F X pos f π B' s r τ :=
  ⟨h.cross, fun p => (h.track p).mono hB, fun p q e => (h.surface p q e).mono hB,
    fun x => (h.segment x).mono hB⟩

include hX hedge

/-- The track of a node. -/
theorem isTrack_node (u : P.SplitNode) :
    IsTrack F (B + 1) (sideTrack f r τ u) (sideValue f r u) (f (P.nodeVertex u)) := by
  rcases u with ⟨p, _ | _⟩ | v
  · exact (h.track p).mono (Nat.le_succ B)
  · obtain ⟨t, ht⟩ := exists_eq_cons (h.track p).head
    have hstep := IsWalkMap.track_step hX.isFaceRel (hedge _ _ (h.cross p).1)
    refine ⟨rfl, ?_, ?_, Nat.succ_le_succ (h.track p).length_le⟩
    · show ((r p).2 :: τ p).getLast? = _
      rw [List.getLast?_cons, (h.track p).last]
      rfl
    · refine List.isChain_cons.2 ⟨fun y hy => ?_, (h.track p).chain⟩
      rw [(h.track p).head, Option.mem_def, Option.some.injEq] at hy
      exact hy ▸ hstep.symm
  · exact (IsTrack.refl (F := F) (f v)).mono (Nat.le_add_left 1 B)

include hrefl

/-- Every step of the split graph is a short walk off the marked surface. -/
theorem split (hrev : ∀ a b, π b a = (π a b).reverse) {u v : P.SplitNode}
    (e : P.SplitStep s u v) :
    IsShortcut F (FlatStep F X) id (3 * B + 2)
      (sideTrack f r τ u ++ (π (P.nodeVertex u) (P.nodeVertex v) ++ (sideTrack f r τ v).reverse))
      (sideValue f r u) (sideValue f r v) := by
  rcases e with ⟨p, q, b, e, rfl, rfl⟩ | ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · cases b
    · simpa [sideTrack, sideValue, nodeVertex] using
        ((h.surface p q e).first_side hX hrefl).mono (show B ≤ 3 * B + 2 by omega)
    · simpa [sideTrack, sideValue, nodeVertex, List.append_assoc] using
        (h.surface p q e).second_side hX hedge hrefl (h.cross p).1
  · exact (h.segment x).mono (by omega)
  · have := (h.segment x).reverse (fun _ _ e => hX.flatStep_symm e) hX.face_rev
    refine IsShortcut.mono ?_ (show B ≤ 3 * B + 2 by omega)
    simpa [← hrev, List.append_assoc] using this

variable (hπ : IsWalkMap C.CellFill F L A f π) (hrev : ∀ a b, π b a = (π a b).reverse)
include hπ hrev

omit h hedge hX hrefl hrev in
/-- Two repeats join the images of two paths to the walk between them. -/
theorem moves_join {u v : List C.Vertex} {a b : C.Vertex} (hu : u.getLast? = some a)
    (hv : v.head? = some b) :
    MovesWithin F 2 (walkImage f π (u ++ v)) (walkImage f π u ++ (π a b ++ walkImage f π v)) := by
  rw [hπ.walkImage_join hu hv]
  obtain ⟨p, hp⟩ := exists_eq_cons (hπ.ends a b).1
  obtain ⟨v, rfl⟩ := exists_eq_cons hv
  obtain ⟨u, rfl⟩ := exists_eq_concat hu
  obtain ⟨q, hq⟩ := exists_eq_cons (hπ.head?_walkImage b v)
  have h₁ := MovesWithin.repeat_join (F := F) (hπ.getLast?_walkImage u a) (p ++ q)
  have h₂ := (MovesWithin.repeat_join (F := F) (hπ.ends a b).2 q).append_left
    (walkImage f π (u ++ [a]))
  simp only [hp, hq, List.tail_cons, List.cons_append] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- **Split maps compose with trackings.** -/
theorem comp {B' : ℕ} {t : Point Q.count → Bool} {r' : Point Q.count → Point P.count}
    {τ' : Point Q.count → List C.Vertex} (h' : IsTracking B' s t r' τ') :
    IsSplitMap F X pos f π (6 * (3 * B + 3) * (B' + 2) + (B' + 1) * A + L * (B' + 1) + 6) t
      (r ∘ r') fun q => τ (r' q) ++ walkImage f π (τ' q) := by
  have h'' := h'.mono (show B' ≤ B' + 1 by omega)
  have hchain : ∀ {w : List C.Vertex} {a b : C.Vertex}, IsTrack C.CellFill (B' + 1) w a b →
      IsTrack F (L * (B' + 1) + 1) (walkImage f π w) (f a) (f b) := fun hw =>
    hπ.isTrack_walkImage hX.isFaceRel hw.head hw.last
      (hw.chain.imp fun _ _ e => isFaceRel_cellFill.rot e.1) hw.length_le
  refine ⟨fun q => h.cross (r' q), fun q => ((h.track (r' q)).append (hchain (h''.track q))
    (hrefl _)).mono (by nlinarith), fun q q' e => ?_, fun x => ?_⟩
  · have := IsShortcut.bind_map (p := Prod.fst) hπ h.track h.surface (h''.surface q q' e)
    have hj := moves_join hπ (h''.track q).last
      (v := (τ' q').reverse) (by rw [List.head?_reverse, (h''.track q').last])
    rw [hπ.walkImage_reverse hrev] at hj
    refine IsShortcut.mono (this.moves (B' := 2) ?_) (by nlinarith)
    simpa [List.append_assoc] using (hj.append_right (τ (r' q')).reverse).append_left (τ (r' q))
  · have hnode : ∀ y : Q.SplitNode, MovesWithin F 1
        (sideTrack f r τ (mapNode r' y) ++ walkImage f π (nodeTrack τ' y))
        (sideTrack f (r ∘ r') (fun q => τ (r' q) ++ walkImage f π (τ' q)) y) := by
      rintro (⟨q, _ | _⟩ | v)
      · exact .refl _ _
      · exact .refl _ _
      · exact MovesWithin.of_move (show PathMove F [f v, f v] [f v] from .repeated [] [] _)
    have hval : ∀ y : Q.SplitNode, sideValue f r (mapNode r' y) = sideValue f (r ∘ r') y := by
      rintro (⟨q, b⟩ | v) <;> rfl
    have hb := IsShortcut.bind_map (p := id) (r := sideValue f r) (B := 3 * B + 2) hπ
      (fun u => (h.isTrack_node hX hedge u).mono (by omega))
      (fun u v e => h.split hX hedge hrefl hrev e) (h''.segment x)
    have hu := h''.isTrack_node (show 1 ≤ B' + 1 by omega) (segTail t x)
    have hv := h''.isTrack_node (show 1 ≤ B' + 1 by omega) (segHead t x)
    have hj := moves_join hπ hu.last
      (v := (nodeTrack τ' (segHead t x)).reverse) (by rw [List.head?_reverse, hv.last])
    rw [hπ.walkImage_reverse hrev] at hj
    rw [hval, hval] at hb
    have h₁ := hnode (segTail t x)
    have h₂ := (hnode (segHead t x)).reverse hX.face_rev
    refine IsShortcut.mono (hb.moves (B' := 4) ?_) (by nlinarith)
    have h₃ := ((hj.append_right (sideTrack f r τ (mapNode r' (segHead t x))).reverse).append_left
      (sideTrack f r τ (mapNode r' (segTail t x))))
    have h₄ := (h₁.append_right (π (Q.nodeVertex (segTail t x)) (Q.nodeVertex (segHead t x)) ++
      (sideTrack f r τ (mapNode r' (segHead t x)) ++
        walkImage f π (nodeTrack τ' (segHead t x))).reverse)).trans
      ((h₂.append_left (π (Q.nodeVertex (segTail t x)) (Q.nodeVertex (segHead t x)))).append_left
        (sideTrack f (r ∘ r') (fun q => τ (r' q) ++ walkImage f π (τ' q)) (segTail t x)))
    simp only [List.reverse_append, List.append_assoc] at h₃ h₄ ⊢
    exact (h₃.trans h₄).mono le_rfl

end IsSplitMap

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
