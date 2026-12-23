import Canon.Lemmas.WFoam.ArrowOnSkeleton

/-!
# The closed components of a foam diagram and its skeleton

The closed components of a foam diagram, each with the parity of its number of wens
(`WFoamB.Diagram.loopParities`), are an invariant of its skeleton: foam diagrams with the same
skeleton of w-tangled foams have the same list of these parities up to order
(`WFoamB.Skeleton.loopParities_perm_of_mk_eq`), in particular the same number of closed
components (`WFoamB.Skeleton.loops_length_eq_of_mk_eq`); the number is the same for the skeleta
of orientable w-tangled foams (`WFoamB.Skeleton.loops_length_eq_of_mk_eq_orientable`). The edges with their reduced wen
parities do not see the closed components, and gluing two tangle ends can close an edge up, so
this is a further invariant beside those of `WFoamB.Diagram.ParityEq`.

The proof follows the one for the wen parities. The only operation that creates a closed
component is the joining of two edges at an end (`WFoamB.Diagram.fuse`), and it creates one
exactly when one edge starts and stops at that end; its parity is then the reduced wen parity of
that edge, whichever ends are twisted (`WFoamB.Diagram.loopParities_fuse`). So the components
that a sequence of joinings creates can be read off the edges with parities
(`WFoamB.Diagram.loopParities_foldr_fuse`), and two diagrams with the same edges with parities,
up to the order of the edges, gain the same (`WFoamB.Diagram.loopParities_foldr_fuse_congr`).
The gluing of tangle ends, the action of a wiring diagram and the two unzips are sequences of
joinings; the other operations and all relations keep the parity of every closed component. The
relation `WFoamB.Diagram.LoopEq` (the same edges with parities and the same closed components
with parities) is therefore respected by all operations on valid diagrams
(`WFoamB.loopEq_foamAux`, `WFoamB.loopEq_ofoamAux`) and contains the relations, which gives the
invariance (`WFoamB.Cong.loopEq_of`).

For the spaces of arrow diagrams this says which diagrams lie on a skeleton: every element of
the space of arrow diagrams of degree `m` on the skeleton of a foam diagram `e` is the class of
a combination of valid diagrams with `m` arrows that have the closed components, the tangle
ends, the vertices, the caps and the edges with parities of `e`, in number
(`WFoamB.ArrowSpace.exists_mk_eq_of_mem_part_false_of_mk_eq`,
`WFoamB.ArrowSpace.exists_mk_eq_of_mem_part_true_of_mk_eq`).
-/

namespace WFoamB

open Diagram

variable {σ : Type}

namespace Diagram

/-! ### The ends of the edges -/

/-- The ends of the edges of a diagram: for each edge the end where it starts and the end
where it stops. -/
def arcs (d : Diagram σ) : List (End × End) :=
  d.strands.map fun s => (s.1, s.2.2)

/-- The ends of the edges of a diagram are read off its edges with parities by forgetting the
parities. -/
theorem arcs_eq_map_edgeParities (d : Diagram σ) :
    d.arcs = d.edgeParities.map fun e => (e.1, e.2.2) := by
  unfold arcs Diagram.edgeParities edgeParitiesOf
  rw [List.map_map]
  rfl

/-- Diagrams with the same edges with parities have the same ends of edges, up to the order
of the edges. -/
theorem ParityEq.arcs_perm {a b : Diagram σ} (h : ParityEq a b) : a.arcs.Perm b.arcs := by
  rw [arcs_eq_map_edgeParities, arcs_eq_map_edgeParities]
  exact h.2.2.2.map _

/-- The first ends of the edges of a diagram are the ends at which its strands start. -/
theorem map_fst_arcs (d : Diagram σ) : d.arcs.map Prod.fst = d.starts := by
  unfold arcs starts
  rw [List.map_map]
  rfl

/-- The second ends of the edges of a diagram are the ends at which its strands stop. -/
theorem map_snd_arcs (d : Diagram σ) : d.arcs.map Prod.snd = d.stops := by
  unfold arcs stops
  rw [List.map_map]
  rfl

/-- Joining, in a list of ends of edges, the edge that stops at the end `ε` to the edge that
starts there: the counterpart of `WFoamB.Diagram.fuse`. -/
def fuseArcs (ε : End) (l : List (End × End)) : List (End × End) :=
  match l.find? (fun a => decide (a.2 = ε)), l.find? (fun a => decide (a.1 = ε)) with
  | some x, some y => if x = y then l.erase x else (x.1, y.2) :: (l.erase x).erase y
  | some _, none => l
  | none, _ => l

/-- The closed components of a diagram, each by the parity of its number of wens. -/
def loopParities (d : Diagram σ) : List Bool :=
  d.loops.map fun w => decide (wenCount w % 2 = 1)

/-- A change of the words on the closed components that keeps the numbers of wens modulo two
keeps the parities of the closed components. -/
theorem loopParities_of_map {τ : Type} {d : Diagram σ} {d' : Diagram τ}
    (g : List Mark → List Mark) (h : d'.loops = d.loops.map g)
    (hg : ∀ w, wenCount (g w) % 2 = wenCount w % 2) : d'.loopParities = d.loopParities := by
  unfold loopParities
  rw [h, List.map_map]
  exact List.map_congr_left fun w _ => by rw [Function.comp_apply, hg]

/-- The parities of the closed components that appear when the edges are joined at the end `ε`,
read off the list of edges with parities. -/
def fuseParities (ε : End) (es : List (End × Bool × End)) : List Bool :=
  match es.find? (fun e => decide (e.1 = ε)) with
  | some y => if y.2.2 = ε then [y.2.1] else []
  | none => []

/-- The ends of the edges after two of them are joined at an end. -/
theorem arcs_fuse {ε : End} {d : Diagram σ} (hd : d.starts.Nodup) :
    (fuse ε d).arcs = fuseArcs ε d.arcs := by
  have hinj : ∀ s ∈ d.strands, ∀ t ∈ d.strands, (s.1, s.2.2) = (t.1, t.2.2) → s = t :=
    fun s hs t ht h => List.inj_on_of_nodup_map hd hs ht (Prod.mk.inj h).1
  have hI : d.arcs.find? (fun a => decide (a.2 = ε)) =
      (d.strandInto ε).map fun s => (s.1, s.2.2) := by
    unfold arcs
    rw [List.find?_map]
    rfl
  have hF : d.arcs.find? (fun a => decide (a.1 = ε)) =
      (d.strandFrom ε).map fun s => (s.1, s.2.2) := by
    unfold arcs
    rw [List.find?_map]
    rfl
  unfold fuseArcs
  rw [hI, hF]
  cases hx : d.strandInto ε with
  | none =>
    rw [fuse_of_strandInto_eq_none hx]
    rfl
  | some x =>
    cases hy : d.strandFrom ε with
    | none =>
      rw [fuse_of_strandFrom_eq_none hy]
      rfl
    | some y =>
      have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
      have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
      simp only [Option.map_some]
      by_cases hxy : x = y
      · subst hxy
        rw [fuse_of_eq hx hy, if_pos rfl]
        change (d.strands.erase x).map (fun s => (s.1, s.2.2)) = _
        unfold arcs
        rw [map_erase_of_forall fun b hb h => hinj b hb x hxm h]
      · rw [fuse_of_ne hx hy hxy, if_neg fun h => hxy (hinj x hxm y hym h)]
        change ((x.1, x.2.1 ++ y.2.1, y.2.2) :: (d.strands.erase x).erase y).map
          (fun s => (s.1, s.2.2)) = _
        unfold arcs
        rw [List.map_cons,
          map_erase_of_forall fun b hb h => hinj b (List.mem_of_mem_erase hb) y hym h,
          map_erase_of_forall fun b hb h => hinj b hb x hxm h]

/-- Joining two edges at an end that is not a cap creates a closed component exactly when one
edge starts and stops at that end, and then with the parity of that edge. -/
theorem loopParities_fuse (tw : End → Bool) {ε : End} (hε : ε.isCap = false) {d : Diagram σ}
    (ht : d.stops.Nodup) :
    (fuse ε d).loopParities =
      fuseParities ε (edgeParitiesOf tw d.strands) ++ d.loopParities := by
  have hF : (edgeParitiesOf tw d.strands).find? (fun e => decide (e.1 = ε)) =
      (d.strandFrom ε).map (entry tw) := by
    rw [edgeParitiesOf_eq_map, List.find?_map]
    rfl
  unfold fuseParities
  rw [hF]
  cases hy : d.strandFrom ε with
  | none =>
    rw [fuse_of_strandFrom_eq_none hy]
    rfl
  | some y =>
    have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
    have hye : y.1 = ε := by simpa using List.find?_some hy
    simp only [Option.map_some]
    change _ = (if y.2.2 = ε then [edgeParity tw y.1 (wenCount y.2.1) y.2.2] else []) ++ _
    cases hx : d.strandInto ε with
    | none =>
      have hne : y.2.2 ≠ ε := by
        intro h
        have := List.find?_eq_none.1 hx y hym
        simp [h] at this
      rw [fuse_of_strandInto_eq_none hx, if_neg hne]
      rfl
    | some x =>
      have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
      have hxe : x.2.2 = ε := by simpa using List.find?_some hx
      by_cases hxy : x = y
      · subst hxy
        rw [fuse_of_eq hx hy, if_pos hxe, hye, hxe]
        have hp : edgeParity tw ε (wenCount x.2.1) ε = decide (wenCount x.2.1 % 2 = 1) := by
          simp [edgeParity, hε]
        rw [hp]
        rfl
      · rw [fuse_of_ne hx hy hxy,
          if_neg fun h => hxy (List.inj_on_of_nodup_map ht hxm hym (hxe.trans h.symm))]
        rfl

/-- The parities of the closed components that appear when edges are joined at an end do not
depend on the order of the edges, when no two edges start at the same end. -/
theorem fuseParities_perm {ε : End} {es es' : List (End × Bool × End)} (h : es.Perm es')
    (hs : (es.map fun e => e.1).Nodup) : fuseParities ε es = fuseParities ε es' := by
  unfold fuseParities
  rw [find?_eq_of_perm h fun a ha b hb pa pb => List.inj_on_of_nodup_map hs ha hb
    ((of_decide_eq_true pa).trans (of_decide_eq_true pb).symm)]

/-- Joining two edges at an end is compatible with permutations of the list of ends of edges,
when no two edges start at the same end and no two stop at the same end. -/
theorem fuseArcs_perm {ε : End} {l l' : List (End × End)} (h : l.Perm l')
    (hs : (l.map Prod.fst).Nodup) (ht : (l.map Prod.snd).Nodup) :
    (fuseArcs ε l).Perm (fuseArcs ε l') := by
  have h1 : l.find? (fun a => decide (a.2 = ε)) = l'.find? (fun a => decide (a.2 = ε)) :=
    find?_eq_of_perm h fun a ha b hb pa pb => List.inj_on_of_nodup_map ht ha hb
      ((of_decide_eq_true pa).trans (of_decide_eq_true pb).symm)
  have h2 : l.find? (fun a => decide (a.1 = ε)) = l'.find? (fun a => decide (a.1 = ε)) :=
    find?_eq_of_perm h fun a ha b hb pa pb => List.inj_on_of_nodup_map hs ha hb
      ((of_decide_eq_true pa).trans (of_decide_eq_true pb).symm)
  unfold fuseArcs
  rw [← h1, ← h2]
  cases l.find? (fun a => decide (a.2 = ε)) with
  | none => exact h
  | some x =>
    cases l.find? (fun a => decide (a.1 = ε)) with
    | none => exact h
    | some y =>
      dsimp only
      split_ifs
      · exact h.erase x
      · exact ((h.erase x).erase y).cons _

/-! ### Joining edges at several ends -/

/-- The parities of the closed components that appear when the edges are joined at the ends of a
list, the last end first. -/
def foldrParities : List End → List (End × Bool × End) → List Bool
  | [], _ => []
  | ε :: εs, es => fuseParities ε (εs.foldr fuseEntries es) ++ foldrParities εs es

/-- The ends of the edges after edges are joined at several ends. -/
theorem arcs_foldr_fuse (εs : List End) {d : Diagram σ} (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) : (εs.foldr fuse d).arcs = εs.foldr fuseArcs d.arcs := by
  induction εs with
  | nil => rfl
  | cons ε εs ih =>
    rw [List.foldr_cons, List.foldr_cons, arcs_fuse (nodup_foldr_fuse εs hs ht).1, ih]

/-- The parities of the closed components after edges are joined at several ends. -/
theorem loopParities_foldr_fuse (tw : End → Bool) (εs : List End)
    (hε : ∀ ε ∈ εs, ε.isCap = false) {d : Diagram σ} (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) :
    (εs.foldr fuse d).loopParities =
      foldrParities εs (edgeParitiesOf tw d.strands) ++ d.loopParities := by
  induction εs with
  | nil => rfl
  | cons ε εs ih =>
    have hn := nodup_foldr_fuse εs hs ht
    have hε' : ∀ e ∈ εs, e.isCap = false := fun e he => hε e (List.mem_cons_of_mem _ he)
    rw [List.foldr_cons, loopParities_fuse tw (hε ε List.mem_cons_self) hn.2, ih hε',
      edgeParitiesOf_foldr_fuse tw εs hε' hs ht, ← List.append_assoc]
    rfl

/-- Joining edges at several ends is compatible with permutations of the list of ends of edges. -/
theorem foldr_fuseArcs_perm (εs : List End) {d : Diagram σ} (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) {l' : List (End × End)} (h : d.arcs.Perm l') :
    (εs.foldr fuseArcs d.arcs).Perm (εs.foldr fuseArcs l') := by
  induction εs with
  | nil => exact h
  | cons ε εs ih =>
    have hn := nodup_foldr_fuse εs hs ht
    have he := arcs_foldr_fuse εs hs ht
    rw [List.foldr_cons, List.foldr_cons]
    refine fuseArcs_perm ih ?_ ?_
    · rw [← he, map_fst_arcs]
      exact hn.1
    · rw [← he, map_snd_arcs]
      exact hn.2

/-- Two diagrams with the same edges with parities, up to the order of the edges, and the same
closed components with parities keep the latter when their edges are joined at the ends of a
list, none of which is a cap. -/
theorem loopParities_foldr_fuse_congr (εs : List End) (hε : ∀ ε ∈ εs, ε.isCap = false)
    (tw tw' : End → Bool) {A B : Diagram σ}
    (hAs : A.starts.Nodup) (hAt : A.stops.Nodup) (hBs : B.starts.Nodup) (hBt : B.stops.Nodup)
    (h : (edgeParitiesOf tw A.strands).Perm (edgeParitiesOf tw' B.strands))
    (hl : A.loopParities.Perm B.loopParities) :
    (εs.foldr fuse A).loopParities.Perm (εs.foldr fuse B).loopParities := by
  have hg : ∀ l : List End, (∀ ε ∈ l, ε.isCap = false) →
      foldrParities l (edgeParitiesOf tw A.strands) =
        foldrParities l (edgeParitiesOf tw' B.strands) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons ε l ih =>
      intro hl'
      have hl'' : ∀ e ∈ l, e.isCap = false := fun e he => hl' e (List.mem_cons_of_mem _ he)
      unfold foldrParities
      rw [ih hl'', fuseParities_perm (foldr_fuseEntries_perm tw l hl'' hAs hAt h) ?_]
      rw [← edgeParitiesOf_foldr_fuse tw l hl'' hAs hAt, map_fst_edgeParitiesOf]
      exact (nodup_foldr_fuse l hAs hAt).1
  rw [loopParities_foldr_fuse tw εs hε hAs hAt, loopParities_foldr_fuse tw' εs hε hBs hBt,
    hg εs hε]
  exact hl.append_left _

/-! ### Diagrams with the same edges and the same closed components with parities -/

/-- Two diagrams have the same numbers of tangle ends, of vertices and of caps, the same
edges with the same reduced wen parities, up to the order of the edges, and the same closed
components with parities, up to their order. -/
def LoopEq (a b : Diagram σ) : Prop :=
  ParityEq a b ∧ a.loopParities.Perm b.loopParities

/-- The relation `LoopEq` is reflexive. -/
theorem LoopEq.refl (a : Diagram σ) : LoopEq a a :=
  ⟨ParityEq.refl a, List.Perm.refl _⟩

/-- The relation `LoopEq` is symmetric. -/
theorem LoopEq.symm {a b : Diagram σ} (h : LoopEq a b) : LoopEq b a :=
  ⟨h.1.symm, h.2.symm⟩

/-- The relation `LoopEq` is transitive. -/
theorem LoopEq.trans {a b c : Diagram σ} (h : LoopEq a b) (h' : LoopEq b c) : LoopEq a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- The parities of the closed components of a disjoint union. -/
theorem loopParities_juxt (a b : Diagram σ) :
    (juxt a b).loopParities = a.loopParities ++ b.loopParities := by
  change (a.loops ++ b.loops.map _).map _ = _
  rw [List.map_append, List.map_map]
  unfold loopParities
  congr 1
  refine List.map_congr_left fun w _ => ?_
  rw [Function.comp_apply, WFoamB.wenCount_map _ (mark_map_eq_wen _)]

/-- The disjoint union respects `LoopEq`, when the two first parts have their skeletons. -/
theorem LoopEq.juxt {a a' b b' : Diagram σ} (ha : a.HasSkeleton) (ha' : a'.HasSkeleton)
    (h : LoopEq a a') (h' : LoopEq b b') : LoopEq (juxt a b) (juxt a' b') := by
  refine ⟨ParityEq.juxt ha ha' h.1 h'.1, ?_⟩
  rw [loopParities_juxt, loopParities_juxt]
  exact h.2.append h'.2

/-- The parities of the closed components of a diagram in which two tangle ends are glued. -/
theorem loopParities_contract {d : Diagram σ} (hd : d.HasSkeleton) {i j : ℕ}
    (h : i < d.ends ∧ j < d.ends ∧ i ≠ j ∧ d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)) :
    (contract i j d).loopParities = fuseParities (End.tangle i)
      (d.edgeParities.map fun e => (End.map (fun k => if k = j then i else k) id id e.1, e.2.1,
        End.map (fun k => if k = j then i else k) id id e.2.2)) ++ d.loopParities := by
  have hn := hd.nodup_mapEnds_ite h.1 h.2.1 h.2.2.2
  rw [contract_of h, ← edgeParities_mapEnds]
  exact loopParities_fuse _ rfl hn.2

/-- The gluing of two tangle ends respects `LoopEq`, for diagrams with their skeletons. -/
theorem LoopEq.contract {a b : Diagram σ} (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (h : LoopEq a b) (i j : ℕ) : LoopEq (contract i j a) (contract i j b) := by
  refine ⟨h.1.contract ha hb i j, ?_⟩
  by_cases hc : i < a.ends ∧ j < a.ends ∧ i ≠ j ∧
      a.isOut (End.tangle i) ≠ a.isOut (End.tangle j)
  · have hc' : i < b.ends ∧ j < b.ends ∧ i ≠ j ∧
        b.isOut (End.tangle i) ≠ b.isOut (End.tangle j) := by
      rw [← h.1.1, ← h.1.isOut_eq, ← h.1.isOut_eq]
      exact hc
    rw [loopParities_contract ha hc, loopParities_contract hb hc',
      fuseParities_perm (h.1.2.2.2.map _) ?_]
    · exact h.2.append_left _
    · rw [← edgeParities_mapEnds, ← starts_eq_map]
      exact (ha.nodup_mapEnds_ite hc.1 hc.2.1 hc.2.2.2).1
  · have hc' : ¬(i < b.ends ∧ j < b.ends ∧ i ≠ j ∧
        b.isOut (End.tangle i) ≠ b.isOut (End.tangle j)) := by
      rw [← h.1.1, ← h.1.isOut_eq, ← h.1.isOut_eq]
      exact hc
    rw [contract_of_not hc, contract_of_not hc']
    exact h.2

/-- The gluing of the last `m` pairs of tangle ends respects `LoopEq`, for valid diagrams. -/
theorem LoopEq.contractLast (n : ℕ) : ∀ (m : ℕ) {a b : Diagram σ}, a.Valid → b.Valid →
    LoopEq a b → LoopEq (contractLast n m a) (contractLast n m b)
  | 0, _, _, _, _, h => h
  | m + 1, _, _, ha, hb, h =>
    LoopEq.contractLast n m (ha.contract _ _) (hb.contract _ _) (h.contract ha.1 hb.1 _ _)

/-- The action of a wiring diagram respects `LoopEq`, for valid diagrams. -/
theorem LoopEq.rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    {a b : Diagram σ} (ha : a.Valid) (hb : b.Valid) (h : LoopEq a b) :
    LoopEq (rewire D a) (rewire D b) := by
  unfold Diagram.rewire
  rw [← h.1.boundary_eq]
  split_ifs
  · exact LoopEq.contractLast _ _ ((valid_ofWiring D).juxt ha) ((valid_ofWiring D).juxt hb)
      (LoopEq.juxt (valid_ofWiring D).1 (valid_ofWiring D).1 (LoopEq.refl _) h)
  · exact h

/-! ### Reversing and deleting an edge -/

/-- Reversing an edge keeps the closed components. -/
theorem loops_switch (flip : σ → σ) (ε : End) (d : Diagram σ) :
    (d.switch flip ε).loops = d.loops := by
  unfold Diagram.switch
  cases d.strandAt ε <;> rfl

/-- The reversal of the edge at an end respects `LoopEq`, for diagrams with their skeletons. -/
theorem LoopEq.switch (flip : σ → σ) {a b : Diagram σ} (ha : a.HasSkeleton)
    (hb : b.HasSkeleton) (h : LoopEq a b) (ε : End) :
    LoopEq (a.switch flip ε) (b.switch flip ε) :=
  ⟨h.1.switch flip ha hb ε,
    by unfold loopParities; rw [loops_switch, loops_switch]; exact h.2⟩

/-- Forgetting the chords without marks keeps the parities of the closed components. -/
theorem loopParities_compact (d : Diagram σ) : (compact d).loopParities = d.loopParities :=
  loopParities_of_map _ rfl fun w => by rw [WFoamB.wenCount_map _ (mark_map_eq_wen _)]

/-- Removing chords keeps the parities of the closed components. -/
theorem loopParities_removeChords (cs : List ℕ) (d : Diagram σ) :
    (removeChords cs d).loopParities = d.loopParities := by
  unfold removeChords
  rw [loopParities_compact]
  exact loopParities_of_map _ rfl fun w => by rw [wenCount_filter _ (by simp [Mark.chord])]

/-- Deleting a long strand keeps the parities of the closed components. -/
theorem loopParities_delete (ε : End) (d : Diagram σ) :
    (Diagram.delete ε d).loopParities = d.loopParities := by
  rcases hs : d.strandAt ε with _ | ⟨(i | x), w, (j | y)⟩
  · rw [delete_of_none hs]
  · rw [delete_of_tangle hs]
    split_ifs
    · have h : ∀ (X : Diagram σ) (f : End → End) (n : ℕ),
          ((X.mapEnds f).setEnds n).loopParities = X.loopParities := fun _ _ _ => rfl
      rw [h, loopParities_removeChords]
      rfl
    · rfl
  · rw [delete_of_not_tangle hs]
    intro i j h
    cases h.2
  · rw [delete_of_not_tangle hs]
    intro i j h
    cases h.1
  · rw [delete_of_not_tangle hs]
    intro i j h
    cases h.1

/-- The deletion of the long strand at an end respects `LoopEq`, for diagrams with their skeletons.
-/
theorem LoopEq.delete {a b : Diagram σ} (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (h : LoopEq a b) (ε : End) : LoopEq (Diagram.delete ε a) (Diagram.delete ε b) :=
  ⟨h.1.delete ha hb ε, by rw [loopParities_delete, loopParities_delete]; exact h.2⟩

end Diagram

/-! ### The unzips -/

/-- Doubling an edge keeps the parities of the closed components. -/
theorem loopParities_doubled (v : ℕ) (w : List Mark) (d : Diagram Bool) :
    (doubled v w d).1.loopParities = d.loopParities :=
  loopParities_of_map _ rfl fun u => by rw [wenCount_flatMap _ (wenCount_unzipMark _ _ _ _)]

/-- The edges with parities of a diagram whose edges are those of another one, one edge being
replaced by two. -/
theorem edgeParitiesOf_replace {σ : Type} {d : Diagram σ} (hd : d.starts.Nodup) {s : Strand}
    (hs : s ∈ d.strands) (tw : End → Bool) (c1 c2 : Strand) :
    edgeParitiesOf tw (c1 :: c2 :: d.strands.erase s) =
      entry tw c1 :: entry tw c2 :: (edgeParitiesOf tw d.strands).erase (entry tw s) := by
  rw [edgeParitiesOf_eq_map, edgeParitiesOf_eq_map, List.map_cons, List.map_cons,
    map_erase_of_forall fun b hb h => entry_injOn hd tw hb hs h]

/-- Unzipping an edge between two vertices changes the closed components with parities by a list
that depends only on the edges with parities. -/
theorem loopParities_edgeUnzipFrom_congr {a b : Diagram Bool} (ha : a.HasSkeleton)
    (hb : b.HasSkeleton) (h : LoopEq a b) {v v' : ℕ} (hua : EdgeUnzippable v v' a)
    (hub : EdgeUnzippable v v' b) :
    (edgeUnzipFrom v a).loopParities.Perm (edgeUnzipFrom v b).loopParities := by
  obtain ⟨hvv, ho1, ho2, hf1, hf2, w, hs, hpar⟩ := id hua
  obtain ⟨-, ho1', ho2', hf1', hf2', w', hs', hpar'⟩ := id hub
  rw [edgeUnzipFrom_of hs hua, edgeUnzipFrom_of hs' hub, loopParities_compact,
    loopParities_compact]
  have key : ∀ {d : Diagram Bool} {w : List Mark}, d.HasSkeleton →
      d.isOut (End.leg v 1) = true → d.isOut (End.leg v 2) = true →
      (d.strandFrom (End.leg v' 1)).isSome → (d.strandFrom (End.leg v' 2)).isSome →
      d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) →
      ((d.vertices.getD v true = d.vertices.getD v' true) ↔ wenCount w % 2 = 1) →
      ∃ X : Diagram Bool, X.starts.Nodup ∧ X.stops.Nodup ∧
        edgeParitiesOf (End.twist d.vertices) X.strands =
          (End.leg v 1, true, End.leg v' 1) :: (End.leg v 2, true, End.leg v' 2) ::
            d.edgeParities.erase (End.leg v 0, true, End.leg v' 0) ∧
        X.loopParities = d.loopParities ∧
        (edgeUnzipWith v v' (doubled v w d).2.1 (doubled v w d).2.2
          (doubled v w d).1).loopParities =
          (List.foldr fuse X
            [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1]).loopParities := by
    intro d w hd ho1 ho2 hf1 hf2 hs hpar
    have hD : (doubled v w d).1.HasSkeleton := (hasSkeleton_doubled v w d).2 hd
    have hsD : (doubled v w d).1.strandFrom (End.leg v 0) =
        some (End.leg v 0, (doubled v w d).2.1, End.leg v' 0) := by
      rw [strandFrom_doubled, hs]
      rfl
    have hsm := List.mem_of_find?_eq_some hsD
    have m1 : End.leg v 1 ∈ (doubled v w d).1.stops :=
      isOut_iff.1 (by rw [isOut_doubled, ho1])
    have m2 : End.leg v 2 ∈ (doubled v w d).1.stops :=
      isOut_iff.1 (by rw [isOut_doubled, ho2])
    have m3 : End.leg v' 1 ∈ (doubled v w d).1.starts :=
      strandFrom_isSome_iff.1 (by rw [strandFrom_doubled, Option.isSome_map]; exact hf1)
    have m4 : End.leg v' 2 ∈ (doubled v w d).1.starts :=
      strandFrom_isSome_iff.1 (by rw [strandFrom_doubled, Option.isSome_map]; exact hf2)
    have k1 : End.leg v 1 ∉ (doubled v w d).1.starts := fun h => hD.not_mem_stops h m1
    have k2 : End.leg v 2 ∉ (doubled v w d).1.starts := fun h => hD.not_mem_stops h m2
    have k3 : End.leg v' 1 ∉ (doubled v w d).1.stops := hD.not_mem_stops m3
    have k4 : End.leg v' 2 ∉ (doubled v w d).1.stops := hD.not_mem_stops m4
    have hent : ∀ (l l' : Leg) (u : List Mark), wenCount u % 2 = wenCount w % 2 →
        entry (End.twist d.vertices) (End.leg v l, u, End.leg v' l') =
          (End.leg v l, true, End.leg v' l') := by
      intro l l' u hu
      change (_, edgeParity _ _ (wenCount u) _, _) = _
      rw [(edgeParity_leg_eq_true d.vertices v v' l l' (wenCount u)).2 (by rwa [hu])]
    refine ⟨(doubled v w d).1.setStrands ((End.leg v 1, (doubled v w d).2.1, End.leg v' 1) ::
      (End.leg v 2, (doubled v w d).2.2, End.leg v' 2) ::
        (doubled v w d).1.strands.erase (End.leg v 0, (doubled v w d).2.1, End.leg v' 0)),
      ?_, ?_, ?_, loopParities_doubled v w d, ?_⟩
    · change (End.leg v 1 :: End.leg v 2 :: ((doubled v w d).1.strands.erase
        (End.leg v 0, (doubled v w d).2.1, End.leg v' 0)).map (fun t => t.1)).Nodup
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun h => ?_, fun h => k2 ((List.erase_sublist.map _).subset h),
        hD.nodup_starts.sublist (List.erase_sublist.map _)⟩
      rcases List.mem_cons.1 h with h | h
      · exact absurd (leg_inj.1 h).2 (by decide)
      · exact k1 ((List.erase_sublist.map _).subset h)
    · change (End.leg v' 1 :: End.leg v' 2 :: ((doubled v w d).1.strands.erase
        (End.leg v 0, (doubled v w d).2.1, End.leg v' 0)).map (fun t => t.2.2)).Nodup
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun h => ?_, fun h => k4 ((List.erase_sublist.map _).subset h),
        hD.nodup_stops.sublist (List.erase_sublist.map _)⟩
      rcases List.mem_cons.1 h with h | h
      · exact absurd (leg_inj.1 h).2 (by decide)
      · exact k3 ((List.erase_sublist.map _).subset h)
    · have hwc := wenCount_doubled v w d
      change edgeParitiesOf _ (_ :: _ :: (doubled v w d).1.strands.erase _) = _
      rw [edgeParitiesOf_replace hD.nodup_starts hsm, hent 1 1 _ (by rw [hwc.1]),
        hent 2 2 _ (by rw [hwc.2]), hent 0 0 _ (by rw [hwc.1]),
        ← (wenSame_doubled v w d).edgeParities_eq]
      rfl
    · rw [edgeUnzipWith_of hsD]
      rfl
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := key ha ho1 ho2 hf1 hf2 hs hpar
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := key hb ho1' ho2' hf1' hf2' hs' hpar'
  rw [a5, b5]
  refine loopParities_foldr_fuse_congr _ (fun e he => ?_) (End.twist a.vertices)
    (End.twist b.vertices) a1 a2 b1 b2 ?_ (by rw [a4, b4]; exact h.2)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl
  · rw [a3, b3]
    exact ((h.1.2.2.2.erase _).cons _).cons _

/-- Unzipping a capped edge changes the closed components with parities by a list that depends
only on the edges with parities and the number of caps. -/
theorem loopParities_discUnzipFrom_congr {a b : Diagram Bool} (ha : a.HasSkeleton)
    (hb : b.HasSkeleton) (h : LoopEq a b) {v c : ℕ}
    (hua : DiscUnzippable v c a) (hub : DiscUnzippable v c b) :
    (discUnzipFrom v a).loopParities.Perm (discUnzipFrom v b).loopParities := by
  obtain ⟨ho1, ho2, w, hs⟩ := id hua
  obtain ⟨ho1', ho2', w', hs'⟩ := id hub
  rw [discUnzipFrom_of hs hua, discUnzipFrom_of hs' hub, loopParities_compact,
    loopParities_compact]
  have key : ∀ {d : Diagram Bool} {w : List Mark}, d.HasSkeleton →
      d.isOut (End.leg v 1) = true → d.isOut (End.leg v 2) = true →
      d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c) →
      ∃ X : Diagram Bool, X.starts.Nodup ∧ X.stops.Nodup ∧
        edgeParitiesOf (End.twist d.vertices) X.strands =
          (End.leg v 1, false, End.cap c) :: (End.leg v 2, false, End.cap d.caps) ::
            d.edgeParities.erase (End.leg v 0, false, End.cap c) ∧
        X.loopParities = d.loopParities ∧
        (discUnzipWith v c (doubled v w d).2.1 (doubled v w d).2.2
          (doubled v w d).1).loopParities =
          (List.foldr fuse X [End.leg v 2, End.leg v 1]).loopParities := by
    intro d w hd ho1 ho2 hs
    have hD : (doubled v w d).1.HasSkeleton := (hasSkeleton_doubled v w d).2 hd
    have hsD : (doubled v w d).1.strandFrom (End.leg v 0) =
        some (End.leg v 0, (doubled v w d).2.1, End.cap c) := by
      rw [strandFrom_doubled, hs]
      rfl
    have hsm := List.mem_of_find?_eq_some hsD
    have m1 : End.leg v 1 ∈ (doubled v w d).1.stops :=
      isOut_iff.1 (by rw [isOut_doubled, ho1])
    have m2 : End.leg v 2 ∈ (doubled v w d).1.stops :=
      isOut_iff.1 (by rw [isOut_doubled, ho2])
    have m6 : End.cap c ∈ (doubled v w d).1.stops := List.mem_map.2 ⟨_, hsm, rfl⟩
    have k1 : End.leg v 1 ∉ (doubled v w d).1.starts := fun h => hD.not_mem_stops h m1
    have k2 : End.leg v 2 ∉ (doubled v w d).1.starts := fun h => hD.not_mem_stops h m2
    have k7 : End.cap (doubled v w d).1.caps ∉ (doubled v w d).1.stops := fun h =>
      cap_caps_not_mem_skeletonEnds _ (hD.mem_iff.1 (mem_strandEnds_of_mem_stops h))
    refine ⟨mk (doubled v w d).1.ends (doubled v w d).1.vertices ((doubled v w d).1.caps + 1)
      ((End.leg v 1, (doubled v w d).2.1, End.cap c) ::
        (End.leg v 2, (doubled v w d).2.2, End.cap (doubled v w d).1.caps) ::
        (doubled v w d).1.strands.erase (End.leg v 0, (doubled v w d).2.1, End.cap c))
      (doubled v w d).1.loops (doubled v w d).1.chords,
      ?_, ?_, ?_, loopParities_doubled v w d, ?_⟩
    · change (End.leg v 1 :: End.leg v 2 :: ((doubled v w d).1.strands.erase
        (End.leg v 0, (doubled v w d).2.1, End.cap c)).map (fun t => t.1)).Nodup
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun h => ?_, fun h => k2 ((List.erase_sublist.map _).subset h),
        hD.nodup_starts.sublist (List.erase_sublist.map _)⟩
      rcases List.mem_cons.1 h with h | h
      · exact absurd (leg_inj.1 h).2 (by decide)
      · exact k1 ((List.erase_sublist.map _).subset h)
    · change (End.cap c :: End.cap (doubled v w d).1.caps :: ((doubled v w d).1.strands.erase
        (End.leg v 0, (doubled v w d).2.1, End.cap c)).map (fun t => t.2.2)).Nodup
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun h => ?_, fun h => k7 ((List.erase_sublist.map _).subset h),
        hD.nodup_stops.sublist (List.erase_sublist.map _)⟩
      rcases List.mem_cons.1 h with h | h
      · exact k7 (h ▸ m6)
      · exact ((mem_erase_ends hD hsm _).2.1 h).2 rfl
    · change edgeParitiesOf _ (_ :: _ :: (doubled v w d).1.strands.erase _) = _
      rw [edgeParitiesOf_replace hD.nodup_starts hsm,
        ← (wenSame_doubled v w d).edgeParities_eq]
      simp only [entry, edgeParity_cap]
      rfl
    · rw [discUnzipWith_of hsD]
      rfl
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := key ha ho1 ho2 hs
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := key hb ho1' ho2' hs'
  rw [a5, b5]
  refine loopParities_foldr_fuse_congr _ (fun e he => ?_) (End.twist a.vertices)
    (End.twist b.vertices) a1 a2 b1 b2 ?_ (by rw [a4, b4]; exact h.2)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> rfl
  · rw [a3, b3, h.1.2.2.1]
    exact ((h.1.2.2.2.erase _).cons _).cons _

/-- The unzip of the edge from the stem of the vertex `v`, as an edge between two vertices, respects
`LoopEq`, for diagrams with their skeletons. -/
theorem loopEq_edgeUnzipFrom {a b : Diagram Bool} (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (h : LoopEq a b) (v : ℕ) : LoopEq (edgeUnzipFrom v a) (edgeUnzipFrom v b) := by
  refine ⟨parityEq_edgeUnzipFrom ha hb h.1 v, ?_⟩
  by_cases hu : ∃ v', EdgeUnzippable v v' a
  · obtain ⟨v', hu⟩ := hu
    have hu' : EdgeUnzippable v v' b := (h.1.edgeUnzippable_iff ha hb v v').1 hu
    exact loopParities_edgeUnzipFrom_congr ha hb h hu hu' 
  · have hu' : ∀ v', ¬EdgeUnzippable v v' b :=
      fun v' hb' => hu ⟨v', (h.1.edgeUnzippable_iff ha hb v v').2 hb'⟩
    rw [edgeUnzipFrom_of_not fun v' hv' => hu ⟨v', hv'⟩, edgeUnzipFrom_of_not hu']
    exact h.2

/-- The unzip of the edge from the stem of the vertex `v`, as a capped edge, respects `LoopEq`, for
diagrams with their skeletons. -/
theorem loopEq_discUnzipFrom {a b : Diagram Bool} (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (h : LoopEq a b) (v : ℕ) : LoopEq (discUnzipFrom v a) (discUnzipFrom v b) := by
  refine ⟨parityEq_discUnzipFrom ha hb h.1 v, ?_⟩
  by_cases hu : ∃ c, DiscUnzippable v c a
  · obtain ⟨c, hu⟩ := hu
    have hu' : DiscUnzippable v c b := (h.1.discUnzippable_iff ha hb v c).1 hu
    exact loopParities_discUnzipFrom_congr ha hb h hu hu' 
  · have hu' : ∀ c, ¬DiscUnzippable v c b :=
      fun c hb' => hu ⟨c, (h.1.discUnzippable_iff ha hb v c).2 hb'⟩
    rw [discUnzipFrom_of_not fun c hc => hu ⟨c, hc⟩, discUnzipFrom_of_not hu']
    exact h.2

/-- On two diagrams with the same edges, the unzip of an edge between two vertices does
nothing, or unzips the edge that starts at the stem of the same vertex. -/
theorem unzip_cases {a b : Diagram Bool} (ha : a.HasSkeleton) (h : ParityEq a b) (ε : End) :
    (unzip ε a = a ∧ unzip ε b = b) ∨
      ∃ v, unzip ε a = edgeUnzipFrom v a ∧ unzip ε b = edgeUnzipFrom v b := by
  by_cases hε : ∃ v, ε = End.leg v 0
  · obtain ⟨v, rfl⟩ := hε
    have hF := h.strandFrom_map ha (End.leg v 0)
    have hI := h.strandInto_map ha (End.leg v 0)
    rcases hfa : a.strandFrom (End.leg v 0) with _ | sa <;>
      rcases hfb : b.strandFrom (End.leg v 0) with _ | sb
    · rcases hia : a.strandInto (End.leg v 0) with _ | ta <;>
        rcases hib : b.strandInto (End.leg v 0) with _ | tb
      · exact Or.inl ⟨unzip_of_into_not_leg hfa (fun t ht => by rw [hia] at ht; cases ht),
          unzip_of_into_not_leg hfb (fun t ht => by rw [hib] at ht; cases ht)⟩
      · rw [hia, hib] at hI
        cases hI
      · rw [hia, hib] at hI
        cases hI
      · rw [hia, hib] at hI
        have hst : entry (End.twist a.vertices) ta = entry (End.twist b.vertices) tb :=
          Option.some.inj hI
        have h1 : ta.1 = tb.1 := (congrArg Prod.fst hst : (entry _ ta).1 = (entry _ tb).1)
        obtain ⟨x, w, e⟩ := ta
        obtain ⟨x', w', e'⟩ := tb
        simp only at h1
        subst h1
        by_cases hx : ∃ v' l', x = End.leg v' l'
        · obtain ⟨v', l', rfl⟩ := hx
          rw [unzip_of_into_leg hfa hia, unzip_of_into_leg hfb hib]
          split_ifs
          · exact Or.inr ⟨v', rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨unzip_of_into_not_leg hfa fun t ht v' l' hx' => hx ⟨v', l', by
              rw [hia] at ht
              cases ht
              exact hx'⟩,
            unzip_of_into_not_leg hfb fun t ht v' l' hx' => hx ⟨v', l', by
              rw [hib] at ht
              cases ht
              exact hx'⟩⟩
    · rw [hfa, hfb] at hF
      cases hF
    · rw [hfa, hfb] at hF
      cases hF
    · exact Or.inr ⟨v, unzip_of_from hfa, unzip_of_from hfb⟩
  · exact Or.inl ⟨unzip_of_ne (fun v hv => hε ⟨v, hv⟩) a,
      unzip_of_ne (fun v hv => hε ⟨v, hv⟩) b⟩

/-- The unzip of the edge at an end respects `LoopEq`, for diagrams with their skeletons. -/
theorem loopEq_unzip {a b : Diagram Bool} (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (h : LoopEq a b) (ε : End) : LoopEq (unzip ε a) (unzip ε b) := by
  rcases unzip_cases ha h.1 ε with ⟨ea, eb⟩ | ⟨v, ea, eb⟩
  · rw [ea, eb]
    exact h
  · rw [ea, eb]
    exact loopEq_edgeUnzipFrom ha hb h v

/-- The orientation switch of the edge at an end respects `LoopEq`, for diagrams with their
skeletons. -/
theorem loopEq_switchEdge {a b : Diagram Bool} (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (h : LoopEq a b) (ε : End) : LoopEq (switchEdge ε a) (switchEdge ε b) :=
  LoopEq.switch not ha hb h ε

/-- On two diagrams with the same edges, the disc unzip does nothing, or unzips the capped
edge that starts at the stem of the same vertex, or does so after the edges at the vertex
are reversed. -/
theorem discUnzip_cases {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) (h : ParityEq a b)
    (ε : End) :
    (discUnzip ε a = a ∧ discUnzip ε b = b) ∨
      (∃ v, discUnzip ε a = discUnzipFrom v a ∧ discUnzip ε b = discUnzipFrom v b) ∨
      ∃ v c, discUnzip ε a = switchEdge (End.cap a.caps) (switchEdge (End.cap c)
          (discUnzipFrom v (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
            (switchEdge (End.leg v 0) a))))) ∧
        discUnzip ε b = switchEdge (End.cap b.caps) (switchEdge (End.cap c)
          (discUnzipFrom v (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
            (switchEdge (End.leg v 0) b))))) := by
  by_cases hε : ∃ v, ε = End.leg v 0
  · obtain ⟨v, rfl⟩ := hε
    have hF := h.strandFrom_map ha.1 (End.leg v 0)
    have hI := h.strandInto_map ha.1 (End.leg v 0)
    rcases hfa : a.strandFrom (End.leg v 0) with _ | sa <;>
      rcases hfb : b.strandFrom (End.leg v 0) with _ | sb
    · rcases hia : a.strandInto (End.leg v 0) with _ | ta <;>
        rcases hib : b.strandInto (End.leg v 0) with _ | tb
      · exact Or.inl ⟨discUnzip_of_into_not_cap hfa (fun t ht => by rw [hia] at ht; cases ht),
          discUnzip_of_into_not_cap hfb (fun t ht => by rw [hib] at ht; cases ht)⟩
      · rw [hia, hib] at hI
        cases hI
      · rw [hia, hib] at hI
        cases hI
      · rw [hia, hib] at hI
        have hst : entry (End.twist a.vertices) ta = entry (End.twist b.vertices) tb :=
          Option.some.inj hI
        have h1 : ta.1 = tb.1 := (congrArg Prod.fst hst : (entry _ ta).1 = (entry _ tb).1)
        obtain ⟨x, w, e⟩ := ta
        obtain ⟨x', w', e'⟩ := tb
        simp only at h1
        subst h1
        by_cases hx : ∃ c, x = End.cap c
        · obtain ⟨c, rfl⟩ := hx
          rw [discUnzip_of_into_cap hfa hia, discUnzip_of_into_cap hfb hib]
          have va₁ : (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
              (switchEdge (End.leg v 0) a))).Valid :=
            (valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 ha))
          have vb₁ : (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
              (switchEdge (End.leg v 0) b))).Valid :=
            (valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 hb))
          have h₁ : ParityEq (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
              (switchEdge (End.leg v 0) a))) (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
              (switchEdge (End.leg v 0) b))) :=
            parityEq_switchEdge ((valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 ha)).1
              ((valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 hb)).1
              (parityEq_switchEdge ((valid_switchEdge _ _).2 ha).1 ((valid_switchEdge _ _).2 hb).1
                (parityEq_switchEdge ha.1 hb.1 h _) _) _
          have hiff := h₁.discUnzippable_iff va₁.1 vb₁.1 v c
          by_cases hc : DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
              (switchEdge (End.leg v 0) a)))
          · rw [if_pos hc, if_pos (hiff.1 hc)]
            exact Or.inr (Or.inr ⟨v, c, rfl, rfl⟩)
          · rw [if_neg hc, if_neg fun hc' => hc (hiff.2 hc')]
            exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨discUnzip_of_into_not_cap hfa fun t ht c hx' => hx ⟨c, by
              rw [hia] at ht
              cases ht
              exact hx'⟩,
            discUnzip_of_into_not_cap hfb fun t ht c hx' => hx ⟨c, by
              rw [hib] at ht
              cases ht
              exact hx'⟩⟩
    · rw [hfa, hfb] at hF
      cases hF
    · rw [hfa, hfb] at hF
      cases hF
    · exact Or.inr (Or.inl ⟨v, discUnzip_of_from hfa, discUnzip_of_from hfb⟩)
  · exact Or.inl ⟨discUnzip_of_ne (fun v hv => hε ⟨v, hv⟩) a,
      discUnzip_of_ne (fun v hv => hε ⟨v, hv⟩) b⟩

/-- The disc unzip of the edge at an end respects `LoopEq`, for valid diagrams. -/
theorem loopEq_discUnzip {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) (h : LoopEq a b)
    (ε : End) : LoopEq (discUnzip ε a) (discUnzip ε b) := by
  rcases discUnzip_cases ha hb h.1 ε with ⟨ea, eb⟩ | ⟨v, ea, eb⟩ | ⟨v, c, ea, eb⟩
  · rw [ea, eb]
    exact h
  · rw [ea, eb]
    exact loopEq_discUnzipFrom ha.1 hb.1 h v
  · rw [ea, eb, ← h.1.2.2.1]
    have va₀ := (valid_switchEdge (End.leg v 0) a).2 ha
    have vb₀ := (valid_switchEdge (End.leg v 0) b).2 hb
    have va₁ := (valid_switchEdge (End.leg v 1) _).2 va₀
    have vb₁ := (valid_switchEdge (End.leg v 1) _).2 vb₀
    have va₂ := (valid_switchEdge (End.leg v 2) _).2 va₁
    have vb₂ := (valid_switchEdge (End.leg v 2) _).2 vb₁
    have va₃ := valid_discUnzipFrom va₂ v
    have vb₃ := valid_discUnzipFrom vb₂ v
    have va₄ := (valid_switchEdge (End.cap c) _).2 va₃
    have vb₄ := (valid_switchEdge (End.cap c) _).2 vb₃
    exact loopEq_switchEdge va₄.1 vb₄.1 (loopEq_switchEdge va₃.1 vb₃.1
      (loopEq_discUnzipFrom va₂.1 vb₂.1 (loopEq_switchEdge va₁.1 vb₁.1
        (loopEq_switchEdge va₀.1 vb₀.1 (loopEq_switchEdge ha.1 hb.1 h _) _) _) v) _) _

/-- The unzip of either sort of the edge at an end respects `LoopEq`, for valid diagrams. -/
theorem loopEq_unzipAt {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) (h : LoopEq a b)
    (ε : End) : LoopEq (unzipAt ε a) (unzipAt ε b) := by
  have hu := loopEq_unzip ha.1 hb.1 h ε
  have key : unzip ε a = a ↔ unzip ε b = b := by
    constructor
    · intro e
      rcases unzip_eq_or_lt hb.1 ε with e' | lt
      · exact e'
      · have h1 := hu.1.2.1
        rw [e] at h1
        have h2 := h.1.2.1
        omega
    · intro e
      rcases unzip_eq_or_lt ha.1 ε with e' | lt
      · exact e'
      · have h1 := hu.1.2.1
        rw [e] at h1
        have h2 := h.1.2.1
        omega
  unfold WFoamB.unzipAt
  by_cases e : unzip ε a = a
  · rw [if_pos e, if_pos (key.1 e)]
    exact loopEq_discUnzip ha hb h ε
  · rw [if_neg e, if_neg fun e' => e (key.2 e')]
    exact hu

/-- Every auxiliary operation of w-tangled foams respects `LoopEq`, for valid diagrams. -/
theorem loopEq_foamAux {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) (h : LoopEq a b)
    (i : End ⊕ End ⊕ End) : LoopEq (foamAux i a) (foamAux i b) := by
  rcases i with ε | ε | ε
  · exact loopEq_switchEdge ha.1 hb.1 h ε
  · exact loopEq_unzipAt ha hb h ε
  · exact h.delete ha.1 hb.1 ε

/-- Wenjugation respects `LoopEq`, for diagrams with their skeletons. -/
theorem loopEq_wenjugate {a b : Diagram Bool} (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (h : LoopEq a b) : LoopEq (wenjugate a) (wenjugate b) :=
  ⟨parityEq_wenjugate ha hb h.1, h.2⟩

/-- Every auxiliary operation of orientable w-tangled foams respects `LoopEq`, for valid diagrams.
-/
theorem loopEq_ofoamAux {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) (h : LoopEq a b)
    (i : (End ⊕ End ⊕ End) ⊕ Unit) : LoopEq (ofoamAux i a) (ofoamAux i b) := by
  rcases i with i | u
  · exact loopEq_foamAux ha hb h i
  · exact loopEq_wenjugate ha.1 hb.1 h

/-! ### The relations of w-tangled foams -/

namespace Diagram

/-- Equality on a skeleton keeps the parities of the closed components. -/
theorem Same.loopParities_perm {d d' : Diagram σ} (h : Same d d') :
    d'.loopParities.Perm d.loopParities := by
  have hc : ∀ L : List (List Mark),
      (List.map (fun (w : Cycle Mark) => w) (L >>= fun a => pure (a : Cycle Mark))).map
          (fun c => decide (c.toMultiset.count Mark.wen % 2 = 1)) =
        L.map fun w => decide (wenCount w % 2 = 1) := by
    intro L
    induction L with
    | nil => rfl
    | cons w L ih =>
      change decide ((w : Cycle Mark).toMultiset.count Mark.wen % 2 = 1) :: _ =
        decide (wenCount w % 2 = 1) :: _
      exact congrArg₂ List.cons (decide_eq_decide.2 (by simp [wenCount])) ih
  have h6 := h.2.2.2.2.2.map fun c : Cycle Mark =>
    decide (c.toMultiset.count Mark.wen % 2 = 1)
  rw [hc, hc] at h6
  exact h6

/-- Exchanging two marks that are not wens keeps the parities of the closed components. -/
theorem loopParities_swapMarks {x y : Mark} (hx : x ≠ Mark.wen) (hy : y ≠ Mark.wen)
    (d : Diagram σ) : (d.swapMarks x y).loopParities = d.loopParities := by
  refine loopParities_of_map _ rfl fun w => ?_
  rw [WFoamB.wenCount_map _ fun z => ?_]
  by_cases hz : z = Mark.wen
  · subst hz
    simp [Ne.symm hx, Ne.symm hy]
  · simp only [hz, iff_false]
    split_ifs <;> assumption

/-- A diagram and its skeleton have the same parities of the closed components. -/
theorem loopParities_skeleton {τ : Type} (d : Diagram σ) :
    (d.skeleton : Diagram τ).loopParities = d.loopParities :=
  loopParities_of_map _ rfl fun w => by rw [wenCount_filter _ (by simp)]

/-- A diagram and its skeleton have the same number of closed components. -/
theorem loops_length_skeleton {τ : Type} (d : Diagram σ) :
    (d.skeleton : Diagram τ).loops.length = d.loops.length := by
  change (d.loops.map _).length = _
  rw [List.length_map]

end Diagram

/-- The fourth Reidemeister move at a vertex keeps the parities of the closed components. -/
theorem loopParities_moveR4 (up : Bool) (v c : ℕ) (d : Diagram Bool) :
    (moveR4 up v c d).loopParities = d.loopParities := by
  have h1 : ∀ (X : Diagram Bool) (cs : List Bool), (X.setChords cs).loops = X.loops :=
    fun _ _ => rfl
  have h2 : ∀ (ε : End) (x : Mark) (X : Diagram Bool), (insertAt ε x X).loops = X.loops :=
    fun _ _ _ => rfl
  refine loopParities_of_map _ (by unfold moveR4; dsimp only; rw [h1, h2, h2]; rfl) fun w => ?_
  rw [wenCount_flatMap _ fun z => ?_]
  by_cases hz : z = Mark.wen
  · subst hz
    cases up <;> rfl
  · simp only [hz, if_false]
    split_ifs <;> cases up <;>
      first | rfl | exact List.count_eq_zero.mpr (by simpa using Ne.symm hz)

/-- The relations of orientable w-tangled foams keep the parities of the closed components. -/
theorem ORel.loopParities_perm {d d' : Diagram Bool} (h : ORel d d') :
    d.loopParities.Perm d'.loopParities := by
  obtain ⟨-, -, h | h | h | h | h | h | h | h⟩ := h
  · exact (Same.loopParities_perm h).symm
  · obtain ⟨a, -, b, -, rfl⟩ := h
    exact List.Perm.of_eq (Diagram.loopParities_of_map _ rfl
      fun w => by rw [WFoamB.wenCount_map _ (mark_map_eq_wen _)]).symm
  · obtain ⟨c, -, -, rfl⟩ := h
    rw [loopParities_swapMarks (over_ne_wen _) (under_ne_wen _)]
  · obtain ⟨a, -, b, -, -, -, -, rfl⟩ := h
    rw [loopParities_removeChords]
  · obtain ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ := h
    rw [loopParities_swapMarks (under_ne_wen _) (under_ne_wen _),
      loopParities_swapMarks (under_ne_wen _) (over_ne_wen _),
      loopParities_swapMarks (over_ne_wen _) (over_ne_wen _)]
  · obtain ⟨up, v, -, c, -, -, rfl⟩ := h
    rw [loopParities_moveR4 up v c d]
  · obtain ⟨a, -, b, -, -, rfl⟩ := h
    rw [loopParities_swapMarks (over_ne_wen _) (over_ne_wen _)]
  · obtain ⟨c, -, k, -, -, rfl⟩ := h
    rw [loopParities_removeChords]

/-- The relations of w-tangled foams keep the parities of the closed components. -/
theorem WRel.loopParities_perm {d d' : Diagram Bool} (h : WRel d d') :
    d.loopParities.Perm d'.loopParities := by
  obtain h | ⟨-, -, h | h | h | h⟩ := h
  · exact h.loopParities_perm
  · obtain ⟨c, -, rfl | ⟨-, rfl⟩⟩ := h
    · exact List.Perm.of_eq (Diagram.loopParities_of_map (d := d) _ rfl
        fun w => by rw [wenCount_swapAdj]).symm
    · exact List.Perm.of_eq (Diagram.loopParities_of_map (d := d) _ rfl
        fun w => by rw [wenCount_swapAdj]).symm
  · obtain rfl := h
    exact List.Perm.of_eq (Diagram.loopParities_of_map (d := d) _ rfl wenCount_dropWens).symm
  · obtain ⟨k, -, -, rfl⟩ := h
    exact List.Perm.refl _
  · obtain ⟨v, -, -, -, -, rfl⟩ := h
    exact List.Perm.refl _

/-- Two diagrams related by a relation of w-tangled foams are related by `LoopEq`. -/
theorem WRel.loopEq {d d' : Diagram Bool} (h : WRel d d') : LoopEq d d' :=
  ⟨h.parityEq, h.loopParities_perm⟩

/-- A valid diagram and its skeleton are related by `LoopEq`. -/
theorem Forget.loopEq {d d' : Diagram Bool} (h : Forget d d') : LoopEq d d' := by
  refine ⟨h.parityEq, ?_⟩
  obtain ⟨-, rfl⟩ := h
  rw [loopParities_skeleton]

/-! ### The congruences of w-tangled foams -/

/-- Diagrams that are congruent, for a relation between valid diagrams that keeps the numbers
of tangle ends, of vertices, of caps and of closed components and the edges with their reduced
wen parities, and for auxiliary operations that keep valid diagrams valid and respect these
data, are equal or are valid diagrams with the same numbers and the same edges with parities,
up to the order of the edges. -/
theorem Cong.loopEq_of {κ : Type} {M : Diagram Bool → Diagram Bool → Prop}
    {u : κ → Diagram Bool → Diagram Bool}
    (hM : ∀ a b, M a b → a.Valid ∧ b.Valid ∧ LoopEq a b)
    (hv : ∀ i a, a.Valid → (u i a).Valid)
    (hu : ∀ i a b, a.Valid → b.Valid → LoopEq a b → LoopEq (u i a) (u i b))
    {d d' : Diagram Bool} (h : Cong M u d d') :
    d = d' ∨ (d.Valid ∧ d'.Valid ∧ LoopEq d d') := by
  have hp : ∀ {a b : Diagram Bool}, (a = b ∨ (a.Valid ∧ b.Valid ∧ LoopEq a b)) →
      LoopEq a.proper b.proper := by
    rintro a b (rfl | ⟨ha, hb, hab⟩)
    · exact LoopEq.refl _
    · rwa [proper_of_valid ha, proper_of_valid hb]
  have hop : ∀ (f : Diagram Bool → Diagram Bool) (a : Diagram Bool), (f a.proper).Valid →
      properOp f a = f a.proper := fun f a hf => if_pos hf
  refine h (fun a b => a = b ∨ (a.Valid ∧ b.Valid ∧ LoopEq a b))
    ⟨fun _ => Or.inl rfl, ?_, ?_⟩ (fun a b hab => Or.inr (hM a b hab)) ?_ ?_ ?_
  · rintro a b (rfl | ⟨ha, hb, hab⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, ha, hab.symm⟩
  · rintro a b c (rfl | ⟨ha, hb, hab⟩) (rfl | ⟨hb', hc, hbc⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb', hc, hbc⟩
    · exact Or.inr ⟨ha, hb, hab⟩
    · exact Or.inr ⟨ha, hc, hab.trans hbc⟩
  · intro a a' b b' h1 h2
    exact Or.inr ⟨valid_properJuxt a b, valid_properJuxt a' b',
      LoopEq.juxt (valid_proper a).1 (valid_proper a').1 (hp h1) (hp h2)⟩
  · intro ins out D a b hab
    refine Or.inr ⟨valid_properOp _ a, valid_properOp _ b, ?_⟩
    rw [hop _ a ((valid_proper a).rewire D), hop _ b ((valid_proper b).rewire D)]
    exact LoopEq.rewire D (valid_proper a) (valid_proper b) (hp hab)
  · intro i a b hab
    refine Or.inr ⟨valid_properOp _ a, valid_properOp _ b, ?_⟩
    rw [hop _ a (hv i _ (valid_proper a)), hop _ b (hv i _ (valid_proper b))]
    exact hu i _ _ (valid_proper a) (valid_proper b) (hp hab)

/-- **The closed components with the parities of their numbers of wens are an invariant of the
skeleton of a w-tangled foam**: foam diagrams with the same skeleton have the same parities, up
to order. -/
theorem Skeleton.loopParities_perm_of_mk_eq {a b : Diagram Bool}
    (h : (Quot.mk _ a : Skeleton WRel foamAux) = Quot.mk _ b) :
    a.loopParities.Perm b.loopParities := by
  rcases Cong.loopEq_of (fun a b hab => hab.elim
    (fun hab => ⟨(valid_of_wRel hab).1, (valid_of_wRel hab).2, hab.loopEq⟩)
    (fun hab => ⟨hab.1, hab.2 ▸ hab.1.skeleton, hab.loopEq⟩))
    (fun i a ha => valid_foamAux ha i)
    (fun i a b ha hb hab => loopEq_foamAux ha hb hab i)
    ((Cong.equivalence _ foamAux).eqvGen_iff.1 (Quot.eqvGen_exact h)) with rfl | ⟨-, -, hp⟩
  · exact List.Perm.refl _
  · exact hp.2

/-- **The number of closed components is an invariant of the skeleton of a w-tangled foam**:
foam diagrams with the same skeleton have the same number of closed components. -/
theorem Skeleton.loops_length_eq_of_mk_eq {a b : Diagram Bool}
    (h : (Quot.mk _ a : Skeleton WRel foamAux) = Quot.mk _ b) :
    a.loops.length = b.loops.length := by
  simpa [loopParities] using (Skeleton.loopParities_perm_of_mk_eq h).length_eq

/-- **The number of closed components is an invariant of the skeleton of an orientable
w-tangled foam**: foam diagrams with the same skeleton have the same number of closed
components. -/
theorem Skeleton.loops_length_eq_of_mk_eq_orientable {a b : Diagram Bool}
    (h : (Quot.mk _ a : Skeleton ORel ofoamAux) = Quot.mk _ b) :
    a.loops.length = b.loops.length := by
  rcases Cong.loopEq_of (fun a b hab => hab.elim
    (fun hab => ⟨hab.1, hab.2.1, WRel.loopEq (Or.inl hab)⟩)
    (fun hab => ⟨hab.1, hab.2 ▸ hab.1.skeleton, hab.loopEq⟩))
    (fun i a ha => valid_ofoamAux ha i)
    (fun i a b ha hb hab => loopEq_ofoamAux ha hb hab i)
    ((Cong.equivalence _ ofoamAux).eqvGen_iff.1 (Quot.eqvGen_exact h)) with rfl | ⟨-, -, hp⟩
  · rfl
  · simpa [loopParities] using hp.2.length_eq

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- **The arrow diagrams on the skeleton of a w-tangled foam**: every element of the space of
arrow diagrams of degree `m` on the skeleton of the foam diagram `e` is the class of a formal
combination of valid diagrams with exactly `m` arrows that have as many closed components,
tangle ends, vertices and caps as `e` and the edges of `e` with their reduced wen parities, up
to the order of the edges. -/
theorem exists_mk_eq_of_mem_part_false_of_mk_eq (s : skeletonSig.Kind) (m : ℕ)
    {x : Raw K false} (h : x ∈ part K false s m) {e : Diagram Bool}
    (he : (Quot.mk _ e : Skeleton WRel foamAux) = s.1) :
    ∃ y : Diagram Unit →₀ K, mk K false y = x ∧ ∀ d ∈ y.support, d.Valid ∧
      d.chords.length = m ∧ d.loops.length = e.loops.length ∧ d.ends = e.ends ∧
      d.vertices.length = e.vertices.length ∧ d.caps = e.caps ∧
      d.edgeParities.Perm e.edgeParities := by
  obtain ⟨y, hy, hd⟩ := exists_mk_eq_of_mem_part_false K s m h
  refine ⟨y, hy, fun d hdy => ?_⟩
  obtain ⟨hv, hm, hs⟩ := hd d hdy
  have hp := Skeleton.parityEq_of_mk_eq (hs.trans he.symm)
  exact ⟨hv, hm, (loops_length_skeleton d).symm.trans
      (Skeleton.loops_length_eq_of_mk_eq (hs.trans he.symm)), hp.1, hp.2.1, hp.2.2.1,
    (List.Perm.of_eq (wenSame_skeleton d).edgeParities_eq.symm).trans hp.2.2.2⟩

/-- **The arrow diagrams on the skeleton of an orientable w-tangled foam**: every element of
the space of arrow diagrams of degree `m` on the skeleton of the foam diagram `e` is the class
of a formal combination of valid diagrams with exactly `m` arrows that have as many closed
components, tangle ends, vertices and caps as `e` and the edges of `e` with their reduced wen
parities, up to the order of the edges. -/
theorem exists_mk_eq_of_mem_part_true_of_mk_eq (s : oSkeletonSig.Kind) (m : ℕ)
    {x : Raw K true} (h : x ∈ part K true s m) {e : Diagram Bool}
    (he : (Quot.mk _ e : Skeleton ORel ofoamAux) = s.1) :
    ∃ y : Diagram Unit →₀ K, mk K true y = x ∧ ∀ d ∈ y.support, d.Valid ∧
      d.chords.length = m ∧ d.loops.length = e.loops.length ∧ d.ends = e.ends ∧
      d.vertices.length = e.vertices.length ∧ d.caps = e.caps ∧
      d.edgeParities.Perm e.edgeParities := by
  obtain ⟨y, hy, hd⟩ := exists_mk_eq_of_mem_part_true K s m h
  refine ⟨y, hy, fun d hdy => ?_⟩
  obtain ⟨hv, hm, hs⟩ := hd d hdy
  have hp := Skeleton.parityEq_of_mk_eq_orientable (hs.trans he.symm)
  exact ⟨hv, hm, (loops_length_skeleton d).symm.trans
      (Skeleton.loops_length_eq_of_mk_eq_orientable (hs.trans he.symm)), hp.1, hp.2.1,
    hp.2.2.1, (List.Perm.of_eq (wenSame_skeleton d).edgeParities_eq.symm).trans hp.2.2.2⟩

end ArrowSpace

end WFoamB
