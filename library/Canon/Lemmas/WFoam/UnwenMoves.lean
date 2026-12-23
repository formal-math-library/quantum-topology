import Canon.Lemmas.WFoam.OrientRelation
import Canon.Lemmas.WFoam.Unwen

/-!
# The relations of w-tangled foams with the wens left out

The proof of Proposition 4.22 of Bar-Natan and Dancso for one relation: for two diagrams
without closed components that differ by a relation of w-tangled foams, each potential of one
gives one of the other with the same values at the tangle ends, and the two diagrams without
wens that they give are congruent by the relations of orientable w-tangled foams
(`WFoamB.Diagram.WenStep`). The wen relations give equal diagrams; the other relations give
the same relation, except that a move R3 in which the parity changes between the pieces becomes
R3 with a move OC before it and one after it.

## Main results

* `WFoamB.WRel.wenStep`.
-/

namespace WFoamB

open Diagram


namespace Diagram

variable {a b : Diagram Bool} {p : End → Bool}

/-- Each potential of one diagram gives a potential of the other that agrees with it at the
tangle ends and gives, without wens, a congruent diagram. -/
def WenStep (a b : Diagram Bool) : Prop :=
  ∀ p, IsPotential p a → ∃ q, IsPotential q b ∧ (∀ i, q (End.tangle i) = p (End.tangle i)) ∧
    Cong ORel ofoamAux (a.unwen p) (b.unwen q)

/-- A change of the potential that, for every potential, keeps the diagram without wens up to
congruence goes in both directions. -/
theorem wenStep_both (f : (End → Bool) → End → Bool) (hf : ∀ p, f (f p) = p)
    (ht : ∀ p i, f p (End.tangle i) = p (End.tangle i))
    (hiff : ∀ p, IsPotential p a ↔ IsPotential (f p) b)
    (h : ∀ p, IsPotential p a → Cong ORel ofoamAux (a.unwen p) (b.unwen (f p))) :
    WenStep a b ∧ WenStep b a := by
  refine ⟨fun p hp => ⟨f p, (hiff p).1 hp, ht p, h p hp⟩, fun q hq => ?_⟩
  have hp : IsPotential (f q) a := (hiff _).2 (by rwa [hf])
  exact ⟨f q, hp, ht q, Cong.symm _ _ (by simpa [hf] using h _ hp)⟩

/-- A potential depends on the edges with their parities of wens only. -/
theorem isPotential_congr {σ τ : Type} {d : Diagram σ} {d' : Diagram τ}
    (h : d'.strands.map wenKey = d.strands.map wenKey) (p : End → Bool) :
    IsPotential p d ↔ IsPotential p d' := by
  have key : ∀ L : List Strand,
      (∀ s ∈ L, decide (wenCount s.2.1 % 2 = 1) = (p s.1 != p s.2.2)) ↔
        ∀ k ∈ L.map wenKey, decide (k.2.1 = 1) = (p k.1 != p k.2.2) :=
    fun L => by simp only [List.forall_mem_map, wenKey]; exact Iff.rfl
  constructor <;> intro hp <;> refine ⟨hp.leg, ?_⟩
  · rw [key, h, ← key]
    exact hp.edge
  · rw [key, ← h, ← key]
    exact hp.edge

/-- A change of the potential that does not change it. -/
theorem wenStep_of_wenSame (hw : WenSame a b)
    (h : ∀ p, IsPotential p a → Cong ORel ofoamAux (a.unwen p) (b.unwen p)) :
    WenStep a b ∧ WenStep b a :=
  wenStep_both id (fun _ => rfl) (fun _ _ => rfl) (isPotential_congr hw.2) h

/-- Two diagrams without loops are equal when they have the same fields. -/
theorem ext_of_loops {σ : Type} {d d' : Diagram σ} (h1 : d.ends = d'.ends)
    (h2 : d.vertices = d'.vertices) (h3 : d.caps = d'.caps) (h4 : d.strands = d'.strands)
    (h5 : d.loops = []) (h5' : d'.loops = []) (h6 : d.chords = d'.chords) : d = d' :=
  ext_of h1 h2 h3 h4 (h5.trans h5'.symm) h6

/-- Leaving out the wens creates no closed component. -/
theorem loops_unwen (hl : a.loops = []) (p : End → Bool) : (a.unwen p).loops = [] := by
  change a.loops.map _ = []
  rw [hl]
  rfl

/-- Lists of signs are equal when the signs are. -/
theorem chords_ext {d d' : Diagram Bool} (hl : d.chords.length = d'.chords.length)
    (h : ∀ c < d.chords.length, sgn d c = sgn d' c) : d.chords = d'.chords := by
  refine List.ext_getElem hl fun c h1 h2 => ?_
  have := h c h1
  simpa [sgn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] using this

/-- A word map that neither creates nor destroys wens commutes with leaving out the wens. -/
theorem strands_unwen_flatMap {g : Mark → List Mark} (q : End → Bool)
    (hS : b.strands = a.strands.map fun s => (s.1, s.2.1.flatMap g, s.2.2))
    (hg : ∀ x ∈ a.marks, (g x).flatMap Mark.dropWen = (Mark.dropWen x).flatMap g) :
    (b.unwen q).strands =
      (a.unwen p).strands.map fun s => (s.1, s.2.1.flatMap g, s.2.2) := by
  rw [strands_unwen, strands_unwen, hS, List.map_map, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply, List.flatMap_assoc]
  exact Prod.ext rfl (Prod.ext
    (List.flatMap_congr fun x hx => hg x (mem_marks_of_mem_strand hs hx)) rfl)

/-- Replacing marks by marks that are wens exactly when they are commutes with leaving out the
wens. -/
theorem dropWen_comm {g : Mark → List Mark} {x : Mark} (hw : g Mark.wen = [Mark.wen])
    (hn : x ≠ Mark.wen → ∀ y ∈ g x, y ≠ Mark.wen) :
    (g x).flatMap Mark.dropWen = (Mark.dropWen x).flatMap g := by
  by_cases h : x = Mark.wen
  · simp [h, hw, Mark.dropWen]
  · have : ∀ y ∈ g x, Mark.dropWen y = [y] := fun y hy => if_neg (hn h y hy)
    rw [List.flatMap_congr this, List.flatMap_singleton']
    simp [Mark.dropWen, h]

/-- Consecutive passages stay consecutive when the wens are left out. -/
theorem Before.unwen {x y : Mark} (h : Before x y a) (hx : x ≠ Mark.wen) (hy : y ≠ Mark.wen)
    (p : End → Bool) : Before x y (a.unwen p) := by
  obtain ⟨w, hw, u, v, rfl⟩ := h
  refine ⟨(u ++ [x, y] ++ v).flatMap Mark.dropWen, ?_, u.flatMap Mark.dropWen,
    v.flatMap Mark.dropWen, by simp [Mark.dropWen, hx, hy]⟩
  change _ ∈ (a.bindMarks Mark.dropWen).words
  rw [bindMarks_eq_reword, words_reword]
  exact List.mem_map_of_mem hw

/-- Neighbouring passages stay neighbours when the wens are left out. -/
theorem Adjacent.unwen {x y : Mark} (h : Adjacent x y a) (hx : x ≠ Mark.wen)
    (hy : y ≠ Mark.wen) (p : End → Bool) : Adjacent x y (a.unwen p) :=
  h.imp (fun h => h.unwen hx hy p) fun h => h.unwen hy hx p

/-- Two passages cannot stand before each other. -/
theorem Valid.not_before_before {σ : Type} {d : Diagram σ} (hd : d.Valid) {x y : Mark}
    (hx : x ≠ Mark.wen) (hy : y ≠ Mark.wen) (h : Before x y d) : ¬ Before y x d := by
  intro h'
  obtain ⟨w, hw, hi⟩ := h
  obtain ⟨w', hw', hi'⟩ := h'
  have hww : w = w' := hd.eq_of_mem_words hw hw' hx (hi.subset (by simp)) (hi'.subset (by simp))
  subst hww
  have hnd : (w.filter fun z => z ≠ Mark.wen).Nodup :=
    (hd.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)).sublist
      ((List.sublist_flatten_of_mem hw).filter _)
  obtain ⟨u, v, rfl⟩ := hi
  obtain ⟨u', v', hu⟩ := hi'
  have e : u'.filter (fun z => z ≠ Mark.wen) ++ y :: x :: v'.filter (fun z => z ≠ Mark.wen) =
      u.filter (fun z => z ≠ Mark.wen) ++ x :: y :: v.filter (fun z => z ≠ Mark.wen) := by
    have := congrArg (List.filter fun z => z ≠ Mark.wen) hu
    simpa [hx, hy] using this
  have hxy : x ≠ y := fun e => by simp [e, hy, List.nodup_append] at hnd
  simp only [List.filter_append, List.filter_cons, hx, hy, ne_eq,
    not_false_eq_true, decide_true, if_true, List.append_assoc, List.cons_append,
    List.nil_append] at hnd
  have h1 : List.idxOf x (u.filter (fun z => z ≠ Mark.wen) ++
      x :: y :: v.filter fun z => z ≠ Mark.wen) + 1 =
      List.idxOf y (u.filter (fun z => z ≠ Mark.wen) ++
        x :: y :: v.filter fun z => z ≠ Mark.wen) := by
    have n1 := (List.nodup_append.1 hnd).2.2
    rw [List.idxOf_append_of_notMem (fun e => n1 x e x List.mem_cons_self rfl),
      List.idxOf_append_of_notMem (fun e => n1 y e y (by simp) rfl),
      List.idxOf_cons_self, List.idxOf_cons_ne _ hxy, List.idxOf_cons_self]
  rw [← e] at h1 hnd
  have n2 := (List.nodup_append.1 hnd).2.2
  rw [List.idxOf_append_of_notMem (fun e => n2 x e x (by simp) rfl),
    List.idxOf_append_of_notMem (fun e => n2 y e y List.mem_cons_self rfl),
    List.idxOf_cons_self, List.idxOf_cons_ne _ hxy.symm, List.idxOf_cons_self] at h1
  omega

/-- The order of neighbouring passages is seen without the wens. -/
theorem before_unwen_iff (ha : a.Valid) {x y : Mark} (hx : x ≠ Mark.wen) (hy : y ≠ Mark.wen)
    (h : Adjacent x y a) (p : End → Bool) : Before x y (a.unwen p) ↔ Before x y a :=
  ⟨fun e => h.resolve_right fun e' =>
    (ha.unwen p).not_before_before hx hy e (e'.unwen hy hx p), fun e => e.unwen hx hy p⟩

/-- An exchange of two passages as a map of marks to words. -/
theorem swapMarks_strands {σ : Type} (d : Diagram σ) (x y : Mark) :
    (d.swapMarks x y).strands = d.strands.map fun s =>
      (s.1, s.2.1.flatMap (fun z => [if z = x then y else if z = y then x else z]), s.2.2) := by
  change d.strands.map _ = _
  simp only [List.map_eq_flatMap]

/-- An exchange keeps the absence of closed components. -/
theorem loops_swapMarks {σ : Type} {d : Diagram σ} (hl : d.loops = []) (x y : Mark) :
    (d.swapMarks x y).loops = [] := by
  change d.loops.map _ = []
  rw [hl]
  rfl

/-- Exchanging two passages of one parity commutes with leaving out the wens. -/
theorem unwen_swapMarks (hl : a.loops = []) (p : End → Bool) {x y : Mark} (hx : x ≠ Mark.wen)
    (hy : y ≠ Mark.wen) (he : a.markFlag p x = a.markFlag p y) :
    (a.swapMarks x y).unwen p = (a.unwen p).swapMarks x y ∧
      ∀ z, z ≠ Mark.wen → (a.swapMarks x y).markFlag p z = a.markFlag p z := by
  set f : Mark → Mark := fun z => if z = x then y else if z = y then x else z with hf
  have hfw : ∀ z, f z = Mark.wen ↔ z = Mark.wen := fun z => by
    simp only [hf]
    split_ifs <;> simp_all
  have hflag : ∀ z, z ≠ Mark.wen → (a.swapMarks x y).markFlag p z = a.markFlag p z := by
    intro z hz
    have h2 : ∀ z, f (f z) = z := fun z => by
      simp only [hf]
      split_ifs <;> simp_all
    rw [markFlag_map_flatMap (swapMarks_strands a x y) (z₀ := f z)
      (fun e => hz ((h2 z).symm.trans (by rw [e]; exact (hfw _).2 rfl)))
      (fun u _ => by
        change wenCount [f u] = _
        by_cases hu : u = Mark.wen
        · rw [hu, (hfw _).2 rfl]
        · simp [wenCount, hu, hfw u])
      (fun u _ => by
        change z ∈ [f u] ↔ _
        simp only [List.mem_singleton]
        exact ⟨fun e => by rw [e, h2], fun e => by rw [e, h2]⟩)]
    simp only [hf]
    split_ifs with h h' <;> simp_all
  refine ⟨ext_of_loops rfl rfl rfl ?_ (loops_unwen (loops_swapMarks hl x y) p)
    (loops_swapMarks (loops_unwen hl p) x y) ?_, hflag⟩
  · rw [swapMarks_strands]
    exact strands_unwen_flatMap p (swapMarks_strands a x y) fun z _ =>
      dropWen_comm (g := fun z => [f z]) (x := z) (by rw [(hfw _).2 rfl])
        fun hz u hu => by
          rw [List.mem_singleton.1 hu]
          exact fun e => hz ((hfw z).1 e)
  · change _ = (a.unwen p).chords
    rw [chords_unwen, chords_unwen]
    exact List.map_congr_left fun c _ => by rw [hflag _ (over_ne_wen c.2)]

/-- Exchanging an over passage with a neighbour commutes with leaving out the wens. -/
theorem unwen_swapMarks_of_adjacent (ha : a.Valid) (hl : a.loops = []) (p : End → Bool)
    {x y : Mark} (hx : x ≠ Mark.wen) (hy : y ≠ Mark.wen) (h : Adjacent x y a) :
    (a.swapMarks x y).unwen p = (a.unwen p).swapMarks x y :=
  (unwen_swapMarks hl p hx hy (markFlag_of_adjacent ha hl p hx hy h)).1

/-- Keeping some crossings commutes with leaving out the wens. -/
theorem unwen_kept (ha : a.Valid) (hl : a.loops = []) (p : End → Bool) (S : Finset ℕ) :
    (a.kept S).unwen p = (a.unwen p).kept S := by
  have hk : ∀ x : Mark, Mark.keep S [x] =
      if Mark.within S x then [Mark.map (rank S) x] else [] := fun x => by
    by_cases h : Mark.within S x = true <;> simp [Mark.keep, h]
  have hkeep : ∀ w, Mark.keep S w = w.flatMap fun x => Mark.keep S [x] := by
    intro w
    induction w with
    | nil => rfl
    | cons x w ih => rw [List.flatMap_cons, ← ih, ← Mark.keep_append]; rfl
  have hS : ∀ d : Diagram Bool, (d.kept S).strands =
      d.strands.map fun s => (s.1, s.2.1.flatMap (fun x => Mark.keep S [x]), s.2.2) := fun d => by
    rw [strands_kept]
    simp only [← hkeep]
  refine ext_of_loops rfl rfl rfl ?_ (loops_unwen (by rw [loops_kept, hl]; rfl) p)
    (by rw [loops_kept, loops_unwen hl p]; rfl) ?_
  · rw [hS]
    exact strands_unwen_flatMap p (hS a) fun z _ =>
      dropWen_comm (g := fun x => Mark.keep S [x]) (x := z) (by rw [hk]; rfl) fun hz u hu => by
        simp only [hk] at hu
        split_ifs at hu
        · rw [List.mem_singleton.1 hu]
          exact fun e => hz ((Mark.map_eq_wen _ z).1 e)
        · simp at hu
  · refine chords_ext (by simp [chords_unwen, chords_kept, length_keptAttrs]) fun k hk' => ?_
    rw [chords_unwen, chords_kept, List.length_map, List.length_zipIdx,
      length_keptAttrs] at hk'
    obtain ⟨c, hc, hcS, rfl⟩ : ∃ c < a.chords.length, c ∈ S ∧ rank S c = k := by
      generalize hn : a.chords.length = n at hk'
      clear hn
      induction n with
      | zero => simp at hk'
      | succ n ih =>
        rw [rank_succ] at hk'
        by_cases hnS : n ∈ S
        · rcases Nat.lt_or_ge k (rank S n) with h | h
          · obtain ⟨c, h1, h2⟩ := ih h
            exact ⟨c, by omega, h2⟩
          · exact ⟨n, Nat.lt_succ_self n, hnS, by simp [hnS] at hk'; omega⟩
        · obtain ⟨c, h1, h2⟩ := ih (by simpa [hnS] using hk')
          exact ⟨c, by omega, h2⟩
    have hflag : (a.kept S).markFlag p (Mark.over (rank S c)) = a.markFlag p (Mark.over c) := by
      refine markFlag_map_flatMap (hS a) (over_ne_wen c) (fun x _ => Mark.wenCount_keep S [x]) ?_
      intro x hx
      rw [hk]
      rcases ha.mark_lt hx with rfl | ⟨j, -, rfl | rfl⟩
      · simp [Mark.map, over_ne_wen, Ne.symm (over_ne_wen c)]
      · by_cases hj : j ∈ S
        · simp only [Mark.within_over, hj, decide_true, if_true, List.mem_singleton, Mark.map]
          exact ⟨fun e => congrArg Mark.over (rank_injOn S hj hcS (over_inj.1 e.symm)),
            fun e => by rw [over_inj.1 e]⟩
        · have hjc : j ≠ c := fun e => hj (e ▸ hcS)
          simp [hj, hjc, over_inj]
      · by_cases hj : j ∈ S <;> simp [hj, Mark.map, under_ne_over, Ne.symm (under_ne_over _ _)]
    have hs : ∀ d : Diagram Bool, c < d.chords.length → sgn (d.kept S) (rank S c) = sgn d c :=
      fun d hd => by
        simp [sgn, List.getD_eq_getElem?_getD, chords_kept, getElem?_keptAttrs hcS hd]
    rw [sgn_unwen p (a.kept S) (by rwa [chords_kept, length_keptAttrs]), hflag, hs a hc,
      hs (a.unwen p) (by simpa [chords_unwen] using hc), sgn_unwen p a hc]

/-- Removing crossings commutes with leaving out the wens. -/
theorem unwen_removeChords (ha : a.Valid) (hl : a.loops = []) (p : End → Bool) (cs : List ℕ) :
    (a.removeChords cs).unwen p = (a.unwen p).removeChords cs := by
  rw [removeChords_eq_kept ha, removeChords_eq_kept (ha.unwen p), unwen_kept ha hl]
  simp [chords_unwen]

/-- The mark next to an end stays next to it when the wens are left out. -/
theorem NextTo.unwen {z : Mark} {ε : End} (h : NextTo z ε a) (hz : z ≠ Mark.wen)
    (p : End → Bool) : NextTo z ε (a.unwen p) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨(s.1, s.2.1.flatMap Mark.dropWen, s.2.2), ?_, ?_⟩
  · rw [strands_unwen]
    exact List.mem_map.2 ⟨s, hs, rfl⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, ?_⟩
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 h2
      simp [ht, Mark.dropWen, hz]
    · refine Or.inr ⟨h1, ?_⟩
      obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 h2
      simp [ht, Mark.dropWen, hz]

/-- Exchanging two passages of a valid diagram keeps it valid. -/
theorem Valid.swapMarks {σ : Type} {d : Diagram σ} (hd : d.Valid) {i j : ℕ}
    (hi : i < d.chords.length) (hj : j < d.chords.length) (u u' : Bool) :
    (d.swapMarks (if u then Mark.over i else Mark.under i)
      (if u' then Mark.over j else Mark.under j)).Valid := by
  set x := if u then Mark.over i else Mark.under i with hx
  set y := if u' then Mark.over j else Mark.under j with hy
  have hxw : x ≠ Mark.wen := by cases u <;> simp [hx, over_ne_wen, under_ne_wen]
  have hyw : y ≠ Mark.wen := by cases u' <;> simp [hy, over_ne_wen, under_ne_wen]
  set f : Mark → Mark := fun z => if z = x then y else if z = y then x else z with hf
  have h2 : ∀ z, f (f z) = z := fun z => by simp only [hf]; split_ifs <;> simp_all
  refine ⟨?_, ?_⟩
  · change (d.mapMarks f).strandEnds.Perm _
    rw [strandEnds_mapMarks]
    exact hd.1
  · change ((d.mapMarks f).marks.filter fun z => z ≠ Mark.wen).Perm _
    have hfl : (d.marks.map f).filter (fun z => z ≠ Mark.wen) =
        (d.marks.filter fun z => z ≠ Mark.wen).map f := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun z _ => decide_eq_decide.2 ⟨fun e e' => e ?_, fun e e' => e ?_⟩
      · simp [hf, e', Ne.symm hxw, Ne.symm hyw]
      · rw [← h2 z, e']
        simp [hf, Ne.symm hxw, Ne.symm hyw]
    rw [marks_mapMarks, hfl]
    refine (hd.2.map f).trans ?_
    have hinj : Function.Injective f := fun z z' e => by rw [← h2 z, e, h2]
    have hxm : x ∈ (List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c] :=
      List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by cases u <;> simp [hx]⟩
    have hym : y ∈ (List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c] :=
      List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, by cases u' <;> simp [hy]⟩
    have hnd := nodup_flatMap_passages (List.nodup_range (n := d.chords.length))
    refine (List.perm_ext_iff_of_nodup (hnd.map hinj) hnd).2 fun z => ?_
    rw [← h2 z, List.mem_map_of_injective hinj, h2]
    simp only [hf]
    split_ifs <;> simp_all

/-- Consecutive marks are carried to consecutive marks by an exchange. -/
theorem Before.swapMarks {σ : Type} {d : Diagram σ} {z w : Mark} (h : Before z w d) (x y : Mark) :
    Before (if z = x then y else if z = y then x else z)
      (if w = x then y else if w = y then x else w) (d.swapMarks x y) := by
  obtain ⟨l, hl, hi⟩ := h
  refine ⟨l.map fun z => if z = x then y else if z = y then x else z, ?_,
    hi.map fun z => if z = x then y else if z = y then x else z⟩
  unfold Diagram.swapMarks
  rw [mapMarks_eq_bindMarks, bindMarks_eq_reword, words_reword]
  exact List.mem_map.2 ⟨l, hl, List.map_eq_flatMap.symm⟩

/-- The first Reidemeister move without the wens. -/
theorem wenStep_moveR1s (ha : a.Valid) (hl : a.loops = []) (hb : b.Valid) (h : MoveR1s a b) :
    WenStep a b ∧ WenStep b a := by
  obtain ⟨c, hc, hadj, rfl⟩ := h
  refine wenStep_of_wenSame (wenSame_swapMarks a _ _ (over_ne_wen c) (under_ne_wen c))
    fun p _ => Cong.of _ _ ⟨ha.unwen p, hb.unwen p, Or.inr (Or.inr (Or.inl
      ⟨c, by rwa [crossings_unwen], hadj.unwen (over_ne_wen c) (under_ne_wen c) p,
        unwen_swapMarks_of_adjacent ha hl p (over_ne_wen c) (under_ne_wen c) hadj⟩))⟩

/-- The second Reidemeister move without the wens. -/
theorem wenStep_moveR2 (ha : a.Valid) (hl : a.loops = []) (hb : b.Valid) (h : MoveR2 a b) :
    WenStep a b ∧ WenStep b a := by
  obtain ⟨i, hi, j, hj, hs, ho, hu, rfl⟩ := h
  refine wenStep_of_wenSame (wenSame_removeChords _ a) fun p _ => Cong.of _ _
    ⟨ha.unwen p, hb.unwen p, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, by rwa [crossings_unwen], j,
      by rwa [crossings_unwen], ?_, ho.unwen (over_ne_wen i) (over_ne_wen j) p,
      hu.unwen (under_ne_wen i) (under_ne_wen j) p, unwen_removeChords ha hl p _⟩)))⟩
  rw [sgn_unwen p a (List.mem_range.1 hi), sgn_unwen p a (List.mem_range.1 hj),
    markFlag_of_adjacent ha hl p (over_ne_wen i) (over_ne_wen j) ho]
  simpa using hs

/-- Overcrossings commute without the wens. -/
theorem wenStep_moveOC (ha : a.Valid) (hl : a.loops = []) (hb : b.Valid) (h : MoveOC a b) :
    WenStep a b ∧ WenStep b a := by
  obtain ⟨i, hi, j, hj, ho, rfl⟩ := h
  exact wenStep_of_wenSame (wenSame_swapMarks a _ _ (over_ne_wen i) (over_ne_wen j))
    fun p _ => Cong.of _ _ ⟨ha.unwen p, hb.unwen p, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨i, by rwa [crossings_unwen], j, by rwa [crossings_unwen],
        ho.unwen (over_ne_wen i) (over_ne_wen j) p,
        unwen_swapMarks_of_adjacent ha hl p (over_ne_wen i) (over_ne_wen j) ho⟩))))))⟩

/-- Cap pull-out without the wens. -/
theorem wenStep_moveCP (ha : a.Valid) (hl : a.loops = []) (hb : b.Valid) (h : MoveCP a b) :
    WenStep a b ∧ WenStep b a := by
  obtain ⟨c, hc, k, hk, hn, rfl⟩ := h
  exact wenStep_of_wenSame (wenSame_removeChords _ a) fun p _ => Cong.of _ _
    ⟨ha.unwen p, hb.unwen p, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c, by rwa [crossings_unwen], k, hk, hn.unwen (under_ne_wen c) p,
        unwen_removeChords ha hl p _⟩))))))⟩

/-- Two exchanges of marks that have no mark in common commute. -/
theorem swapMarks_swapMarks_comm {σ : Type} (d : Diagram σ) {x y u v : Mark} (h1 : x ≠ u)
    (h2 : x ≠ v) (h3 : y ≠ u) (h4 : y ≠ v) :
    (d.swapMarks x y).swapMarks u v = (d.swapMarks u v).swapMarks x y := by
  unfold Diagram.swapMarks
  rw [mapMarks_eq_bindMarks, mapMarks_eq_bindMarks, mapMarks_eq_bindMarks, mapMarks_eq_bindMarks,
    Orientation.bindMarks_bindMarks, Orientation.bindMarks_bindMarks]
  congr 1
  funext z
  simp only [List.flatMap_singleton]
  congr 1
  split_ifs <;> simp_all

/-- Exchanging two marks twice changes nothing. -/
theorem swapMarks_swapMarks_self {σ : Type} (d : Diagram σ) (x y : Mark) :
    (d.swapMarks x y).swapMarks x y = d := by
  have h : ∀ z, (fun z => if z = x then y else if z = y then x else z)
      ((fun z => if z = x then y else if z = y then x else z) z) = z := fun z => by
    dsimp only
    split_ifs <;> simp_all
  unfold Diagram.swapMarks
  rw [mapMarks_eq_bindMarks, mapMarks_eq_bindMarks, Orientation.bindMarks_bindMarks]
  simp only [List.flatMap_singleton, h]
  exact ext_of rfl rfl rfl (by change d.strands.map _ = _; simp)
    (by change d.loops.map _ = _; simp) rfl

/-- Three crossings as for R3, but with the sign condition between the top and the middle piece
reversed: OC, R3 and OC reverse the two passages on each piece. -/
theorem cong_skewR3 {A : Diagram Bool} {i j k : ℕ} (hA : A.Valid)
    (hB : (((A.swapMarks (Mark.over i) (Mark.over j)).swapMarks (Mark.under i)
      (Mark.over k)).swapMarks (Mark.under j) (Mark.under k)).Valid)
    (hi : i ∈ crossings A) (hj : j ∈ crossings A) (hk : k ∈ crossings A) (hik : i ≠ k)
    (h1 : Adjacent (Mark.over i) (Mark.over j) A) (h2 : Adjacent (Mark.under i) (Mark.over k) A)
    (h3 : Adjacent (Mark.under j) (Mark.under k) A)
    (s1 : (sgn A i = sgn A j) ↔
      (Before (Mark.under i) (Mark.over k) A ↔ Before (Mark.under j) (Mark.under k) A))
    (s2 : (sgn A j = sgn A k) ↔
      ¬(Before (Mark.over i) (Mark.over j) A ↔ Before (Mark.under i) (Mark.over k) A)) :
    Cong ORel ofoamAux A (((A.swapMarks (Mark.over i) (Mark.over j)).swapMarks (Mark.under i)
      (Mark.over k)).swapMarks (Mark.under j) (Mark.under k)) := by
  have oi := over_ne_wen i
  have oj := over_ne_wen j
  have under_inj : ∀ {c c' : ℕ}, Mark.under c = Mark.under c' ↔ c = c' :=
    fun {c c'} => ⟨fun e => Sum.inr.inj (Sum.inl.inj e), congrArg _⟩
  have hij : i ≠ j := fun e => hA.ne_of_adjacent oi h1 (congrArg Mark.over e)
  have hjk : j ≠ k := fun e => hA.ne_of_adjacent (under_ne_wen j) h3 (congrArg Mark.under e)
  have hi' := List.mem_range.1 hi
  have hj' := List.mem_range.1 hj
  have hk' := List.mem_range.1 hk
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = A.swapMarks (Mark.over i) (Mark.over j) := ⟨_, rfl⟩
  have v₁ : A₁.Valid := by
    rw [hA₁]
    exact hA.swapMarks hi' hj' true true
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = ((A₁.swapMarks (Mark.over i) (Mark.over j)).swapMarks
    (Mark.under i) (Mark.over k)).swapMarks (Mark.under j) (Mark.under k) := ⟨_, rfl⟩
  have v₂ : A₂.Valid := by
    rw [hA₂, hA₁, swapMarks_swapMarks_self]
    exact (hA.swapMarks hi' hk' false true).swapMarks hj' hk' false false
  have hui : ∀ c : ℕ, Mark.under i ≠ Mark.over c := fun c => under_ne_over i c
  have fixed : ∀ {z w : Mark}, z ≠ Mark.over i → z ≠ Mark.over j → w ≠ Mark.over i →
      w ≠ Mark.over j → Before z w A → Before z w A₁ := by
    intro z w n1 n2 n3 n4 e
    have := e.swapMarks (Mark.over i) (Mark.over j)
    simpa only [n1, n2, n3, n4, if_false, ← hA₁] using this
  have top : ∀ {x y}, (x = i ∧ y = j) ∨ (x = j ∧ y = i) →
      Before (Mark.over x) (Mark.over y) A → Before (Mark.over y) (Mark.over x) A₁ := by
    intro x y hxy e
    have := e.swapMarks (Mark.over i) (Mark.over j)
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simpa [over_inj, hij, hij.symm, ← hA₁] using this
  have ok_i : Mark.over k ≠ Mark.over i := fun e => hik (over_inj.1 e).symm
  have ok_j : Mark.over k ≠ Mark.over j := fun e => hjk (over_inj.1 e).symm
  have a1 : Adjacent (Mark.over i) (Mark.over j) A₁ :=
    h1.elim (fun e => Or.inr (top (Or.inl ⟨rfl, rfl⟩) e))
      fun e => Or.inl (top (Or.inr ⟨rfl, rfl⟩) e)
  have a2 : Adjacent (Mark.under i) (Mark.over k) A₁ :=
    h2.imp (fixed (hui i) (hui j) ok_i ok_j) (fixed ok_i ok_j (hui i) (hui j))
  have a3 : Adjacent (Mark.under j) (Mark.under k) A₁ :=
    h3.imp (fixed (under_ne_over _ _) (under_ne_over _ _) (under_ne_over _ _) (under_ne_over _ _))
      (fixed (under_ne_over _ _) (under_ne_over _ _) (under_ne_over _ _) (under_ne_over _ _))
  have t1 : Before (Mark.over i) (Mark.over j) A₁ ↔ ¬ Before (Mark.over i) (Mark.over j) A :=
    ⟨fun e e' => v₁.not_before_before oi oj e (top (Or.inl ⟨rfl, rfl⟩) e'),
      fun e => top (Or.inr ⟨rfl, rfl⟩) (h1.resolve_left e)⟩
  have t2 : Before (Mark.under i) (Mark.over k) A₁ ↔ Before (Mark.under i) (Mark.over k) A :=
    ⟨fun e => h2.resolve_right fun e' => v₁.not_before_before (under_ne_wen i) (over_ne_wen k) e
      (fixed ok_i ok_j (hui i) (hui j) e'), fixed (hui i) (hui j) ok_i ok_j⟩
  have t3 : Before (Mark.under j) (Mark.under k) A₁ ↔ Before (Mark.under j) (Mark.under k) A :=
    ⟨fun e => h3.resolve_right fun e' => v₁.not_before_before (under_ne_wen j) (under_ne_wen k) e
      (fixed (under_ne_over _ _) (under_ne_over _ _) (under_ne_over _ _) (under_ne_over _ _) e'),
      fixed (under_ne_over _ _) (under_ne_over _ _) (under_ne_over _ _) (under_ne_over _ _)⟩
  have hc : crossings A₁ = crossings A := by rw [hA₁]; rfl
  have hc₂ : crossings A₂ = crossings A := by rw [hA₂, hA₁]; rfl
  have hs : ∀ c, sgn A₁ c = sgn A c := fun c => by rw [hA₁]; rfl
  have step₁ : Cong ORel ofoamAux A A₁ := Cong.of _ _ ⟨hA, v₁, Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, h1, hA₁⟩))))))⟩
  have step₂ : Cong ORel ofoamAux A₁ A₂ := by
    refine Cong.of _ _ ⟨v₁, v₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, by rwa [hc], j, by rwa [hc], k, by rwa [hc], hik, a1, a2, a3, ?_, ?_, hA₂⟩))))⟩
    · rw [hs, hs, t2, t3]
      exact s1
    · rw [hs, hs, t1, t2, s2]
      exact not_iff
  have hlast : ((A.swapMarks (Mark.over i) (Mark.over j)).swapMarks (Mark.under i)
      (Mark.over k)).swapMarks (Mark.under j) (Mark.under k) =
        A₂.swapMarks (Mark.over i) (Mark.over j) := by
    rw [hA₂, hA₁, swapMarks_swapMarks_self,
      swapMarks_swapMarks_comm _ (under_ne_over _ _) (under_ne_over _ _) (under_ne_over _ _)
        (under_ne_over _ _),
      swapMarks_swapMarks_comm A (hui i) (hui j) ok_i ok_j]
  have a1' : Adjacent (Mark.over i) (Mark.over j) A₂ := by
    have mv : ∀ {x y}, (x = i ∨ x = j) → (y = i ∨ y = j) → Before (Mark.over x) (Mark.over y) A →
        Before (Mark.over x) (Mark.over y) A₂ := by
      intro x y hx hy e
      have hxk : x ≠ k := by rcases hx with rfl | rfl <;> assumption
      have hyk : y ≠ k := by rcases hy with rfl | rfl <;> assumption
      have := (e.swapMarks (Mark.under i) (Mark.over k)).swapMarks (Mark.under j) (Mark.under k)
      simp only [Ne.symm (under_ne_over _ _), over_inj, hxk, hyk, if_false] at this
      rwa [hA₂, hA₁, swapMarks_swapMarks_self]
    exact h1.imp (mv (Or.inl rfl) (Or.inr rfl)) (mv (Or.inr rfl) (Or.inl rfl))
  refine (step₁.trans _ _ step₂).trans _ _ (Cong.of _ _ ⟨v₂, hB, Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨i, by rwa [hc₂], j, by rwa [hc₂], a1', hlast⟩))))))⟩)

/-- The third Reidemeister move without the wens: the same move when the parity at the top
piece is that at the middle piece, and otherwise that move with OC before and after it. -/
theorem wenStep_moveR3 (ha : a.Valid) (hl : a.loops = []) (hb : b.Valid) (h : MoveR3 a b) :
    WenStep a b ∧ WenStep b a := by
  obtain ⟨i, hi, j, hj, k, hk, hik, h1, h2, h3, s1, s2, rfl⟩ := h
  have oi := over_ne_wen i
  have oj := over_ne_wen j
  have ok := over_ne_wen k
  have ui := under_ne_wen i
  have uj := under_ne_wen j
  have uk := under_ne_wen k
  refine wenStep_of_wenSame (((wenSame_swapMarks a _ _ oi oj).trans
    (wenSame_swapMarks _ _ _ ui ok)).trans (wenSame_swapMarks _ _ _ uj uk)) fun p _ => ?_
  have f1 := markFlag_of_adjacent ha hl p oi oj h1
  have f2 := markFlag_of_adjacent ha hl p ui ok h2
  have f3 := markFlag_of_adjacent ha hl p uj uk h3
  have e1 := unwen_swapMarks hl p oi oj f1
  have l1 := loops_swapMarks hl (Mark.over i) (Mark.over j)
  have e2 := unwen_swapMarks l1 p ui ok (by rw [e1.2 _ ui, e1.2 _ ok, f2])
  have e3 := unwen_swapMarks (loops_swapMarks l1 (Mark.under i) (Mark.over k)) p uj uk
    (by rw [e2.2 _ uj, e2.2 _ uk, e1.2 _ uj, e1.2 _ uk, f3])
  have hB := hb.unwen p
  rw [e3.1, e2.1, e1.1] at hB ⊢
  have hA := ha.unwen p
  have hi' : i ∈ crossings (a.unwen p) := by rwa [crossings_unwen]
  have hj' : j ∈ crossings (a.unwen p) := by rwa [crossings_unwen]
  have hk' : k ∈ crossings (a.unwen p) := by rwa [crossings_unwen]
  have b1 := before_unwen_iff ha oi oj h1 p
  have b2 := before_unwen_iff ha ui ok h2 p
  have b3 := before_unwen_iff ha uj uk h3 p
  have a1 := h1.unwen oi oj p
  have a2 := h2.unwen ui ok p
  have a3 := h3.unwen uj uk p
  have si := sgn_unwen p a (List.mem_range.1 hi)
  have sj := sgn_unwen p a (List.mem_range.1 hj)
  have sk := sgn_unwen p a (List.mem_range.1 hk)
  rw [← f1] at sj
  have c1 : (sgn (a.unwen p) i = sgn (a.unwen p) j) ↔
      (Before (Mark.under i) (Mark.over k) (a.unwen p) ↔
        Before (Mark.under j) (Mark.under k) (a.unwen p)) := by
    rw [si, sj, b2, b3, ← s1]
    cases sgn a i <;> cases sgn a j <;> cases a.markFlag p (Mark.over i) <;> decide
  by_cases hf : a.markFlag p (Mark.over i) = a.markFlag p (Mark.over k)
  · refine Cong.of _ _ ⟨hA, hB, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, hi', j, hj', k, hk', hik, a1, a2, a3, c1, ?_, rfl⟩))))⟩
    rw [sj, sk, b1, b2, ← s2, hf]
    cases sgn a j <;> cases sgn a k <;> cases a.markFlag p (Mark.over k) <;> decide
  exact cong_skewR3 hA hB hi' hj' hk' hik a1 a2 a3 c1 (by
    rw [sj, sk, b1, b2]
    revert s2 hf
    by_cases P : Before (Mark.over i) (Mark.over j) a <;>
      by_cases Q : Before (Mark.under i) (Mark.over k) a <;>
      cases sgn a j <;> cases sgn a k <;> cases a.markFlag p (Mark.over i) <;>
      cases a.markFlag p (Mark.over k) <;> simp [P, Q])

end Diagram

end WFoamB
