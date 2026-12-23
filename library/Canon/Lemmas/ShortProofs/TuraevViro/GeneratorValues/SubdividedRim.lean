/-
Bands whose rim runs around a subdivided plane tree.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths

/-!
# Rims made of paths

Discs through marked points and arcs between marked points can cut a band to one cell whose rim is
made of paths: once along every circle, out and back along every arc.  When these segments follow
each other as the darts of a plane tree, erasing the inner vertices of the paths, read for the
signs that run along them, leaves that tree.  So stars of any number of arcs need only their
segment words.

## Main definitions

* `TreeShape.IsSegmentWord`: segments following each other as the darts of a tree.
* `IsSubdividedRim`: a rim made of such segments; `rimSides`: the sides at the inner vertices;
  `rimSign`: the signs along the paths.

## Main results

* `IsSubdividedRim.exists_treePathShape`: **the rim is the word of the subdivided tree.**
* `IsSubdividedRim.root_cycle`, `IsSubdividedRim.rimSign_pair`: one rim cycle, opposite signs at
  the two sides of an edge.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet TreeShape

namespace TreeShape

variable {X : Type t} {back : X → X}

/-- The segments `w` follow each other as the darts of the tree: one of `cs` at every leaf, one
of `as` and at the other end of the branch its reverse `back` at every spike, in their orders. -/
inductive IsSegmentWord (back : X → X) : TreeShape → List X → List X → List X → Prop
  | nil : IsSegmentWord back .nil [] [] []
  | leaf {r : TreeShape} {w as cs : List X} {c : X} : IsSegmentWord back r w as cs →
      IsSegmentWord back (.leaf r) (c :: w) as (c :: cs)
  | spike {a r : TreeShape} {w w' as as' cs cs' : List X} {A : X} : IsSegmentWord back a w as cs →
      IsSegmentWord back r w' as' cs' →
      IsSegmentWord back (.spike a r) (A :: (w ++ back A :: w')) (A :: (as ++ as')) (cs ++ cs')

variable {T : TreeShape} {w as cs : List X}

/-- There is one segment for every dart. -/
theorem IsSegmentWord.length (h : IsSegmentWord back T w as cs) : w.length = T.len 0 := by
  induction h with
  | nil => rfl
  | leaf _ ih => simp [len, ih]
  | @spike a r _ _ _ _ _ _ _ _ _ ih ih' =>
    simp only [List.length_cons, List.length_append, len, ih, ih']
    rw [a.len_eq_add (r.len 0 + 1)]

/-- The segments are the arcs, their reverses and the circles. -/
theorem IsSegmentWord.perm (h : IsSegmentWord back T w as cs) :
    w.Perm (as ++ cs ++ as.map back) := by
  classical
  induction h with
  | nil => rfl
  | leaf _ ih =>
    refine List.perm_iff_count.2 fun x => ?_
    have := List.perm_iff_count.1 ih x
    simp only [List.count_cons, List.count_append] at this ⊢
    omega
  | spike _ _ ih ih' =>
    refine List.perm_iff_count.2 fun x => ?_
    have := List.perm_iff_count.1 ih x
    have := List.perm_iff_count.1 ih' x
    simp only [List.count_cons, List.count_append, List.map_cons, List.map_append] at *
    omega

/-- An orbit through the first elements of the segments reads the tree. -/
theorem IsSegmentWord.reads {ι : Type t} {s p : ι → ι} {hd : X → ι}
    (h : IsSegmentWord back T w as cs) (i : ι) (hi : List.iterate s i (T.len 0) = w.map hd)
    (hp : ∀ A ∈ as, p (hd A) = hd (back A)) :
    T.Paired s p i ∧ T.leaves s i = cs.map hd ∧ T.spikes s i = as.map hd := by
  induction h generalizing i with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | @leaf r _ _ _ _ _ ih =>
    obtain ⟨rfl, hi⟩ := List.cons.inj hi
    obtain ⟨h₁, h₂, h₃⟩ := ih _ hi hp
    exact ⟨h₁, congrArg (List.cons _) h₂, h₃⟩
  | @spike a r w w' as as' cs cs' A ha _ ih ih' =>
    simp only [len, List.map_cons, List.map_append] at hi
    rw [List.iterate, a.len_eq_add, List.iterate_add] at hi
    obtain ⟨rfl, hi⟩ := List.cons.inj hi
    obtain ⟨hia, hi⟩ := List.append_inj hi (by simp [ha.length])
    have e : a.last s (s (hd A)) = s^[a.len 0] (s (hd A)) := (a.iterate_len s 0 _).symm
    rw [← e, List.iterate] at hi
    obtain ⟨hlast, hir⟩ := List.cons.inj hi
    obtain ⟨h₁, h₂, h₃⟩ := ih _ hia fun B hB => hp B (by simp [hB])
    obtain ⟨g₁, g₂, g₃⟩ := ih' _ hir fun B hB => hp B (by simp [hB])
    refine ⟨⟨h₁, g₁, hlast.trans (hp A List.mem_cons_self).symm⟩, ?_, ?_⟩
    · simp [leaves, h₂, g₂]
    · simp [spikes, h₃, g₃]

end TreeShape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}

/-- The rim of a band read backwards from `b₀` is made of the segments `segs`, which follow each
other as the darts of `T`: out along the `arcs` at the spikes, their partners back, and the discs
`cs`, read backwards from their marked points, at the leaves. -/
structure IsSubdividedRim (S : BandShape C Rm κ) (pair : Rm → Rm) (b₀ : Rm) (T : TreeShape)
    (arcs : List (List Rm)) (cs : List κ) (segs : List (List Rm)) : Prop where
  segWord : T.IsSegmentWord (fun A => (A.map pair).reverse) segs arcs
    (cs.map fun c => (S.side c).reverse)
  ne_nil : ∀ A ∈ segs, A ≠ []
  word : List.iterate (⇑S.next⁻¹) b₀ (Function.minimalPeriod (⇑S.next⁻¹) b₀) = segs.flatten
  cover : ∀ b, b ∈ segs.flatten
  pair_arc : ∀ b ∈ arcs.flatten, pair (pair b) = b
  pair_circle : ∀ c, ∀ b ∈ S.side c, pair b = b
  covered : ∀ c, c ∈ cs

/-- The paths along the rim: the arcs and the discs read backwards. -/
abbrev rimPaths (S : BandShape C Rm κ) (arcs : List (List Rm)) (cs : List κ) : List (List Rm) :=
  arcs ++ cs.map fun c => (S.side c).reverse

/-- The sides at the inner vertices of the paths, each path from its far end. -/
def rimSides (S : BandShape C Rm κ) (arcs : List (List Rm)) (cs : List κ) : List Rm :=
  ((rimPaths S arcs cs).map fun A => A.tail.reverse).flatten

open Classical in
/-- The signs of the sides for the orientation along the arcs. -/
def rimSign (pair : Rm → Rm) (arcs : List (List Rm)) (b : Rm) : Bool :=
  decide (b ∈ arcs.flatten.map pair)

section Lists

/-- An element that follows another in a list without repetitions. -/
theorem mem_of_append_eq_append_cons_cons {L : Type*} {u v P Q : List L} {a a' : L}
    (h : u ++ a :: v = P ++ a' :: a :: Q) (hn : (u ++ a :: v).Nodup) : a' ∈ u := by
  rw [h] at hn
  have hne : a' ≠ a := fun e => by
    rw [e] at hn
    simp [List.nodup_append] at hn
  have hP : a ∉ P := fun e => by
    simp only [List.nodup_append] at hn
    exact hn.2.2 a e a (by simp) rfl
  rcases List.append_eq_append_iff.1 h with ⟨as, hPu, hav⟩ | ⟨cs, hu, hc⟩
  · rcases as with _ | ⟨x, as⟩
    · exact absurd (List.cons.inj hav).1 hne.symm
    · obtain ⟨rfl, -⟩ := List.cons.inj hav
      exact absurd (hPu ▸ List.mem_append_right _ List.mem_cons_self) hP
  · rcases cs with _ | ⟨x, cs⟩
    · exact absurd (List.cons.inj hc).1 hne
    · obtain ⟨rfl, -⟩ := List.cons.inj hc
      exact hu ▸ List.mem_append_right _ List.mem_cons_self

/-- Along a list in which each element leads to the one before it, the last leads to the first
through the others. -/
theorem iterate_getLast {L : Type*} (f : L → L) : ∀ (x : L) (t : List L),
    (∀ u a b v, x :: t = u ++ a :: b :: v → f b = a) →
    f^[t.length] ((x :: t).getLast (List.cons_ne_nil _ _)) = x ∧
      ∀ m < t.length, f^[m] ((x :: t).getLast (List.cons_ne_nil _ _)) ∈ t
  | x, [], _ => ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | x, c :: t, h => by
    obtain ⟨h₁, h₂⟩ := iterate_getLast f c t fun u a b v e => h (x :: u) a b v (by rw [e]; rfl)
    rw [List.getLast_cons (List.cons_ne_nil c t)]
    refine ⟨?_, fun m hm => ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply', h₁]
      exact h [] x c t rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact List.mem_cons_of_mem _ (h₂ m hm)
      · rw [h₁]
        exact List.mem_cons_self

/-- An element of the tail follows another. -/
theorem exists_eq_append_of_mem_tail {L : Type*} {A : List L} {b : L} (h : b ∈ A.tail) :
    ∃ u a v, A = u ++ a :: b :: v := by
  rcases A with _ | ⟨x, t⟩
  · simp at h
  · obtain ⟨u, v, rfl⟩ := List.append_of_mem h
    rcases List.eq_nil_or_concat' u with rfl | ⟨u, a, rfl⟩
    · exact ⟨[], x, v, rfl⟩
    · exact ⟨x :: u, a, v, by simp⟩

/-- An element before the last is followed by another, in the tail. -/
theorem exists_eq_append_of_mem_dropLast {L : Type*} {A : List L} {a : L} (h : a ∈ A.dropLast) :
    ∃ u b v, A = u ++ a :: b :: v ∧ b ∈ A.tail := by
  rcases List.eq_nil_or_concat' A with rfl | ⟨t, x, rfl⟩
  · simp at h
  · rw [List.dropLast_concat] at h
    obtain ⟨u, v, rfl⟩ := List.append_of_mem h
    obtain ⟨u', rfl⟩ : ∃ u', u' = u := ⟨u, rfl⟩
    rcases v with _ | ⟨b, v⟩
    · exact ⟨u', x, [], by simp, by rcases u' with _ | _ <;> simp⟩
    · exact ⟨u', b, v ++ [x], by simp, by rcases u' with _ | _ <;> simp⟩

end Lists

variable {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape}
  {arcs : List (List Rm)} {cs : List κ} {segs : List (List Rm)}
  (h : IsSubdividedRim S pair b₀ T arcs cs segs)

include h

namespace IsSubdividedRim

/-- The paths and the partners of the arcs are segments. -/
theorem mem_segs :
    (∀ A ∈ rimPaths S arcs cs, A ∈ segs) ∧ ∀ A ∈ arcs, (A.map pair).reverse ∈ segs :=
  ⟨fun _ hA => h.segWord.perm.mem_iff.2 (List.mem_append_left _ hA),
    fun A hA => h.segWord.perm.mem_iff.2 (List.mem_append_right _ (List.mem_map.2 ⟨A, hA, rfl⟩))⟩

/-- The sides occur once. -/
theorem nodup : (rimPaths S arcs cs ++ arcs.map fun A => (A.map pair).reverse).flatten.Nodup := by
  refine (h.segWord.perm.flatten).nodup_iff.1 ?_
  rw [← h.word]
  refine List.nodup_iff_injective_getElem.2 fun m n e => Fin.ext ?_
  simp only [List.getElem_iterate] at e
  exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using m.2) (by simpa using n.2) e

/-- Each side of a segment leads back to the side before it. -/
theorem next_eq {A : List Rm} (hA : A ∈ segs) {u v : List Rm} {a b : Rm}
    (e : A = u ++ a :: b :: v) : S.next b = a := by
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hA
  subst e
  have hw := h.word
  rw [hPQ, List.flatten_append, List.flatten_cons, show P.flatten ++ (u ++ a :: b :: v ++
    Q.flatten) = (P.flatten ++ u) ++ a :: b :: (v ++ Q.flatten) by simp] at hw
  have e₁ := List.getElem_of_eq hw (i := (P.flatten ++ u).length) (by rw [hw]; simp)
  have e₂ := List.getElem_of_eq hw (i := (P.flatten ++ u).length + 1)
    (by rw [hw]; simp; omega)
  rw [List.getElem_append_right le_rfl] at e₁
  rw [List.getElem_append_right (Nat.le_add_right _ 1)] at e₂
  simp only [List.getElem_iterate, Function.iterate_succ_apply', Nat.sub_self,
    Nat.add_sub_cancel_left, List.getElem_cons_zero, List.getElem_cons_succ] at e₁ e₂
  rw [e₁] at e₂
  exact (congrArg S.next e₂.symm).trans (S.next.apply_symm_apply a)

/-- Two paths with a common side are one. -/
theorem eq_of_mem {A B : List Rm} (hA : A ∈ rimPaths S arcs cs) (hB : B ∈ rimPaths S arcs cs)
    {x : Rm} (hx : x ∈ A)
    (hy : x ∈ B) : A = B := by
  by_contra hne
  have hn := h.nodup
  rw [List.flatten_append, List.nodup_append] at hn
  have : Std.Symm (@List.Disjoint Rm) := ⟨fun _ _ d => d.symm⟩
  exact (List.nodup_flatten.1 hn.1).2.forall hA hB hne hx hy

/-- A side of a path is no partner of a side of the arcs. -/
theorem notMem_map_pair {A : List Rm} (hA : A ∈ rimPaths S arcs cs) {x : Rm} (hx : x ∈ A) :
    x ∉ arcs.flatten.map pair := fun hmem => by
  have hn := h.nodup
  rw [List.flatten_append, List.nodup_append] at hn
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨B, hB, hcB⟩ := List.mem_flatten.1 hc
  exact hn.2.2 _ (List.mem_flatten.2 ⟨A, hA, hx⟩) _ (List.mem_flatten.2
    ⟨_, List.mem_map.2 ⟨B, hB, rfl⟩, List.mem_reverse.2 (List.mem_map_of_mem hcB)⟩) rfl

/-- Each segment is free of repetitions. -/
theorem nodup_seg {A : List Rm} (hA : A ∈ segs) : A.Nodup :=
  (List.nodup_flatten.1 h.nodup).1 A (h.segWord.perm.mem_iff.1 hA)

/-- A path is an arc, where the partners are inverse, or a circle, where each side is its own. -/
theorem arc_or_circle {A : List Rm} (hA : A ∈ rimPaths S arcs cs) :
    A ∈ arcs ∧ (∀ x ∈ A, pair x ≠ x ∧ pair (pair x) = x) ∨
      (∀ x ∈ A, pair x = x) ∧ ∃ c, S.side c = A.reverse := by
  rcases List.mem_append.1 hA with hA' | hA'
  · refine Or.inl ⟨hA', fun x hx => ?_⟩
    have hx' : x ∈ arcs.flatten := List.mem_flatten.2 ⟨A, hA', hx⟩
    exact ⟨fun e => h.notMem_map_pair hA hx (e ▸ List.mem_map_of_mem hx'), h.pair_arc x hx'⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hA'
    exact Or.inr ⟨fun x hx => h.pair_circle c x (List.mem_reverse.1 hx), c, by simp⟩

/-- A listed side is in the tail of a path and leads back to the side before it there. -/
theorem exists_of_mem_sides {a : Rm} (ha : a ∈ rimSides S arcs cs) :
    ∃ A ∈ rimPaths S arcs cs, ∃ u v, A = u ++ S.next a :: a :: v := by
  simp only [rimSides, List.mem_flatten, List.mem_map] at ha
  obtain ⟨_, ⟨A, hA, rfl⟩, ha⟩ := ha
  obtain ⟨u, b, v, e⟩ := exists_eq_append_of_mem_tail (List.mem_reverse.1 ha)
  exact ⟨A, hA, u, v, by rwa [h.next_eq (h.mem_segs.1 A hA) e]⟩

/-- The listed sides occur once. -/
theorem nodup_sides : (rimSides S arcs cs).Nodup := by
  have hn := h.nodup
  rw [List.flatten_append, List.nodup_append] at hn
  obtain ⟨hn₁, hn₂⟩ := List.nodup_flatten.1 hn.1
  simp only [rimSides, List.nodup_flatten, List.mem_map, List.pairwise_map]
  exact ⟨fun _ ⟨A, hA, e⟩ => e ▸ List.nodup_reverse.2
    ((hn₁ A hA).sublist (List.tail_sublist A)), hn₂.imp fun hdj b hb hb' =>
      hdj (List.mem_of_mem_tail (List.mem_reverse.1 hb))
        (List.mem_of_mem_tail (List.mem_reverse.1 hb'))⟩

omit h in
/-- A side after the first of a path is listed. -/
theorem mem_sides {A : List Rm} (hA : A ∈ rimPaths S arcs cs) {a : Rm} (ha : a ∈ A.tail) :
    a ∈ rimSides S arcs cs :=
  List.mem_flatten.2 ⟨_, List.mem_map_of_mem hA, List.mem_reverse.2 ha⟩

/-- The first side of a segment is kept. -/
theorem isKeptSide_head {x : Rm} {t : List Rm} (hx : x :: t ∈ segs) :
    IsKeptSide S pair (rimSides S arcs cs) x := by
  rcases List.mem_append.1 (h.segWord.perm.mem_iff.1 hx) with hp | hb
  · refine ⟨fun hl => ?_, fun a ha hne e => ?_⟩
    · obtain ⟨B, hB, u, v, e⟩ := h.exists_of_mem_sides hl
      obtain rfl := h.eq_of_mem hp hB List.mem_cons_self (by rw [e]; simp)
      have hn := h.nodup_seg hx
      rw [e] at hn
      rcases u with _ | ⟨y, u⟩
      · obtain ⟨e', -⟩ := List.cons.inj e
        simp [← e'] at hn
      · obtain ⟨rfl, -⟩ := List.cons.inj e
        simp at hn
    · obtain ⟨B, hB, u, v, eB⟩ := h.exists_of_mem_sides ha
      rcases h.arc_or_circle hB with ⟨hBa, -⟩ | ⟨hc, -⟩
      · exact h.notMem_map_pair hp List.mem_cons_self (e ▸ List.mem_map_of_mem
          (List.mem_flatten.2 ⟨B, hBa, by rw [eB]; simp⟩))
      · exact hne (hc _ (by rw [eB]; simp))
  · obtain ⟨A, hA, e⟩ := List.mem_map.1 hb
    have hne : A ≠ [] := fun e' => by simp [e'] at e
    obtain rfl : pair (A.getLast hne) = x := by
      simpa [List.getLast?_eq_some_getLast hne] using congrArg List.head? e
    have hlast : A.getLast hne ∈ arcs.flatten :=
      List.mem_flatten.2 ⟨A, hA, List.getLast_mem hne⟩
    refine ⟨fun hl => ?_, fun a ha hne' e' => ?_⟩
    · obtain ⟨B, hB, u, v, eB⟩ := h.exists_of_mem_sides hl
      exact h.notMem_map_pair hB (by rw [eB]; simp) (List.mem_map_of_mem hlast)
    · obtain ⟨B, hB, u, v, eB⟩ := h.exists_of_mem_sides ha
      rcases h.arc_or_circle hB with ⟨-, hBa⟩ | ⟨hc, -⟩
      · have e'' := congrArg pair e'
        rw [h.pair_arc _ hlast, (hBa _ (by rw [eB]; simp)).2] at e''
        obtain rfl := h.eq_of_mem (List.mem_append_left _ hA) hB (List.getLast_mem hne)
          (by rw [e'', eB]; simp)
        have hn := h.nodup_seg (h.mem_segs.1 _ hB)
        have hlast' : A.getLast hne = (a :: v).getLast (List.cons_ne_nil _ _) := by simp [eB]
        rw [eB, List.nodup_append, List.nodup_cons] at hn
        exact hn.2.1.1 (by rw [← e'', hlast']; exact List.getLast_mem _)
      · exact hne' (hc _ (by rw [eB]; simp))

/-- The other sides of a segment are not kept. -/
theorem not_isKeptSide_of_mem_tail {A : List Rm} (hA : A ∈ segs) {x : Rm} (hx : x ∈ A.tail) :
    ¬IsKeptSide S pair (rimSides S arcs cs) x := by
  rcases List.mem_append.1 (h.segWord.perm.mem_iff.1 hA) with hp | hb
  · exact fun hk => hk.1 (mem_sides hp hx)
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hb
    rw [List.tail_reverse, List.mem_reverse, ← List.map_dropLast] at hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨u, b, v, e, hb'⟩ := exists_eq_append_of_mem_dropLast hc
    have hBp : B ∈ rimPaths S arcs cs := List.mem_append_left _ hB
    have hnext : S.next b = c := h.next_eq (h.mem_segs.1 B hBp) e
    intro hk
    refine hk.2 b (mem_sides hBp hb') ?_ (by rw [hnext])
    rw [hnext]
    intro e'
    exact h.notMem_map_pair hBp (List.dropLast_subset B hc)
      (e' ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨B, hB, List.dropLast_subset B hc⟩))

open Classical in
/-- The kept sides are the first sides of the segments. -/
theorem filter_kept :
    segs.flatten.filter (fun b => decide (IsKeptSide S pair (rimSides S arcs cs) b)) =
    segs.map fun A => A.headD b₀ := by
  rw [List.filter_flatten, List.map_congr_left (g := fun A => [A.headD b₀]) fun A hA => ?_,
    ← List.flatMap_def, List.map_eq_flatMap]
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (h.ne_nil A hA)
  rw [List.filter_cons, if_pos (by simpa using h.isKeptSide_head hA), List.filter_eq_nil_iff.2]
  · rfl
  · exact fun b hb hk => h.not_isKeptSide_of_mem_tail hA (x := b) hb (of_decide_eq_true hk)

/-- A segment runs back from its last side to its first through sides that are not kept. -/
theorem exists_path {x : Rm} {t : List Rm} (hA : x :: t ∈ segs) :
    ∃ n, (⇑S.next)^[n] ((x :: t).getLast (List.cons_ne_nil _ _)) = x ∧ ∀ m < n,
      ¬IsKeptSide S pair (rimSides S arcs cs)
        ((⇑S.next)^[m] ((x :: t).getLast (List.cons_ne_nil _ _))) := by
  obtain ⟨h₁, h₂⟩ := iterate_getLast (⇑S.next) x t fun u a b v e => h.next_eq hA e
  exact ⟨_, h₁, fun m hm => h.not_isKeptSide_of_mem_tail hA (h₂ m hm)⟩

/-- The first segment starts at `b₀`. -/
theorem head_eq : ∃ A segs', segs = A :: segs' ∧ A.headD b₀ = b₀ := by
  rcases hs : segs with _ | ⟨A, segs'⟩
  · have := h.cover b₀
    simp [hs] at this
  · refine ⟨A, segs', rfl, ?_⟩
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (h.ne_nil A (by simp [hs]))
    have hw := h.word
    rw [hs] at hw
    have e := List.getElem_of_eq hw (i := 0) (by rw [hw]; simp)
    simpa using e.symm

open Classical in
/-- **The rim is the word of the subdivided tree**, with the discs at the leaves in their
order. -/
theorem exists_treePathShape [Nonempty κ] :
    ∃ (σ p : Rm → Rm) (d : Rm → κ),
      IsTreePathShape { S with sign := rimSign pair arcs } pair (rimSides S arcs cs) b₀ T σ p d ∧
      (T.leaves σ b₀).map d = cs := by
  set hd : List Rm → Rm := fun A => A.headD b₀
  set kl := segs.map hd with hkl
  have hfilter : (List.iterate (⇑S.next⁻¹) b₀ (Function.minimalPeriod (⇑S.next⁻¹) b₀)).filter
      (fun b => decide (IsKeptSide S pair (rimSides S arcs cs) b)) = kl := by
    rw [h.word, h.filter_kept]
  have hkn : kl.Nodup := by
    rw [← hfilter, h.word]
    exact List.Nodup.filter _ ((h.segWord.perm.flatten).nodup_iff.2 h.nodup)
  let σ : Rm → Rm := fun b => kl.formPerm b
  have hσ : List.iterate σ b₀ (T.len 0) = kl := by
    refine List.ext_getElem (by simp [hkl, h.segWord.length]) fun i hi hi' => ?_
    obtain ⟨A, segs', hs, hA⟩ := h.head_eq
    have h0 : kl[0]'(by simp [hkl, hs]) = b₀ := by simpa [hkl, hs, hd] using hA
    have := List.formPerm_pow_apply_getElem kl hkn i 0 (by simp [hkl, hs])
    rw [h0, ← Equiv.Perm.iterate_eq_pow] at this
    rw [List.getElem_iterate]
    refine this.trans ?_
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hi']
  let p : Rm → Rm := fun b =>
    if hb : ∃ A ∈ arcs, hd A = b then hd (hb.choose.map pair).reverse else b
  let d : Rm → κ := fun b =>
    if hb : ∃ c ∈ cs, hd (S.side c).reverse = b then hb.choose else Classical.arbitrary κ
  have hsame : ∀ A ∈ rimPaths S arcs cs, ∀ B ∈ rimPaths S arcs cs, hd A = hd B → A = B :=
      fun A hA B hB e => by
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (h.ne_nil A (h.mem_segs.1 A hA))
    obtain ⟨y, t', rfl⟩ := List.exists_cons_of_ne_nil (h.ne_nil B (h.mem_segs.1 B hB))
    simp only [hd, List.headD_cons] at e
    exact h.eq_of_mem hA hB List.mem_cons_self (e ▸ List.mem_cons_self)
  have hp : ∀ A ∈ arcs, p (hd A) = hd (A.map pair).reverse := fun A hA => by
    have hb : ∃ B ∈ arcs, hd B = hd A := ⟨A, hA, rfl⟩
    simp only [p, dif_pos hb]
    rw [hsame _ (List.mem_append_left _ hb.choose_spec.1) A (List.mem_append_left _ hA)
      hb.choose_spec.2]
  have hdc : ∀ c ∈ cs, d (hd (S.side c).reverse) = c := fun c hc => by
    have hb : ∃ c' ∈ cs, hd (S.side c').reverse = hd (S.side c).reverse := ⟨c, hc, rfl⟩
    simp only [d, dif_pos hb]
    have e := hsame _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hb.choose_spec.1, rfl⟩)) _
      (List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)) hb.choose_spec.2
    have hn : (cs.map fun c => (S.side c).reverse).Nodup := by
      refine (List.pairwise_append.1 (List.pairwise_append.1
        (List.nodup_flatten.1 h.nodup).2).1).2.1.imp_of_mem fun {A B} hA hB hdj e => ?_
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil A
        (h.ne_nil A (h.mem_segs.1 A (List.mem_append_right _ hA)))
      exact hdj hx (e ▸ hx)
    exact List.inj_on_of_nodup_map hn hb.choose_spec.1 hc e
  obtain ⟨hpaired, hleaves, hspikes⟩ := h.segWord.reads b₀ hσ hp
  have hmap : (T.leaves σ b₀).map d = cs := by
    rw [hleaves, List.map_map, List.map_map]
    exact (List.map_congr_left hdc).trans (List.map_id' cs)
  refine ⟨σ, p, d, ⟨?valency, ?ne_rot, ?sign_eq, ?nodup, ?head_ne, ?root_kept, ?path, ?word,
    hpaired, ?spike, ?leaf, ?covered⟩, hmap⟩
  case valency =>
    intro a ha
    obtain ⟨A, hA, u, v, eA⟩ := h.exists_of_mem_sides ha
    rcases h.arc_or_circle hA with ⟨hAa, hAp⟩ | ⟨hc, i, hi⟩
    · have hm : S.next a ∈ A ∧ a ∈ A := by rw [eA]; simp
      refine Or.inl ⟨(hAp _ hm.1).1, (hAp _ hm.2).1, ?_⟩
      have hB : (A.map pair).reverse =
          (v.map pair).reverse ++ pair a :: pair (S.next a) :: (u.map pair).reverse := by
        simp [eA]
      show pair (S.next (pair (S.next a))) = a
      rw [h.next_eq (h.mem_segs.2 A hAa) hB, (hAp _ hm.2).2]
    · refine Or.inr ⟨hc _ (by rw [eA]; simp), i, v.reverse, u.reverse, ?_⟩
      show S.side i = _
      rw [hi, eA]
      simp
  case ne_rot =>
    intro a ha e
    obtain ⟨A, hA, u, v, eA⟩ := h.exists_of_mem_sides ha
    rcases h.arc_or_circle hA with ⟨hAa, -⟩ | ⟨hc, -⟩
    · exact h.notMem_map_pair hA (x := a) (by rw [eA]; simp)
        (e ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨A, hAa, by rw [eA]; simp⟩))
    · change pair (S.next a) = a at e
      have hn := h.nodup_seg (h.mem_segs.1 A hA)
      rw [hc _ (by rw [eA]; simp)] at e
      rw [eA, e, List.nodup_append, List.nodup_cons] at hn
      exact hn.2.1.1 List.mem_cons_self
  case sign_eq =>
    intro a ha
    obtain ⟨A, hA, u, v, eA⟩ := h.exists_of_mem_sides ha
    show rimSign pair _ _ = rimSign pair _ _
    simp only [rimSign]
    rw [decide_eq_false (h.notMem_map_pair hA (by rw [eA]; simp)),
      decide_eq_false (h.notMem_map_pair hA (by rw [eA]; simp))]
  case nodup =>
    refine ⟨?_, fun a ha a' ha' hne e => ?_⟩
    · exact h.nodup_sides
    · obtain ⟨A, hA, u, v, eA⟩ := h.exists_of_mem_sides ha
      obtain ⟨B, hB, u', v', eB⟩ := h.exists_of_mem_sides ha'
      rcases h.arc_or_circle hA with ⟨hAa, -⟩ | ⟨hc, -⟩
      · exact h.notMem_map_pair hB (x := a') (by rw [eB]; simp)
          (e ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨A, hAa, by rw [eA]; simp⟩))
      · exact hne (hc _ (by rw [eA]; simp))
  case head_ne =>
    intro i a ha
    obtain ⟨A, hA, u, v, eA⟩ := h.exists_of_mem_sides ha
    show (S.side i).head? ≠ some (S.next a)
    rw [← List.reverse_reverse (S.side i), List.head?_reverse]
    intro e
    obtain rfl := h.eq_of_mem hA (List.mem_append_right _ (List.mem_map.2 ⟨i, h.covered i, rfl⟩))
      (x := S.next a) (by rw [eA]; simp) (List.mem_of_getLast? e)
    have hn := h.nodup_seg (h.mem_segs.1 _ hA)
    rw [eA, List.getLast?_append_cons, List.getLast?_cons_cons] at e
    rw [eA, List.nodup_append, List.nodup_cons] at hn
    exact hn.2.1.1 (List.mem_of_getLast? e)
  case root_kept =>
    obtain ⟨A, segs', hs, hA⟩ := h.head_eq
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (h.ne_nil A (by simp [hs]))
    obtain rfl : x = b₀ := hA
    exact h.isKeptSide_head (t := t) (by simp [hs])
  case path =>
    intro u a v hl
    have ha : a ∈ rimSides S arcs cs := by rw [hl]; simp
    obtain ⟨A, hA, u', v', eA⟩ := h.exists_of_mem_sides ha
    have hn := h.nodup_seg (h.mem_segs.1 A hA)
    rcases v' with _ | ⟨a', v''⟩
    · refine Or.inr ⟨fun b hb e => ?_, fun hne hl' => ?_⟩
      · obtain ⟨B, hB, u₂, v₂, eB⟩ := h.exists_of_mem_sides hb
        change S.next b = a at e
        obtain rfl := h.eq_of_mem hA hB (x := a) (by rw [eA]; simp) (by rw [eB, e]; simp)
        have hlast : A.getLast? = some a := by simp [eA]
        rw [eB, e, List.getLast?_append_cons, List.getLast?_cons_cons] at hlast
        rw [eB, e, List.nodup_append, List.nodup_cons] at hn
        exact hn.2.1.1 (List.mem_of_getLast? hlast)
      · obtain ⟨B, hB, u₂, v₂, eB⟩ := h.exists_of_mem_sides hl'
        rcases h.arc_or_circle hA with ⟨hAa, -⟩ | ⟨hc, -⟩
        · exact h.notMem_map_pair hB (x := pair a) (by rw [eB]; simp)
            (List.mem_map_of_mem (List.mem_flatten.2 ⟨A, hAa, by rw [eA]; simp⟩))
        · exact hne (hc a (by rw [eA]; simp))
    · have hnext : S.next a' = a := h.next_eq (h.mem_segs.1 A hA)
        (show A = (u' ++ [S.next a]) ++ a :: a' :: v'' by simp [eA])
      obtain ⟨P, Q, hPQ⟩ : ∃ P Q, (rimSides S arcs cs) = P ++ a' :: a :: Q := by
        obtain ⟨c, r, hc⟩ : ∃ c r, A.tail.reverse = c ++ a' :: a :: r := by
          rcases u' with _ | ⟨q, u'⟩
          · exact ⟨v''.reverse, [], by simp [eA]⟩
          · exact ⟨v''.reverse, S.next a :: u'.reverse, by simp [eA]⟩
        obtain ⟨P, Q, e⟩ := List.append_of_mem hA
        exact ⟨(P.map fun A => A.tail.reverse).flatten ++ c,
          r ++ (Q.map fun A => A.tail.reverse).flatten, by simp [rimSides, e, hc]⟩
      refine Or.inl ⟨a', mem_of_append_eq_append_cons_cons (hl.symm.trans hPQ) (hl ▸ ?_), hnext⟩
      exact h.nodup_sides
  case word => exact hfilter.trans hσ.symm
  case spike =>
    intro b hb
    rw [hspikes] at hb
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hb
    have hBs := h.mem_segs.2 A hA
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil
      (h.ne_nil A (h.mem_segs.1 A (List.mem_append_left _ hA)))
    obtain ⟨y, t', hy⟩ := List.exists_cons_of_ne_nil (h.ne_nil _ hBs)
    rw [hy] at hBs
    obtain ⟨n, hn, hm⟩ := h.exists_path hBs
    have hlast : (y :: t').getLast (List.cons_ne_nil _ _) = pair x := by simp [← hy]
    rw [hlast] at hn hm
    refine ⟨((h.arc_or_circle (List.mem_append_left _ hA)).resolve_right fun hc => ?_).2 x
      List.mem_cons_self |>.1, n, ?_, hm⟩
    · exact h.notMem_map_pair (List.mem_append_left _ hA) List.mem_cons_self
        (hc.1 x List.mem_cons_self ▸ List.mem_map_of_mem
          (List.mem_flatten.2 ⟨_, hA, List.mem_cons_self⟩))
    · show (⇑S.next)^[n] (pair x) = p (hd (x :: t))
      rw [hp _ hA, hn, hy]
      simp [hd]
  case leaf =>
    intro b hb
    have hdb : ∃ c ∈ cs, hd (S.side c).reverse = b := by
      rw [hleaves] at hb
      simpa using hb
    obtain ⟨c, hc, rfl⟩ := hdb
    rw [hdc c hc]
    have hA := h.mem_segs.1 _ (List.mem_append_right arcs (List.mem_map.2 ⟨c, hc, rfl⟩))
    obtain ⟨x, t, hxt⟩ := List.exists_cons_of_ne_nil (h.ne_nil _ hA)
    rw [hxt] at hA
    have hne : x :: t ≠ [] := List.cons_ne_nil _ _
    obtain ⟨n, hn, hm⟩ := h.exists_path hA
    refine ⟨(x :: t).getLast hne, (x :: t).dropLast.reverse, ?_, fun q hq => ?_, n, ?_, hm⟩
    · show S.side c = _
      rw [← List.reverse_reverse (S.side c), hxt]
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      simp
    · obtain ⟨u, b', v, e, hb'⟩ := exists_eq_append_of_mem_dropLast (List.mem_reverse.1 hq)
      exact ⟨b', mem_sides (List.mem_append_right _ (List.mem_map.2 ⟨c, hc, hxt⟩)) hb',
        h.next_eq hA e⟩
    · rw [hn]
      simp [hd, hxt]
  case covered =>
    intro i
    have hi : i ∈ (T.leaves σ b₀).map d := hmap ▸ h.covered i
    exact List.mem_map.1 hi

/-- The rim is one cycle. -/
theorem root_cycle : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q' := by
  have key : ∀ b, S.next.SameCycle b₀ b := fun b => by
    have hb := h.cover b
    rw [← h.word] at hb
    obtain ⟨m, -, e⟩ := List.mem_iterate.1 hb
    refine ⟨-(m : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← Equiv.Perm.iterate_eq_pow, e]
  intro q q'
  induction q using Quotient.ind with | _ b => ?_
  induction q' using Quotient.ind with | _ b' => ?_
  exact Quotient.sound ((key b).symm.trans (key b'))

/-- The signs along the arcs are opposite at the two sides of an edge. -/
theorem rimSign_pair {b : Rm} (hb : pair b ≠ b) :
    rimSign pair arcs (pair b) = !rimSign pair arcs b := by
  classical
  obtain ⟨B, hB, hbB⟩ := List.mem_flatten.1 (h.cover b)
  simp only [rimSign]
  rcases List.mem_append.1 (h.segWord.perm.mem_iff.1 hB) with hp | hp
  · rcases h.arc_or_circle hp with ⟨hBa, -⟩ | ⟨hc, -⟩
    · rw [decide_eq_true (List.mem_map_of_mem (List.mem_flatten.2 ⟨B, hBa, hbB⟩)),
        decide_eq_false (h.notMem_map_pair hp hbB)]
      rfl
    · exact absurd (hc b hbB) hb
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hbB)
    have hcm : c ∈ arcs.flatten := List.mem_flatten.2 ⟨A, hA, hc⟩
    rw [h.pair_arc c hcm, decide_eq_false (h.notMem_map_pair (List.mem_append_left _ hA) hc),
      decide_eq_true (List.mem_map_of_mem hcm)]
    rfl

end IsSubdividedRim

end ShortProofs.TuraevViroExtended

end
