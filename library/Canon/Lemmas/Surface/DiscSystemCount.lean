/-
Surfaces made of discs glued along boundary arcs: genus and boundary circles from the count.
-/
import Canon.Lemmas.Surface.DiscBandCount
import Canon.Lemmas.Surface.DiscTrim

/-!
# Discs glued along boundary arcs

Let finitely many closed discs of two kinds be given in a Hausdorff space, each with its boundary
circle cut into sides (a marked disc).  Discs of the same kind are disjoint, and a disc of the
first kind meets a disc of the second kind exactly in their common sides, a side of the one
being the reverse of a side of the other; common sides are never adjacent on a disc of the second
kind.  If the union is connected, it is a compact orientable surface whose genus `g` and number
`n` of boundary circles satisfy `2 g + n + #discs = #common sides + 2`.  This file contains
lemmas only.

* `Surface.IsMarked.exists_trim_of_mem`: a strip is cut off a marked disc along any side of its
  chain, wherever the side stands in the chain and however short the chain is;
* `Surface.IsMarked.exists_trim_list`: strips are cut off a marked disc along several sides with
  pairwise disjoint ranges, one after the other;
* `Surface.exists_isOfType_iUnion_discs`: the count.

The proof: two sides of a closed chain are disjoint exactly when they are different and not
consecutive, so the common sides of a disc of the second kind have pairwise disjoint ranges.
Along each of them a strip is cut off from the disc (`Surface.IsMarked.exists_trim`, after a
rotation of the chain, and after cutting the other side in two if the chain has two sides); the
trimmed discs and the discs of the first kind are pairwise disjoint, the strips are bands
attached to them, and `Surface.exists_isOfType_union_discs_bands` applies.
-/

open Set Function

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A list with at least three members, one of them `c`, has a rotation in which `c` is the
second member. -/
theorem _root_.List.exists_rotate_eq_cons_cons_cons {α : Type*} {l : List α}
    (hl : 3 ≤ l.length) {c : α} (hc : c ∈ l) :
    ∃ (r : ℕ) (f₁ f₂ : α) (P : List α), l.rotate r = f₁ :: c :: f₂ :: P := by
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨r, hr⟩ : ∃ r, (1 + r) % l.length = a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · exact ⟨l.length - 1, by rw [h0, show 1 + (l.length - 1) = l.length by omega, Nat.mod_self]⟩
    · exact ⟨a - 1, by rw [show 1 + (a - 1) = a by omega, Nat.mod_eq_of_lt ha]⟩
  have hlen : (l.rotate r).length = l.length := List.length_rotate ..
  have h1 : (l.rotate r)[1]? = some l[a] := by
    rw [List.getElem?_rotate (by omega)]
    simp only [hr, List.getElem?_eq_getElem ha]
  obtain ⟨f₁, c', f₂, P, hm⟩ : ∃ f₁ c' f₂ P, l.rotate r = f₁ :: c' :: f₂ :: P := by
    match hm : l.rotate r, (hlen ▸ hl : 3 ≤ (l.rotate r).length) with
    | f₁ :: c' :: f₂ :: P, _ => exact ⟨f₁, c', f₂, P, rfl⟩
    | [], h => exact absurd h (by simp)
    | [_], h => exact absurd h (by simp)
    | [_, _], h => exact absurd h (by simp)
  rw [hm] at h1
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
  exact ⟨r, f₁, f₂, P, by rw [hm, h1]⟩

/-- Two cyclically consecutive arcs of a closed chain have a common point. -/
theorem IsClosedChain.not_disjoint_cons_cons {f c : C(unitInterval, X)}
    {l : List C(unitInterval, X)} (h : IsClosedChain (f :: c :: l)) :
    ¬ Disjoint (range f) (range c) := by
  intro hd
  have h0 := h.next 0 (by simp)
  have h1 : (0 + 1) % (f :: c :: l).length = 1 := Nat.mod_eq_of_lt (by simp)
  simp only [h1, List.getElem_cons_zero, List.getElem_cons_succ] at h0
  exact Set.disjoint_left.1 hd ⟨1, rfl⟩ ⟨0, h0.symm⟩

/-- Two arcs of a closed chain of two arcs have a common point. -/
theorem IsClosedChain.not_disjoint_of_length_eq_two {l : List C(unitInterval, X)}
    (h : IsClosedChain l) (hl : l.length = 2) {c d : C(unitInterval, X)} (hc : c ∈ l)
    (hd : d ∈ l) : ¬ Disjoint (range d) (range c) := by
  match l, hl, h, hc, hd with
  | [x, y], _, h, hc, hd =>
    have hxy := h.not_disjoint_cons_cons
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hd
    have hne : ∀ z : C(unitInterval, X), ¬ Disjoint (range z) (range z) := fun z hz =>
      Set.disjoint_left.1 hz ⟨0, rfl⟩ ⟨0, rfl⟩
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact hne _
    · exact fun hh => hxy hh.symm
    · exact hxy
    · exact hne _

/-- A marked piece has a chain of at least three arcs which contains a given arc `c` of its chain
and every arc of its chain disjoint from `c`. -/
theorem IsMarked.exists_three_le_length {E : Set X} {l : List C(unitInterval, X)} {g n : ℕ}
    (hE : IsMarked E l g n) {c : C(unitInterval, X)} (hc : c ∈ l) :
    ∃ l₀ : List C(unitInterval, X), IsMarked E l₀ g n ∧ 3 ≤ l₀.length ∧ c ∈ l₀ ∧
      ∀ d ∈ l, Disjoint (range d) (range c) → d ∈ l₀ := by
  by_cases h3 : 3 ≤ l.length
  · exact ⟨l, hE, h3, hc, fun d hd _ => hd⟩
  have h2 : l.length = 2 := by
    have := hE.isClosedChain.two_le
    omega
  have hno : ∀ d ∈ l, Disjoint (range d) (range c) → False := fun d hd hdc =>
    hE.isClosedChain.not_disjoint_of_length_eq_two h2 hc hd hdc
  match l, h2, hE, hc, hno with
  | [x, y], _, hE, hc, hno =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨[c] ++ subdivideArc 2 y ++ [],
        (isMarked_subdivideArc_iff (by norm_num) (by simp)).2 hE, ?_, by simp,
        fun d hd hdc => (hno d hd hdc).elim⟩
      simp [subdivideArc]
    · refine ⟨[] ++ subdivideArc 2 x ++ [c],
        (isMarked_subdivideArc_iff (by norm_num) (by simp)).2 hE, ?_, by simp,
        fun d hd hdc => (hno d hd hdc).elim⟩
      simp [subdivideArc]

/-- **Cutting a strip off a marked disc along any side.**  Let `E` be a marked disc and `c` a
side of its chain.  Then `E` is the union of a marked disc `E'` and a band `b` with first
attaching arc the reverse of `c`, which meet exactly in the second attaching arc of the band, a
side of `E'`.  The disc `E'` does not meet `c`, its chain contains every side of `E` disjoint
from `c`, and the band does not meet these sides. -/
theorem IsMarked.exists_trim_of_mem [T2Space X] {E : Set X} {l : List C(unitInterval, X)}
    (hE : IsMarked E l 0 0) {c : C(unitInterval, X)} (hc : c ∈ l) :
    ∃ (E' : Set X) (l' : List C(unitInterval, X)) (b : Band X),
      IsMarked E' l' 0 0 ∧ E' ∪ b.carrier = E ∧ E' ∩ b.carrier = range b.snd ∧
      b.fst = reverseArc c ∧ b.snd ∈ l' ∧
      IsMarked b.carrier [reverseArc b.fst, b.left, reverseArc b.snd, b.right] 0 0 ∧
      Disjoint E' (range c) ∧
      ∀ d ∈ l, Disjoint (range d) (range c) → d ∈ l' ∧ Disjoint b.carrier (range d) := by
  obtain ⟨l₀, hE₀, h3, hc₀, hl₀⟩ := hE.exists_three_le_length hc
  obtain ⟨r, f₁, f₂, P, hr⟩ := List.exists_rotate_eq_cons_cons_cons h3 hc₀
  have hrot : IsMarked E (f₁ :: c :: f₂ :: P) 0 0 := hr ▸ hE₀.rotate r
  obtain ⟨E', S, f₁', f₂', k, u, v, hES, hESk, hE', hS, -, -, hSP⟩ := hrot.exists_trim
  have hcS : range c ⊆ S := hS.subset c (by simp)
  have hck : Disjoint (range c) (range k) := by
    rw [Set.disjoint_left]
    rintro x ⟨s, rfl⟩ hx
    rw [← range_reverseArc] at hx
    obtain ⟨t, ht⟩ := hx
    have := hS.isClosedChain.separated 0 2 (by simp) (by simp) s t (by norm_num) ht.symm
    simp at this
  refine ⟨E', f₁' :: k :: f₂' :: P, ⟨S, reverseArc c, k, v, u⟩, hE', hES, hESk, rfl, by simp,
    by simpa only [reverseArc_reverseArc] using hS, ?_, fun d hd hdc => ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hxc
    have hxk : x ∈ range k := hESk ▸ ⟨hx, hcS hxc⟩
    exact Set.disjoint_left.1 hck hxc hxk
  · have hd' : d ∈ f₁ :: c :: f₂ :: P := hr ▸ List.mem_rotate.2 (hl₀ d hd hdc)
    simp only [List.mem_cons] at hd'
    rcases hd' with rfl | rfl | rfl | hdP
    · exact (hrot.isClosedChain.not_disjoint_cons_cons hdc).elim
    · exact (Set.disjoint_left.1 hdc ⟨0, rfl⟩ ⟨0, rfl⟩).elim
    · have h1 := hrot.isClosedChain.next 1 (by simp)
      have h2 : (1 + 1) % (f₁ :: c :: d :: P).length = 2 := Nat.mod_eq_of_lt (by simp)
      simp only [h2, List.getElem_cons_zero, List.getElem_cons_succ] at h1
      exact (Set.disjoint_left.1 hdc ⟨0, h1.symm⟩ ⟨1, rfl⟩).elim
    · exact ⟨by simp [hdP], hSP d hdP⟩

/-- **Cutting strips off a marked disc along several sides.**  Let `E` be a marked disc and `T`
a list of sides of its chain with pairwise disjoint ranges.  Then `E` is the union of a marked
disc `E'` and one band `B c` for each `c` in `T`, with first attaching arc the reverse of `c` and
second attaching arc a side of `E'`, in which the band meets `E'`.  The bands are pairwise
disjoint, the band of one side of `T` does not meet the other sides of `T`, and `E'` meets none
of them.  A side of `E` disjoint from all sides of `T` is a side of `E'` and meets no band. -/
theorem IsMarked.exists_trim_list [T2Space X] (T : List C(unitInterval, X)) :
    ∀ {E : Set X} {l : List C(unitInterval, X)}, IsMarked E l 0 0 → (∀ c ∈ T, c ∈ l) →
      T.Pairwise (fun c c' : C(unitInterval, X) => Disjoint (range c) (range c')) →
      ∃ (E' : Set X) (l' : List C(unitInterval, X)) (B : C(unitInterval, X) → Band X),
        IsMarked E' l' 0 0 ∧ E' ∪ ⋃ c ∈ T, (B c).carrier = E ∧
        (∀ c ∈ T, (B c).fst = reverseArc c ∧ (B c).snd ∈ l' ∧
          IsMarked (B c).carrier
            [reverseArc (B c).fst, (B c).left, reverseArc (B c).snd, (B c).right] 0 0 ∧
          E' ∩ (B c).carrier = range (B c).snd ∧ Disjoint E' (range c)) ∧
        (∀ c ∈ T, ∀ c' ∈ T, c ≠ c' →
          Disjoint (B c).carrier (B c').carrier ∧ Disjoint (B c).carrier (range c')) ∧
        ∀ d ∈ l, (∀ t ∈ T, Disjoint (range d) (range t)) →
          d ∈ l' ∧ ∀ c ∈ T, Disjoint (B c).carrier (range d) := by
  classical
  induction T with
  | nil =>
    intro E l hE _ _
    exact ⟨E, l, fun c => ⟨∅, c, c, c, c⟩, hE, by simp, by simp, by simp,
      fun d hd _ => ⟨hd, by simp⟩⟩
  | cons c T ih =>
    intro E l hE hT hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨hcT, hpw⟩ := hpw
    obtain ⟨E₁, l₁, b, hE₁, hEb, hEbk, hbfst, hbsnd, hb, hE₁c, hl₁⟩ :=
      hE.exists_trim_of_mem (hT c (by simp))
    have hTl₁ : ∀ t ∈ T, t ∈ l₁ := fun t ht =>
      (hl₁ t (hT t (by simp [ht])) (hcT t ht).symm).1
    obtain ⟨E', l', B, hE', hEB, hB, hBB, hl'⟩ := ih hE₁ hTl₁ hpw
    have hcnot : ∀ t ∈ T, t ≠ c := by
      rintro t ht rfl
      exact Set.disjoint_left.1 (hcT t ht) ⟨0, rfl⟩ ⟨0, rfl⟩
    have hkb : range b.snd ⊆ b.carrier := by
      rw [← range_reverseArc]
      exact hb.subset _ (by simp)
    have hcb : range c ⊆ b.carrier := by
      rw [← range_reverseArc c, ← hbfst, ← range_reverseArc b.fst]
      exact hb.subset _ (by simp)
    have hkT : ∀ t ∈ T, Disjoint (range b.snd) (range t) := fun t ht =>
      ((hl₁ t (hT t (by simp [ht])) (hcT t ht).symm).2).mono_left hkb
    obtain ⟨hkl', hkB⟩ := hl' b.snd hbsnd hkT
    have hBE₁ : ∀ t ∈ T, (B t).carrier ⊆ E₁ := fun t ht => by
      rw [← hEB]
      exact subset_union_of_subset_right (subset_biUnion_of_mem (u := fun c => (B c).carrier) ht) _
    have hE'E₁ : E' ⊆ E₁ := hEB ▸ subset_union_left
    have hBt : ∀ t ∈ T, Function.update B c b t = B t := fun t ht =>
      Function.update_of_ne (hcnot t ht) _ _
    have hBc : Function.update B c b c = b := Function.update_self ..
    have hbB : ∀ t ∈ T, Disjoint b.carrier (B t).carrier := by
      intro t ht
      rw [Set.disjoint_left]
      intro x hxb hxt
      have hxk : x ∈ range b.snd := hEbk ▸ ⟨hBE₁ t ht hxt, hxb⟩
      exact Set.disjoint_left.1 (hkB t ht) hxt hxk
    refine ⟨E', l', Function.update B c b, hE', ?_, ?_, ?_, ?_⟩
    · rw [List.forall_mem_cons] at hT
      have : ⋃ t ∈ c :: T, (Function.update B c b t).carrier =
          b.carrier ∪ ⋃ t ∈ T, (B t).carrier := by
        ext x
        simp only [List.mem_cons, mem_iUnion, exists_prop, mem_union]
        constructor
        · rintro ⟨t, rfl | ht, hx⟩
          · exact Or.inl (hBc ▸ hx)
          · exact Or.inr ⟨t, ht, hBt t ht ▸ hx⟩
        · rintro (hx | ⟨t, ht, hx⟩)
          · exact ⟨c, Or.inl rfl, hBc.symm ▸ hx⟩
          · exact ⟨t, Or.inr ht, (hBt t ht).symm ▸ hx⟩
      rw [this, union_left_comm, hEB, union_comm, hEb]
    · rw [List.forall_mem_cons]
      refine ⟨?_, fun t ht => ?_⟩
      · rw [hBc]
        refine ⟨hbfst, hkl', hb, ?_, hE₁c.mono_left hE'E₁⟩
        refine subset_antisymm (fun x hx => ?_) (subset_inter (hE'.subset _ hkl') hkb)
        exact hEbk ▸ ⟨hE'E₁ hx.1, hx.2⟩
      · rw [hBt t ht]
        exact hB t ht
    · intro t ht t' ht' hne
      rw [List.mem_cons] at ht ht'
      rcases ht with rfl | ht <;> rcases ht' with rfl | ht'
      · exact (hne rfl).elim
      · rw [hBc, hBt t' ht']
        exact ⟨hbB t' ht', (hl₁ t' (hT t' (by simp [ht'])) (hcT t' ht').symm).2⟩
      · rw [hBc, hBt t ht]
        exact ⟨(hbB t ht).symm, (hE₁c.mono_left (hBE₁ t ht))⟩
      · rw [hBt t ht, hBt t' ht']
        exact hBB t ht t' ht' hne
    · intro d hd hdT
      rw [List.forall_mem_cons] at hdT
      obtain ⟨hdl₁, hbd⟩ := hl₁ d hd hdT.1
      obtain ⟨hdl', hBd⟩ := hl' d hdl₁ hdT.2
      refine ⟨hdl', ?_⟩
      rw [List.forall_mem_cons]
      refine ⟨?_, fun t ht => ?_⟩
      · rw [hBc]
        exact hbd
      · rw [hBt t ht]
        exact hBd t ht

/-- **Discs glued along boundary arcs: the count.**  Let `P i` and `Q j` be two finite families
of marked discs in a Hausdorff space, with chains `lP i` and `lQ j`.  Suppose that the `P i` are
pairwise disjoint, the `Q j` are pairwise disjoint, each `P i` meets each `Q j` exactly in the
sides of `Q j` whose reverse is a side of `P i`, and no two cyclically consecutive sides of a
`Q j` are both reverses of sides of discs of the first family.  If the union of all the discs is
connected, it is a compact orientable surface of some genus `g` with `n` boundary circles, and
`2 g + n + #discs = #common sides + 2`. -/
theorem exists_isOfType_iUnion_discs [T2Space X] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → Set X) (lP : ι → List C(unitInterval, X)) (Q : κ → Set X)
    (lQ : κ → List C(unitInterval, X)) (hP : ∀ i, IsMarked (P i) (lP i) 0 0)
    (hQ : ∀ j, IsMarked (Q j) (lQ j) 0 0) (hPP : Pairwise fun i i' => Disjoint (P i) (P i'))
    (hQQ : Pairwise fun j j' => Disjoint (Q j) (Q j'))
    (hPQ : ∀ i j, P i ∩ Q j = ⋃ c ∈ {c | c ∈ lQ j ∧ reverseArc c ∈ lP i}, range c)
    (hadj : ∀ (j : κ) (a : ℕ) (ha : a < (lQ j).length),
      ¬ ((∃ i, reverseArc ((lQ j)[a]) ∈ lP i) ∧
        ∃ i, reverseArc ((lQ j)[(a + 1) % (lQ j).length]'(Nat.mod_lt _ (by omega))) ∈ lP i))
    (hconn : IsConnected ((⋃ i, P i) ∪ ⋃ j, Q j)) :
    ∃ g n : ℕ, IsOfType ↥((⋃ i, P i) ∪ ⋃ j, Q j) g n 0 ∧
      2 * g + n + Fintype.card ι + Fintype.card κ =
        (∑ j, {c | c ∈ lQ j ∧ ∃ i, reverseArc c ∈ lP i}.ncard) + 2 := by
  classical
  -- the common sides of `Q j`
  set T : κ → List C(unitInterval, X) := fun j =>
    (lQ j).filter fun c => ∃ i, reverseArc c ∈ lP i with hTdef
  have hTmem : ∀ j c, c ∈ T j ↔ c ∈ lQ j ∧ ∃ i, reverseArc c ∈ lP i := fun j c => by
    simp [hTdef]
  have hTnd : ∀ j, (T j).Nodup := fun j => ((hQ j).isClosedChain.nodup).filter _
  have hTpw : ∀ j, (T j).Pairwise
      fun c c' : C(unitInterval, X) => Disjoint (range c) (range c') := by
    intro j
    refine (hTnd j).pairwise_of_forall_ne fun c hc c' hc' hne => ?_
    rw [hTmem] at hc hc'
    rw [Set.disjoint_left]
    rintro x ⟨s, rfl⟩ ⟨t, ht⟩
    obtain ⟨hcl, hci⟩ := hc
    obtain ⟨hcl', hci'⟩ := hc'
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hcl
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hcl'
    have hab : a ≠ b := fun h => hne (by subst h; rfl)
    rcases (hQ j).isClosedChain.separated a b ha hb s t hab ht.symm with
      ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
    · exact hadj j a ha ⟨hci, hci'⟩
    · exact hadj j b hb ⟨hci', hci⟩
  -- the strips are cut off
  choose E' l' B hE' hEB hB hBB hl' using fun j =>
    (hQ j).exists_trim_list (T j) (fun c hc => ((hTmem j c).1 hc).1) (hTpw j)
  set Ds : List (Set X × List C(unitInterval, X)) :=
    (Finset.univ.toList.map fun i => (P i, lP i)) ++
      (Finset.univ.toList.map fun j => (E' j, l' j)) with hDs
  set bs : List (Band X) :=
    (Finset.univ : Finset κ).toList.flatMap fun j => (T j).map (B j) with hbs
  have hDmem : ∀ D, D ∈ Ds ↔ (∃ i, D = (P i, lP i)) ∨ ∃ j, D = (E' j, l' j) := by
    intro D
    simp [hDs, eq_comm]
  have hbmem : ∀ b, b ∈ bs ↔ ∃ j, ∃ c ∈ T j, B j c = b := by
    intro b
    simp [hbs]
  have hE'Q : ∀ j, E' j ⊆ Q j := fun j => (hEB j) ▸ subset_union_left
  have hBQ : ∀ j, ∀ c ∈ T j, (B j c).carrier ⊆ Q j := fun j c hc => by
    rw [← hEB j]
    exact subset_union_of_subset_right
      (subset_biUnion_of_mem (u := fun c => (B j c).carrier) hc) _
  have hU : ⋃ D ∈ Ds, D.1 = (⋃ i, P i) ∪ ⋃ j, E' j := by
    ext x
    simp only [mem_iUnion, exists_prop, hDmem, mem_union]
    constructor
    · rintro ⟨D, ⟨i, rfl⟩ | ⟨j, rfl⟩, hx⟩
      · exact Or.inl ⟨i, hx⟩
      · exact Or.inr ⟨j, hx⟩
    · rintro (⟨i, hx⟩ | ⟨j, hx⟩)
      · exact ⟨_, Or.inl ⟨i, rfl⟩, hx⟩
      · exact ⟨_, Or.inr ⟨j, rfl⟩, hx⟩
  have hV : ⋃ b ∈ bs, b.carrier = ⋃ j, ⋃ c ∈ T j, (B j c).carrier := by
    ext x
    simp only [mem_iUnion, exists_prop, hbmem]
    constructor
    · rintro ⟨b, ⟨j, c, hc, rfl⟩, hx⟩
      exact ⟨j, c, hc, hx⟩
    · rintro ⟨j, c, hc, hx⟩
      exact ⟨_, ⟨j, c, hc, rfl⟩, hx⟩
  have hUV : (⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ bs, b.carrier = (⋃ i, P i) ∪ ⋃ j, Q j := by
    rw [hU, hV, union_assoc, ← iUnion_union_distrib]
    exact congrArg _ (iUnion_congr hEB)
  have hne : Ds ≠ [] := by
    obtain ⟨x, hx | hx⟩ := hconn.nonempty
    · obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact List.ne_nil_of_mem ((hDmem _).2 (Or.inl ⟨i, rfl⟩))
    · obtain ⟨j, -⟩ := mem_iUnion.1 hx
      exact List.ne_nil_of_mem ((hDmem _).2 (Or.inr ⟨j, rfl⟩))
  have hDsM : ∀ D ∈ Ds, IsMarked D.1 D.2 0 0 := by
    intro D hD
    rcases (hDmem D).1 hD with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hP i
    · exact hE' j
  have hPE : ∀ i j, Disjoint (P i) (E' j) := by
    intro i j
    rw [Set.disjoint_left]
    intro x hxP hxE
    have hx : x ∈ P i ∩ Q j := ⟨hxP, hE'Q j hxE⟩
    rw [hPQ] at hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨c, ⟨hc, hci⟩, hxc⟩ := hx
    exact Set.disjoint_left.1 (hB j c ((hTmem j c).2 ⟨hc, i, hci⟩)).2.2.2.2 hxE hxc
  have hDD : Ds.Pairwise fun D D' => Disjoint D.1 D'.1 := by
    rw [hDs, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (Finset.nodup_toList _).pairwise_of_forall_ne fun i _ i' _ h => hPP h
    · rw [List.pairwise_map]
      exact (Finset.nodup_toList _).pairwise_of_forall_ne fun j _ j' _ h =>
        (hQQ h).mono (hE'Q j) (hE'Q j')
    · intro D hD D' hD'
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hD hD'
      obtain ⟨i, rfl⟩ := hD
      obtain ⟨j, rfl⟩ := hD'
      exact hPE i j
  have hbb : bs.Pairwise fun b b' => Disjoint b.carrier b'.carrier := by
    rw [hbs, List.pairwise_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (hTnd j).pairwise_of_forall_ne fun c hc c' hc' h => (hBB j c hc c' hc' h).1
    · refine (Finset.nodup_toList _).pairwise_of_forall_ne fun j _ j' _ h b hb b' hb' => ?_
      simp only [List.mem_map] at hb hb'
      obtain ⟨c, hc, rfl⟩ := hb
      obtain ⟨c', hc', rfl⟩ := hb'
      exact (hQQ h).mono (hBQ j c hc) (hBQ j' c' hc')
  have hon : ∀ b ∈ bs, b.IsOn (⋃ D ∈ Ds, D.1) ((Ds.map Prod.snd).flatten) := by
    intro b hb
    obtain ⟨j, c, hc, rfl⟩ := (hbmem b).1 hb
    obtain ⟨hfst, hsnd, hmk, hEk, -⟩ := hB j c hc
    obtain ⟨-, i, hci⟩ := (hTmem j c).1 hc
    have hcB : range c ⊆ (B j c).carrier := by
      rw [← range_reverseArc c, ← hfst, ← range_reverseArc (B j c).fst]
      exact hmk.subset _ (by simp)
    refine ⟨?_, ?_, hmk, ?_⟩
    · rw [List.mem_flatten]
      exact ⟨lP i, List.mem_map.2 ⟨(P i, lP i), (hDmem _).2 (Or.inl ⟨i, rfl⟩), rfl⟩,
        hfst ▸ hci⟩
    · rw [List.mem_flatten]
      exact ⟨l' j, List.mem_map.2 ⟨(E' j, l' j), (hDmem _).2 (Or.inr ⟨j, rfl⟩), rfl⟩, hsnd⟩
    · rw [hU, hfst, range_reverseArc]
      ext x
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · obtain ⟨i', hxi'⟩ := mem_iUnion.1 hx
          have hx' : x ∈ P i' ∩ Q j := ⟨hxi', hBQ j c hc hxB⟩
          rw [hPQ] at hx'
          simp only [mem_iUnion, exists_prop] at hx'
          obtain ⟨c', ⟨hc', hci'⟩, hxc'⟩ := hx'
          by_cases hcc : c = c'
          · exact Or.inl (hcc ▸ hxc')
          · exact (Set.disjoint_left.1
              (hBB j c hc c' ((hTmem j c').2 ⟨hc', i', hci'⟩) hcc).2 hxB hxc').elim
        · obtain ⟨j', hxj'⟩ := mem_iUnion.1 hx
          by_cases hjj : j' = j
          · subst hjj
            exact Or.inr (hEk ▸ ⟨hxj', hxB⟩)
          · exact (Set.disjoint_left.1 (hQQ hjj) (hE'Q j' hxj') (hBQ j c hc hxB)).elim
      · rintro (hx | hx)
        · refine ⟨Or.inl (mem_iUnion.2 ⟨i, (hP i).subset _ hci ?_⟩), hcB hx⟩
          rwa [range_reverseArc]
        · have hx' : x ∈ E' j ∩ (B j c).carrier := hEk.symm ▸ hx
          exact ⟨Or.inr (mem_iUnion.2 ⟨j, hx'.1⟩), hx'.2⟩
  have hDlen : Ds.length = Fintype.card ι + Fintype.card κ := by
    simp [hDs]
  have hblen : bs.length = ∑ j, {c | c ∈ lQ j ∧ ∃ i, reverseArc c ∈ lP i}.ncard := by
    rw [hbs, List.length_flatMap]
    simp only [List.length_map]
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hset : {c | c ∈ lQ j ∧ ∃ i, reverseArc c ∈ lP i} = ↑(T j).toFinset := by
      ext c
      simp [hTmem]
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hTnd j)]
  obtain ⟨g, n, hgn, hcount⟩ := exists_isOfType_union_discs_bands Ds hne hDsM hDD bs hon hbb
    (hUV ▸ hconn.isPreconnected)
  refine ⟨g, n, hUV ▸ hgn, ?_⟩
  rw [← hblen, ← hcount, hDlen]
  ring

end Surface
