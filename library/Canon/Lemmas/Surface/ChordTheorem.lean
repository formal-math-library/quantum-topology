/-
Bands attached to one boundary circle of a surface of finite type: the count.
-/
import Canon.Lemmas.Surface.CrossedBands

/-!
# Bands on one boundary circle

Let `A` be a marked piece of type `(g, n + 1, 0)` and let `k` pairwise disjoint bands be attached
to the marked boundary circle, each along two sides of its chain.  This file contains one lemma.

* `Surface.IsMarked.exists_isOfType_union_bands`: the union has type `(g + h, n + m, 0)` for
  some `h` and `m` with `2 h + m = k + 1`.

The proof is an induction on `k`.  If some band is crossed by another one (their attaching sides
alternate along the chain), the two bands are attached together and add a handle
(`Surface.IsMarked.union_crossed_bands`); all other bands are attached to the new marked circle.
Otherwise a band is attached alone and splits the marked circle into two circles
(`Surface.IsMarked.union_band`), and each other band is attached to one of the two; the two
families are treated one after the other, the second circle staying a boundary circle because
the bands of the first family are closed and do not meet it (`Surface.isPlanarAt_union_iff`).
-/

open Set Function

noncomputable section

namespace Surface

/-! ### Unions over the members of a list -/

section List

variable {α β : Type*}

/-- The union over the members of a list with one more member in front. -/
private theorem biUnion_mem_cons (f : α → Set β) (a : α) (l : List α) :
    ⋃ x ∈ a :: l, f x = f a ∪ ⋃ x ∈ l, f x := by
  simp only [List.mem_cons, iUnion_iUnion_eq_or_left]

/-- The union over the members of a concatenation of two lists. -/
private theorem biUnion_mem_append (f : α → Set β) (l₁ l₂ : List α) :
    ⋃ x ∈ l₁ ++ l₂, f x = (⋃ x ∈ l₁, f x) ∪ ⋃ x ∈ l₂, f x := by
  simp only [List.mem_append, iUnion_or, iUnion_union_distrib]

/-- The union over the members of a list, split by a test. -/
private theorem biUnion_mem_filter (f : α → Set β) (p : α → Bool) (l : List α) :
    ⋃ x ∈ l, f x = (⋃ x ∈ l.filter p, f x) ∪ ⋃ x ∈ l.filter (!p ·), f x := by
  ext y
  simp only [mem_iUnion, mem_union, List.mem_filter, exists_prop]
  constructor
  · rintro ⟨x, hx, hy⟩
    by_cases hp : p x = true
    · exact Or.inl ⟨x, ⟨hx, hp⟩, hy⟩
    · exact Or.inr ⟨x, ⟨hx, by simpa using hp⟩, hy⟩
  · rintro (⟨x, ⟨hx, -⟩, hy⟩ | ⟨x, ⟨hx, -⟩, hy⟩) <;> exact ⟨x, hx, hy⟩

/-- A list with two different members can be rotated so that it begins with the first of them;
the second one then cuts the rest in two parts. -/
private theorem exists_rotate_eq_cons_append {l : List α} {c c' : α} (hc : c ∈ l)
    (hc' : c' ∈ l) (hne : c ≠ c') :
    ∃ (i : ℕ) (P₁ P₂ : List α), l.rotate i = c :: (P₁ ++ c' :: P₂) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have h₁ : l.rotate i = l[i] :: (l.drop (i + 1) ++ l.take i) := by
    rw [List.rotate_eq_drop_append_take hi.le, List.drop_eq_getElem_cons hi, List.cons_append]
  have h₂ : c' ∈ l.drop (i + 1) ++ l.take i := by
    have h₃ : c' ∈ l.rotate i := List.mem_rotate.2 hc'
    rw [h₁, List.mem_cons] at h₃
    exact h₃.resolve_left fun h => hne h.symm
  obtain ⟨P₁, P₂, h₄⟩ := List.append_of_mem h₂
  exact ⟨i, P₁, P₂, by rw [h₁, h₄]⟩

end List

variable {X : Type*} [TopologicalSpace X]

/-! ### Bands attached to a piece -/

/-- The two attaching arcs of an attached band are different. -/
private theorem Band.IsOn.fst_ne_snd {b : Band X} {U : Set X} {L : List C(unitInterval, X)}
    (h : b.IsOn U L) : b.fst ≠ b.snd := by
  intro he
  have hn := h.2.2.1.isClosedChain.nodup
  rw [he] at hn
  simp at hn

/-- The attaching arcs of an attached band lie in the band. -/
private theorem Band.IsOn.range_subset {b : Band X} {U : Set X} {L : List C(unitInterval, X)}
    (h : b.IsOn U L) {c : C(unitInterval, X)} (hc : c = b.fst ∨ c = b.snd) :
    range c ⊆ b.carrier := by
  rcases hc with rfl | rfl
  · rw [← range_reverseArc]
    exact h.2.2.1.subset _ (by simp)
  · rw [← range_reverseArc]
    exact h.2.2.1.subset _ (by simp)

/-- Two disjoint attached bands have no attaching arc in common. -/
private theorem Band.IsOn.ne_of_disjoint {b b' : Band X} {U U' : Set X}
    {L L' : List C(unitInterval, X)} (h : b.IsOn U L) (h' : b'.IsOn U' L')
    (hd : Disjoint b.carrier b'.carrier) {c c' : C(unitInterval, X)}
    (hc : c = b.fst ∨ c = b.snd) (hc' : c' = b'.fst ∨ c' = b'.snd) : c ≠ c' := by
  rintro rfl
  exact disjoint_left.1 hd (h.range_subset hc (mem_range_self 0))
    (h'.range_subset hc' (mem_range_self 0))

/-- An attached band is attached along any list that contains its two attaching arcs. -/
private theorem Band.IsOn.of_mem {b : Band X} {U : Set X} {L L' : List C(unitInterval, X)}
    (h : b.IsOn U L) (h₁ : b.fst ∈ L') (h₂ : b.snd ∈ L') : b.IsOn U L' :=
  ⟨h₁, h₂, h.2.2.1, h.2.2.2⟩

/-- A band attached to a set is attached to the union of that set with a set that does not meet
the band. -/
private theorem Band.IsOn.union {b : Band X} {U V : Set X} {L : List C(unitInterval, X)}
    (h : b.IsOn U L) (hV : Disjoint V b.carrier) : b.IsOn (U ∪ V) L :=
  ⟨h.1, h.2.1, h.2.2.1, by rw [union_inter_distrib_right, h.2.2.2, hV.inter_eq, union_empty]⟩

/-! ### The count -/

/-- The induction behind `Surface.IsMarked.exists_isOfType_union_bands`, on the number `k` of
bands. -/
private theorem IsMarked.exists_isOfType_union_bands_aux [T2Space X] (k : ℕ) :
    ∀ {A : Set X} {l : List C(unitInterval, X)} {g n : ℕ}, IsMarked A l g n →
      ∀ bs : List (Band X), bs.length = k → (∀ b ∈ bs, b.IsOn A l) →
        (bs.Pairwise fun b b' => Disjoint b.carrier b'.carrier) →
        ∃ h m : ℕ, IsOfType ↥(A ∪ ⋃ b ∈ bs, b.carrier) (g + h) (n + m) 0 ∧
          2 * h + m = bs.length + 1 := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A l g n hA bs hk hon hdisj
    have : Std.Symm fun b b' : Band X => Disjoint b.carrier b'.carrier :=
      ⟨fun _ _ h => h.symm⟩
    cases bs with
    | nil =>
      refine ⟨0, 1, ?_, rfl⟩
      have he : A ∪ ⋃ b ∈ ([] : List (Band X)), b.carrier = A := by simp
      rw [he]
      exact hA.isOfType
    | cons b rest =>
      have hb : b.IsOn A l := hon b List.mem_cons_self
      rw [List.pairwise_cons] at hdisj
      obtain ⟨hdb, hdrest⟩ := hdisj
      -- rotate the chain so that it begins with the first side of `b`
      obtain ⟨i, P₁, P₂, hrot⟩ := exists_rotate_eq_cons_append hb.1 hb.2.1 hb.fst_ne_snd
      have hA' : IsMarked A (b.fst :: (P₁ ++ b.snd :: P₂)) g n := hrot ▸ hA.rotate i
      have hmem : ∀ {c : C(unitInterval, X)}, c ∈ l →
          c = b.fst ∨ c ∈ P₁ ∨ c = b.snd ∨ c ∈ P₂ := by
        intro c hc
        have hc' : c ∈ l.rotate i := List.mem_rotate.2 hc
        rw [hrot] at hc'
        simpa using hc'
      -- the sides of the other bands lie in the two parts of the chain
      have hside : ∀ x ∈ rest, ∀ {c : C(unitInterval, X)}, c = x.fst ∨ c = x.snd →
          c ∈ P₁ ∨ c ∈ P₂ := by
        intro x hx c hc
        have hxon := hon x (List.mem_cons_of_mem _ hx)
        have hcl : c ∈ l := by
          rcases hc with rfl | rfl
          · exact hxon.1
          · exact hxon.2.1
        rcases hmem hcl with h | h | h | h
        · exact absurd h.symm (hb.ne_of_disjoint hxon (hdb x hx) (Or.inl rfl) hc)
        · exact Or.inl h
        · exact absurd h.symm (hb.ne_of_disjoint hxon (hdb x hx) (Or.inr rfl) hc)
        · exact Or.inr h
      by_cases hx : ∃ b' ∈ rest, (b'.fst ∈ P₁ ∧ b'.snd ∈ P₂) ∨ (b'.fst ∈ P₂ ∧ b'.snd ∈ P₁)
      · -- a band crosses `b`: the two bands add a handle
        obtain ⟨b', hb'mem, hcr⟩ := hx
        have hb'on := hon b' (List.mem_cons_of_mem _ hb'mem)
        obtain ⟨b₂, hcar, hb₂, h₁, h₂⟩ : ∃ b₂ : Band X, b₂.carrier = b'.carrier ∧
            b₂.IsOn A l ∧ b₂.fst ∈ P₁ ∧ b₂.snd ∈ P₂ := by
          rcases hcr with h | h
          · exact ⟨b', rfl, hb'on, h.1, h.2⟩
          · exact ⟨b'.swap, rfl, hb'on.swap, h.2, h.1⟩
        obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem h₁
        obtain ⟨Q₃, Q₄, rfl⟩ := List.append_of_mem h₂
        obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hb'mem
        have hA'' : IsMarked A
            (b.fst :: Q₁ ++ b₂.fst :: Q₂ ++ b.snd :: Q₃ ++ b₂.snd :: Q₄) g n := by
          have he : b.fst :: Q₁ ++ b₂.fst :: Q₂ ++ b.snd :: Q₃ ++ b₂.snd :: Q₄ =
              b.fst :: (Q₁ ++ b₂.fst :: Q₂ ++ b.snd :: (Q₃ ++ b₂.snd :: Q₄)) := by simp
          rw [he]
          exact hA'
        have hbb₂ : Disjoint b.carrier b₂.carrier := hcar ▸ hdb b' hb'mem
        have hnew := hA''.union_crossed_bands hb.2.2.1 hb₂.2.2.1 hb.2.2.2 hb₂.2.2.2 hbb₂
        rw [List.pairwise_append, List.pairwise_cons] at hdrest
        obtain ⟨hp₁, ⟨hb'r₂, hp₂⟩, hr₁⟩ := hdrest
        have hrest_sub : ∀ x ∈ r₁ ++ r₂, x ∈ r₁ ++ b' :: r₂ := by
          intro x hx
          rw [List.mem_append] at hx ⊢
          exact hx.imp id (List.mem_cons_of_mem _)
        have hdb' : ∀ x ∈ r₁ ++ r₂, Disjoint b₂.carrier x.carrier := by
          intro x hx
          rw [hcar]
          rcases List.mem_append.1 hx with h | h
          · exact (hr₁ x h b' List.mem_cons_self).symm
          · exact hb'r₂ x h
        have hon' : ∀ x ∈ r₁ ++ r₂, x.IsOn (A ∪ b.carrier ∪ b₂.carrier)
            (Q₁ ++ b₂.left :: Q₄ ++ b.left :: Q₃ ++ b₂.right :: Q₂ ++ [b.right]) := by
          intro x hx
          have hxr := hrest_sub x hx
          have hxon := hon x (List.mem_cons_of_mem _ hxr)
          have key : ∀ {c : C(unitInterval, X)}, c = x.fst ∨ c = x.snd →
              c ∈ Q₁ ++ b₂.left :: Q₄ ++ b.left :: Q₃ ++ b₂.right :: Q₂ ++ [b.right] := by
            intro c hc
            have hne₁ : c ≠ b₂.fst :=
              fun h => hb₂.ne_of_disjoint hxon (hdb' x hx) (Or.inl rfl) hc h.symm
            have hne₂ : c ≠ b₂.snd :=
              fun h => hb₂.ne_of_disjoint hxon (hdb' x hx) (Or.inr rfl) hc h.symm
            have hs := hside x hxr hc
            simp only [List.mem_append, List.mem_cons] at hs ⊢
            tauto
          exact ((hxon.union (hdb x hxr)).union (hdb' x hx)).of_mem (key (Or.inl rfl))
            (key (Or.inr rfl))
        have hpair' : (r₁ ++ r₂).Pairwise fun b b' => Disjoint b.carrier b'.carrier := by
          rw [List.pairwise_append]
          exact ⟨hp₁, hp₂, fun x hx y hy => hr₁ x hx y (List.mem_cons_of_mem _ hy)⟩
        have hlen : (r₁ ++ r₂).length < k := by
          simp only [List.length_cons, List.length_append] at hk ⊢
          omega
        obtain ⟨h', m', hT, hcount⟩ := ih _ hlen hnew (r₁ ++ r₂) rfl hon' hpair'
        refine ⟨h' + 1, m', ?_, ?_⟩
        · have he : A ∪ ⋃ x ∈ b :: (r₁ ++ b' :: r₂), x.carrier =
              A ∪ b.carrier ∪ b₂.carrier ∪ ⋃ x ∈ r₁ ++ r₂, x.carrier := by
            rw [biUnion_mem_cons, biUnion_mem_append, biUnion_mem_cons, biUnion_mem_append,
              hcar]
            ac_rfl
          rw [he, show g + (h' + 1) = g + 1 + h' by omega]
          exact hT
        · simp only [List.length_cons, List.length_append] at hcount ⊢
          omega
      · -- no band crosses `b`: the band splits the circle, and the other bands with it
        obtain ⟨hM₁, hM₂, hdj⟩ := hA'.union_band hb.2.2.1 hb.2.2.2
        have hnc : ∀ x ∈ rest, (x.fst ∈ P₁ ∧ x.snd ∈ P₁) ∨ (x.fst ∉ P₁ ∧ x.fst ∈ P₂ ∧
            x.snd ∈ P₂) := by
          intro x hxr
          have h₁ := hside x hxr (Or.inl rfl)
          have h₂ := hside x hxr (Or.inr rfl)
          have h₃ : ¬((x.fst ∈ P₁ ∧ x.snd ∈ P₂) ∨ (x.fst ∈ P₂ ∧ x.snd ∈ P₁)) :=
            fun h => hx ⟨x, hxr, h⟩
          have hnd := hA'.isClosedChain.nodup
          have h₄ : x.fst ∈ P₁ → x.fst ∉ P₂ := by
            intro h h'
            rw [List.nodup_cons, List.nodup_append] at hnd
            exact hnd.2.2.2 _ h _ (List.mem_cons_of_mem _ h') rfl
          tauto
        set R₁ := rest.filter fun x => decide (x.fst ∈ P₁) with hR₁
        set R₂ := rest.filter fun x => !decide (x.fst ∈ P₁) with hR₂
        have hR₁mem : ∀ x ∈ R₁, x ∈ rest ∧ x.fst ∈ P₁ ∧ x.snd ∈ P₁ := by
          intro x hxR
          rw [hR₁, List.mem_filter, decide_eq_true_eq] at hxR
          rcases hnc x hxR.1 with h | h
          · exact ⟨hxR.1, h⟩
          · exact absurd hxR.2 h.1
        have hR₂mem : ∀ x ∈ R₂, x ∈ rest ∧ x.fst ∉ P₁ ∧ x.fst ∈ P₂ ∧ x.snd ∈ P₂ := by
          intro x hxR
          rw [hR₂, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hxR
          rcases hnc x hxR.1 with h | h
          · exact absurd h.1 hxR.2
          · exact ⟨hxR.1, h⟩
        have hlenR : rest.length = R₁.length + R₂.length :=
          List.length_eq_length_filter_add _
        -- the bands on the first circle
        have hon₁ : ∀ x ∈ R₁, x.IsOn (A ∪ b.carrier) (P₁ ++ [b.right]) := by
          intro x hxR
          obtain ⟨hxr, hx₁, hx₂⟩ := hR₁mem x hxR
          exact ((hon x (List.mem_cons_of_mem _ hxr)).union (hdb x hxr)).of_mem
            (List.mem_append_left _ hx₁) (List.mem_append_left _ hx₂)
        have hpair₁ : R₁.Pairwise fun b b' => Disjoint b.carrier b'.carrier :=
          hdrest.sublist List.filter_sublist
        have hlen₁ : R₁.length < k := by
          simp only [List.length_cons] at hk
          omega
        obtain ⟨h₁, m₁, hT₁, hc₁⟩ := ih _ hlen₁ hM₁ R₁ rfl hon₁ hpair₁
        -- the second circle is still a boundary circle
        have hcl : IsClosed (⋃ y ∈ R₁, y.carrier) :=
          (List.finite_toSet R₁).isClosed_biUnion fun y hy =>
            (hon₁ y hy).2.2.1.isCompact.isClosed
        have hA₁ : IsMarked (A ∪ b.carrier ∪ ⋃ y ∈ R₁, y.carrier) (P₂ ++ [b.left]) (g + h₁)
            (n + m₁) := by
          refine ⟨?_, hM₂.isClosedChain, fun c hc => (hM₂.subset c hc).trans subset_union_left,
            ?_⟩
          · rw [show n + m₁ + 1 = n + 1 + m₁ by omega]
            exact hT₁
          · intro a ha hpl
            have hmem₂ : ∀ c ∈ P₂ ++ [b.left], range c ⊆ A ∪ b.carrier := hM₂.subset
            have haAB : (a : X) ∈ A ∪ b.carrier := by
              simp only [mem_iUnion, exists_prop] at ha
              obtain ⟨c, hc, hac⟩ := ha
              exact hmem₂ c hc hac
            have haR : (a : X) ∉ ⋃ y ∈ R₁, y.carrier := by
              intro hmemR
              simp only [mem_iUnion, exists_prop] at hmemR
              obtain ⟨y, hy, hay⟩ := hmemR
              obtain ⟨-, hy₁, hy₂⟩ := hR₁mem y hy
              have h₃ : (a : X) ∈ range y.fst ∪ range y.snd := by
                rw [← (hon₁ y hy).2.2.2]
                exact ⟨haAB, hay⟩
              have h₄ : (a : X) ∈ ⋃ d ∈ P₁ ++ [b.right], range d := by
                simp only [mem_iUnion, exists_prop]
                rcases h₃ with h | h
                · exact ⟨y.fst, List.mem_append_left _ hy₁, h⟩
                · exact ⟨y.snd, List.mem_append_left _ hy₂, h⟩
              exact disjoint_left.1 hdj h₄ ha
            have hpl' : IsPlanarAt (⟨(a : X), Or.inl haAB⟩ :
                ↥(A ∪ b.carrier ∪ ⋃ y ∈ R₁, y.carrier)) := hpl
            exact hM₂.not_isPlanarAt ⟨(a : X), haAB⟩ ha
              ((isPlanarAt_union_iff hcl haAB haR).1 hpl')
        -- the bands on the second circle
        have hon₂ : ∀ x ∈ R₂, x.IsOn (A ∪ b.carrier ∪ ⋃ y ∈ R₁, y.carrier)
            (P₂ ++ [b.left]) := by
          intro x hxR
          obtain ⟨hxr, hx₀, hx₁, hx₂⟩ := hR₂mem x hxR
          have hd : Disjoint (⋃ y ∈ R₁, y.carrier) x.carrier := by
            simp only [disjoint_iUnion_left]
            intro y hy
            obtain ⟨hyr, hy₁, -⟩ := hR₁mem y hy
            exact hdrest.forall hyr hxr fun h => hx₀ (h ▸ hy₁)
          exact (((hon x (List.mem_cons_of_mem _ hxr)).union (hdb x hxr)).union hd).of_mem
            (List.mem_append_left _ hx₁) (List.mem_append_left _ hx₂)
        have hpair₂ : R₂.Pairwise fun b b' => Disjoint b.carrier b'.carrier :=
          hdrest.sublist List.filter_sublist
        have hlen₂ : R₂.length < k := by
          simp only [List.length_cons] at hk
          omega
        obtain ⟨h₂, m₂, hT₂, hc₂⟩ := ih _ hlen₂ hA₁ R₂ rfl hon₂ hpair₂
        refine ⟨h₁ + h₂, m₁ + m₂, ?_, ?_⟩
        · have he : A ∪ ⋃ x ∈ b :: rest, x.carrier =
              A ∪ b.carrier ∪ (⋃ y ∈ R₁, y.carrier) ∪ ⋃ x ∈ R₂, x.carrier := by
            rw [biUnion_mem_cons,
              biUnion_mem_filter (fun x : Band X => x.carrier) (fun x => decide (x.fst ∈ P₁))
                rest]
            simp only [union_assoc]
            rfl
          rw [he, show g + (h₁ + h₂) = g + h₁ + h₂ by omega,
            show n + (m₁ + m₂) = n + m₁ + m₂ by omega]
          exact hT₂
        · simp only [List.length_cons]
          omega

/-- **Bands on one boundary circle.**  Let `A` be a marked piece of type `(g, n + 1, 0)` with
chain `l`, in a Hausdorff space, and let `bs` be a list of pairwise disjoint bands attached to
`A` along sides of `l`.  Then the union of `A` and the bands has type `(g + h, n + m, 0)` with
`2 h + m` equal to the number of bands plus one. -/
theorem IsMarked.exists_isOfType_union_bands [T2Space X] {A : Set X}
    {l : List C(unitInterval, X)} {g n : ℕ} (hA : IsMarked A l g n) (bs : List (Band X))
    (hon : ∀ b ∈ bs, b.IsOn A l)
    (hdisj : bs.Pairwise fun b b' => Disjoint b.carrier b'.carrier) :
    ∃ h m : ℕ, IsOfType ↥(A ∪ ⋃ b ∈ bs, b.carrier) (g + h) (n + m) 0 ∧
      2 * h + m = bs.length + 1 :=
  IsMarked.exists_isOfType_union_bands_aux bs.length hA bs rfl hon hdisj

end Surface
