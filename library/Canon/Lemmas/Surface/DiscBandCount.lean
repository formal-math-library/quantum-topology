/-
Surfaces made of discs and bands: genus and boundary circles from the count.
-/
import Canon.Lemmas.Surface.ChordTheorem
import Canon.Lemmas.Surface.UnionDisc

/-!
# Discs and bands

A surface made of finitely many pairwise disjoint discs and finitely many pairwise disjoint
bands, each band attached along two of the sides into which the boundary circles of the discs
are cut, in the direction opposite to the direction of the circles, is orientable; if it is
connected, its genus `g` and its number `n` of boundary circles satisfy
`2 g + n + #discs = #bands + 2` (its Euler characteristic is `#discs - #bands`).  This is the
count behind Seifert's algorithm.

* `Surface.IsMarked.exists_isOfType_union_discs_bands`: the same with a marked piece of any type
  as one of the pieces.
* `Surface.exists_isOfType_union_discs_bands`: discs and bands.

The proof: by connectedness some band joins the root piece to one of the discs
(`Surface.IsMarked.exists_band_joining`); the band and the disc are attached to the root one
after the other, each along one arc (`Surface.IsMarked.union_disc`), which does not change the
type (`Surface.IsMarked.exists_union_disc_band`).  When no disc is left, all remaining bands are
attached to the marked circle of the root (`Surface.IsMarked.exists_isOfType_union_bands`).
-/

open Set Function

noncomputable section

namespace Surface

/-- The union of a family of sets over a list with one more member is the union of the set of
that member and the union over the list without it. -/
theorem biUnion_append_cons {α β : Type*} (f : α → Set β) (l₁ l₂ : List α) (a : α) :
    ⋃ x ∈ l₁ ++ a :: l₂, f x = f a ∪ ⋃ x ∈ l₁ ++ l₂, f x := by
  ext y
  simp only [mem_iUnion, mem_union, List.mem_append, List.mem_cons, exists_prop]
  constructor
  · rintro ⟨x, (hx | rfl | hx), hy⟩
    · exact Or.inr ⟨x, Or.inl hx, hy⟩
    · exact Or.inl hy
    · exact Or.inr ⟨x, Or.inr hx, hy⟩
  · rintro (hy | ⟨x, (hx | hx), hy⟩)
    · exact ⟨a, Or.inr (Or.inl rfl), hy⟩
    · exact ⟨x, Or.inl hx, hy⟩
    · exact ⟨x, Or.inr (Or.inr hx), hy⟩

variable {X : Type*} [TopologicalSpace X]

/-- A marked piece is not empty: it contains the arcs of its chain. -/
theorem IsMarked.nonempty {A : Set X} {l : List C(unitInterval, X)} {g n : ℕ}
    (hA : IsMarked A l g n) : A.Nonempty := by
  obtain ⟨c, hc⟩ : ∃ c, c ∈ l := by
    have h2 := hA.isClosedChain.two_le
    cases l with
    | nil => simp at h2
    | cons c _ => exact ⟨c, List.mem_cons_self⟩
  exact ⟨c 0, hA.subset c hc (mem_range_self 0)⟩

/-- The first attaching arc of an attached band lies in the band. -/
theorem Band.IsOn.range_fst_subset {b : Band X} {U : Set X} {L : List C(unitInterval, X)}
    (h : b.IsOn U L) : range b.fst ⊆ b.carrier := by
  have := h.2.2.1.subset (reverseArc b.fst) (by simp)
  rwa [range_reverseArc] at this

/-- The second attaching arc of an attached band lies in the band. -/
theorem Band.IsOn.range_snd_subset {b : Band X} {U : Set X} {L : List C(unitInterval, X)}
    (h : b.IsOn U L) : range b.snd ⊆ b.carrier := by
  have := h.2.2.1.subset (reverseArc b.snd) (by simp)
  rwa [range_reverseArc] at this

/-- An arc of the concatenated chains of a list of pieces is an arc of the chain of one of the
pieces. -/
theorem mem_flatten_map_snd {Ds : List (Set X × List C(unitInterval, X))}
    {c : C(unitInterval, X)} : c ∈ (Ds.map Prod.snd).flatten ↔ ∃ D ∈ Ds, c ∈ D.2 := by
  constructor
  · intro h
    obtain ⟨l', hl', hc⟩ := List.mem_flatten.1 h
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hl'
    exact ⟨D, hD, hc⟩
  · rintro ⟨D, hD, hc⟩
    exact List.mem_flatten.2 ⟨D.2, List.mem_map.2 ⟨D, hD, rfl⟩, hc⟩

/-- **A band joins the root to a disc.**  Let `A` be a marked piece, `Ds` a non-empty list of
marked discs disjoint from `A`, and `bs` a list of pairwise disjoint bands, each attached along
two sides of the chains of `A` and of the discs.  If the union is connected, one of the bands is
attached along a side of `A` and a side of one of the discs. -/
theorem IsMarked.exists_band_joining [T2Space X] {A : Set X} {l : List C(unitInterval, X)}
    {g n : ℕ} (hA : IsMarked A l g n) (Ds : List (Set X × List C(unitInterval, X)))
    (hne : Ds ≠ []) (hDs : ∀ D ∈ Ds, IsMarked D.1 D.2 0 0) (hAD : ∀ D ∈ Ds, Disjoint A D.1)
    (bs : List (Band X))
    (hon : ∀ b ∈ bs, b.IsOn (A ∪ ⋃ D ∈ Ds, D.1) (l ++ (Ds.map Prod.snd).flatten))
    (hbb : bs.Pairwise fun b b' => Disjoint b.carrier b'.carrier)
    (hconn : IsPreconnected (A ∪ (⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ bs, b.carrier)) :
    ∃ b ∈ bs, ∃ D ∈ Ds, (b.fst ∈ l ∧ b.snd ∈ D.2) ∨ (b.snd ∈ l ∧ b.fst ∈ D.2) := by
  by_contra hno
  push Not at hno
  have hmem : ∀ c, c ∈ l ++ (Ds.map Prod.snd).flatten → c ∈ l ∨ ∃ D ∈ Ds, c ∈ D.2 := by
    intro c hc
    rcases List.mem_append.1 hc with h | h
    · exact Or.inl h
    · exact Or.inr (mem_flatten_map_snd.1 h)
  -- a band whose first side is on the root has its second side on the root
  have hA2 : ∀ b ∈ bs, b.fst ∈ l → b.snd ∈ l := by
    intro b hb h1
    rcases hmem _ (hon b hb).2.1 with h | ⟨D, hD, h⟩
    · exact h
    · exact absurd h ((hno b hb D hD).1 h1)
  -- a band whose first side is not on the root has both sides on discs
  have hD2 : ∀ b ∈ bs, b.fst ∉ l → (∃ D ∈ Ds, b.fst ∈ D.2) ∧ ∃ D ∈ Ds, b.snd ∈ D.2 := by
    intro b hb h1
    obtain ⟨D, hD, hf⟩ : ∃ D ∈ Ds, b.fst ∈ D.2 := (hmem _ (hon b hb).1).resolve_left h1
    refine ⟨⟨D, hD, hf⟩, ?_⟩
    rcases hmem _ (hon b hb).2.1 with h | h
    · exact absurd hf ((hno b hb D hD).2 h)
    · exact h
  -- the two closed parts
  have hc1 : IsClosed (A ∪ ⋃ b ∈ {b | b ∈ bs ∧ b.fst ∈ l}, b.carrier) :=
    hA.isCompact.isClosed.union
      (((List.finite_toSet bs).subset fun b hb => hb.1).isClosed_biUnion fun b hb =>
        (hon b hb.1).2.2.1.isCompact.isClosed)
  have hc2 : IsClosed ((⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ {b | b ∈ bs ∧ b.fst ∉ l}, b.carrier) :=
    ((List.finite_toSet Ds).isClosed_biUnion fun D hD => (hDs D hD).isCompact.isClosed).union
      (((List.finite_toSet bs).subset fun b hb => hb.1).isClosed_biUnion fun b hb =>
        (hon b hb.1).2.2.1.isCompact.isClosed)
  have hcov : A ∪ (⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ bs, b.carrier ⊆
      (A ∪ ⋃ b ∈ {b | b ∈ bs ∧ b.fst ∈ l}, b.carrier) ∪
        ((⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ {b | b ∈ bs ∧ b.fst ∉ l}, b.carrier) := by
    rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hx)
    · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
      by_cases h1 : b.fst ∈ l
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨b, ⟨hb, h1⟩, hxb⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨b, ⟨hb, h1⟩, hxb⟩))
  have hne1 : ((A ∪ (⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ bs, b.carrier) ∩
      (A ∪ ⋃ b ∈ {b | b ∈ bs ∧ b.fst ∈ l}, b.carrier)).Nonempty := by
    obtain ⟨a, ha⟩ := hA.nonempty
    exact ⟨a, Or.inl (Or.inl ha), Or.inl ha⟩
  have hne2 : ((A ∪ (⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ bs, b.carrier) ∩
      ((⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ {b | b ∈ bs ∧ b.fst ∉ l}, b.carrier)).Nonempty := by
    obtain ⟨D, hD⟩ := List.exists_mem_of_ne_nil Ds hne
    obtain ⟨a, ha⟩ := (hDs D hD).nonempty
    have : a ∈ ⋃ D ∈ Ds, D.1 := mem_iUnion₂.2 ⟨D, hD, ha⟩
    exact ⟨a, Or.inl (Or.inr this), Or.inl this⟩
  obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 hconn _ _ hc1 hc2 hcov hne1 hne2
  have : Std.Symm fun b b' : Band X => Disjoint b.carrier b'.carrier := ⟨fun _ _ h => h.symm⟩
  rcases hx1 with hxA | hx1
  · rcases hx2 with hx2 | hx2
    · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hx2
      exact disjoint_left.1 (hAD D hD) hxA hxD
    · obtain ⟨b, ⟨hb, h1⟩, hxb⟩ := mem_iUnion₂.1 hx2
      obtain ⟨⟨D, hD, hf⟩, ⟨D', hD', hs⟩⟩ := hD2 b hb h1
      have hx : x ∈ range b.fst ∪ range b.snd := by
        rw [← (hon b hb).2.2.2]
        exact ⟨Or.inl hxA, hxb⟩
      rcases hx with hx | hx
      · exact disjoint_left.1 (hAD D hD) hxA ((hDs D hD).subset _ hf hx)
      · exact disjoint_left.1 (hAD D' hD') hxA ((hDs D' hD').subset _ hs hx)
  · obtain ⟨b, ⟨hb, h1⟩, hxb⟩ := mem_iUnion₂.1 hx1
    rcases hx2 with hx2 | hx2
    · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hx2
      have hx : x ∈ range b.fst ∪ range b.snd := by
        rw [← (hon b hb).2.2.2]
        exact ⟨Or.inr (mem_iUnion₂.2 ⟨D, hD, hxD⟩), hxb⟩
      rcases hx with hx | hx
      · exact disjoint_left.1 (hAD D hD) (hA.subset _ h1 hx) hxD
      · exact disjoint_left.1 (hAD D hD) (hA.subset _ (hA2 b hb h1) hx) hxD
    · obtain ⟨b', ⟨hb', h1'⟩, hxb'⟩ := mem_iUnion₂.1 hx2
      have hbb' : b ≠ b' := fun h => h1' (h ▸ h1)
      exact disjoint_left.1 (hbb.forall hb hb' hbb') hxb hxb'

/-- **A disc joined to the root by a band is absorbed.**  Let `A` be a marked piece with chain
`l`, `D` a marked disc with chain `lD` disjoint from `A`, and `b` a band attached to a set
containing `A` and `D` along a side of `l` and a side of `lD`.  Then the union of `A`, `D` and
the band is a marked piece of the same type as `A`, whose chain contains the other sides of `l`
and of `lD`. -/
theorem IsMarked.exists_union_disc_band [T2Space X] {A D : Set X}
    {l lD : List C(unitInterval, X)} {g n : ℕ} (hA : IsMarked A l g n)
    (hD : IsMarked D lD 0 0) (hAD : Disjoint A D) {b : Band X} {U : Set X}
    {L : List C(unitInterval, X)} (hb : b.IsOn U L) (hAU : A ⊆ U) (hDU : D ⊆ U)
    (h1 : b.fst ∈ l) (h2 : b.snd ∈ lD) :
    ∃ l', IsMarked (A ∪ (D ∪ b.carrier)) l' g n ∧ (∀ c ∈ l, c ≠ b.fst → c ∈ l') ∧
      ∀ c ∈ lD, c ≠ b.snd → c ∈ l' := by
  have hfb := hb.range_fst_subset
  have hsb := hb.range_snd_subset
  obtain ⟨-, -, hbm, hUb⟩ := hb
  have hfA : range b.fst ⊆ A := hA.subset _ h1
  have hsD : range b.snd ⊆ D := hD.subset _ h2
  obtain ⟨s₁, t₁, rfl⟩ := List.append_of_mem h1
  obtain ⟨s₂, t₂, rfl⟩ := List.append_of_mem h2
  -- the chains, rotated so that the sides of the band come first
  have hA' : IsMarked A (b.fst :: (t₁ ++ s₁)) g n := by
    have := hA.rotate s₁.length
    rwa [List.rotate_append_length_eq] at this
  have hD' : IsMarked D (b.snd :: (t₂ ++ s₂)) 0 0 := by
    have := hD.rotate s₂.length
    rwa [List.rotate_append_length_eq] at this
  have hb' : IsMarked b.carrier (reverseArc b.snd :: [b.right, reverseArc b.fst, b.left]) 0 0 :=
    hbm.rotate 2
  -- the band is attached to the disc
  have hDb : D ∩ b.carrier = range b.snd := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxb⟩
      have hx : x ∈ range b.fst ∪ range b.snd := by
        rw [← hUb]
        exact ⟨hDU hxD, hxb⟩
      rcases hx with hx | hx
      · exact absurd hxD (disjoint_left.1 hAD (hfA hx))
      · exact hx
    · exact fun x hx => ⟨hsD hx, hsb hx⟩
  have h3 : IsMarked (D ∪ b.carrier)
      (reverseArc b.fst :: (b.left :: (t₂ ++ s₂ ++ [b.right]))) 0 0 := by
    have := (hD'.union_disc hb' hDb).rotate (t₂ ++ s₂ ++ [b.right]).length
    have e : t₂ ++ s₂ ++ [b.right, reverseArc b.fst, b.left] =
        (t₂ ++ s₂ ++ [b.right]) ++ [reverseArc b.fst, b.left] := by simp
    rwa [e, List.rotate_append_length_eq] at this
  -- the disc with the band is attached to the root
  have hAb : A ∩ (D ∪ b.carrier) = range b.fst := by
    apply Subset.antisymm
    · rintro x ⟨hxA, hxD | hxb⟩
      · exact absurd hxD (disjoint_left.1 hAD hxA)
      · have hx : x ∈ range b.fst ∪ range b.snd := by
          rw [← hUb]
          exact ⟨hAU hxA, hxb⟩
        rcases hx with hx | hx
        · exact hx
        · exact absurd (hsD hx) (disjoint_left.1 hAD hxA)
    · exact fun x hx => ⟨hfA hx, Or.inr (hfb hx)⟩
  refine ⟨_, hA'.union_disc h3 hAb, ?_, ?_⟩
  · intro c hc hne
    simp only [List.mem_append, List.mem_cons] at hc ⊢
    tauto
  · intro c hc hne
    simp only [List.mem_append, List.mem_cons] at hc ⊢
    tauto

/-- **A marked piece, discs and bands.**  Let `A` be a marked piece of type `(g, n + 1, 0)`, `Ds`
a list of marked discs, pairwise disjoint and disjoint from `A`, and `bs` a list of pairwise
disjoint bands, each attached along two sides of the chains of `A` and of the discs.  If the
union is connected, it has type `(g + h, n + m, 0)` with
`2 h + m + #discs = #bands + 1`. -/
theorem IsMarked.exists_isOfType_union_discs_bands [T2Space X] {A : Set X}
    {l : List C(unitInterval, X)} {g n : ℕ} (hA : IsMarked A l g n)
    (Ds : List (Set X × List C(unitInterval, X))) (hDs : ∀ D ∈ Ds, IsMarked D.1 D.2 0 0)
    (hAD : ∀ D ∈ Ds, Disjoint A D.1) (hDD : Ds.Pairwise fun D D' => Disjoint D.1 D'.1)
    (bs : List (Band X))
    (hon : ∀ b ∈ bs, b.IsOn (A ∪ ⋃ D ∈ Ds, D.1) (l ++ (Ds.map Prod.snd).flatten))
    (hbb : bs.Pairwise fun b b' => Disjoint b.carrier b'.carrier)
    (hconn : IsPreconnected (A ∪ (⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ bs, b.carrier)) :
    ∃ h m : ℕ, IsOfType ↥(A ∪ (⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ bs, b.carrier) (g + h) (n + m) 0 ∧
      2 * h + m + Ds.length = bs.length + 1 := by
  induction hk : Ds.length generalizing A l Ds bs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hk
    have hS : A ∪ (⋃ D ∈ ([] : List (Set X × List C(unitInterval, X))), D.1) ∪
        ⋃ b ∈ bs, b.carrier = A ∪ ⋃ b ∈ bs, b.carrier := by simp
    have hon' : ∀ b ∈ bs, b.IsOn A l := by
      intro b hb
      simpa using hon b hb
    obtain ⟨h, m, hT, hcount⟩ := hA.exists_isOfType_union_bands bs hon' hbb
    refine ⟨h, m, ?_, by simpa using hcount⟩
    rw [hS]
    exact hT
  | succ k ih =>
    have hne : Ds ≠ [] := by
      rintro rfl
      simp at hk
    obtain ⟨b, hb, D, hD, hjoin⟩ := hA.exists_band_joining Ds hne hDs hAD bs hon hbb hconn
    -- the band, with its first side on the root and its second side on the disc
    obtain ⟨b₀, hb₀, hcar, h1, h2⟩ : ∃ b₀ : Band X,
        b₀.IsOn (A ∪ ⋃ D ∈ Ds, D.1) (l ++ (Ds.map Prod.snd).flatten) ∧
          b₀.carrier = b.carrier ∧ b₀.fst ∈ l ∧ b₀.snd ∈ D.2 := by
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨b, hon b hb, rfl, h1, h2⟩
      · exact ⟨b.swap, (hon b hb).swap, rfl, h1, h2⟩
    have hDU : D.1 ⊆ A ∪ ⋃ D ∈ Ds, D.1 := fun x hx => Or.inr (mem_iUnion₂.2 ⟨D, hD, hx⟩)
    obtain ⟨l', hA', hl1, hl2⟩ :=
      hA.exists_union_disc_band (hDs D hD) (hAD D hD) hb₀ subset_union_left hDU h1 h2
    rw [hcar] at hA'
    have hfb₀ : range b₀.fst ⊆ b.carrier := hcar ▸ hb₀.range_fst_subset
    have hsb₀ : range b₀.snd ⊆ b.carrier := hcar ▸ hb₀.range_snd_subset
    obtain ⟨Ds₁, Ds₂, rfl⟩ := List.append_of_mem hD
    obtain ⟨bs₁, bs₂, rfl⟩ := List.append_of_mem hb
    -- the other discs are disjoint from `D`, the other bands from `b`
    have hDD' : ∀ D' ∈ Ds₁ ++ Ds₂, Disjoint D.1 D'.1 := by
      intro D' hD'
      rw [List.pairwise_append, List.pairwise_cons] at hDD
      rcases List.mem_append.1 hD' with h | h
      · exact (hDD.2.2 D' h D List.mem_cons_self).symm
      · exact hDD.2.1.1 D' h
    have hbb' : ∀ b' ∈ bs₁ ++ bs₂, Disjoint b.carrier b'.carrier := by
      intro b' hb'
      rw [List.pairwise_append, List.pairwise_cons] at hbb
      rcases List.mem_append.1 hb' with h | h
      · exact (hbb.2.2 b' h b List.mem_cons_self).symm
      · exact hbb.2.1.1 b' h
    have hsubD : (Ds₁ ++ Ds₂).Sublist (Ds₁ ++ D :: Ds₂) :=
      (List.Sublist.refl Ds₁).append (List.sublist_cons_self D Ds₂)
    have hsubb : (bs₁ ++ bs₂).Sublist (bs₁ ++ b :: bs₂) :=
      (List.Sublist.refl bs₁).append (List.sublist_cons_self b bs₂)
    -- the new pieces make up the same set
    have hUD : ⋃ D' ∈ Ds₁ ++ D :: Ds₂, D'.1 = D.1 ∪ ⋃ D' ∈ Ds₁ ++ Ds₂, D'.1 :=
      biUnion_append_cons (fun D' : Set X × List C(unitInterval, X) => D'.1) Ds₁ Ds₂ D
    have hUb : ⋃ b' ∈ bs₁ ++ b :: bs₂, b'.carrier = b.carrier ∪ ⋃ b' ∈ bs₁ ++ bs₂, b'.carrier :=
      biUnion_append_cons (fun b' : Band X => b'.carrier) bs₁ bs₂ b
    have hS : A ∪ (D.1 ∪ b.carrier) ∪ (⋃ D' ∈ Ds₁ ++ Ds₂, D'.1) ∪
        ⋃ b' ∈ bs₁ ++ bs₂, b'.carrier =
          A ∪ (⋃ D' ∈ Ds₁ ++ D :: Ds₂, D'.1) ∪ ⋃ b' ∈ bs₁ ++ b :: bs₂, b'.carrier := by
      rw [hUD, hUb]
      ext x
      simp only [mem_union]
      tauto
    have hU : A ∪ (D.1 ∪ b.carrier) ∪ (⋃ D' ∈ Ds₁ ++ Ds₂, D'.1) =
        (A ∪ ⋃ D' ∈ Ds₁ ++ D :: Ds₂, D'.1) ∪ b.carrier := by
      rw [hUD]
      ext x
      simp only [mem_union]
      tauto
    -- the induction hypothesis
    obtain ⟨h, m, hT, hcount⟩ := ih (A := A ∪ (D.1 ∪ b.carrier)) (l := l') hA' (Ds₁ ++ Ds₂)
      (fun D' hD' => hDs D' (hsubD.subset hD'))
      (fun D' hD' => by
        have hD'' := hsubD.subset hD'
        refine Disjoint.union_left (hAD D' hD'') (Disjoint.union_left (hDD' D' hD') ?_)
        rw [disjoint_left]
        intro x hxb hxD'
        have hx : x ∈ range b₀.fst ∪ range b₀.snd := by
          rw [← hb₀.2.2.2, hcar]
          exact ⟨Or.inr (mem_iUnion₂.2 ⟨D', hD'', hxD'⟩), hxb⟩
        rcases hx with hx | hx
        · exact disjoint_left.1 (hAD D' hD'') (hA.subset _ h1 hx) hxD'
        · exact disjoint_left.1 (hDD' D' hD') ((hDs D hD).subset _ h2 hx) hxD')
      (hDD.sublist hsubD) (bs₁ ++ bs₂)
      (fun b' hb' => by
        have hb'' := hsubb.subset hb'
        have hon' := hon b' hb''
        have hdis := hbb' b' hb'
        -- the sides of `b'` are not sides of `b`
        have hne : ∀ c : C(unitInterval, X), range c ⊆ b'.carrier → c ≠ b₀.fst ∧ c ≠ b₀.snd := by
          intro c hc
          constructor
          · rintro rfl
            exact disjoint_left.1 hdis (hfb₀ (mem_range_self 0)) (hc (mem_range_self 0))
          · rintro rfl
            exact disjoint_left.1 hdis (hsb₀ (mem_range_self 0)) (hc (mem_range_self 0))
        have hmem : ∀ c : C(unitInterval, X), range c ⊆ b'.carrier →
            c ∈ l ++ ((Ds₁ ++ D :: Ds₂).map Prod.snd).flatten →
              c ∈ l' ++ ((Ds₁ ++ Ds₂).map Prod.snd).flatten := by
          intro c hc hcL
          obtain ⟨hc1, hc2⟩ := hne c hc
          rcases List.mem_append.1 hcL with h | h
          · exact List.mem_append.2 (Or.inl (hl1 c h hc1))
          · obtain ⟨D', hD', hcD'⟩ := mem_flatten_map_snd.1 h
            rcases List.mem_append.1 hD' with hD' | hD'
            · exact List.mem_append.2 (Or.inr (mem_flatten_map_snd.2
                ⟨D', List.mem_append.2 (Or.inl hD'), hcD'⟩))
            · rcases List.mem_cons.1 hD' with rfl | hD'
              · exact List.mem_append.2 (Or.inl (hl2 c hcD' hc2))
              · exact List.mem_append.2 (Or.inr (mem_flatten_map_snd.2
                  ⟨D', List.mem_append.2 (Or.inr hD'), hcD'⟩))
        refine ⟨hmem _ hon'.range_fst_subset hon'.1, hmem _ hon'.range_snd_subset hon'.2.1,
          hon'.2.2.1, ?_⟩
        rw [hU, union_inter_distrib_right, hon'.2.2.2, hdis.inter_eq, union_empty])
      (hbb.sublist hsubb) (by rw [hS]; exact hconn)
      (by simp only [List.length_append, List.length_cons] at hk ⊢; omega)
    refine ⟨h, m, ?_, ?_⟩
    · rw [← hS]
      exact hT
    · simp only [List.length_append, List.length_cons] at hcount ⊢
      omega

/-- **Discs and bands.**  Let `Ds` be a non-empty list of pairwise disjoint marked discs in a
Hausdorff space and `bs` a list of pairwise disjoint bands, each attached along two sides of the
chains of the discs.  If the union is connected, it is a compact orientable surface of some
genus `g` with `n` boundary circles, where `2 g + n + #discs = #bands + 2`. -/
theorem exists_isOfType_union_discs_bands [T2Space X]
    (Ds : List (Set X × List C(unitInterval, X))) (hne : Ds ≠ [])
    (hDs : ∀ D ∈ Ds, IsMarked D.1 D.2 0 0) (hDD : Ds.Pairwise fun D D' => Disjoint D.1 D'.1)
    (bs : List (Band X))
    (hon : ∀ b ∈ bs, b.IsOn (⋃ D ∈ Ds, D.1) ((Ds.map Prod.snd).flatten))
    (hbb : bs.Pairwise fun b b' => Disjoint b.carrier b'.carrier)
    (hconn : IsPreconnected ((⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ bs, b.carrier)) :
    ∃ g n : ℕ, IsOfType ↥((⋃ D ∈ Ds, D.1) ∪ ⋃ b ∈ bs, b.carrier) g n 0 ∧
      2 * g + n + Ds.length = bs.length + 2 := by
  obtain ⟨D₀, Ds', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hU : ⋃ D ∈ D₀ :: Ds', D.1 = D₀.1 ∪ ⋃ D ∈ Ds', D.1 :=
    biUnion_append_cons (fun D : Set X × List C(unitInterval, X) => D.1) [] Ds' D₀
  rw [List.pairwise_cons] at hDD
  rw [hU] at hon hconn ⊢
  obtain ⟨h, m, hT, hcount⟩ :=
    (hDs D₀ List.mem_cons_self).exists_isOfType_union_discs_bands Ds'
      (fun D hD => hDs D (List.mem_cons_of_mem _ hD)) hDD.1 hDD.2 bs
      (fun b hb => by simpa using hon b hb) hbb hconn
  refine ⟨h, m, by simpa using hT, ?_⟩
  simp only [List.length_cons]
  omega

end Surface
