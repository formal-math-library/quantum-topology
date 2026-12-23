import Canon.SimplicialComplex.Stellar
import Canon.Lemmas.SimplicialComplex.Flip
import Canon.Lemmas.SimplicialComplex.FlipSingular

/-!
# Stellar subdivision through bistellar flips

Two general facts relate the stellar subdivision of a complex `K` on a simplex `e`, with new
vertex `a`, to bistellar flips.

* If `K` is in a flippable position along `e` and a set `t` containing `a`, the stellar
  subdivision is that flip (`Flippable.stellarSubdivision_eq_flip`).
* A flip along `s ⊇ e` and a set `t` containing `a` does not change the stellar subdivision on
  `e` with vertex `a` (`Flippable.stellarSubdivision_flip`).

Hence a chain of flips whose removed simplices contain `e` and whose inserted simplices contain
`a`, ending with a flip that removes `e` itself, produces the stellar subdivision
(`StellarChain.eq_stellarSubdivision`).
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- Membership in a stellar subdivision. -/
theorem mem_stellarSubdivision {K : PreAbstractSimplicialComplex V} {s f : Finset V} {a : V} :
    f ∈ K.stellarSubdivisionB s a ↔
      (f ∈ K ∧ ¬ s ⊆ f) ∨ (a ∈ f ∧ ¬ s ⊆ f.erase a ∧ f.erase a ∪ s ∈ K) :=
  Iff.rfl

omit [DecidableEq V] in
/-- A point that is not a vertex of a complex lies in none of its faces. -/
theorem notMem_of_notMem_vertices {K : PreAbstractSimplicialComplex V} {a : V}
    (ha : a ∉ K.vertices) {f : Finset V} (hf : f ∈ K) : a ∉ f := fun haf =>
  ha (mem_of_subset hf (Finset.singleton_subset_iff.2 haf) (Finset.singleton_nonempty a))

/-- If `K` is in a flippable position along `e` and `t`, and `a ∈ t`, then the stellar
subdivision of `K` on `e` with vertex `a` is the flip of `K` along `e` and `t`. -/
theorem Flippable.stellarSubdivision_eq_flip {K : PreAbstractSimplicialComplex V}
    {e t : Finset V} {a : V} (h : K.Flippable e t) (ha : a ∈ t) :
    K.stellarSubdivisionB e a = K.flip e t := by
  have hae : a ∉ e := fun hae => Finset.disjoint_left.1 h.disjoint hae ha
  ext f
  change f ∈ K.stellarSubdivisionB e a ↔ f ∈ K.flip e t
  rw [mem_stellarSubdivision, mem_flip]
  constructor
  · rintro (⟨hf, hef⟩ | ⟨haf, hef, hf⟩)
    · exact ⟨hef, Or.inl hf⟩
    · refine ⟨fun hef' => hef fun x hx => Finset.mem_erase.2 ⟨?_, hef' hx⟩,
        Or.inr ⟨⟨a, haf⟩, ?_⟩⟩
      · rintro rfl
        exact hae hx
      · have h1 := h.subset_union_of_mem hf Finset.subset_union_right
        intro x hx
        by_cases hxa : x = a
        · subst hxa
          exact Finset.mem_union_right _ ha
        · exact h1 (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxa, hx⟩))
  · rintro ⟨hef, hf | ⟨hne, hf⟩⟩
    · exact Or.inl ⟨hf, hef⟩
    · by_cases haf : a ∈ f
      · refine Or.inr ⟨haf, fun hef' => hef (hef'.trans (Finset.erase_subset _ _)), ?_⟩
        refine h.mem_of_subset_union (h.nonempty_left.mono Finset.subset_union_right)
          (Finset.union_subset ((Finset.erase_subset _ _).trans hf) Finset.subset_union_left)
          fun hts => ?_
        rcases Finset.mem_union.1 (hts ha) with h1 | h1
        · exact (Finset.mem_erase.1 h1).1 rfl
        · exact hae h1
      · exact Or.inl ⟨h.mem_of_subset_union hne hf fun hts => haf (hts ha), hef⟩

/-- A flip along `s ⊇ e` and a set `t` containing `a` does not change the stellar subdivision
on `e` with vertex `a`. -/
theorem Flippable.stellarSubdivision_flip {K : PreAbstractSimplicialComplex V}
    {s t e : Finset V} {a : V} (h : K.Flippable s t) (he : e ⊆ s) (ha : a ∈ t) :
    (K.flip s t).stellarSubdivisionB e a = K.stellarSubdivisionB e a := by
  have has : a ∉ s := fun has => Finset.disjoint_left.1 h.disjoint has ha
  have hae : a ∉ e := fun hae => has (he hae)
  ext f
  change f ∈ (K.flip s t).stellarSubdivisionB e a ↔ f ∈ K.stellarSubdivisionB e a
  rw [mem_stellarSubdivision, mem_stellarSubdivision, mem_flip, mem_flip]
  constructor
  · rintro (⟨⟨-, hf | ⟨hne, hf⟩⟩, hef⟩ | ⟨haf, hef, -, hf | ⟨hne, hf⟩⟩)
    · exact Or.inl ⟨hf, hef⟩
    · by_cases haf : a ∈ f
      · have hef' : ¬ e ⊆ f.erase a := fun h1 => hef (h1.trans (Finset.erase_subset _ _))
        have hene : e.Nonempty := Finset.nonempty_of_ne_empty fun h1 =>
          hef (h1 ▸ Finset.empty_subset _)
        refine Or.inr ⟨haf, hef', ?_⟩
        refine h.mem_of_subset_union (hene.mono Finset.subset_union_right)
          (Finset.union_subset ((Finset.erase_subset _ _).trans hf)
            (he.trans Finset.subset_union_left)) fun hts => ?_
        rcases Finset.mem_union.1 (hts ha) with h1 | h1
        · exact (Finset.mem_erase.1 h1).1 rfl
        · exact hae h1
      · exact Or.inl ⟨h.mem_of_subset_union hne hf fun hts => haf (hts ha), hef⟩
    · exact Or.inr ⟨haf, hef, hf⟩
    · refine Or.inr ⟨haf, hef, h.mem_of_subset_union hne hf fun hts => ?_⟩
      rcases Finset.mem_union.1 (hts ha) with h1 | h1
      · exact (Finset.mem_erase.1 h1).1 rfl
      · exact hae h1
  · rintro (⟨hf, hef⟩ | ⟨haf, hef, hf⟩)
    · exact Or.inl ⟨⟨fun hsf => hef (he.trans hsf), Or.inl hf⟩, hef⟩
    · by_cases hs : s ⊆ f.erase a ∪ e
      · have hef' : ¬ e ⊆ f := fun h1 => hef fun x hx => Finset.mem_erase.2 ⟨by
          rintro rfl
          exact hae hx, h1 hx⟩
        have h1 := h.subset_union_of_mem hf hs
        refine Or.inl ⟨⟨fun hsf => hef' (he.trans hsf), Or.inr ⟨⟨a, haf⟩, ?_⟩⟩, hef'⟩
        intro x hx
        by_cases hxa : x = a
        · subst hxa
          exact Finset.mem_union_right _ ha
        · exact h1 (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hxa, hx⟩))
      · exact Or.inr ⟨haf, hef, hs, Or.inl hf⟩

/-- A chain of bistellar flips from `L` to `L'` adapted to the simplex `e` and the vertex `a`:
every flip removes a simplex containing `e` and inserts a simplex containing `a`, and the last
flip removes `e` itself.  Each flip exchanges simplices with five vertices in total. -/
inductive StellarChain (e : Finset V) (a : V) :
    PreAbstractSimplicialComplex V → PreAbstractSimplicialComplex V → Prop
  | last {L : PreAbstractSimplicialComplex V} {t : Finset V} (h : L.Flippable e t)
      (ha : a ∈ t) (hcard : e.card + t.card = 5) : StellarChain e a L (L.flip e t)
  | step {L L' : PreAbstractSimplicialComplex V} {s t : Finset V} (h : L.Flippable s t)
      (he : e ⊆ s) (ha : a ∈ t) (hcard : s.card + t.card = 5)
      (hc : StellarChain e a (L.flip s t) L') : StellarChain e a L L'

/-- A chain of flips adapted to `e` and `a` ends at the stellar subdivision on `e` with
vertex `a`. -/
theorem StellarChain.eq_stellarSubdivision {e : Finset V} {a : V}
    {L L' : PreAbstractSimplicialComplex V} (h : StellarChain e a L L') :
    L' = L.stellarSubdivisionB e a := by
  induction h with
  | last h ha hcard => exact (h.stellarSubdivision_eq_flip ha).symm
  | step h he ha hcard hc ih => rw [ih, h.stellarSubdivision_flip he ha]

end PreAbstractSimplicialComplex

/-!
# Stellar subdivisions of a singular 3-manifold as chains of elementary moves

Stellar subdivision on a tetrahedron is one move of type 1-4.  Stellar subdivision on a triangle
whose link consists of two points is a move of type 1-4 followed by a move of type 2-3
(Barrett–Westbury, Lemma 4.8).  Stellar subdivision on an edge whose link is a circle with `p`
corners is a move of type 1-4, followed by `p - 2` moves of type 2-3 and one move of type 3-2
(Barrett–Westbury, Lemma 4.9).
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- A face `s` that is contained in no larger face is in a flippable position along `s` and
`{a}` for every point `a` that is not a vertex. -/
theorem flippable_singleton_of_maximal {K : PreAbstractSimplicialComplex V} {s : Finset V}
    {a : V} (hs : s ∈ K) (hmax : ∀ f ∈ K, s ⊆ f → f ⊆ s) (ha : a ∉ K.vertices) :
    K.Flippable s {a} where
  mem := hs
  not_mem := ha
  nonempty := Finset.singleton_nonempty a
  disjoint := Finset.disjoint_singleton_right.2 (notMem_of_notMem_vertices ha hs)
  link_iff := by
    intro g hg
    constructor
    · rintro ⟨hd, hm⟩
      obtain ⟨x, hx⟩ := hg
      exact absurd (hmax _ hm Finset.subset_union_right (Finset.mem_union_left _ hx))
        (Finset.disjoint_left.1 hd hx)
    · intro h
      rw [Finset.ssubset_singleton_iff] at h
      exact absurd h hg.ne_empty

/-- Stellar subdivision on a face with four vertices of a complex of dimension at most three is
a single flip, of type 1-4. -/
theorem stellarChain_of_card_eq_four {K : PreAbstractSimplicialComplex V} {s : Finset V} {a : V}
    (hdim : ∀ f ∈ K, f.card ≤ 4) (hs : s ∈ K) (hcard : s.card = 4) (ha : a ∉ K.vertices) :
    StellarChain s a K (K.stellarSubdivisionB s a) := by
  have hmax : ∀ f ∈ K, s ⊆ f → f ⊆ s := by
    intro f hf hsf
    have h1 := Finset.card_le_card hsf
    have h2 := hdim f hf
    exact (Finset.eq_of_subset_of_card_le hsf (by omega)).symm.subset
  have h := flippable_singleton_of_maximal hs hmax ha
  have hc := StellarChain.last h (Finset.mem_singleton_self a)
    (by rw [hcard, Finset.card_singleton])
  exact hc.eq_stellarSubdivision ▸ hc

/-- Stellar subdivision on a face with three vertices whose link consists of two points is a
flip of type 1-4 followed by a flip of type 2-3. -/
theorem stellarChain_of_isTwoPoints {K : PreAbstractSimplicialComplex V} {s : Finset V} {a : V}
    (hs : s ∈ K) (hcard : s.card = 3) (hlink : (K.link s).IsTwoPoints) (ha : a ∉ K.vertices) :
    StellarChain s a K (K.stellarSubdivisionB s a) := by
  obtain ⟨N, S, hNS, hf⟩ := hlink
  have hmem : ∀ g : Finset V, g ∈ K.link s ↔ g = {N} ∨ g = {S} := by
    intro g
    change g ∈ (K.link s).faces ↔ _
    rw [hf]
    simp
  have hN := mem_link.1 ((hmem _).2 (Or.inl rfl))
  have hS := mem_link.1 ((hmem _).2 (Or.inr rfl))
  have hNs : N ∉ s := Finset.disjoint_singleton_left.1 hN.2.1
  have hSs : S ∉ s := Finset.disjoint_singleton_left.1 hS.2.1
  have hNK : insert N s ∈ K := by
    rw [Finset.insert_eq]
    exact hN.2.2
  have hSK : insert S s ∈ K := by
    rw [Finset.insert_eq]
    exact hS.2.2
  have has : a ∉ s := notMem_of_notMem_vertices ha hs
  have haN : a ≠ N := fun h =>
    notMem_of_notMem_vertices ha hNK (h ▸ Finset.mem_insert_self _ _)
  have haS : a ≠ S := fun h =>
    notMem_of_notMem_vertices ha hSK (h ▸ Finset.mem_insert_self _ _)
  have hmax : ∀ f ∈ K, insert N s ⊆ f → f ⊆ insert N s := by
    intro f hf hsub
    have hNf : N ∈ f \ s := Finset.mem_sdiff.2 ⟨hsub (Finset.mem_insert_self _ _), hNs⟩
    have h1 : f \ s ∈ K.link s := by
      refine mem_link.2 ⟨⟨N, hNf⟩, Finset.sdiff_disjoint, ?_⟩
      rw [Finset.sdiff_union_of_subset ((Finset.subset_insert _ _).trans hsub)]
      exact hf
    rcases (hmem _).1 h1 with h2 | h2
    · intro x hx
      by_cases hxs : x ∈ s
      · exact Finset.mem_insert_of_mem hxs
      · have h3 : x ∈ f \ s := Finset.mem_sdiff.2 ⟨hx, hxs⟩
        rw [h2, Finset.mem_singleton] at h3
        exact h3 ▸ Finset.mem_insert_self _ _
    · rw [h2, Finset.mem_singleton] at hNf
      exact absurd hNf hNS
  have h1 : K.Flippable (insert N s) {a} := flippable_singleton_of_maximal hNK hmax ha
  have h2 : (K.flip (insert N s) {a}).Flippable s {a, S} := by
    refine ⟨?_, ?_, Finset.insert_nonempty _ _, ?_, ?_⟩
    · exact mem_flip.2 ⟨fun h => hNs (h (Finset.mem_insert_self _ _)), Or.inl hs⟩
    · rintro ⟨-, h | ⟨-, h⟩⟩
      · exact notMem_of_notMem_vertices ha h (Finset.mem_insert_self _ _)
      · have h3 := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self S))
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with (h3 | h3) | h3
        · exact hNS h3.symm
        · exact hSs h3
        · exact haS h3.symm
    · rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      exact ⟨has, hSs⟩
    · intro g hg
      rw [mem_flip]
      constructor
      · rintro ⟨hd, hns, h | ⟨-, h⟩⟩
        · rcases (hmem g).1 (mem_link.2 ⟨hg, hd, h⟩) with rfl | rfl
          · exact absurd (by rw [Finset.insert_eq]) hns
          · refine ⟨by simp, fun h' => haS ?_⟩
            simpa using h' (Finset.mem_insert_self a _)
        · have hNg : N ∉ g := fun hNg => hns (Finset.insert_subset_iff.2
            ⟨Finset.mem_union_left _ hNg, Finset.subset_union_right⟩)
          have hga : g = {a} := by
            ext x
            constructor
            · intro hx
              have h3 := h (Finset.mem_union_left _ hx)
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h3
              rcases h3 with (h3 | h3) | h3
              · exact absurd (h3 ▸ hx) hNg
              · exact absurd h3 (Finset.disjoint_left.1 hd hx)
              · exact Finset.mem_singleton.2 h3
            · intro hx
              obtain ⟨y, hy⟩ := hg
              have h3 := h (Finset.mem_union_left _ hy)
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h3
              rcases h3 with (h3 | h3) | h3
              · exact absurd (h3 ▸ hy) hNg
              · exact absurd h3 (Finset.disjoint_left.1 hd hy)
              · rw [Finset.mem_singleton] at hx
                rw [hx, ← h3]
                exact hy
          subst hga
          refine ⟨by simp, fun h' => haS ?_⟩
          exact (Finset.mem_singleton.1
            (h' (Finset.mem_insert_of_mem (Finset.mem_singleton_self S)))).symm
      · intro hg'
        have h3 : g = {a} ∨ g = {S} := by
          by_cases hag : a ∈ g
          · left
            ext x
            have := hg'.1
            have hSg : S ∉ g := fun hSg => hg'.2 (Finset.insert_subset_iff.2
              ⟨hag, Finset.singleton_subset_iff.2 hSg⟩)
            grind
          · right
            obtain ⟨y, hy⟩ := hg
            have := hg'.1
            ext x
            grind
        rcases h3 with rfl | rfl
        · refine ⟨Finset.disjoint_singleton_left.2 has, fun h => ?_, Or.inr
            ⟨hg.mono Finset.subset_union_left, ?_⟩⟩
          · have h4 := h (Finset.mem_insert_self N s)
            simp only [Finset.mem_union, Finset.mem_singleton] at h4
            rcases h4 with h4 | h4
            · exact haN h4.symm
            · exact hNs h4
          · intro x hx
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            tauto
        · refine ⟨hS.2.1, fun h => ?_, Or.inl hS.2.2⟩
          have h4 := h (Finset.mem_insert_self N s)
          simp only [Finset.mem_union, Finset.mem_singleton] at h4
          rcases h4 with h4 | h4
          · exact hNS h4
          · exact hNs h4
  have hc := StellarChain.step h1 (Finset.subset_insert _ _) (Finset.mem_singleton_self a)
    (by rw [Finset.card_insert_of_notMem hNs, hcard, Finset.card_singleton])
    (StellarChain.last h2 (Finset.mem_insert_self _ _)
      (by rw [hcard, Finset.card_pair haS]))
  exact hc.eq_stellarSubdivision ▸ hc

end PreAbstractSimplicialComplex

/-!
# Stellar subdivision on an edge whose link is a circle

If the link of a face `e` with two vertices is a circle with `p` corners, the stellar
subdivision on `e` is a flip of type 1-4, followed by `p - 2` flips of type 2-3 and a flip of
type 3-2 (Barrett–Westbury, Lemma 4.9).  After the first flip the new vertex `a` is a corner of
the link of `e`; each flip of type 2-3 removes the corner next to `a` from that link, until the
link is a triangle through `a`, which the last flip removes together with `e`.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- A nonempty proper subset of a pair is one of its two singletons. -/
theorem ssubset_pair_iff_of_nonempty {g : Finset V} {a b : V} (hg : g.Nonempty)
    (hab : a ≠ b) : g ⊂ {a, b} ↔ g = {a} ∨ g = {b} := by
  have ha : a ∈ ({a, b} : Finset V) := by simp
  have hb : b ∈ ({a, b} : Finset V) := by simp
  constructor
  · rintro ⟨hsub, hns⟩
    by_cases hag : a ∈ g <;> by_cases hbg : b ∈ g
    · exact absurd (by intro v hv; grind) hns
    · exact Or.inl (by ext v; grind)
    · exact Or.inr (by ext v; grind)
    · obtain ⟨v, hv⟩ := hg
      have := hsub hv
      grind
  · rintro (rfl | rfl)
    · refine ⟨by intro u hu; grind, fun h => ?_⟩
      have h2 := h hb
      grind
    · refine ⟨by intro u hu; grind, fun h => ?_⟩
      have h1 := h ha
      grind

/-- In the closed polygon on the list `a :: x :: y :: m`, a nonempty set `g` not containing the
corner `x` spans a face together with `x` exactly when it is one of the two neighbours `a`, `y`
of `x`. -/
theorem IsCycleOf.union_singleton_mem_iff {L : PreAbstractSimplicialComplex V} {a x y : V}
    {m : List V} (h : L.IsCycleOf (a :: x :: y :: m)) {g : Finset V} (hg : g.Nonempty)
    (hx : x ∉ g) : g ∪ {x} ∈ L ↔ g = {a} ∨ g = {y} := by
  obtain ⟨hnd, hn, hf⟩ := h
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hax, hay, ham⟩, ⟨hxy, hxm⟩, hym, hmnd⟩ := hnd
  have hA : ∀ p q, (∃ n, a :: x :: y :: m ~r p :: q :: n) ↔
      (p = a ∧ x = q) ∨ (p = x ∧ y = q) ∨ [p, q] <:+: y :: m ∨
        ((y :: m).getLast? = some p ∧ q = a) := by
    intro p q
    rw [List.exists_isRotated_cons_iff (by simp), List.pair_infix_cons_iff]
    simp [or_assoc]
  have hxmem : x ∈ g ∪ {x} := Finset.mem_union_right _ (Finset.mem_singleton_self x)
  rw [hf]
  constructor
  · rintro (⟨z, hz, h1⟩ | ⟨p, q, hpq, h1⟩)
    · obtain ⟨w, hw⟩ := hg
      have h2 : w ∈ g ∪ {x} := Finset.mem_union_left _ hw
      rw [h1, Finset.mem_singleton] at h2 hxmem
      exact absurd (h2.trans hxmem.symm ▸ hw) hx
    · rw [hA] at hpq
      rw [h1, Finset.mem_insert, Finset.mem_singleton] at hxmem
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h2 | ⟨h2, rfl⟩
      · left
        ext w
        have := Finset.ext_iff.1 h1 w
        grind
      · right
        ext w
        have := Finset.ext_iff.1 h1 w
        grind
      · have hp : p ∈ y :: m := h2.subset (by simp)
        have hq : q ∈ y :: m := h2.subset (by simp)
        simp only [List.mem_cons] at hp hq
        rcases hxmem with rfl | rfl
        · rcases hp with hp | hp
          · exact absurd hp hxy
          · exact absurd hp hxm
        · rcases hq with hq | hq
          · exact absurd hq hxy
          · exact absurd hq hxm
      · have hp : p ∈ y :: m := List.mem_of_getLast? h2
        simp only [List.mem_cons] at hp
        rcases hxmem with rfl | rfl
        · rcases hp with hp | hp
          · exact absurd hp hxy
          · exact absurd hp hxm
        · exact absurd rfl hax
  · rintro (rfl | rfl)
    · exact Or.inr ⟨a, x, (hA a x).2 (Or.inl ⟨rfl, rfl⟩), (Finset.insert_eq _ _).symm⟩
    · refine Or.inr ⟨x, y, (hA x y).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      rw [Finset.union_comm]
      exact (Finset.insert_eq _ _).symm

/-- The corners of a closed polygon that is the link of `e` do not lie in `e`, and span a face
together with `e`. -/
theorem IsCycleOf.notMem_and_insert_mem {K : PreAbstractSimplicialComplex V} {e : Finset V}
    {l : List V} (h : (K.link e).IsCycleOf l) {v : V} (hv : v ∈ l) :
    v ∉ e ∧ insert v e ∈ K := by
  have h1 := mem_link.1 ((h.2.2 {v}).2 (Or.inl ⟨v, hv, rfl⟩))
  refine ⟨Finset.disjoint_singleton_left.1 h1.2.1, ?_⟩
  rw [Finset.insert_eq]
  exact h1.2.2

/-- One flip of type 2-3 in the subdivision of an edge: if the link of `e` is the closed polygon
on `a :: x :: y :: m` with `m` nonempty and `{a, y}` is not a face, then the complex is in a
flippable position along `insert x e` and `{a, y}`, and in the flipped complex the link of `e`
is the closed polygon on `a :: y :: m`. -/
theorem flippable_insert_of_isCycleOf {L : PreAbstractSimplicialComplex V} {e : Finset V}
    {a x y : V} {m : List V} (hc : (L.link e).IsCycleOf (a :: x :: y :: m)) (hm : m ≠ [])
    (hay : {a, y} ∉ L) :
    L.Flippable (insert x e) {a, y} ∧
      ((L.flip (insert x e) {a, y}).link e).IsCycleOf (a :: y :: m) := by
  have hnd := hc.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hax, hay', ham⟩, ⟨hxy, hxm⟩, hym, hmnd⟩ := hnd
  obtain ⟨hae, -⟩ := hc.notMem_and_insert_mem (v := a) (by simp)
  obtain ⟨hxe, hxK⟩ := hc.notMem_and_insert_mem (v := x) (by simp)
  obtain ⟨hye, -⟩ := hc.notMem_and_insert_mem (v := y) (by simp)
  have hdisj : Disjoint (insert x e) {a, y} := by
    rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right, Finset.mem_insert,
      Finset.mem_insert]
    exact ⟨fun h => h.elim hax hae, fun h => h.elim (fun h' => hxy h'.symm) hye⟩
  refine ⟨⟨hxK, hay, Finset.insert_nonempty _ _, hdisj, ?_⟩, ?_⟩
  · intro g hg
    rw [ssubset_pair_iff_of_nonempty hg hay', Finset.disjoint_insert_right]
    constructor
    · rintro ⟨⟨hxg, hge⟩, hK⟩
      refine (hc.union_singleton_mem_iff hg hxg).1 (mem_link.2
        ⟨hg.mono Finset.subset_union_left, ?_, ?_⟩)
      · rw [Finset.disjoint_union_left]
        exact ⟨hge, Finset.disjoint_singleton_left.2 hxe⟩
      · rw [Finset.union_assoc, ← Finset.insert_eq]
        exact hK
    · intro h
      have hxg : x ∉ g := by
        rcases h with rfl | rfl
        · simpa using fun h' : x = a => hax h'.symm
        · simpa using hxy
      have h1 := mem_link.1 ((hc.union_singleton_mem_iff hg hxg).2 h)
      rw [Finset.disjoint_union_left, Finset.union_assoc, ← Finset.insert_eq] at h1
      exact ⟨⟨hxg, h1.2.1.1⟩, h1.2.2⟩
  · have e1 : (L.flip (insert x e) {a, y}).link e =
        (L.link e).flip (insert x e \ e) ({a, y} \ e) :=
      link_flip_of_subset L ((Finset.subset_insert _ _).trans Finset.subset_union_left)
    have e2 : insert x e \ e = {x} := by
      rw [Finset.insert_sdiff_of_notMem _ hxe, Finset.sdiff_self]
      rfl
    have e3 : ({a, y} : Finset V) \ e = {a, y} := by
      refine Finset.sdiff_eq_self_of_disjoint ?_
      rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
      exact ⟨hae, hye⟩
    rw [e1, e2, e3]
    have hrot : (a :: x :: y :: m) ~r (x :: y :: (m ++ [a])) :=
      List.isRotated_append (l := [a]) (l' := x :: y :: m)
    have hc' := hc.rotated hrot
    have hlen : 2 ≤ (m ++ [a]).length := by
      cases m with
      | nil => exact absurd rfl hm
      | cons b m' => simp
    have hlast : (y :: (m ++ [a])).getLast? = some a := by
      rw [← List.cons_append, List.getLast?_append]
      simp
    have hc'' := hc'.flip_cons hlen hlast
    exact hc''.rotated (List.isRotated_append (l := y :: m) (l' := [a]))

/-- The last flip in the subdivision of an edge: if the link of a nonempty set `e` is the
triangle with corners `a`, `p`, `z` and `{a, p, z}` is not a face, the complex is in a flippable
position along `e` and `{a, p, z}`. -/
theorem flippable_of_isCycleOf_triple {L : PreAbstractSimplicialComplex V} {e : Finset V}
    {a p z : V} (hene : e.Nonempty) (hc : (L.link e).IsCycleOf [a, p, z])
    (hn : {a, p, z} ∉ L) : L.Flippable e {a, p, z} := by
  have hnd := hc.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hnd
  obtain ⟨⟨hap, haz⟩, hpz, -⟩ := hnd
  obtain ⟨hae, haK⟩ := hc.notMem_and_insert_mem (v := a) (by simp)
  obtain ⟨hpe, -⟩ := hc.notMem_and_insert_mem (v := p) (by simp)
  obtain ⟨hze, -⟩ := hc.notMem_and_insert_mem (v := z) (by simp)
  refine ⟨mem_of_subset haK (Finset.subset_insert _ _) hene, hn, Finset.insert_nonempty _ _,
    ?_, ?_⟩
  · rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right,
      Finset.disjoint_singleton_right]
    exact ⟨hae, hpe, hze⟩
  · intro g hg
    have h1 := hc.2.2 g
    have h2 := (isCycleOf_simplexBoundary hap haz hpz).2.2 g
    rw [mem_link] at h1
    rw [mem_simplexBoundary] at h2
    constructor
    · intro h
      exact (h2.2 (h1.1 ⟨hg, h⟩)).2
    · intro h
      exact (h1.2 (h2.1 ⟨hg, h⟩)).2

/-- The flips of type 2-3 and the final flip of type 3-2 in the subdivision of an edge `e`:
if the link of `e` is the closed polygon on `a :: x :: (q ++ [p, z])` and no face through `a`
contains a corner listed in `q ++ [p]`, the stellar subdivision on `e` with vertex `a` is
reached by a chain of flips. -/
theorem stellarChain_of_isCycleOf_cons {e : Finset V} {a p z : V} (he : e.card = 2) :
    ∀ (q : List V) (L : PreAbstractSimplicialComplex V) (x : V),
      (L.link e).IsCycleOf (a :: x :: (q ++ [p, z])) →
      (∀ f ∈ L, a ∈ f → ∀ v ∈ q ++ [p], v ∉ f) →
      StellarChain e a L (L.stellarSubdivisionB e a) := by
  have hene : e.Nonempty := Finset.card_pos.1 (by omega)
  intro q
  induction q with
  | nil =>
    intro L x hc hI
    have hc0 : (L.link e).IsCycleOf (a :: x :: p :: [z]) := hc
    have hnd := hc0.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hnd
    obtain ⟨⟨hax, hap, haz⟩, ⟨hxp, hxz⟩, hpz, -⟩ := hnd
    obtain ⟨hxe, -⟩ := hc0.notMem_and_insert_mem (v := x) (by simp)
    obtain ⟨hze, -⟩ := hc0.notMem_and_insert_mem (v := z) (by simp)
    have hap' : ({a, p} : Finset V) ∉ L := fun h =>
      hI _ h (Finset.mem_insert_self _ _) p (by simp)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
    obtain ⟨h1, hc1⟩ := flippable_insert_of_isCycleOf hc0 (by simp) hap'
    have hn : ({a, p, z} : Finset V) ∉ L.flip (insert x e) {a, p} := by
      rintro ⟨-, h | ⟨-, h⟩⟩
      · exact hI _ h (Finset.mem_insert_self _ _) p (by simp)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · have h3 := h (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self z)))
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with (h3 | h3) | h3 | h3
        · exact hxz h3.symm
        · exact hze h3
        · exact haz h3.symm
        · exact hpz h3.symm
    have h2 := flippable_of_isCycleOf_triple hene hc1 hn
    have hch := StellarChain.step h1 (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
      (by rw [Finset.card_insert_of_notMem hxe, he, Finset.card_pair hap])
      (StellarChain.last h2 (Finset.mem_insert_self _ _)
        (by rw [he, Finset.card_insert_of_notMem (by simp [hap, haz]), Finset.card_pair hpz]))
    exact hch.eq_stellarSubdivision ▸ hch
  | cons y q ih =>
    intro L x hc hI
    have hc0 : (L.link e).IsCycleOf (a :: x :: y :: (q ++ [p, z])) := hc
    have hnd := hc0.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hax, hay, ham⟩, ⟨hxy, hxm⟩, hym, hmnd⟩ := hnd
    obtain ⟨hxe, -⟩ := hc0.notMem_and_insert_mem (v := x) (by simp)
    have hay' : ({a, y} : Finset V) ∉ L := fun h =>
      hI _ h (Finset.mem_insert_self _ _) y (by simp)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    obtain ⟨h1, hc1⟩ := flippable_insert_of_isCycleOf hc0 (by simp) hay'
    have hI1 : ∀ f ∈ L.flip (insert x e) {a, y}, a ∈ f → ∀ v ∈ q ++ [p], v ∉ f := by
      rintro f ⟨-, hf | ⟨-, hf⟩⟩ haf v hv hvf
      · exact hI f hf haf v (List.mem_cons_of_mem _ hv) hvf
      · have hv' : v ∈ q ++ [p, z] := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
          tauto
        obtain ⟨hve, -⟩ := hc0.notMem_and_insert_mem (v := v) (by simp [hv'])
        have h3 := hf hvf
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with (h3 | h3) | h3 | h3
        · exact hxm (h3 ▸ hv')
        · exact hve h3
        · exact ham (h3 ▸ hv')
        · exact hym (h3 ▸ hv')
    have hch := StellarChain.step h1 (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
      (by rw [Finset.card_insert_of_notMem hxe, he, Finset.card_pair hay])
      (ih _ y hc1 hI1)
    exact hch.eq_stellarSubdivision ▸ hch

/-- Stellar subdivision on a face `e` with two vertices whose link is a circle is reached by a
chain of flips: one of type 1-4, then flips of type 2-3, then one of type 3-2. -/
theorem stellarChain_of_isCircle {K : PreAbstractSimplicialComplex V} {e : Finset V} {a : V}
    (hcard : e.card = 2) (hlink : (K.link e).IsCircle) (ha : a ∉ K.vertices) :
    StellarChain e a K (K.stellarSubdivisionB e a) := by
  obtain ⟨l, hl⟩ := isCircle_iff_exists_isCycleOf.1 hlink
  have hn := hl.2.1
  match l, hl, hn with
  | [], _, hn => simp at hn
  | [_], _, hn => simp at hn
  | [_, _], _, hn => simp at hn
  | x₀ :: y₀ :: c :: m', hl, _ =>
    have hm : (c :: m') ≠ [] := by simp
    obtain ⟨q, p, hqp⟩ : ∃ q p, c :: m' = q ++ [p] :=
      ⟨_, _, (List.dropLast_concat_getLast hm).symm⟩
    rw [hqp] at hl
    have hnd := hl.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hxy, hxm⟩, hym, hmnd⟩ := hnd
    obtain ⟨hxe, -⟩ := hl.notMem_and_insert_mem (v := x₀) (by simp)
    obtain ⟨hye, -⟩ := hl.notMem_and_insert_mem (v := y₀) (by simp)
    have hT : insert x₀ (insert y₀ e) ∈ K := by
      have h1 := mem_link.1 ((hl.2.2 {x₀, y₀}).2
        (Or.inr ⟨x₀, y₀, ⟨_, List.IsRotated.refl _⟩, rfl⟩))
      have h2 : ({x₀, y₀} : Finset V) ∪ e = insert x₀ (insert y₀ e) := by
        ext v
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [← h2]
      exact h1.2.2
    have haK : ∀ f ∈ K, a ∉ f := fun f hf => notMem_of_notMem_vertices ha hf
    have hae : a ∉ e := fun h => haK _ hT (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hmax : ∀ f ∈ K, insert x₀ (insert y₀ e) ⊆ f → f ⊆ insert x₀ (insert y₀ e) := by
      intro f hf hsub
      have hxf : x₀ ∈ f \ e := Finset.mem_sdiff.2 ⟨hsub (Finset.mem_insert_self _ _), hxe⟩
      have hyf : y₀ ∈ f \ e := Finset.mem_sdiff.2
        ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hye⟩
      have hef : e ⊆ f := ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)).trans hsub
      have h1 : f \ e ∈ K.link e := by
        refine mem_link.2 ⟨⟨x₀, hxf⟩, Finset.sdiff_disjoint, ?_⟩
        rw [Finset.sdiff_union_of_subset hef]
        exact hf
      rcases (hl.2.2 _).1 h1 with ⟨v, -, h2⟩ | ⟨v, w, -, h2⟩
      · rw [h2, Finset.mem_singleton] at hxf hyf
        exact absurd (hxf.trans hyf.symm) hxy
      · rw [h2, Finset.mem_insert, Finset.mem_singleton] at hxf hyf
        intro u hu
        by_cases hue : u ∈ e
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hue)
        · have h3 : u ∈ f \ e := Finset.mem_sdiff.2 ⟨hu, hue⟩
          rw [h2, Finset.mem_insert, Finset.mem_singleton] at h3
          simp only [Finset.mem_insert]
          grind
    have h1 : K.Flippable (insert x₀ (insert y₀ e)) {a} :=
      flippable_singleton_of_maximal hT hmax ha
    have hsub : e ⊆ insert x₀ (insert y₀ e) :=
      (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    have e1 : (K.flip (insert x₀ (insert y₀ e)) {a}).link e =
        (K.link e).flip (insert x₀ (insert y₀ e) \ e) ({a} \ e) :=
      link_flip_of_subset K (hsub.trans Finset.subset_union_left)
    have e2 : insert x₀ (insert y₀ e) \ e = {x₀, y₀} := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h, hve⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hve
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hxe⟩
        · exact ⟨Or.inr (Or.inl rfl), hye⟩
    have e3 : ({a} : Finset V) \ e = {a} :=
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.2 hae)
    have haL : ({a} : Finset V) ∉ K.link e := fun h =>
      haK _ (mem_link.1 h).2.2 (Finset.mem_union_left _ (Finset.mem_singleton_self a))
    have hc1 : ((K.flip (insert x₀ (insert y₀ e)) {a}).link e).IsCycleOf
        (a :: y₀ :: (q ++ [p, x₀])) := by
      rw [e1, e2, e3]
      have h3 := hl.flip_cons_cons haL
      have hrot : (x₀ :: a :: y₀ :: (q ++ [p])) ~r (a :: y₀ :: (q ++ [p, x₀])) := by
        have h4 := List.isRotated_append (l := [x₀]) (l' := a :: y₀ :: (q ++ [p]))
        simpa using h4
      exact h3.rotated hrot
    have hI : ∀ f ∈ K.flip (insert x₀ (insert y₀ e)) {a}, a ∈ f → ∀ v ∈ q ++ [p], v ∉ f := by
      rintro f ⟨-, hf | ⟨-, hf⟩⟩ haf v hv hvf
      · exact haK f hf haf
      · obtain ⟨hve, hvK⟩ := hl.notMem_and_insert_mem (v := v) (by simp [hv])
        have h3 := hf hvf
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with (h3 | h3 | h3) | h3
        · exact hxm (h3 ▸ hv)
        · exact hym (h3 ▸ hv)
        · exact hve h3
        · exact haK _ hvK (h3 ▸ Finset.mem_insert_self _ _)
    have hT4 : (insert x₀ (insert y₀ e)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hye, hcard]
      simp only [Finset.mem_insert, not_or]
      exact ⟨hxy, hxe⟩
    have hch := StellarChain.step h1 hsub (Finset.mem_singleton_self a)
      (by rw [hT4, Finset.card_singleton])
      (stellarChain_of_isCycleOf_cons hcard q _ y₀ hc1 hI)
    exact hch.eq_stellarSubdivision ▸ hch

/-- Stellar subdivision of a singular 3-manifold on a face with at least two vertices, with a
new vertex, is reached by a chain of flips exchanging simplices with five vertices in total. -/
theorem IsSingularManifold.stellarChain {K : PreAbstractSimplicialComplex V} {s : Finset V}
    {a : V} (hK : K.IsSingularManifold) (hs : s ∈ K) (h2 : 2 ≤ s.card) (ha : a ∉ K.vertices) :
    StellarChain s a K (K.stellarSubdivisionB s a) := by
  obtain ⟨-, hdim, hedge, htri⟩ := hK
  have h4 := hdim s hs
  have hcases : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases hcases with h | h | h
  · exact stellarChain_of_isCircle h (hedge s hs h) ha
  · exact stellarChain_of_isTwoPoints hs h (htri s hs h) ha
  · exact stellarChain_of_card_eq_four hdim hs h ha

/-- A chain of flips adapted to a simplex and a vertex, starting at a singular 3-manifold, ends
at a singular 3-manifold. -/
theorem StellarChain.isSingularManifold {e : Finset V} {a : V}
    {L L' : PreAbstractSimplicialComplex V} (h : StellarChain e a L L')
    (hL : L.IsSingularManifold) : L'.IsSingularManifold := by
  induction h with
  | last h ha hcard => exact hL.flip h hcard
  | step h he ha hcard hc ih => exact ih (hL.flip h hcard)

/-- The stellar subdivision of a singular 3-manifold on a face with at least two vertices, with
a new vertex, is a singular 3-manifold. -/
theorem IsSingularManifold.stellarSubdivision_of_two_le {K : PreAbstractSimplicialComplex V}
    {s : Finset V} {a : V} (hK : K.IsSingularManifold) (hs : s ∈ K) (h2 : 2 ≤ s.card)
    (ha : a ∉ K.vertices) : (K.stellarSubdivisionB s a).IsSingularManifold :=
  (hK.stellarChain hs h2 ha).isSingularManifold hK

end PreAbstractSimplicialComplex
