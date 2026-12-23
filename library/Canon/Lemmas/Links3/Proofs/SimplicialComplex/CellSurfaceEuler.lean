import Canon.Bridge.Proofs.SmithConjecture.Core.CellCount
import Canon.Lemmas.SimplicialComplex.OnFinsuppMap
import Canon.Topology.PiecewiseLinear.Shadow.StateSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The alternating count of the cells of a surface

`SmithConjecture.CellCount.euler F m` counts the members of a family `F` of finite sets that have
`m`, `m + 1` and `m + 2` elements, with alternating signs.

* For the family of all faces of a finite simplicial complex of dimension at most two and `m = 1`
  this is the Euler characteristic `Geometry.SimplicialComplex.eulerChar`.
* For every `m`, when these members are the cells of a surface, it is the Euler characteristic of
  the barycentric subdivision of the surface, whose vertices are the cells and whose simplices are
  the flags of cells.

## Main definitions

* `Published3.Links.CellSurface.flagComplex`: the barycentric subdivision of a cell surface.

## Main results

* `Published3.Links.CellSurface.eulerChar_eq_euler`
* `Published3.Links.CellSurface.eulerChar_flagComplex`
-/

open Finset Geometry.SimplicialComplex SmithConjecture.CellCount

namespace Published3.Links.CellSurface

/-- The Euler characteristic of a complex with finitely many faces, as a finite sum. -/
theorem eulerChar_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {F : Finset (Finset E)} (hF : ∀ s, s ∈ K.faces ↔ s ∈ F) :
    K.eulerChar = ∑ s ∈ F, (-1) ^ (s.card + 1) := by
  rw [eulerChar, finsum_subtype_eq_finsum_cond (f := fun s : Finset E => (-1 : ℤ) ^ (s.card + 1))
    (fun s => s ∈ K.faces)]
  exact finsum_cond_eq_sum_of_cond_iff _ fun _ => hF _

/-- **Complexes of dimension at most two.** The alternating count of the faces with one, two and
three vertices is the Euler characteristic. -/
theorem eulerChar_eq_euler {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {F : Finset (Finset E)} (hF : ∀ s, s ∈ K.faces ↔ s ∈ F)
    (h3 : ∀ s ∈ F, s.card ≤ 3) : K.eulerChar = euler F 1 := by
  have hcard : ∀ s ∈ F, ((-1) ^ (s.card + 1) : ℤ) = (if s.card = 1 then 1 else 0) -
      (if s.card = 1 + 1 then 1 else 0) + if s.card = 1 + 2 then 1 else 0 := fun s hs => by
    have h0 : 0 < s.card := card_pos.2 (K.nonempty_of_mem_faces ((hF s).2 hs))
    have h3 := h3 s hs
    interval_cases s.card <;> norm_num
  rw [eulerChar_eq_sum hF, sum_congr rfl hcard, sum_add_distrib, sum_sub_distrib, euler]
  simp only [sum_boole, cells]

variable {α : Type*} [DecidableEq α]

/-- The standard realisation of a complex with finitely many faces has the Euler characteristic
that its faces count. -/
theorem eulerChar_onFinsupp {P : PreAbstractSimplicialComplex α} {F : Finset (Finset α)}
    (hF : ∀ s, s ∈ P.faces ↔ s ∈ F) :
    (onFinsupp (𝕜 := ℝ) P).eulerChar = ∑ s ∈ F, (-1) ^ (s.card + 1) := by
  have hinj : Function.Injective fun i : α => Finsupp.single i (1 : ℝ) :=
    Finsupp.single_left_injective one_ne_zero
  rw [eulerChar_eq_sum (F := F.image fun u => u.image fun i => Finsupp.single i (1 : ℝ)),
    sum_image fun s _ t _ h => image_injective hinj h]
  · exact sum_congr rfl fun s _ => by rw [card_image_of_injective s hinj]
  · intro s
    rw [mem_image]
    constructor
    · intro hs
      obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hs
      exact ⟨u, (hF u).1 hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact (image_single_mem_faces_onFinsupp P u).2 ((hF u).2 hu)

/-- The flags of a finite family of finite sets, the empty one included. -/
def flags (P : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  P.powerset.filter fun c => ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s

/-- The members of `flags P`. -/
theorem mem_flags {P : Finset (Finset α)} {c : Finset (Finset α)} :
    c ∈ flags P ↔ c ⊆ P ∧ IsChain (· ⊆ ·) (c : Set (Finset α)) := by
  rw [flags, mem_filter, mem_powerset]
  exact and_congr_right fun _ =>
    ⟨fun h s hs t ht _ => h s hs t ht, fun h s hs t ht => h.total hs ht⟩

/-- The flags counted with signs. -/
def signedFlags (P : Finset (Finset α)) : ℤ :=
  ∑ c ∈ flags P, (-1) ^ c.card

/-- A flag that is not empty has a greatest member, and this is the union of its members. -/
theorem exists_greatest {c : Finset (Finset α)} (hc : IsChain (· ⊆ ·) (c : Set (Finset α)))
    (hne : c.Nonempty) : c.sup id ∈ c := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image c card hne
  have hle : ∀ y ∈ c, y ⊆ x := fun y hy => (hc.total hy hx).elim id fun h =>
    (eq_of_subset_of_card_le h (hmax y hy)).symm.subset
  rwa [show c.sup id = x from le_antisymm (Finset.sup_le hle) (le_sup (f := id) hx)]

/-- The flags that are not empty, sorted by their greatest members. -/
theorem sum_flags_erase_empty (P : Finset (Finset α)) :
    ∑ c ∈ (flags P).erase ∅, (-1 : ℤ) ^ (c.card + 1) =
      ∑ x ∈ P, signedFlags (P.filter (· ⊂ x)) := by
  simp only [signedFlags]
  rw [sum_sigma']
  refine sum_bij' (fun c _ => ⟨c.sup id, c.erase (c.sup id)⟩) (fun a _ => insert a.1 a.2)
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hne, hc⟩ := mem_erase.1 hc
    obtain ⟨hcP, hch⟩ := mem_flags.1 hc
    have hs := exists_greatest hch (nonempty_iff_ne_empty.2 hne)
    refine mem_sigma.2 ⟨hcP hs, mem_flags.2 ⟨fun y hy => ?_, hch.mono (erase_subset _ _)⟩⟩
    obtain ⟨hyn, hy⟩ := mem_erase.1 hy
    exact mem_filter.2 ⟨hcP hy, (le_sup (f := id) hy).lt_of_ne hyn⟩
  · rintro ⟨x, c⟩ hc
    obtain ⟨hx, hc⟩ := mem_sigma.1 hc
    obtain ⟨hcP, hch⟩ := mem_flags.1 hc
    refine mem_erase.2 ⟨(insert_nonempty x c).ne_empty, mem_flags.2
      ⟨insert_subset hx fun y hy => (mem_filter.1 (hcP hy)).1, ?_⟩⟩
    rw [coe_insert]
    exact hch.insert fun y hy _ => Or.inr (mem_filter.1 (hcP hy)).2.subset
  · intro c hc
    obtain ⟨hne, hc⟩ := mem_erase.1 hc
    exact insert_erase (exists_greatest (mem_flags.1 hc).2 (nonempty_iff_ne_empty.2 hne))
  · rintro ⟨x, c⟩ hc
    have hlt : ∀ y ∈ c, y ⊂ x := fun y hy =>
      (mem_filter.1 ((mem_flags.1 (mem_sigma.1 hc).2).1 hy)).2
    have hs : (insert x c).sup id = x := by
      rw [sup_insert, id, sup_eq_left]
      exact Finset.sup_le fun y hy => (hlt y hy).subset
    have he : (insert x c).erase x = c := erase_insert fun h => (hlt x h).ne rfl
    simp only [hs, he]
  · intro c hc
    obtain ⟨hne, hc⟩ := mem_erase.1 hc
    have := card_erase_add_one
      (exists_greatest (mem_flags.1 hc).2 (nonempty_iff_ne_empty.2 hne))
    rw [← this, pow_add, pow_add]
    norm_num

/-- The signed number of flags, from those below each member. -/
theorem signedFlags_eq (P : Finset (Finset α)) :
    signedFlags P = 1 - ∑ x ∈ P, signedFlags (P.filter (· ⊂ x)) := by
  have h0 : (∅ : Finset (Finset α)) ∈ flags P :=
    mem_flags.2 ⟨empty_subset P, by simp [IsChain]⟩
  rw [← sum_flags_erase_empty, signedFlags, ← add_sum_erase _ _ h0, card_empty, pow_zero,
    sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg (1 + ·) (sum_congr rfl fun c _ => by rw [pow_succ]; ring)

/-- The barycentric subdivision of the surface whose cells are the members of `F` with `m`, `m + 1`
and `m + 2` elements: its vertices are the cells and its simplices the flags of cells. -/
def flagComplex (F : Finset (Finset α)) (m : ℕ) : PreAbstractSimplicialComplex (Finset α) where
  faces := {c : Finset (Finset α) | c.Nonempty ∧ (∀ s ∈ c, s ∈ F ∧ m ≤ s.card ∧ s.card ≤ m + 2) ∧
    IsChain (· ⊆ ·) (c : Set (Finset α))}
  isRelLowerSet_faces := by
    rintro c ⟨hne, hF, hc⟩
    exact ⟨hne, fun d hd hne' => ⟨hne', fun s hs => hF s (hd hs), hc.mono (coe_subset.2 hd)⟩⟩

/-- **Cell surfaces.** The alternating count of the cells of a surface is the Euler characteristic
of its barycentric subdivision. -/
theorem eulerChar_flagComplex {F : Finset (Finset α)} {m : ℕ} (h : IsCellSurface F m) :
    (onFinsupp (𝕜 := ℝ) (flagComplex F m)).eulerChar = euler F m := by
  set P := F.filter fun s => m ≤ s.card ∧ s.card ≤ m + 2 with hP
  have hmem : ∀ {s}, s ∈ P ↔ s ∈ F ∧ m ≤ s.card ∧ s.card ≤ m + 2 := mem_filter
  set ρ : Finset α → ℤ := fun x => signedFlags (P.filter (· ⊂ x)) with hρ
  have hrec : ∀ x, ρ x = 1 - ∑ y ∈ P.filter (· ⊂ x), ρ y := fun x => by
    rw [hρ]
    dsimp only
    rw [signedFlags_eq]
    refine congrArg (1 - ·) (sum_congr rfl fun y hy => congrArg signedFlags ?_)
    rw [filter_filter]
    exact filter_congr fun z _ => ⟨And.right, fun hz => ⟨hz.trans (mem_filter.1 hy).2, hz⟩⟩
  have h0 : ∀ v ∈ cells F m, ρ v = 1 := fun v hv => by
    rw [hrec, filter_eq_empty_iff.2, sum_empty, sub_zero]
    intro s hs hsv
    have := card_lt_card hsv
    have := (hmem.1 hs).2.1
    have := (mem_cells.1 hv).2
    omega
  have h1 : ∀ e ∈ cells F (m + 1), ρ e = -1 := fun e he => by
    have hsub : P.filter (· ⊂ e) = sides F m e := by
      ext s
      rw [mem_filter, hmem, mem_sides]
      have := (mem_cells.1 he).2
      refine ⟨fun ⟨⟨hs, h1, h2⟩, h3⟩ => ?_, fun ⟨⟨hs, h1⟩, h2⟩ => ?_⟩
      · have := card_lt_card h3
        exact ⟨⟨hs, by omega⟩, h3.subset⟩
      · exact ⟨⟨hs, by omega, by omega⟩, h2.ssubset_of_ne fun h => by subst h; omega⟩
    rw [hrec, hsub, sum_congr rfl fun v hv => h0 v (mem_cells.2 (mem_sides.1 hv).1), sum_const,
      h.card_ends e he]
    norm_num
  have h2 : ∀ u ∈ cells F (m + 2), ρ u = 1 := fun u hu => by
    have hsub : P.filter (· ⊂ u) = sides F m u ∪ sides F (m + 1) u := by
      ext s
      rw [mem_filter, hmem, mem_union, mem_sides, mem_sides]
      have := (mem_cells.1 hu).2
      refine ⟨fun ⟨⟨hs, h1, h2⟩, h3⟩ => ?_, ?_⟩
      · have := card_lt_card h3
        rcases (show s.card = m ∨ s.card = m + 1 by omega) with h | h
        · exact Or.inl ⟨⟨hs, h⟩, h3.subset⟩
        · exact Or.inr ⟨⟨hs, h⟩, h3.subset⟩
      · rintro (⟨⟨hs, h1⟩, h2⟩ | ⟨⟨hs, h1⟩, h2⟩)
        · exact ⟨⟨hs, by omega, by omega⟩, h2.ssubset_of_ne fun h => by subst h; omega⟩
        · exact ⟨⟨hs, by omega, by omega⟩, h2.ssubset_of_ne fun h => by subst h; omega⟩
    have hdisj : Disjoint (sides F m u) (sides F (m + 1) u) := disjoint_left.2 fun s hs hs' => by
      have := (mem_sides.1 hs).1.2
      have := (mem_sides.1 hs').1.2
      omega
    have hcount : (sides F m u).card = (sides F (m + 1) u).card := by
      have key := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := sides F m u) (t := sides F (m + 1) u) (· ⊆ ·)
      rw [sum_congr rfl fun v hv => show (bipartiteAbove (· ⊆ ·) (sides F (m + 1) u) v).card = 2
          from h.card_between (mem_cells.2 (mem_sides.1 hv).1) hu (mem_sides.1 hv).2,
        sum_congr rfl fun e he => show (bipartiteBelow (· ⊆ ·) (sides F m u) e).card = 2 from ?_]
        at key
      · simpa using key
      · rw [← h.card_ends e (mem_cells.2 (mem_sides.1 he).1)]
        congr 1
        ext v
        rw [bipartiteBelow, mem_filter, mem_sides, mem_sides]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (mem_sides.1 he).2⟩, h.2⟩⟩
    rw [hrec, hsub, sum_union hdisj,
      sum_congr rfl fun v hv => h0 v (mem_cells.2 (mem_sides.1 hv).1),
      sum_congr rfl fun e he => h1 e (mem_cells.2 (mem_sides.1 he).1), sum_const, sum_const, hcount]
    simp
  have hcells : P = (cells F m ∪ cells F (m + 1)) ∪ cells F (m + 2) := by
    ext s
    simp only [hmem, mem_union, mem_cells]
    constructor
    · rintro ⟨hs, h1, h2⟩
      rcases (show s.card = m ∨ s.card = m + 1 ∨ s.card = m + 2 by omega) with h | h | h <;>
        simp [hs, h]
    · rintro ((⟨hs, h⟩ | ⟨hs, h⟩) | ⟨hs, h⟩) <;> exact ⟨hs, by omega, by omega⟩
  have hd : ∀ {i j}, i ≠ j → Disjoint (cells F i) (cells F j) := fun hij =>
    disjoint_left.2 fun s hs hs' => hij ((mem_cells.1 hs).2.symm.trans (mem_cells.1 hs').2)
  rw [eulerChar_onFinsupp (F := (flags P).erase ∅), sum_flags_erase_empty]
  · change ∑ x ∈ P, ρ x = _
    rw [hcells, sum_union (disjoint_union_left.2 ⟨hd (by omega), hd (by omega)⟩),
      sum_union (hd (by omega)), sum_congr rfl h0, sum_congr rfl h1, sum_congr rfl h2, euler]
    simp only [sum_const, nsmul_eq_mul]
    ring
  · intro c
    rw [mem_erase, mem_flags, ← nonempty_iff_ne_empty]
    exact and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun h s hs => hmem.2 (h s hs), fun h s hs => hmem.1 (h hs)⟩

end Published3.Links.CellSurface
