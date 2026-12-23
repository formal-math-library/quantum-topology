/-
Spaces that are built from finitely many cells of any shape.
-/
import Canon.Lemmas.Topology.CollapseSuspend
import Canon.Lemmas.Topology.CompactQuotient

/-!
# Spaces built from cells

A compact Hausdorff space with a base point can be built by attaching finitely many compact spaces,
its cells, one after the other.  A cell is attached along a subset, its boundary.  The step in which
one cell is attached is a cofibre sequence: the quotient is the cell with its boundary collapsed to
the base point.

## Main definitions

* `StatementNotions.KhovanovFlow.IsCellular`: a space that is built from cells.
* `StatementNotions.KhovanovFlow.part`: the part of the space that is built from some of the cells.
* `StatementNotions.KhovanovFlow.IsCellQuotient`: the quotient of one cell by its boundary.

## Main results

* `StatementNotions.KhovanovFlow.IsCellular.exists_isCofibreSequence`: attaching one cell.
-/

open Set Topology

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} {K : ι → Type*} [∀ x, TopologicalSpace (K x)]

/-- A space `X` with a base point `pt` is *built from the cells* `K x` with the boundaries `B x` by
the maps `q x : K x → X`, if every point other than the base point is the image of exactly one point
outside the boundaries, and the boundary of a cell is sent to the base point and to cells of lower
levels. -/
structure IsCellular (g : ι → ℕ) (B : ∀ x, Set (K x)) {X : Type*} [TopologicalSpace X] (pt : X)
    (q : ∀ x, K x → X) : Prop where
  continuous : ∀ x, Continuous (q x)
  exists_eq : ∀ p, p ≠ pt → ∃ x, ∃ a ∉ B x, q x a = p
  ne_pt : ∀ x, ∀ a ∉ B x, q x a ≠ pt
  sigma_eq : ∀ x y, ∀ a ∉ B x, ∀ b ∉ B y, q x a = q y b → (⟨x, a⟩ : Σ x, K x) = ⟨y, b⟩
  boundary : ∀ x, ∀ a ∈ B x, q x a = pt ∨ ∃ y, g y < g x ∧ ∃ b, q y b = q x a

/-- A space `P` with a base point `p` is the *quotient of a cell* `K` by its boundary `B`, by the
map `c : K → P`.  If the boundary is empty, then the base point is a further point. -/
structure IsCellQuotient {K P : Type*} [TopologicalSpace K] [TopologicalSpace P] (B : Set K) (p : P)
    (c : K → P) : Prop where
  continuous : Continuous c
  exists_eq : ∀ y, y ≠ p → ∃ a, c a = y
  eq_iff : ∀ a, c a = p ↔ a ∈ B
  eq_of_eq : ∀ a ∉ B, ∀ b, c a = c b → a = b

section Part

variable {X : Type*}

/-- The part of a space that is built from the cells in the set `S` and the base point. -/
def part (pt : X) (q : ∀ x, K x → X) (S : Set ι) : Set X :=
  insert pt (⋃ x ∈ S, range (q x))

omit [∀ x, TopologicalSpace (K x)] in
/-- The base point lies in every part. -/
theorem pt_mem_part (pt : X) (q : ∀ x, K x → X) (S : Set ι) : pt ∈ part pt q S :=
  mem_insert _ _

omit [∀ x, TopologicalSpace (K x)] in
/-- The cells in `S` lie in the part built from `S`. -/
theorem mem_part {pt : X} {q : ∀ x, K x → X} {S : Set ι} {x : ι} (hx : x ∈ S) (a : K x) :
    q x a ∈ part pt q S :=
  Or.inr (mem_biUnion hx (mem_range_self a))

omit [∀ x, TopologicalSpace (K x)] in
/-- The points of a part. -/
theorem mem_part_iff {pt : X} {q : ∀ x, K x → X} {S : Set ι} {p : X} :
    p ∈ part pt q S ↔ p = pt ∨ ∃ x ∈ S, ∃ a, q x a = p := by
  simp [part]

omit [∀ x, TopologicalSpace (K x)] in
/-- A larger set of cells gives a larger part. -/
theorem part_mono (pt : X) (q : ∀ x, K x → X) {S S' : Set ι} (h : S ⊆ S') :
    part pt q S ⊆ part pt q S' :=
  insert_subset_insert (biUnion_subset_biUnion_left h)

omit [∀ x, TopologicalSpace (K x)] in
/-- The part with one further cell. -/
theorem part_insert (pt : X) (q : ∀ x, K x → X) (S : Set ι) (x : ι) :
    part pt q (insert x S) = part pt q S ∪ range (q x) := by
  ext p
  simp only [mem_part_iff, mem_insert_iff, mem_union, mem_range]
  constructor
  · rintro (h | ⟨y, rfl | hy, a, ha⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨a, ha⟩
    · exact Or.inl (Or.inr ⟨y, hy, a, ha⟩)
  · rintro ((h | ⟨y, hy, a, ha⟩) | ⟨a, ha⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, Or.inr hy, a, ha⟩
    · exact Or.inr ⟨x, Or.inl rfl, a, ha⟩

end Part

namespace IsCellular

variable {g : ι → ℕ} {B : ∀ x, Set (K x)} {X : Type*} [TopologicalSpace X] {pt : X}
  {q : ∀ x, K x → X}

/-- All cells together build the whole space. -/
theorem part_univ (h : IsCellular g B pt q) : part pt q univ = univ := by
  refine eq_univ_of_forall fun p => mem_part_iff.2 ?_
  by_cases hp : p = pt
  · exact Or.inl hp
  · obtain ⟨x, a, -, hxa⟩ := h.exists_eq p hp
    exact Or.inr ⟨x, mem_univ x, a, hxa⟩

/-- A part built from finitely many compact cells is compact. -/
theorem isCompact_part [∀ x, CompactSpace (K x)] (h : IsCellular g B pt q) {S : Set ι}
    (hS : S.Finite) : IsCompact (part pt q S) :=
  isCompact_singleton.union (hS.isCompact_biUnion fun x _ => isCompact_range (h.continuous x))

/-- Every point of a cell that is not sent to the base point has the image of a point outside the
boundaries, of the same cell or of a cell of a lower level. -/
theorem exists_notMem_boundary (h : IsCellular g B pt q) {y : ι} {b : K y} (hb : q y b ≠ pt) :
    ∃ z, (z = y ∨ g z < g y) ∧ ∃ c ∉ B z, q z c = q y b := by
  induction hn : g y using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hbB : b ∈ B y
    · rcases h.boundary y b hbB with h1 | ⟨y', hy', b', hb'⟩
      · exact absurd h1 hb
      · obtain ⟨z, hz, c, hc, hzc⟩ := ih (g y') (hn ▸ hy') (by rwa [hb']) rfl
        refine ⟨z, Or.inr ?_, c, hc, hzc.trans hb'⟩
        rcases hz with rfl | hz
        · exact hn ▸ hy'
        · exact hn ▸ hz.trans hy'
    · exact ⟨y, Or.inl rfl, b, hbB, rfl⟩

/-- If a set of cells contains all cells of lower levels than its members and than one further
cell, then exactly the boundary of the further cell is sent to the part built from the set. -/
theorem map_mem_part_iff (h : IsCellular g B pt q) {S : Set ι}
    (hS : ∀ y ∈ S, ∀ z, g z < g y → z ∈ S) {x : ι} (hx : x ∉ S) (hxS : ∀ z, g z < g x → z ∈ S)
    (a : K x) :
    q x a ∈ part pt q S ↔ a ∈ B x := by
  constructor
  · intro ha
    by_contra haB
    rcases mem_part_iff.1 ha with h1 | ⟨y, hy, b, hb⟩
    · exact h.ne_pt x a haB h1
    · obtain ⟨z, hz, c, hc, hzc⟩ := h.exists_notMem_boundary (b := b) (hb ▸ h.ne_pt x a haB)
      have e := congrArg Sigma.fst (h.sigma_eq z x c hc a haB (hzc.trans hb))
      change z = x at e
      subst e
      rcases hz with rfl | hz
      · exact hx hy
      · exact hx (hS y hy _ hz)
  · intro ha
    rcases h.boundary x a ha with h1 | ⟨y, hy, b, hb⟩
    · exact mem_part_iff.2 (Or.inl h1)
    · exact mem_part_iff.2 (Or.inr ⟨y, hxS y hy, b, hb⟩)

/-- **Attaching one cell.**  Let `S` be a finite set of cells that contains all cells of lower
levels than its members and than one further cell `K x`.  The part built from `S`, the part built
from `S` and `K x`, and the quotient of `K x` by its boundary form a cofibre sequence. -/
theorem exists_isCofibreSequence [T2Space X] [∀ x, CompactSpace (K x)] (h : IsCellular g B pt q)
    {S : Set ι} (hfin : S.Finite) (hS : ∀ y ∈ S, ∀ z, g z < g y → z ∈ S) {x : ι} (hx : x ∉ S)
    (hxS : ∀ z, g z < g x → z ∈ S) (hB : Cofibred (B x)) {P : Type*} [TopologicalSpace P]
    [T2Space P] {p : P} {c : K x → P} (hc : IsCellQuotient (B x) p c) :
    ∃ k : C(part pt q (insert x S), P), (∀ a, k ⟨q x a, mem_part (mem_insert x S) a⟩ = c a) ∧
      (∀ y, y.1 ∈ part pt q S → k y = p) ∧
        IsCofibreSequence (P := .of (part pt q S) ⟨pt, pt_mem_part pt q S⟩)
          (Q := .of (part pt q (insert x S)) ⟨pt, pt_mem_part pt q _⟩) (R := .of P p)
          ⟨inclusion (part_mono pt q (subset_insert x S)), continuous_inclusion _⟩ k := by
  have hA : CompactSpace (part pt q S) := isCompact_iff_compactSpace.1 (h.isCompact_part hfin)
  set Y : Set X := part pt q (insert x S) with hY
  set i : part pt q S → Y := inclusion (part_mono pt q (subset_insert x S)) with hi
  have hic : Continuous i := continuous_inclusion _
  set π : C(K x, Y) :=
    ⟨fun a => ⟨q x a, mem_part (mem_insert x S) a⟩, (h.continuous x).subtype_mk _⟩ with hπ
  have hYc : CompactSpace Y := isCompact_iff_compactSpace.1 (h.isCompact_part (hfin.insert x))
  -- the part is glued from the smaller part and the cell
  have hs : ∀ y : Y, y.1 ∈ part pt q S ∨ ∃ a, π a = y := by
    rintro ⟨y, hy⟩
    rw [hY, part_insert] at hy
    exact hy.imp id fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩
  have hmem : ∀ a, (π a).1 ∈ part pt q S ↔ a ∈ B x := h.map_mem_part_iff hS hx hxS
  have hinj : ∀ a a', π a = π a' → a = a' ∨ (a ∈ B x ∧ a' ∈ B x) := by
    intro a a' haa
    by_cases ha : a ∈ B x
    · exact Or.inr ⟨ha, (hmem a').1 (haa ▸ (hmem a).2 ha)⟩
    · have ha' : a' ∉ B x := fun ha' => ha ((hmem a).1 (haa ▸ (hmem a').2 ha'))
      have he := h.sigma_eq x x a ha a' ha' (congrArg Subtype.val haa)
      exact Or.inl (eq_of_heq (Sigma.mk.inj he).2)
  have hq : IsQuotientMap (Sum.elim i π) := by
    refine IsQuotientMap.of_compact_t2 (hic.sumElim π.continuous) fun y => ?_
    rcases hs y with hy | ⟨a, rfl⟩
    · exact ⟨Sum.inl ⟨y, hy⟩, rfl⟩
    · exact ⟨Sum.inr a, rfl⟩
  obtain ⟨k, hk⟩ := exists_lift hq
    (⟨Sum.elim (fun _ => p) c, continuous_const.sumElim hc.continuous⟩ :
      C(part pt q S ⊕ K x, P)) (by
      rintro (b | a) (b' | a') hzz
      · rfl
      · exact ((hc.eq_iff a').2 ((hmem a').1 (congrArg Subtype.val hzz ▸ b.2))).symm
      · exact (hc.eq_iff a).2 ((hmem a).1 (congrArg Subtype.val hzz ▸ b'.2))
      · rcases hinj a a' hzz with rfl | ⟨ha, ha'⟩
        · rfl
        · exact ((hc.eq_iff a).2 ha).trans ((hc.eq_iff a').2 ha').symm)
  have hkA : ∀ y : Y, y.1 ∈ part pt q S → k y = p := fun y hy => hk (Sum.inl ⟨y, hy⟩)
  have hkK : ∀ a, k (π a) = c a := fun a => hk (Sum.inr a)
  have hkp : ∀ y : Y, k y = p ↔ y.1 ∈ part pt q S := by
    refine fun y => ⟨fun hy => ?_, hkA y⟩
    rcases hs y with h1 | ⟨a, rfl⟩
    · exact h1
    · exact (hmem a).2 ((hc.eq_iff a).1 (hkK a ▸ hy))
  have hr : ∀ y : Y, y ∈ range i ↔ y.1 ∈ part pt q S :=
    fun y => ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  have hcof : Cofibred (range i) := by
    have e : range i = Subtype.val ⁻¹' part pt q S := Set.ext hr
    rw [e]
    have : CompactSpace (Subtype.val ⁻¹' part pt q S : Set Y) := by
      rw [← e]
      exact isCompact_iff_compactSpace.1 (isCompact_range hic)
    refine hB.of_attach π ?_ hmem hinj
    refine IsQuotientMap.of_compact_t2 (continuous_subtype_val.sumElim π.continuous) fun y => ?_
    rcases hs y with hy | ⟨a, rfl⟩
    · exact ⟨Sum.inl ⟨y, hy⟩, rfl⟩
    · exact ⟨Sum.inr a, rfl⟩
  have hcoll : IsCollapse (range i) k := by
    refine ⟨IsQuotientMap.of_compact_t2 k.continuous fun y => ?_, fun y y' => ?_⟩
    · by_cases hy : y = p
      · exact ⟨⟨pt, pt_mem_part pt q _⟩, (hkA _ (pt_mem_part pt q S)).trans hy.symm⟩
      · obtain ⟨a, rfl⟩ := hc.exists_eq y hy
        exact ⟨π a, hkK a⟩
    · rw [hr, hr, ← hkp, ← hkp]
      constructor
      · intro hyy
        by_cases hy : k y = p
        · exact Or.inr ⟨hy, hyy ▸ hy⟩
        · have hy' : k y' ≠ p := hyy ▸ hy
          rcases hs y with h1 | ⟨a, rfl⟩
          · exact absurd (hkA y h1) hy
          rcases hs y' with h1 | ⟨a', rfl⟩
          · exact absurd (hkA y' h1) hy'
          rw [hkK, hkK] at hyy
          have ha : a ∉ B x := fun ha => hy ((hkK a).trans ((hc.eq_iff a).2 ha))
          exact Or.inl (congrArg π (hc.eq_of_eq a ha a' hyy))
      · rintro (rfl | ⟨h1, h2⟩)
        · rfl
        · exact h1.trans h2.symm
  have hpt : IsClosed ({⟨pt, pt_mem_part pt q _⟩} : Set Y) := isClosed_singleton
  exact ⟨k, hkK, hkA, ⟨IsEmbedding.inclusion (part_mono pt q (subset_insert x S)), rfl, hcof, hcoll,
    hkA _ (pt_mem_part pt q S), hpt⟩⟩

end IsCellular

end StatementNotions.KhovanovFlow
