/-
Exchanges in finite complexes given by their sets of faces, the empty face included.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin

/-!
# Exchanges in finite complexes

A finite complex is handled here as the set of its faces with the empty face included
(`Pachner.IsFiniteComplex`), so that the link of a maximal face is `{∅}`. For disjoint sets `A`
and `Q` of vertices such that the link of `A` is the join of the boundary of `Q` with a further
complex `W`, the exchange `Pachner.exchange K A Q` replaces `A * ∂Q * W` by `∂A * Q * W`. For
`W = {∅}` this is a bistellar move and for `Q` one new vertex it is a stellar subdivision.

* `Pachner.IsExchange.symm`, `Pachner.IsExchange.exchange_exchange`: exchanges are reversible.
* `Pachner.IsExchange.exchange_singleton`: starring `A` before and `Q` after the exchange gives
  the same complex.
* `Pachner.link_exchange`, `Pachner.link_exchange_of_not_mem`,
  `Pachner.mem_link_exchange_of_subset`: links in the result.
* `Pachner.exchange_comm`: exchanging inside the link of a starred face.
-/

open Finset

namespace Pachner

variable {V : Type*} [DecidableEq V]

/-- A finite complex with the empty face included. -/
structure IsFiniteComplex (K : Set (Finset V)) : Prop where
  /-- The empty set is a face. -/
  empty_mem : ∅ ∈ K
  /-- Subsets of faces are faces. -/
  mem_of_subset : ∀ {s t : Finset V}, s ∈ K → t ⊆ s → t ∈ K
  /-- There are finitely many vertices. -/
  bounded : ∃ U : Finset V, ∀ t ∈ K, t ⊆ U

omit [DecidableEq V] in
/-- Outside any finite set there is a point that is no vertex of a finite complex. -/
theorem IsFiniteComplex.exists_fresh [Infinite V] {K : Set (Finset V)} (hK : IsFiniteComplex K)
    (S : Finset V) : ∃ a, a ∉ S ∧ ∀ t ∈ K, a ∉ t := by
  classical
  obtain ⟨U, hU⟩ := hK.bounded
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (S ∪ U)
  exact ⟨a, fun h => ha (mem_union_left _ h), fun t ht h => ha (mem_union_right _ (hU t ht h))⟩

/-- The link of `X`, containing the empty face exactly when `X` is a face. -/
def link (K : Set (Finset V)) (X : Finset V) : Set (Finset V) :=
  {t | Disjoint X t ∧ X ∪ t ∈ K}

/-- Membership in a link. -/
theorem mem_link {K : Set (Finset V)} {X t : Finset V} :
    t ∈ link K X ↔ Disjoint X t ∧ X ∪ t ∈ K :=
  Iff.rfl

/-- The link of a face of a finite complex is a finite complex. -/
theorem IsFiniteComplex.link {K : Set (Finset V)} (hK : IsFiniteComplex K) {X : Finset V}
    (hX : X ∈ K) : IsFiniteComplex (link K X) where
  empty_mem := ⟨disjoint_empty_right X, by rwa [union_empty]⟩
  mem_of_subset hs hts := ⟨hs.1.mono_right hts,
    hK.mem_of_subset hs.2 (union_subset_union_right hts)⟩
  bounded := hK.bounded.imp fun _ hU t ht => subset_union_right.trans (hU _ ht.2)

/-- The link of a face in a link is the link of the union. -/
theorem link_link (K : Set (Finset V)) {X Y : Finset V} (h : Disjoint X Y) :
    link (link K X) Y = link K (X ∪ Y) := by
  ext t
  simp only [mem_link, disjoint_union_left, disjoint_union_right, union_assoc]
  tauto

/-- The boundary of the simplex on `A`, the empty face included. -/
def boundary (A : Finset V) : Set (Finset V) :=
  {t | t ⊂ A}

omit [DecidableEq V] in
/-- Membership in the boundary of a simplex. -/
theorem mem_boundary {A t : Finset V} : t ∈ boundary A ↔ t ⊆ A ∧ ¬A ⊆ t :=
  Iff.rfl

/-- The exchange along `A` and `Q`: the faces not containing `A`, and the sets not containing `A`
whose vertices outside `Q` form a face with `A`. -/
def exchange (K : Set (Finset V)) (A Q : Finset V) : Set (Finset V) :=
  {t | ¬A ⊆ t ∧ (t ∈ K ∨ A ∪ t \ Q ∈ K)}

/-- Membership in an exchange. -/
theorem mem_exchange {K : Set (Finset V)} {A Q t : Finset V} :
    t ∈ exchange K A Q ↔ ¬A ⊆ t ∧ (t ∈ K ∨ A ∪ t \ Q ∈ K) :=
  Iff.rfl

/-- An exchange can be made along `A` and `Q` when `A` is a face, `Q` is none and the link of `A`
is the join of the boundary of `Q` with the faces of that link disjoint from `Q`. -/
structure IsExchange (K : Set (Finset V)) (A Q : Finset V) : Prop where
  /-- `A` is nonempty. -/
  nonempty_left : A.Nonempty
  /-- `Q` is nonempty. -/
  nonempty_right : Q.Nonempty
  /-- `A` and `Q` are disjoint. -/
  disjoint : Disjoint A Q
  /-- `A` is a face. -/
  mem : A ∈ K
  /-- `Q` is no face. -/
  not_mem : Q ∉ K
  /-- The link of `A` is a join with the boundary of `Q`. -/
  union_mem : ∀ t, Disjoint A t → ¬Q ⊆ t → A ∪ t \ Q ∈ K → A ∪ t ∈ K

/-- A single vertex outside a complex can be exchanged for any nonempty face. -/
theorem isExchange_singleton {K : Set (Finset V)} {A : Finset V}
    (hA : A.Nonempty) (hAK : A ∈ K) {a : V} (ha : ∀ t ∈ K, a ∉ t) : IsExchange K A {a} where
  nonempty_left := hA
  nonempty_right := singleton_nonempty a
  disjoint := disjoint_singleton_right.2 (ha A hAK)
  mem := hAK
  not_mem h := ha _ h (mem_singleton_self a)
  union_mem t _ hQ h := by
    rw [singleton_subset_iff] at hQ
    rwa [sdiff_singleton_eq_erase, erase_eq_of_notMem hQ] at h

/-- The exchange of a finite complex is a finite complex. -/
theorem IsFiniteComplex.exchange {K : Set (Finset V)} (hK : IsFiniteComplex K) {A : Finset V}
    (hA : A.Nonempty) (Q : Finset V) : IsFiniteComplex (exchange K A Q) where
  empty_mem := ⟨fun h => hA.ne_empty (subset_empty.1 h), Or.inl hK.empty_mem⟩
  mem_of_subset hs hts := ⟨fun h => hs.1 (h.trans hts), hs.2.imp (hK.mem_of_subset · hts)
    (hK.mem_of_subset · (union_subset_union_right (sdiff_subset_sdiff hts subset_rfl)))⟩
  bounded := by
    obtain ⟨U, hU⟩ := hK.bounded
    refine ⟨U ∪ Q, fun t ht x hx => ?_⟩
    by_cases hxQ : x ∈ Q
    · exact mem_union_right _ hxQ
    refine mem_union_left _ ?_
    rcases ht.2 with h | h
    · exact hU t h hx
    · exact hU _ h (mem_union_right _ (mem_sdiff.2 ⟨hx, hxQ⟩))

namespace IsExchange

variable {K : Set (Finset V)} {A Q : Finset V}

/-- A set containing `Q` is no face before the exchange. -/
theorem not_subset (h : IsExchange K A Q) (hK : IsFiniteComplex K) {t : Finset V} (ht : t ∈ K) :
    ¬Q ⊆ t :=
  fun hQ => h.not_mem (hK.mem_of_subset ht hQ)

/-- A set is a face with `A` exactly when it does not contain `Q` and its part outside `Q` is a
face with `A`. -/
theorem union_mem_iff (h : IsExchange K A Q) (hK : IsFiniteComplex K) {t : Finset V}
    (ht : Disjoint A t) : A ∪ t ∈ K ↔ ¬Q ⊆ t ∧ A ∪ t \ Q ∈ K :=
  ⟨fun hm => ⟨fun hQ => h.not_subset hK hm (hQ.trans subset_union_right),
    hK.mem_of_subset hm (union_subset_union_right sdiff_subset)⟩,
    fun hm => h.union_mem t ht hm.1 hm.2⟩

/-- A set not containing `Q` that is a face with `A` outside `Q` is a face with `A`. -/
theorem union_mem' (h : IsExchange K A Q) {t : Finset V} (hQ : ¬Q ⊆ t)
    (hm : A ∪ t \ Q ∈ K) : A ∪ t ∈ K := by
  have e : A ∪ (t \ A) \ Q = A ∪ t \ Q := by grind
  have := h.union_mem (t \ A) disjoint_sdiff (fun hc => hQ (hc.trans sdiff_subset)) (e ▸ hm)
  rwa [union_sdiff_self_eq_union] at this

/-- The exchanged faces. -/
theorem union_mem_exchange_iff (h : IsExchange K A Q) (hK : IsFiniteComplex K) {t : Finset V}
    (ht : Disjoint Q t) : Q ∪ t ∈ exchange K A Q ↔ ¬A ⊆ t ∧ A ∪ t ∈ K := by
  have e : (Q ∪ t) \ Q = t := by rw [union_sdiff_left, sdiff_eq_self_of_disjoint ht.symm]
  have e' : A ⊆ Q ∪ t ↔ A ⊆ t :=
    ⟨fun hs => h.disjoint.left_le_of_le_sup_left hs, fun hs => hs.trans subset_union_right⟩
  rw [mem_exchange, e, e']
  exact and_congr_right fun _ =>
    ⟨fun hm => hm.resolve_left fun hm => h.not_subset hK hm subset_union_left, Or.inr⟩

/-- The reverse exchange can be made. -/
theorem symm (h : IsExchange K A Q) (hK : IsFiniteComplex K) :
    IsExchange (exchange K A Q) Q A where
  nonempty_left := h.nonempty_right
  nonempty_right := h.nonempty_left
  disjoint := h.disjoint.symm
  mem := by
    have := (h.union_mem_exchange_iff hK (disjoint_empty_right Q)).2
      ⟨fun hA => h.nonempty_left.ne_empty (subset_empty.1 hA), by rw [union_empty]; exact h.mem⟩
    rwa [union_empty] at this
  not_mem hA := hA.1 subset_rfl
  union_mem t ht hA hm := by
    rw [h.union_mem_exchange_iff hK (ht.mono_right sdiff_subset), union_sdiff_self_eq_union] at hm
    exact (h.union_mem_exchange_iff hK ht).2 ⟨hA, hm.2⟩

/-- The faces of the link of `Q` after the exchange that are disjoint from `A` are those of the
link of `A` before it that are disjoint from `Q`. -/
theorem union_mem_exchange_iff_of_disjoint (h : IsExchange K A Q) (hK : IsFiniteComplex K)
    {w : Finset V} (hA : Disjoint A w) (hQ : Disjoint Q w) :
    Q ∪ w ∈ exchange K A Q ↔ A ∪ w ∈ K := by
  rw [h.union_mem_exchange_iff hK hQ, and_iff_right]
  exact fun hs => h.nonempty_left.ne_empty (disjoint_self.1 (hA.mono_right hs))

/-- The reverse exchange undoes the exchange. -/
theorem exchange_exchange (h : IsExchange K A Q) (hK : IsFiniteComplex K) :
    Pachner.exchange (Pachner.exchange K A Q) Q A = K := by
  ext t
  have hd : Disjoint Q ((t \ A) \ Q) := disjoint_sdiff
  have e1 : Q ∪ t \ A = Q ∪ (t \ A) \ Q := (union_sdiff_self_eq_union ..).symm
  have e2 : A ∪ (t \ A) \ Q = A ∪ t \ Q := by grind
  rw [mem_exchange, e1, h.union_mem_exchange_iff hK hd, e2, mem_exchange]
  constructor
  · rintro ⟨hQ, ⟨hA, ht | hm⟩ | ⟨-, hm⟩⟩
    · exact ht
    all_goals exact hK.mem_of_subset (h.union_mem' hQ hm) subset_union_right
  · intro ht
    refine ⟨h.not_subset hK ht, ?_⟩
    by_cases hA : A ⊆ t
    · refine Or.inr ⟨fun hs => ?_, hK.mem_of_subset ht (union_subset hA sdiff_subset)⟩
      obtain ⟨x, hx⟩ := h.nonempty_left
      exact (mem_sdiff.1 (mem_sdiff.1 (hs hx)).1).2 hx
    · exact Or.inl ⟨hA, Or.inl ht⟩

/-- Starring `A` before the exchange and `Q` after it at the same new vertex gives the same
complex. -/
theorem exchange_singleton (h : IsExchange K A Q) (hK : IsFiniteComplex K) {a : V}
    (haA : a ∉ A) (haQ : a ∉ Q) :
    Pachner.exchange (Pachner.exchange K A Q) Q {a} = Pachner.exchange K A {a} := by
  ext t
  have hd : Disjoint Q ((t \ {a}) \ Q) := disjoint_sdiff
  have e1 : Q ∪ t \ {a} = Q ∪ (t \ {a}) \ Q := (union_sdiff_self_eq_union ..).symm
  have e2 : A ⊆ (t \ {a}) \ Q ↔ A ⊆ t :=
    ⟨fun hs => hs.trans (sdiff_subset.trans sdiff_subset), fun hs x hx => mem_sdiff.2
      ⟨mem_sdiff.2 ⟨hs hx, fun ha => haA (mem_singleton.1 ha ▸ hx)⟩,
        disjoint_left.1 h.disjoint hx⟩⟩
  have e3 : Q ⊆ t \ {a} ↔ Q ⊆ t :=
    ⟨fun hs => hs.trans sdiff_subset, fun hs x hx => mem_sdiff.2
      ⟨hs hx, fun ha => haQ (mem_singleton.1 ha ▸ hx)⟩⟩
  rw [mem_exchange (K := Pachner.exchange K A Q), e1, h.union_mem_exchange_iff hK hd, e2,
    mem_exchange, mem_exchange]
  constructor
  · rintro ⟨hQ, ⟨hA, ht | hm⟩ | ⟨hA, hm⟩⟩
    · exact ⟨hA, Or.inl ht⟩
    · exact ⟨hA, Or.inl (hK.mem_of_subset (h.union_mem' hQ hm) subset_union_right)⟩
    · exact ⟨hA, Or.inr (h.union_mem' (mt e3.1 hQ) hm)⟩
  · rintro ⟨hA, ht | hm⟩
    · exact ⟨h.not_subset hK ht, Or.inl ⟨hA, Or.inl ht⟩⟩
    · refine ⟨fun hs => h.not_subset hK hm ((e3.2 hs).trans subset_union_right),
        Or.inr ⟨hA, hK.mem_of_subset hm (union_subset_union_right sdiff_subset)⟩⟩

/-- The link of a set meeting neither side condition is exchanged along what is left of `A` and
`Q`. -/
theorem link (h : IsExchange K A Q) {X : Finset V} (hA : ¬A ⊆ X) (hQ : ¬Q ⊆ X)
    (hX : X ∪ A ∈ K) (hK : IsFiniteComplex K) :
    IsExchange (Pachner.link K X) (A \ X) (Q \ X) where
  nonempty_left := sdiff_nonempty.2 hA
  nonempty_right := sdiff_nonempty.2 hQ
  disjoint := h.disjoint.mono sdiff_subset sdiff_subset
  mem := ⟨disjoint_sdiff, by rwa [union_sdiff_self_eq_union]⟩
  not_mem hm := h.not_subset hK hm.2 (union_sdiff_self_eq_union (s := X) (t := Q) ▸
    subset_union_right : Q ⊆ X ∪ Q \ X)
  union_mem t ht hQt hm := by
    obtain ⟨hd, hm⟩ := hm
    have hdt : Disjoint X t := by
      rw [disjoint_left]
      intro x hx hxt
      exact disjoint_left.1 hd hx (mem_union_right _
        (mem_sdiff.2 ⟨hxt, fun hq => (mem_sdiff.1 hq).2 hx⟩))
    refine ⟨disjoint_union_right.2 ⟨disjoint_sdiff, hdt⟩, ?_⟩
    have e : X ∪ (A \ X ∪ t) = A ∪ (X ∪ t) := by grind
    rw [e]
    refine h.union_mem' (fun hs => hQt fun x hx => ?_) (hK.mem_of_subset hm ?_)
    · exact (mem_union.1 (hs (mem_sdiff.1 hx).1)).resolve_left (mem_sdiff.1 hx).2
    · grind

end IsExchange

/-- The link of a set `X` not containing `Q`, in the exchange, when `X` makes a face with `A`. -/
theorem link_exchange {K : Set (Finset V)} {A Q : Finset V} (h : IsExchange K A Q)
    (hK : IsFiniteComplex K) {X : Finset V} (hQ : ¬Q ⊆ X) :
    link (exchange K A Q) X = exchange (link K X) (A \ X) (Q \ X) := by
  ext t
  simp only [mem_link, mem_exchange]
  have e1 : A ⊆ X ∪ t ↔ A \ X ⊆ t := (sdiff_le_iff (a := A) (b := X) (c := t)).symm
  rw [e1]
  constructor
  · rintro ⟨hd, hA, hm | hm⟩
    · exact ⟨hA, Or.inl ⟨hd, hm⟩⟩
    · refine ⟨hA, Or.inr ⟨disjoint_union_right.2 ⟨disjoint_sdiff, hd.mono_right sdiff_subset⟩,
        hK.mem_of_subset (h.union_mem' (t := X ∪ t \ Q) (fun hs => hQ fun x hx => ?_)
          (hK.mem_of_subset hm ?_)) ?_⟩⟩
      · exact (mem_union.1 (hs hx)).resolve_right fun hxt => (mem_sdiff.1 hxt).2 hx
      · grind
      · intro x
        simp only [mem_union, mem_sdiff]
        have h' : x ∈ X → x ∉ t := fun hx => disjoint_left.1 hd hx
        tauto
  · rintro ⟨hA, ⟨hd, hm⟩ | ⟨hd, hm⟩⟩
    · exact ⟨hd, hA, Or.inl hm⟩
    · refine ⟨?_, hA, Or.inr (hK.mem_of_subset hm ?_)⟩
      · rw [disjoint_left]
        intro x hx hxt
        exact disjoint_left.1 hd hx (mem_union_right _
          (mem_sdiff.2 ⟨hxt, fun hq => (mem_sdiff.1 hq).2 hx⟩))
      · grind

/-- The link of a set not containing `Q` that makes no face with `A` is not changed. -/
theorem link_exchange_of_not_mem {K : Set (Finset V)} {A Q : Finset V} (h : IsExchange K A Q)
    (hK : IsFiniteComplex K) {X : Finset V} (hQ : ¬Q ⊆ X) (hX : X ∪ A ∉ K) :
    link (exchange K A Q) X = link K X := by
  rw [link_exchange h hK hQ]
  ext t
  simp only [mem_exchange]
  constructor
  · rintro ⟨-, hm | hm⟩
    · exact hm
    · refine absurd (hK.mem_of_subset hm.2 ?_) hX
      grind
  · intro ht
    refine ⟨fun hs => hX (hK.mem_of_subset ht.2 ?_), Or.inl ht⟩
    grind

/-- The faces of the link of a set containing `Q` after the exchange. -/
theorem mem_link_exchange_of_subset {K : Set (Finset V)} {A Q : Finset V} (h : IsExchange K A Q)
    (hK : IsFiniteComplex K) {X t : Finset V} (hQ : Q ⊆ X) :
    t ∈ link (exchange K A Q) X ↔ Disjoint X t ∧ ¬A ⊆ X ∪ t ∧ A ∪ (X \ Q) ∪ t ∈ K := by
  rw [mem_link, mem_exchange]
  refine and_congr_right fun hd => and_congr_right fun _ => ?_
  have hdQ : Disjoint Q t := hd.mono_left hQ
  have e : A ∪ (X ∪ t) \ Q = A ∪ X \ Q ∪ t := by
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hdQ.symm, union_assoc]
  rw [e]
  exact ⟨fun hm => hm.resolve_left fun hm => h.not_subset hK hm (hQ.trans subset_union_left),
    Or.inr⟩

/-- Starring `B` at `b` after an exchange along `B ∪ A` and `Q` is exchanging along `{b} ∪ A` and
`Q` after starring. -/
theorem exchange_comm {K : Set (Finset V)} (hK : IsFiniteComplex K) {A B Q : Finset V} {b : V}
    (hAB : Disjoint A B) (hQB : Disjoint Q B) (hb : ∀ t ∈ K, b ∉ t) (hbA : b ∉ A)
    (hbB : b ∉ B) (hbQ : b ∉ Q) (hA : A.Nonempty) :
    exchange (exchange K (B ∪ A) Q) B {b} =
      exchange (exchange K B {b}) (insert b A) Q := by
  have hBne : ∀ {t : Finset V}, (B ⊆ insert b A ∪ t \ Q ↔ B ⊆ t) := by
    intro t
    constructor
    · intro hs x hx
      have := hs hx
      have h1 : x ∉ A := fun hxA => disjoint_left.1 hAB hxA hx
      have h2 : x ≠ b := fun e => hbB (e ▸ hx)
      grind
    · intro hs x hx
      have h1 : x ∉ Q := fun hxQ => disjoint_left.1 hQB hxQ hx
      grind
  ext t
  have e0 : B ∪ A ⊆ B ∪ t \ {b} ↔ A ⊆ t := by
    constructor
    · intro hs x hx
      have h1 : x ∉ B := fun hxB => disjoint_left.1 hAB hx hxB
      have := hs (mem_union_right B hx)
      grind
    · intro hs x hx
      have h2 : ∀ y ∈ A, y ≠ b := fun y hy e => hbA (e ▸ hy)
      grind
  have e1 : B ∪ A ∪ (B ∪ t \ {b}) \ Q = B ∪ A ∪ (t \ {b}) \ Q := by grind
  have e2 : B ∪ (insert b A ∪ t \ Q) \ {b} = B ∪ A ∪ (t \ {b}) \ Q := by
    ext x
    simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]
    obtain rfl | hxb := eq_or_ne x b <;> tauto
  simp only [mem_exchange, e0, e1, e2, hBne]
  have h4 : insert b A ∪ t \ Q ∉ K := fun hm =>
    hb _ hm (mem_union_left _ (mem_insert_self b A))
  simp only [h4, false_or]
  by_cases hbt : b ∈ t
  · have htK : t ∉ K := fun hm => hb _ hm hbt
    have h5 : B ∪ A ∪ t \ Q ∉ K := fun hm =>
      hb _ hm (mem_union_right _ (mem_sdiff.2 ⟨hbt, hbQ⟩))
    simp only [htK, h5, false_or, or_false, and_false, insert_subset_iff, hbt, true_and]
    constructor
    · rintro ⟨hB, hA, hm⟩
      exact ⟨hA, hm.elim (fun hm => Or.inl ⟨hB, hm⟩) fun hm => Or.inr ⟨hB, hm⟩⟩
    · rintro ⟨hA, ⟨hB, hm⟩ | ⟨hB, hm⟩⟩
      · exact ⟨hB, hA, Or.inl hm⟩
      · exact ⟨hB, hA, Or.inr hm⟩
  · have e3 : t \ {b} = t := by rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hbt]
    simp only [e3, insert_subset_iff, hbt, false_and, not_false_eq_true, true_and]
    constructor
    · rintro ⟨hB, ⟨-, h | h⟩ | ⟨-, h | h⟩⟩
      · exact Or.inl ⟨hB, Or.inl h⟩
      · exact Or.inr ⟨hB, h⟩
      · exact Or.inl ⟨hB, Or.inr h⟩
      · exact Or.inr ⟨hB, h⟩
    · rintro (⟨hB, h | h⟩ | ⟨hB, h⟩)
      · exact ⟨hB, Or.inl ⟨fun hs => hB (subset_union_left.trans hs), Or.inl h⟩⟩
      · refine ⟨hB, Or.inl ⟨fun hs => hB (subset_union_left.trans hs), Or.inl ?_⟩⟩
        exact hK.mem_of_subset h subset_union_right
      · exact ⟨hB, Or.inl ⟨fun hs => hB (subset_union_left.trans hs), Or.inr h⟩⟩

end Pachner
