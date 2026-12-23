/-
The complex of orbits of chains of labels.
-/
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Group.Action.Pointwise.Set.Finite
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Set.Card

/-!
# Orbits of chains of labels

A group acts by translation on a family of subsets of itself, the labels, which is finite up to
translation.  The chains of labels, ordered by inclusion, are the simplices of a complex on which
the group acts; the orbits of chains are the vertices of the quotient of its subdivision, and the
orbits of nested chains are the simplices.  Since a translation that keeps a finite label is the
identity and two infinite labels are incomparable, this is a simplicial complex: nested chains are
told apart by their orbits, and a simplex of orbits lifts in one way up to translation.  The cusp
vertices, the orbits of a bare infinite label, are never joined to each other.

## Main definitions

* `LowDimensionalTopology.Tower.IsLabelFamily`, `LowDimensionalTopology.Tower.ChainOrbit`,
  `LowDimensionalTopology.Tower.chainComplex`, `LowDimensionalTopology.Tower.IsCuspVertex`.

## Main results

* `LowDimensionalTopology.Tower.IsLabelFamily.exists_smul_eq_of_image_eq`: simplices lift up to translation.
* `LowDimensionalTopology.Tower.IsLabelFamily.card_chainOrbit_le`: the number of vertices.
* `LowDimensionalTopology.Tower.IsLabelFamily.eq_of_isCuspVertex`: cusp vertices are apart.
-/

open Set Pointwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G : Type*} [Group G] {L : Set (Set G)}

open scoped Classical in
/-- The translate of a finite family of subsets. -/
def translateChain (g : G) (c : Finset (Set G)) : Finset (Set G) := g • c

/-- A family of subsets of a group, kept by translations, whose finite members are moved by every
translation and whose infinite members are incomparable. -/
structure IsLabelFamily (L : Set (Set G)) : Prop where
  /-- Translations keep the family. -/
  smul_mem : ∀ g : G, ∀ A ∈ L, g • A ∈ L
  /-- The members are nonempty. -/
  nonempty : ∀ A ∈ L, A.Nonempty
  /-- Up to translation there are finitely many. -/
  finite_one : {A ∈ L | (1 : G) ∈ A}.Finite
  /-- A finite member is kept by the identity alone. -/
  eq_one : ∀ A ∈ L, A.Finite → ∀ g : G, g • A = A → g = 1
  /-- Infinite members are incomparable. -/
  eq_of_subset : ∀ A ∈ L, ∀ B ∈ L, A.Infinite → A ⊆ B → A = B

/-- The nonempty chains of labels. -/
abbrev LabelChain (L : Set (Set G)) : Type _ :=
  {c : Finset (Set G) // c.Nonempty ∧ ↑c ⊆ L ∧ IsChain (· ⊆ ·) (c : Set (Set G))}

open scoped Classical in
theorem mem_translateChain {g : G} {c : Finset (Set G)} {A : Set G} :
    A ∈ translateChain g c ↔ g⁻¹ • A ∈ c := by
  rw [translateChain, Finset.inv_smul_mem_iff]

open scoped Classical in
theorem translateChain_mul (g h : G) (c : Finset (Set G)) :
    translateChain (g * h) c = translateChain g (translateChain h c) :=
  mul_smul g h c

open scoped Classical in
theorem translateChain_one (c : Finset (Set G)) : translateChain 1 c = c := one_smul G c

open scoped Classical in
theorem card_translateChain (g : G) (c : Finset (Set G)) :
    (translateChain g c).card = c.card :=
  Finset.card_smul_finset g c

/-- Two chains are in one orbit. -/
def chainSetoid (L : Set (Set G)) : Setoid (LabelChain L) where
  r c c' := ∃ g : G, c'.1 = translateChain g c.1
  iseqv :=
    ⟨fun c => ⟨1, (translateChain_one c.1).symm⟩,
      fun ⟨g, h⟩ => ⟨g⁻¹, by rw [h, ← translateChain_mul, inv_mul_cancel, translateChain_one]⟩,
      fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [h', h, translateChain_mul]⟩⟩

/-- The orbits of chains of labels. -/
def ChainOrbit (L : Set (Set G)) : Type _ := Quotient (chainSetoid L)

/-- The orbit of a chain. -/
def LabelChain.orbit (c : LabelChain L) : ChainOrbit L := Quotient.mk _ c

theorem LabelChain.orbit_eq_iff {c c' : LabelChain L} :
    c.orbit = c'.orbit ↔ ∃ g : G, c'.1 = translateChain g c.1 :=
  Quotient.eq (r := chainSetoid L)

/-- A family of chains of which one contains the other. -/
def IsNested (D : Set (LabelChain L)) : Prop := IsChain (fun c c' => c.1 ⊆ c'.1) D

/-- **The complex**: the sets of orbits of the nested families of chains. -/
def chainComplex (L : Set (Set G)) : AbstractSimplicialComplex (ChainOrbit L) where
  faces := {s | s.Nonempty ∧ ∃ D : Set (LabelChain L), IsNested D ∧ ↑s = LabelChain.orbit '' D}
  isRelLowerSet_faces := by
    rintro s ⟨hs, D, hD, hsD⟩
    refine ⟨hs, fun t hts ht => ⟨ht, {c ∈ D | c.orbit ∈ t}, hD.mono fun _ hc => hc.1, ?_⟩⟩
    ext v
    refine ⟨fun hv => ?_, fun ⟨c, hc, hcv⟩ => hcv ▸ hc.2⟩
    obtain ⟨c, hc, rfl⟩ := hsD.subset (hts hv)
    exact ⟨c, ⟨hc, hv⟩, rfl⟩
  singleton_mem v := by
    induction v using Quotient.inductionOn with
    | h c => exact ⟨Finset.singleton_nonempty _, {c}, Set.pairwise_singleton _ _, by simp; rfl⟩

/-- The orbit of a chain of infinite labels. -/
def IsCuspVertex (v : ChainOrbit L) : Prop :=
  ∃ c : LabelChain L, c.orbit = v ∧ ∀ A ∈ c.1, A.Infinite

/-- Nested chains in one orbit are equal. -/
theorem IsNested.injOn_orbit {D : Set (LabelChain L)} (hD : IsNested D) :
    InjOn LabelChain.orbit D := by
  intro c hc c' hc' he
  obtain ⟨g, hg⟩ := LabelChain.orbit_eq_iff.1 he
  have hcard : c'.1.card = c.1.card := by rw [hg, card_translateChain]
  refine (hD.total hc hc').elim ?_ ?_ <;> intro hsub
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.le)
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm

namespace IsLabelFamily

variable (hL : IsLabelFamily L)
include hL

omit hL [Group G] in
/-- The least member of a chain. -/
theorem exists_least (c : LabelChain L) : ∃ A ∈ c.1, ∀ B ∈ c.1, A ⊆ B := by
  obtain ⟨A, hA⟩ := c.1.exists_minimal c.2.1
  refine ⟨A, hA.1, fun B hB => ?_⟩
  rcases c.2.2.2.total hA.1 hB with h | h
  · exact h
  · exact hA.2 hB h

/-- A translation between two members of a chain with finite source fixes it. -/
theorem eq_one_of_mem {c : LabelChain L} {A : Set G} {g : G} (hA : A ∈ c.1) (hfin : A.Finite)
    (hg : g • A ∈ c.1) : g = 1 := by
  refine hL.eq_one A (c.2.2.1 hA) hfin g ?_
  rcases c.2.2.2.total hA hg with h | h
  · exact (Set.eq_of_subset_of_ncard_le h (Set.ncard_smul_set g A).le (hfin.smul_set)).symm
  · exact Set.eq_of_subset_of_ncard_le h (Set.ncard_smul_set g A).ge hfin

/-- A translation between two infinite members of one chain keeps the first. -/
theorem smul_eq_of_mem {c : LabelChain L} {A B : Set G} (hA : A ∈ c.1) (hB : B ∈ c.1)
    (hAi : A.Infinite) (hBi : B.Infinite) : A = B := by
  rcases c.2.2.2.total hA hB with h | h
  · exact hL.eq_of_subset A (c.2.2.1 hA) B (c.2.2.1 hB) hAi h
  · exact (hL.eq_of_subset B (c.2.2.1 hB) A (c.2.2.1 hA) hBi h).symm

/-- A chain of two members has a finite one. -/
theorem eq_singleton_of_forall_infinite {c : LabelChain L} (h : ∀ A ∈ c.1, A.Infinite) :
    ∃ A, A.Infinite ∧ c.1 = {A} := by
  obtain ⟨A, hA⟩ := c.2.1
  exact ⟨A, h A hA, Finset.eq_singleton_iff_unique_mem.2
    ⟨hA, fun B hB => hL.smul_eq_of_mem hB hA (h B hB) (h A hA)⟩⟩

/-- A translate of a part of a chain inside the chain is that part. -/
theorem translate_eq_of_subset {c : LabelChain L} {d : LabelChain L} {g : G} (hd : d.1 ⊆ c.1)
    (hg : translateChain g d.1 ⊆ c.1) : translateChain g d.1 = d.1 := by
  classical
  by_cases hinf : ∀ A ∈ d.1, A.Infinite
  · obtain ⟨A, hA, hdA⟩ := hL.eq_singleton_of_forall_infinite hinf
    have hmem : g • A ∈ c.1 := hg (by simp [translateChain, hdA])
    have : g • A = A := hL.smul_eq_of_mem hmem (hd (by simp [hdA]))
      (hA.smul_set) hA
    rw [translateChain, hdA, Finset.smul_finset_singleton, this]
  · push Not at hinf
    obtain ⟨A, hA, hfin⟩ := hinf
    obtain rfl : g = 1 := hL.eq_one_of_mem (hd hA) hfin
      (hg (Finset.smul_mem_smul_finset hA))
    exact translateChain_one _

/-- **Simplices lift up to translation.** -/
theorem exists_smul_eq_of_image_eq {D D' : Finset (LabelChain L)} (hne : D.Nonempty)
    (hD : IsNested (D : Set (LabelChain L))) (hD' : IsNested (D' : Set (LabelChain L)))
    (h : LabelChain.orbit '' (D : Set (LabelChain L)) =
      LabelChain.orbit '' (D' : Set (LabelChain L))) :
    ∃ g : G, ∀ d ∈ D, ∃ d' ∈ D', d'.1 = translateChain g d.1 := by
  obtain ⟨c, hc, hmax⟩ := D.exists_max_image (fun d => d.1.card) hne
  obtain ⟨c', hc', he⟩ := h.subset (mem_image_of_mem _ hc)
  obtain ⟨g, hg⟩ := LabelChain.orbit_eq_iff.1 he.symm
  refine ⟨g, fun d hd => ?_⟩
  obtain ⟨d', hd', he'⟩ := h.subset (mem_image_of_mem _ hd)
  obtain ⟨g', hg'⟩ := LabelChain.orbit_eq_iff.1 he'.symm
  refine ⟨d', hd', ?_⟩
  have hdc : d.1 ⊆ c.1 := by
    rcases hD.total hd hc with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmax d hd)).ge
  have hd'c : d'.1 ⊆ c'.1 := by
    rcases hD'.total hd' hc' with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (by
        rw [hg', hg, card_translateChain, card_translateChain]; exact hmax d hd)).ge
  have key : translateChain (g⁻¹ * g') d.1 ⊆ c.1 := by
    classical
    rw [translateChain_mul, ← hg', ← translateChain_one c.1, ← inv_mul_cancel g,
      translateChain_mul, ← hg]
    exact Finset.smul_finset_subset_smul_finset hd'c
  rw [hg']
  conv_rhs => rw [← hL.translate_eq_of_subset hdc key, ← translateChain_mul, mul_inv_cancel_left]

/-- Every orbit has a chain whose members contain the identity. -/
theorem exists_representative (v : ChainOrbit L) :
    ∃ c : LabelChain L, c.orbit = v ∧ ∀ A ∈ c.1, (1 : G) ∈ A := by
  classical
  induction v using Quotient.inductionOn with
  | h c =>
    obtain ⟨A, hA, hleast⟩ := exists_least c
    obtain ⟨a, ha⟩ := hL.nonempty A (c.2.2.1 hA)
    refine ⟨⟨translateChain a⁻¹ c.1, Finset.Nonempty.smul_finset c.2.1, fun B hB => ?_,
      ?_⟩, (LabelChain.orbit_eq_iff.2 ⟨a⁻¹, rfl⟩).symm, fun B hB => ?_⟩
    · rw [Finset.mem_coe, mem_translateChain] at hB
      simpa using hL.smul_mem a⁻¹ _ (c.2.2.1 hB)
    · intro B hB B' hB' hne
      rw [Finset.mem_coe, mem_translateChain] at hB hB'
      rcases c.2.2.2.total hB hB' with h | h
      · exact .inl (by simpa using h)
      · exact .inr (by simpa using h)
    · rw [mem_translateChain] at hB
      have := hleast _ hB ha
      rwa [mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul, inv_mul_cancel] at this

/-- The orbits are finitely many. -/
theorem finite_chainOrbit : Finite (ChainOrbit L) := by
  classical
  choose c hc h1 using hL.exists_representative
  refine Finite.of_injective
    (fun v => (⟨(c v).1, Finset.mem_powerset.2 fun A hA =>
      hL.finite_one.mem_toFinset.2 ⟨(c v).2.2.1 hA, h1 v A hA⟩⟩ :
      hL.finite_one.toFinset.powerset)) fun v v' h => ?_
  rw [← hc v, ← hc v', Subtype.ext (Subtype.mk_eq_mk.1 h)]

/-- **The number of vertices.** -/
theorem card_chainOrbit_le : Nat.card (ChainOrbit L) ≤ 2 ^ {A ∈ L | (1 : G) ∈ A}.ncard := by
  classical
  choose c hc h1 using hL.exists_representative
  refine (Nat.card_le_card_of_injective
    (fun v => (⟨(c v).1, Finset.mem_powerset.2 fun A hA =>
      hL.finite_one.mem_toFinset.2 ⟨(c v).2.2.1 hA, h1 v A hA⟩⟩ :
      hL.finite_one.toFinset.powerset)) fun v v' h => ?_).trans ?_
  · rw [← hc v, ← hc v', Subtype.ext (Subtype.mk_eq_mk.1 h)]
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset,
      Set.ncard_eq_toFinset_card _ hL.finite_one]

/-- **Cusp vertices are apart**: a simplex has at most one of them. -/
theorem eq_of_isCuspVertex {s : Finset (ChainOrbit L)} (hs : s ∈ (chainComplex L).faces)
    {v w : ChainOrbit L} (hv : v ∈ s) (hw : w ∈ s) (hvc : IsCuspVertex v) (hwc : IsCuspVertex w) :
    v = w := by
  classical
  obtain ⟨-, D, hD, hsD⟩ := hs
  have key : ∀ u ∈ s, IsCuspVertex u → ∃ d ∈ D, d.orbit = u ∧ ∃ A, A.Infinite ∧ d.1 = {A} := by
    rintro u hu ⟨c, rfl, hc⟩
    obtain ⟨d, hd, he⟩ := hsD.subset hu
    obtain ⟨g, hg⟩ := LabelChain.orbit_eq_iff.1 he.symm
    refine ⟨d, hd, he, hL.eq_singleton_of_forall_infinite fun A hA => ?_⟩
    rw [hg, mem_translateChain] at hA
    exact fun hAf => hc _ hA hAf.smul_set
  obtain ⟨d, hd, rfl, A, hA, hdA⟩ := key v hv hvc
  obtain ⟨e, he, rfl, B, hB, heB⟩ := key w hw hwc
  refine congrArg _ (Subtype.ext ?_)
  rcases hD.total hd he with h | h <;> rw [hdA, heB, Finset.singleton_subset_iff,
    Finset.mem_singleton] at h <;> rw [hdA, heB, h]

end IsLabelFamily

end LowDimensionalTopology.Tower
