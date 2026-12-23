import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Sym.Sym2

/-!
# Optimally nested cuts

In a connected multigraph, which need not be locally finite, call a set of vertices small if it
belongs to a given ideal of sets. Among the sets with finite edge boundary that are, like their
complements, not small, one with fewest boundary edges can be chosen so that it is nested with
all its translates under a group which preserves the sizes of boundaries and the small sets.

The proof follows Dunwoody and Krön: a given edge lies in the boundaries of only finitely many
cuts of bounded size with both sides connected, so a cut crosses finitely many cuts of least
size, and a cut of least size crossing fewest of them is nested with its translates by
uncrossing.

## Main result

* `Canon.OptimalCut.exists_isNested_smul`
-/

namespace Canon.OptimalCut

open Set
open scoped Pointwise

variable {V E : Type*} {ends : E → Sym2 V} {F : Set E} {A B C : Set V}

/-- The edges with one end in `A` and one end outside it. -/
def cutEdges (ends : E → Sym2 V) (A : Set V) : Set E :=
  {e | ∃ x y, ends e = s(x, y) ∧ x ∈ A ∧ y ∉ A}

/-- An edge is in the boundary of a set exactly when the set contains one of its ends only. -/
theorem mem_cutEdges {e : E} {x y : V} (h : ends e = s(x, y)) :
    e ∈ cutEdges ends A ↔ ¬(x ∈ A ↔ y ∈ A) := by
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    rcases Sym2.eq_iff.1 (h.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · intro hxy
    by_cases hx : x ∈ A
    · exact ⟨x, y, h, hx, by tauto⟩
    · exact ⟨y, x, h.trans Sym2.eq_swap, by tauto, hx⟩

/-- A set and its complement have the same boundary. -/
@[simp]
theorem cutEdges_compl : cutEdges ends Aᶜ = cutEdges ends A := by
  ext e
  obtain ⟨⟨x, y⟩, h⟩ := Quot.exists_rep (ends e)
  rw [mem_cutEdges h.symm, mem_cutEdges h.symm]
  simp only [mem_compl_iff]
  tauto

/-- Submodularity of the edge boundary. -/
theorem encard_cutEdges_inter_add_union_le :
    (cutEdges ends (A ∩ B)).encard + (cutEdges ends (A ∪ B)).encard ≤
      (cutEdges ends A).encard + (cutEdges ends B).encard := by
  rw [← encard_union_add_encard_inter, ← encard_union_add_encard_inter (cutEdges ends A)]
  refine add_le_add (encard_le_encard ?_) (encard_le_encard ?_) <;> intro e <;>
    obtain ⟨⟨x, y⟩, h⟩ := Quot.exists_rep (ends e) <;>
    simp only [mem_union, mem_inter_iff, mem_cutEdges h.symm] <;> tauto

/-- Two sets are nested if one of the four intersections of them or their complements is empty. -/
def IsNested (A B : Set V) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = univ

/-- Nestedness says that one of the four corners has no element. -/
theorem isNested_iff : IsNested A B ↔ (∀ x, x ∈ A → x ∉ B) ∨ (∀ x, x ∈ A → x ∈ B) ∨
    (∀ x, x ∈ B → x ∈ A) ∨ ∀ x, x ∈ A ∨ x ∈ B := by
  simp only [IsNested, disjoint_left, subset_def, eq_univ_iff_forall, mem_union]

/-- Nestedness is symmetric. -/
theorem isNested_comm : IsNested A B ↔ IsNested B A := by
  simp only [IsNested, disjoint_comm, union_comm]
  tauto

/-- Translates of nested sets are nested. -/
theorem isNested_smul {G : Type*} [Group G] [MulAction G V] (g : G) (h : IsNested A B) :
    IsNested (g • A) (g • B) := by
  rcases h with h | h | h | h
  · exact Or.inl (disjoint_smul_set.2 h)
  · exact Or.inr (Or.inl (smul_set_mono h))
  · exact Or.inr (Or.inr (Or.inl (smul_set_mono h)))
  · exact Or.inr (Or.inr (Or.inr (by rw [← smul_set_union, h, smul_set_univ])))

/-- Nestedness does not change on complementing one of the sets. -/
theorem isNested_compl_right : IsNested A Bᶜ ↔ IsNested A B := by
  simp only [isNested_iff, mem_compl_iff, not_not]
  grind

/-- In a graph with edge set `F`, the set `A` spans a connected subgraph: no proper nonempty part
of it has all its boundary edges in the boundary of `A`. -/
def IsConnectedSide (ends : E → Sym2 V) (F : Set E) (A : Set V) : Prop :=
  ∀ C ⊆ A, C.Nonempty → cutEdges ends C ∩ F ⊆ cutEdges ends A → C = A

/-- Either a finite set of edges of `F` separates `u` from `v`, in the sense of meeting the
boundary of every set that contains `u` only, or a set containing `u` only has no boundary edge
in `F`. -/
theorem exists_finite_or_separated (ends : E → Sym2 V) (F : Set E) (u v : V) :
    (∃ P : Set E, P.Finite ∧ P ⊆ F ∧
        ∀ A : Set V, u ∈ A → v ∉ A → (P ∩ cutEdges ends A).Nonempty) ∨
      ∃ U : Set V, u ∈ U ∧ v ∉ U ∧ Disjoint (cutEdges ends U) F := by
  by_cases hP : ∃ P : Set E, P.Finite ∧ P ⊆ F ∧
      ∀ A : Set V, u ∈ A → v ∉ A → (P ∩ cutEdges ends A).Nonempty
  · exact Or.inl hP
  refine Or.inr ⟨{w | ∃ P : Set E, P.Finite ∧ P ⊆ F ∧
    ∀ A : Set V, u ∈ A → w ∉ A → (P ∩ cutEdges ends A).Nonempty},
    ⟨∅, finite_empty, empty_subset _, fun A hu hw ↦ absurd hu hw⟩, hP, ?_⟩
  rw [disjoint_left]
  rintro f ⟨x, y, hf, ⟨P, hPfin, hPF, hPsep⟩, hy⟩ hfF
  refine hy ⟨insert f P, hPfin.insert f, insert_subset hfF hPF, fun A hu hyA ↦ ?_⟩
  by_cases hxA : x ∈ A
  · exact ⟨f, mem_insert f P, (mem_cutEdges hf).2 (by tauto)⟩
  · obtain ⟨g, hgP, hgA⟩ := hPsep A hu hxA
    exact ⟨g, mem_insert_of_mem f hgP, hgA⟩

/-- In a connected graph an edge lies in only finitely many boundaries of at most `k` edges of
sets which, like their complements, span connected subgraphs. -/
theorem finite_setOf_isConnectedSide (k : ℕ) : ∀ (F : Set E),
    (∀ C : Set V, C.Nonempty → C ≠ univ → (cutEdges ends C ∩ F).Nonempty) → ∀ e ∈ F,
      {A : Set V | IsConnectedSide ends F A ∧ IsConnectedSide ends F Aᶜ ∧
        e ∈ cutEdges ends A ∧ (cutEdges ends A ∩ F).encard ≤ k}.Finite := by
  induction k with
  | zero =>
    intro F _ e heF
    refine finite_empty.subset fun A ⟨_, _, heA, hk⟩ ↦ ?_
    rw [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at hk
    simpa [hk] using (show e ∈ cutEdges ends A ∩ F from ⟨heA, heF⟩)
  | succ k ih =>
    intro F hF e heF
    obtain ⟨⟨u, v⟩, hends⟩ := Quot.exists_rep (ends e)
    replace hends : ends e = s(u, v) := hends.symm
    rcases exists_finite_or_separated ends (F \ {e}) u v with
      ⟨P, hPfin, hPF, hPsep⟩ | ⟨U, huU, hvU, hU⟩
    · have hsep : ∀ A : Set V, e ∈ cutEdges ends A → (P ∩ cutEdges ends A).Nonempty := by
        intro A heA
        rw [mem_cutEdges hends] at heA
        by_cases hu : u ∈ A
        · exact hPsep A hu (by tauto)
        · simpa using hPsep Aᶜ hu (show v ∉ Aᶜ from fun hv ↦ hv (by tauto))
      have hF' : ∀ C : Set V, C.Nonempty → C ≠ univ →
          (cutEdges ends C ∩ (F \ {e})).Nonempty := by
        intro C hC hC'
        obtain ⟨f, hfC, hfF⟩ := hF C hC hC'
        by_cases hfe : f = e
        · obtain ⟨g, hgP, hgC⟩ := hsep C (hfe ▸ hfC)
          exact ⟨g, hgC, hPF hgP⟩
        · exact ⟨f, hfC, hfF, hfe⟩
      refine (hPfin.biUnion fun f hf ↦ ih (F \ {e}) hF' f (hPF hf)).subset ?_
      rintro A ⟨hA, hA', heA, hk⟩
      obtain ⟨f, hfP, hfA⟩ := hsep A heA
      have hmono : ∀ {S C : Set V}, cutEdges ends S = cutEdges ends A →
          cutEdges ends C ∩ (F \ {e}) ⊆ cutEdges ends S →
          cutEdges ends C ∩ F ⊆ cutEdges ends S := by
        intro S C hS hC g hg
        by_cases hge : g = e
        · rw [hS, hge]; exact heA
        · exact hC ⟨hg.1, hg.2, hge⟩
      refine mem_biUnion hfP ⟨fun C hCA hC h ↦ hA C hCA hC (hmono rfl h),
        fun C hCA hC h ↦ hA' C hCA hC (hmono cutEdges_compl h), hfA, ?_⟩
      have h1 : (cutEdges ends A ∩ (F \ {e})).encard + 1 ≤ (k : ℕ∞) + 1 := by
        rw [← inter_sdiff_assoc,
          encard_sdiff_singleton_add_one (show e ∈ cutEdges ends A ∩ F from ⟨heA, heF⟩)]
        simpa using hk
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h1
    · refine (Set.toFinite ({U, Uᶜ} : Set (Set V))).subset fun A ⟨hA, hA', heA, _⟩ ↦ ?_
      have key : ∀ S : Set V, IsConnectedSide ends F S → cutEdges ends S = cutEdges ends A →
          (S ∩ U).Nonempty → S ⊆ U := by
        intro S hS hSA hne
        rw [← hS (S ∩ U) inter_subset_left hne fun f hf ↦ ?_]
        · exact inter_subset_right
        by_cases hfe : f = e
        · rw [hSA, hfe]; exact heA
        obtain ⟨⟨x, y⟩, h⟩ := Quot.exists_rep (ends f)
        have hfU : f ∉ cutEdges ends U := fun h' ↦ disjoint_left.1 hU h' ⟨hf.2, hfe⟩
        have hf1 := hf.1
        simp only [mem_cutEdges h.symm, mem_inter_iff] at hf1 hfU ⊢
        tauto
      rw [mem_cutEdges hends] at heA
      simp only [mem_insert_iff, mem_singleton_iff]
      by_cases huA : u ∈ A
      · refine Or.inl (Subset.antisymm (key A hA rfl ⟨u, huA, huU⟩) fun x hx ↦ ?_)
        by_contra hxA
        exact hvU (key Aᶜ hA' cutEdges_compl ⟨x, hxA, hx⟩ (by tauto))
      · refine Or.inr (Subset.antisymm (fun x hxA hxU ↦ ?_) fun x hx ↦ ?_)
        · exact hvU (key A hA rfl ⟨x, hxA, hxU⟩ (by tauto))
        · by_contra hxA
          exact hx (key Aᶜ hA' cutEdges_compl ⟨u, huA, huU⟩ hxA)

variable {Small : Set V → Prop}

/-- A set is large for `Small` if neither it nor its complement is small. -/
def IsLarge (Small : Set V → Prop) (A : Set V) : Prop :=
  ¬Small A ∧ ¬Small Aᶜ

/-- If no large set has fewer boundary edges than `A`, then `A` spans a connected subgraph. -/
theorem isConnectedSide_univ (hconn : ∀ C : Set V, C.Nonempty → C ≠ univ →
      (cutEdges ends C).Nonempty)
    (mono : ∀ S T : Set V, S ⊆ T → Small T → Small S)
    (union : ∀ S T : Set V, Small S → Small T → Small (S ∪ T))
    (hA : IsLarge Small A) (hfin : (cutEdges ends A).Finite)
    (hmin : ∀ S : Set V, IsLarge Small S → (cutEdges ends A).encard ≤ (cutEdges ends S).encard) :
    IsConnectedSide ends univ A := by
  intro C hCA hC hsub
  rw [inter_univ] at hsub
  by_contra hne
  obtain ⟨a, haA, haC⟩ := exists_of_ssubset (hCA.ssubset_of_ne hne)
  have hdisj : Disjoint (cutEdges ends C) (cutEdges ends (A \ C)) := by
    refine disjoint_left.2 fun f hfC hfD ↦ ?_
    have hfA := hsub hfC
    obtain ⟨⟨x, y⟩, h⟩ := Quot.exists_rep (ends f)
    simp only [mem_cutEdges h.symm, mem_sdiff] at hfC hfD hfA
    have := @hCA x
    have := @hCA y
    tauto
  have hD : cutEdges ends (A \ C) ⊆ cutEdges ends A := by
    intro f hfD
    obtain ⟨⟨x, y⟩, h⟩ := Quot.exists_rep (ends f)
    by_cases hfC : f ∈ cutEdges ends C
    · exact absurd hfD (disjoint_left.1 hdisj hfC)
    · simp only [mem_cutEdges h.symm, mem_sdiff] at hfD hfC ⊢
      tauto
  have notLarge : ∀ S T : Set V, cutEdges ends S ⊆ cutEdges ends A →
      Disjoint (cutEdges ends S) (cutEdges ends T) → cutEdges ends T ⊆ cutEdges ends A →
      (cutEdges ends T).Nonempty → ¬IsLarge Small S := by
    rintro S T hS hST hT ⟨f, hfT⟩ hSl
    have heq := (hfin.subset hS).eq_of_subset_of_encard_le hS (hmin S hSl)
    exact disjoint_left.1 hST (heq ▸ hT hfT) hfT
  obtain ⟨c, hc⟩ := hC
  have hneC : (cutEdges ends C).Nonempty :=
    hconn C ⟨c, hc⟩ fun h ↦ haC (h ▸ mem_univ a)
  have hneD : (cutEdges ends (A \ C)).Nonempty :=
    hconn _ ⟨a, haA, haC⟩ fun h ↦ (h ▸ mem_univ c : c ∈ A \ C).2 hc
  have small : ∀ S : Set V, S ⊆ A → ¬IsLarge Small S → Small S := fun S hS hSl ↦ by
    by_contra h
    exact hSl ⟨h, fun h' ↦ hA.2 (mono _ _ (compl_subset_compl.2 hS) h')⟩
  refine hA.1 (union_sdiff_cancel hCA ▸ union _ _
    (small C hCA (notLarge C (A \ C) hsub hdisj hD hneD))
    (small _ sdiff_subset (notLarge (A \ C) C hD hdisj.symm hsub hneC)))

/-- The cuts of least size crossing a given cut of least size are finite in number. -/
theorem finite_setOf_not_isNested (hconn : ∀ C : Set V, C.Nonempty → C ≠ univ →
      (cutEdges ends C).Nonempty) {k : ℕ} (hAfin : (cutEdges ends A).Finite)
    (S : Set (Set V)) (hS : ∀ C ∈ S, IsConnectedSide ends univ C ∧
      IsConnectedSide ends univ Cᶜ ∧ (cutEdges ends C).encard ≤ k) :
    {C ∈ S | ¬IsNested A C}.Finite := by
  set N : Set V := ⋃ f ∈ cutEdges ends A, {x | x ∈ ends f}
  have hN : N.Finite := hAfin.biUnion fun f _ ↦ by
    obtain ⟨⟨x, y⟩, h⟩ := Quot.exists_rep (ends f)
    refine (toFinite ({x, y} : Set V)).subset fun z hz ↦ ?_
    rw [mem_ofPred_eq, ← h] at hz
    simpa using Sym2.mem_iff.1 hz
  have sep : ∀ x y : V, ∃ P : Set E, P.Finite ∧
      ∀ C : Set V, x ∈ C → y ∉ C → (P ∩ cutEdges ends C).Nonempty := by
    intro x y
    rcases exists_finite_or_separated ends univ x y with ⟨P, hP, _, h⟩ | ⟨U, hx, hy, hU⟩
    · exact ⟨P, hP, h⟩
    · obtain ⟨f, hf⟩ := hconn U ⟨x, hx⟩ fun h ↦ hy (h ▸ mem_univ y)
      exact absurd (mem_univ f) (disjoint_left.1 hU hf)
  choose P hPfin hPsep using sep
  refine ((hN.biUnion fun x _ ↦ hN.biUnion fun y _ ↦ (hPfin x y).biUnion fun f _ ↦
    finite_setOf_isConnectedSide k univ (fun C hC hC' ↦ by simpa using hconn C hC hC')
      f (mem_univ f))).subset ?_
  rintro C ⟨hCS, hCA⟩
  obtain ⟨hC, hC', hCk⟩ := hS C hCS
  have meets : ∀ D : Set V, IsConnectedSide ends univ D → ¬IsNested A D → ∃ x ∈ N, x ∈ D := by
    intro D hD hDA
    simp only [isNested_iff, not_or, not_forall, not_not] at hDA
    obtain ⟨⟨a, haA, haD⟩, -, ⟨b, hbD, hbA⟩, -⟩ := hDA
    by_contra! h
    refine hbA ((Set.ext_iff.1 (hD (D ∩ A) inter_subset_left ⟨a, haD, haA⟩ fun f hf ↦ ?_)
      b).2 hbD).2
    rw [inter_univ] at hf
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (ends f)
    by_contra hfD
    have hfA : f ∈ cutEdges ends A := by
      simp only [mem_cutEdges hxy.symm, mem_inter_iff] at hf hfD ⊢
      tauto
    have hx := h x (mem_iUnion₂.2 ⟨f, hfA, show x ∈ ends f from hxy ▸ Sym2.mem_mk_left x y⟩)
    have hy := h y (mem_iUnion₂.2 ⟨f, hfA, show y ∈ ends f from hxy ▸ Sym2.mem_mk_right x y⟩)
    simp only [mem_cutEdges hxy.symm, mem_inter_iff] at hf
    tauto
  obtain ⟨x, hxN, hxC⟩ := meets C hC hCA
  obtain ⟨y, hyN, hyC⟩ := meets Cᶜ hC' (isNested_compl_right.not.2 hCA)
  obtain ⟨f, hfP, hfC⟩ := hPsep x y C hxC hyC
  exact mem_biUnion hxN (mem_biUnion hyN (mem_biUnion hfP
    ⟨hC, hC', hfC, by simpa using hCk⟩))

/-- Corners of crossing sets: a set crossing the intersection or the union of two crossing sets
crosses one of the two, and a set crossing both crosses both. -/
theorem isNested_inter_union (hAB : ¬IsNested A B) :
    (IsNested A C → IsNested B C → IsNested (A ∩ B) C ∧ IsNested (A ∪ B) C) ∧
      (IsNested A C ∨ IsNested B C → IsNested (A ∩ B) C ∨ IsNested (A ∪ B) C) := by
  simp only [isNested_iff, mem_inter_iff, mem_union, not_or, not_forall, not_not] at hAB ⊢
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hAB
  refine ⟨fun hA hB ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩ <;>
    rcases ‹_› with hA | hA | hA | hA <;> grind

/-- **Optimally nested cut.** In a connected multigraph let the small sets be closed under
subsets and finite unions and invariant under a group which preserves the sizes of boundaries.
If some large set has finite boundary, then there is a large set with finite boundary, of least
size among large sets, which together with its complement spans connected subgraphs and which is
nested with each of its translates. -/
theorem exists_isNested_smul {G : Type*} [Group G] [MulAction G V]
    (hconn : ∀ C : Set V, C.Nonempty → C ≠ univ → (cutEdges ends C).Nonempty)
    (hG : ∀ (g : G) (S : Set V), (cutEdges ends (g • S)).encard = (cutEdges ends S).encard)
    (mono : ∀ S T : Set V, S ⊆ T → Small T → Small S)
    (union : ∀ S T : Set V, Small S → Small T → Small (S ∪ T))
    (inv : ∀ (g : G) (S : Set V), Small S → Small (g • S))
    (hex : ∃ A : Set V, IsLarge Small A ∧ (cutEdges ends A).Finite) :
    ∃ A : Set V, IsLarge Small A ∧ (cutEdges ends A).Finite ∧
      (∀ S : Set V, IsLarge Small S → (cutEdges ends A).encard ≤ (cutEdges ends S).encard) ∧
      IsConnectedSide ends univ A ∧ IsConnectedSide ends univ Aᶜ ∧
      ∀ g : G, IsNested A (g • A) := by
  classical
  have hk : ∃ k : ℕ, ∃ A : Set V, IsLarge Small A ∧ (cutEdges ends A).encard ≤ k := by
    obtain ⟨A, hA, hfin⟩ := hex
    exact ⟨_, A, hA, (hfin.cast_ncard_eq).ge⟩
  set k := Nat.find hk
  have hleast : ∀ S : Set V, IsLarge Small S → (k : ℕ∞) ≤ (cutEdges ends S).encard := by
    intro S hS
    by_contra! h
    obtain ⟨hfin, m, hm, -⟩ := encard_le_coe_iff.1 h.le
    exact Nat.find_min hk (show m < k by rw [hm] at h; exact_mod_cast h) ⟨S, hS, hm.le⟩
  set O : Set (Set V) := {S | IsLarge Small S ∧ (cutEdges ends S).encard ≤ k}
  have hO : ∀ S ∈ O, (cutEdges ends S).Finite ∧
      (∀ T : Set V, IsLarge Small T → (cutEdges ends S).encard ≤ (cutEdges ends T).encard) :=
    fun S hS ↦ ⟨(encard_le_coe_iff.1 hS.2).1, fun T hT ↦ hS.2.trans (hleast T hT)⟩
  have hcompl : ∀ S ∈ O, Sᶜ ∈ O := fun S hS ↦
    ⟨⟨hS.1.2, by rw [compl_compl]; exact hS.1.1⟩, by rw [cutEdges_compl]; exact hS.2⟩
  have hside : ∀ S ∈ O, IsConnectedSide ends univ S := fun S hS ↦
    isConnectedSide_univ hconn mono union hS.1 (hO S hS).1 (hO S hS).2
  have hsmul : ∀ (g : G), ∀ S ∈ O, g • S ∈ O := fun g S hS ↦
    ⟨⟨fun h ↦ hS.1.1 (by simpa using inv g⁻¹ _ h),
      fun h ↦ hS.1.2 (by simpa [smul_set_compl] using inv g⁻¹ _ h)⟩, (hG g S).trans_le hS.2⟩
  set X : Set V → Set (Set V) := fun S ↦ {C ∈ O | ¬IsNested S C}
  have hX : ∀ S ∈ O, (X S).Finite := fun S hS ↦ finite_setOf_not_isNested hconn (hO S hS).1 O
    fun C hC ↦ ⟨hside C hC, hside Cᶜ (hcompl C hC), hC.2⟩
  have hOne : O.Nonempty := let ⟨A, hA⟩ := Nat.find_spec hk; ⟨A, hA⟩
  obtain ⟨A, hAO, hAmin⟩ : ∃ A ∈ O, ∀ S ∈ O, (X A).ncard ≤ (X S).ncard :=
    ⟨_, Function.argminOn_mem (fun S ↦ (X S).ncard) O hOne,
      fun S hS ↦ Function.argminOn_le (fun S ↦ (X S).ncard) O hS⟩
  refine ⟨A, hAO.1, (hO A hAO).1, (hO A hAO).2, hside A hAO, hside _ (hcompl A hAO),
    fun g ↦ by_contra fun hcross ↦ ?_⟩
  have hXsmul : (X (g • A)).ncard = (X A).ncard := by
    have : X (g • A) = (g • ·) '' X A := by
      ext C
      simp only [X, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨hC, hn⟩
        exact ⟨g⁻¹ • C, ⟨hsmul _ C hC, fun h ↦ hn (by simpa using isNested_smul g h)⟩, by simp⟩
      · rintro ⟨D, ⟨hD, hn⟩, rfl⟩
        exact ⟨hsmul g D hD, fun h ↦ hn (by simpa using isNested_smul g⁻¹ h)⟩
    rw [this, ncard_image_of_injective _ (MulAction.injective g)]
  have cover : ∀ {P Q R : Set V}, (∀ x ∈ R, x ∈ P ∨ x ∈ Q) → Small P → Small Q → Small R :=
    fun hR hP hQ ↦ mono _ _ hR (union _ _ hP hQ)
  obtain ⟨B, hBO, hXB, hAB, h1, h2⟩ : ∃ B ∈ O, (X B).ncard = (X A).ncard ∧ ¬IsNested A B ∧
      ¬Small (A ∩ B) ∧ ¬Small (A ∪ B)ᶜ := by
    by_cases h : Small (A ∩ (g • A)) ∨ Small (A ∪ g • A)ᶜ
    · refine ⟨(g • A)ᶜ, hcompl _ (hsmul g A hAO), ?_, isNested_compl_right.not.2 hcross, ?_, ?_⟩
      · rw [← hXsmul]
        refine congrArg ncard (ext fun C ↦ and_congr_right fun _ ↦ not_congr ?_)
        rw [isNested_comm, isNested_compl_right, isNested_comm]
      all_goals
        intro h'
        rcases h with h | h
      · exact hAO.1.1 (cover (fun x hx ↦ by simp [hx, em]) h h')
      · exact (hsmul g A hAO).1.2 (cover (fun x hx ↦ by simp_all [em']) h h')
      · exact (hsmul g A hAO).1.1 (cover (fun x hx ↦ by simp [hx, em]) h h')
      · exact hAO.1.2 (cover (fun x hx ↦ by simp_all [em']) h h')
    · exact ⟨g • A, hsmul g A hAO, hXsmul, hcross, (not_or.1 h).1, (not_or.1 h).2⟩
  have hlI : IsLarge Small (A ∩ B) := ⟨h1, fun h ↦
    h2 (mono _ _ (compl_subset_compl.2 (inter_subset_left.trans subset_union_left)) h)⟩
  have hlU : IsLarge Small (A ∪ B) := ⟨fun h ↦
    h1 (mono _ _ (inter_subset_left.trans subset_union_left) h), h2⟩
  have hsum : (cutEdges ends (A ∩ B)).encard + (cutEdges ends (A ∪ B)).encard ≤
      (k : ℕ∞) + k :=
    encard_cutEdges_inter_add_union_le.trans (add_le_add hAO.2 hBO.2)
  have hI : A ∩ B ∈ O := ⟨hlI, (ENat.add_le_add_iff_right (ENat.natCast_ne_top k)).1
    ((add_le_add le_rfl (hleast _ hlU)).trans hsum)⟩
  have hU : A ∪ B ∈ O := ⟨hlU, (ENat.add_le_add_iff_left (ENat.natCast_ne_top k)).1
    ((add_le_add (hleast _ hlI) le_rfl).trans hsum)⟩
  have hss : X (A ∩ B) ∪ X (A ∪ B) ⊂ X A ∪ X B := by
    refine ⟨fun C hC ↦ ?_, fun h ↦ ?_⟩
    · simp only [X, mem_union, mem_ofPred_eq] at hC ⊢
      have := (isNested_inter_union (C := C) hAB).1
      tauto
    · have : A ∈ X B := ⟨hAO, fun h' ↦ hAB (isNested_comm.1 h')⟩
      rcases h (Or.inr this) with ⟨-, h'⟩ | ⟨-, h'⟩
      · exact h' (Or.inr (Or.inl inter_subset_left))
      · exact h' (Or.inr (Or.inr (Or.inl subset_union_left)))
  have hinter : X (A ∩ B) ∩ X (A ∪ B) ⊆ X A ∩ X B := fun C hC ↦ by
    simp only [X, mem_inter_iff, mem_ofPred_eq] at hC ⊢
    have := (isNested_inter_union (C := C) hAB).2
    tauto
  have h3 := ncard_lt_ncard hss ((hX A hAO).union (hX B hBO))
  have h4 := ncard_le_ncard hinter ((hX A hAO).inter_of_left _)
  have h5 := ncard_union_add_ncard_inter (X (A ∩ B)) (X (A ∪ B)) (hX _ hI) (hX _ hU)
  have h6 := ncard_union_add_ncard_inter (X A) (X B) (hX A hAO) (hX B hBO)
  have h7 := hAmin _ hI
  have h8 := hAmin _ hU
  omega

end Canon.OptimalCut
