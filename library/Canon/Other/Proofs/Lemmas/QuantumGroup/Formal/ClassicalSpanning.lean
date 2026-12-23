import Canon.Other.Proofs.Lemmas.Algebra.OrderedMonomials
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylGroupFiniteType
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Spanning by PBW monomials at `ℏ = 0`

Elements `E i`, `F i`, `H i` of an associative algebra with the Chevalley relations of a Cartan
datum of finite type span, with their iterated brackets, a Lie algebra graded by the root lattice
in which every weight is non-negative or non-positive. If automorphisms lifting the simple
reflections exist, every weight space of a non-zero weight is the line of a root vector of a word
whose product sends the positive cone to the negative one, so the PBW monomials in these root
vectors span the algebra. The Serre relations enter only through those automorphisms.

## Main statements

* `Canon.CartanDatum.ChevalleyRelations.span_pbw_eq_top`
* `Canon.CartanDatum.ChevalleyRelations.H_mul_wordApply_E`, `H_mul_wordApply_F`
-/

noncomputable section

open Finsupp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I) {k : Type*} [CommRing k] {A : Type*} [Ring A]
  [Algebra k A]

/-- The relations among the Chevalley generators that do not involve the Serre relations, for
commutators in an associative algebra. -/
structure ChevalleyRelations (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k A]
    (E F H : I → A) : Prop where
  /-- The Cartan generators commute. -/
  H_H : ∀ i j, ⁅H i, H j⁆ = 0
  /-- `E j` has weight `α_j`. -/
  H_E : ∀ i j, ⁅H i, E j⁆ = (D.a i j : k) • E j
  /-- `F j` has weight `-α_j`. -/
  H_F : ∀ i j, ⁅H i, F j⁆ = -(D.a i j : k) • F j
  /-- The bracket of `E i` and `F i`. -/
  E_F_self : ∀ i, ⁅E i, F i⁆ = H i
  /-- Different nodes commute. -/
  E_F_ne : ∀ ⦃i j⦄, i ≠ j → ⁅E i, F j⁆ = 0

namespace ChevalleyRelations

variable {D} {E F H : I → A}

/-- Exchanging the two kinds of root generators and negating the Cartan ones keeps the
relations. -/
lemma swap (h : D.ChevalleyRelations k E F H) : D.ChevalleyRelations k F E (fun i => -H i) where
  H_H i j := by simp [h.H_H]
  H_E i j := by simp [h.H_F]
  H_F i j := by simp [h.H_E]
  E_F_self i := by rw [← lie_skew, h.E_F_self]
  E_F_ne i j hij := by rw [← lie_skew, h.E_F_ne hij.symm, neg_zero]

/-- The right-nested bracket of the members of a word, ending in the member of `i`. -/
private def nested (X : I → A) (i : I) (w : List I) : A := w.foldr (fun j y => ⁅X j, y⁆) (X i)

/-- The span of all nested brackets. -/
private def half (k : Type*) [CommRing k] [Algebra k A] (X : I → A) : Submodule k A :=
  Submodule.span k (Set.range fun p : I × List I => nested X p.1 p.2)

/-- The span of the nested brackets of both kinds and of the Cartan generators. -/
private def total (k : Type*) [CommRing k] [Algebra k A] (E F H : I → A) : Submodule k A :=
  Submodule.span k (Set.range H) ⊔ half k E ⊔ half k F

/-- The degree of a nested bracket. -/
private def degree (i : I) (w : List I) : I →₀ ℤ :=
  w.foldr (fun j y => single j 1 + y) (single i 1)

/-- Having a given weight under the commutators with the Cartan generators. -/
private def HasWeight (D : CartanDatum I) (k : Type*) [CommRing k] [Algebra k A] (H : I → A)
    (β : I →₀ ℤ) (x : A) : Prop :=
  ∀ j, ⁅H j, x⁆ = ((D.rootLattice.coroot j β : ℤ) : k) • x

private lemma HasWeight.lie {β γ : I →₀ ℤ} {x y : A} (hx : HasWeight D k H β x)
    (hy : HasWeight D k H γ y) : HasWeight D k H (β + γ) ⁅x, y⁆ := fun j => by
  rw [leibniz_lie, hx j, hy j, smul_lie, lie_smul, ← add_smul, map_add, Int.cast_add]

private lemma hasWeight_nested (h : D.ChevalleyRelations k E F H) (i : I) (w : List I) :
    HasWeight D k H (degree i w) (nested E i w) := by
  induction w with
  | nil => exact fun j => by simp [nested, degree, h.H_E, rootLattice_coroot_single]
  | cons l w ih =>
    exact HasWeight.lie (fun j => by simp [h.H_E, rootLattice_coroot_single]) ih

private lemma hasWeight_neg_iff {β : I →₀ ℤ} {x : A} :
    HasWeight D k (fun i => -H i) β x ↔ HasWeight D k H (-β) x := by
  refine forall_congr' fun j => ?_
  rw [neg_lie, map_neg, Int.cast_neg, neg_smul, neg_eq_iff_eq_neg]

private lemma hasWeight_H (h : D.ChevalleyRelations k E F H) (i : I) :
    HasWeight D k H 0 (H i) := fun j => by simp [h.H_H]

private lemma half_cons {X : I → A} {y : A} (l : I) (hy : y ∈ half k X) :
    ⁅X l, y⁆ ∈ half k X := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i, w⟩, rfl⟩ := hy
    exact Submodule.subset_span ⟨(i, l :: w), rfl⟩
  | zero => simp
  | add y z _ _ a b => rw [lie_add]; exact add_mem a b
  | smul r y _ a => rw [lie_smul]; exact Submodule.smul_mem _ r a

private lemma lie_nested_mem (h : D.ChevalleyRelations k E F H) (i : I) :
    ∀ (l : I) (w : List I), ⁅E i, nested F l w⁆ ∈ Submodule.span k (Set.range H) ⊔ half k F := by
  intro l w
  induction w with
  | nil =>
    rcases eq_or_ne i l with rfl | hne
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, (h.E_F_self i).symm⟩)
    · simp [nested, h.E_F_ne hne]
  | cons j w ih =>
    change ⁅E i, ⁅F j, nested F l w⁆⁆ ∈ _
    rw [leibniz_lie]
    have hy : nested F l w ∈ half k F := Submodule.subset_span ⟨(l, w), rfl⟩
    refine Submodule.mem_sup_right (add_mem ?_ ?_)
    · rcases eq_or_ne i j with rfl | hne
      · rw [h.E_F_self, hasWeight_neg_iff.1 (hasWeight_nested h.swap l w) i]
        exact Submodule.smul_mem _ _ hy
      · simp [h.E_F_ne hne]
    · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ih
      rw [← e, lie_add]
      refine add_mem ?_ (half_cons j hb)
      clear e
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨m, rfl⟩ := ha
        rw [← lie_skew, h.H_F]
        exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, []), rfl⟩))
      | zero => simp
      | add y z _ _ a b => rw [lie_add]; exact add_mem a b
      | smul r y _ a => rw [lie_smul]; exact Submodule.smul_mem _ r a

private lemma span_range_neg : Submodule.span k (Set.range fun i => -H i) =
    Submodule.span k (Set.range H) := by
  rw [← Submodule.span_neg (Set.range H)]
  congr 1
  ext x
  simp [Set.mem_neg, neg_eq_iff_eq_neg]

private lemma total_swap : total k F E (fun i => -H i) = total k E F H := by
  rw [total, span_range_neg, total, sup_assoc, sup_comm (half k F), ← sup_assoc]

private lemma E_lie_mem (h : D.ChevalleyRelations k E F H) (i : I) {y : A}
    (hy : y ∈ total k E F H) : ⁅E i, y⁆ ∈ total k E F H := by
  obtain ⟨x, hx, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [lie_add, lie_add]
  refine add_mem (add_mem ?_ (Submodule.mem_sup_left (Submodule.mem_sup_right (half_cons i hb))))
    ?_
  · clear hy hx
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨m, rfl⟩ := ha
      rw [← lie_skew, h.H_E]
      exact neg_mem (Submodule.smul_mem _ _
        (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨(i, []), rfl⟩))))
    | zero => simp
    | add y z _ _ a b => rw [lie_add]; exact add_mem a b
    | smul r y _ a => rw [lie_smul]; exact Submodule.smul_mem _ r a
  · clear hy hx
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨⟨l, w⟩, rfl⟩ := hc
      exact (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
        Submodule.span k (Set.range H) ⊔ half k F ≤ total k E F H) (lie_nested_mem h i l w)
    | zero => simp
    | add y z _ _ a b => rw [lie_add]; exact add_mem a b
    | smul r y _ a => rw [lie_smul]; exact Submodule.smul_mem _ r a

private lemma lie_mem_total (h : D.ChevalleyRelations k E F H) {x y : A}
    (hx : x ∈ total k E F H) (hy : y ∈ total k E F H) : ⁅x, y⁆ ∈ total k E F H := by
  have nest : ∀ (X : I → A), (∀ i, ∀ y ∈ total k E F H, ⁅X i, y⁆ ∈ total k E F H) →
      ∀ i w, ∀ y ∈ total k E F H, ⁅nested X i w, y⁆ ∈ total k E F H := by
    intro X hX i w
    induction w with
    | nil => exact hX i
    | cons j w ih =>
      intro y hy
      change ⁅⁅X j, nested X i w⁆, y⁆ ∈ _
      rw [lie_lie]
      exact sub_mem (hX _ _ (ih y hy)) (ih _ (hX _ _ hy))
  have hE : ∀ i, ∀ y ∈ total k E F H, ⁅E i, y⁆ ∈ total k E F H := fun i y => E_lie_mem h i
  have hF : ∀ i, ∀ y ∈ total k E F H, ⁅F i, y⁆ ∈ total k E F H := fun i y => by
    simpa [total_swap] using E_lie_mem h.swap i (y := y)
  have hH : ∀ i, ∀ y ∈ total k E F H, ⁅H i, y⁆ ∈ total k E F H := fun i y hy => by
    rw [← h.E_F_self, lie_lie]
    exact sub_mem (hE _ _ (hF _ _ hy)) (hF _ _ (hE _ _ hy))
  rw [total, half, half, ← Submodule.span_union, ← Submodule.span_union] at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    rcases ha with (⟨m, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩
    exacts [hH m y hy, nest E hE _ _ y hy, nest F hF _ _ y hy]
  | zero => simp
  | add y z _ _ a b => rw [add_lie]; exact add_mem a b
  | smul r y _ a => rw [smul_lie]; exact Submodule.smul_mem _ r a

/-- The Lie algebra generated by the Chevalley generators is spanned by nested brackets. -/
private lemma lieSpan_eq (h : D.ChevalleyRelations k E F H) :
    (LieSubalgebra.lieSpan k A (Set.range E ∪ Set.range F ∪ Set.range H)).toSubmodule =
      total k E F H := by
  set L := LieSubalgebra.lieSpan k A (Set.range E ∪ Set.range F ∪ Set.range H)
  apply le_antisymm
  · let M : LieSubalgebra k A :=
      { total k E F H with lie_mem' := fun hx hy => lie_mem_total h hx hy }
    suffices L ≤ M from this
    refine LieSubalgebra.lieSpan_le.2 ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨(i, []), rfl⟩))
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨(i, []), rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
  · have key : ∀ X : I → A, (∀ i, X i ∈ L) → half k X ≤ L.toSubmodule := by
      refine fun X hX => Submodule.span_le.2 ?_
      rintro _ ⟨⟨i, w⟩, rfl⟩
      induction w with
      | nil => exact hX i
      | cons j w ih => exact L.lie_mem (hX j) ih
    refine sup_le (sup_le (Submodule.span_le.2 ?_) (key E ?_)) (key F ?_)
    · rintro _ ⟨i, rfl⟩
      exact LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
    · exact fun i => LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact fun i => LieSubalgebra.subset_lieSpan (Or.inl (Or.inr ⟨i, rfl⟩))

/-- An algebra homomorphism sending the generators into their Lie algebra preserves it. -/
lemma map_mem_lieSpan (f : A →ₐ[k] A)
    (hf : ∀ x ∈ Set.range E ∪ Set.range F ∪ Set.range H,
      f x ∈ LieSubalgebra.lieSpan k A (Set.range E ∪ Set.range F ∪ Set.range H)) {x : A}
    (hx : x ∈ LieSubalgebra.lieSpan k A (Set.range E ∪ Set.range F ∪ Set.range H)) :
    f x ∈ LieSubalgebra.lieSpan k A (Set.range E ∪ Set.range F ∪ Set.range H) := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx => exact hf x hx
  | zero => simp
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul r x _ a => rw [map_smul]; exact LieSubalgebra.smul_mem _ r a
  | lie x y _ _ a b =>
    rw [show f ⁅x, y⁆ = ⁅f x, f y⁆ by simp [Ring.lie_def]]
    exact LieSubalgebra.lie_mem _ a b

section Weights

variable {k : Type*} [Field k] [CharZero k] [Algebra k A]

/-- In finite type a vector of the root lattice is determined by its values at the coroots. -/
private lemma eq_of_coroot_eq (hD : D.IsFiniteType) {β γ : I →₀ ℤ}
    (h : ∀ j, D.rootLattice.coroot j β = D.rootLattice.coroot j γ) : β = γ := by
  by_contra hne
  have h0 : ∀ z : I →₀ ℤ, D.form z (β - γ) = 0 := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single i m =>
      rw [← mul_one m, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, LinearMap.smul_apply,
        form_single_one_left, map_sub, h, sub_self, mul_zero, smul_zero]
  exact (hD.2 _ (sub_ne_zero.2 hne)).ne' (h0 _)

private lemma eq_of_hasWeight (hD : D.IsFiniteType) {β γ : I →₀ ℤ} {x : A} (hx : x ≠ 0)
    (hβ : HasWeight D k H β x) (hγ : HasWeight D k H γ x) : β = γ := by
  refine eq_of_coroot_eq hD fun j => ?_
  have h : ((D.rootLattice.coroot j β : ℤ) : k) • x = ((D.rootLattice.coroot j γ : ℤ) : k) • x :=
    (hβ j).symm.trans (hγ j)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h
  exact_mod_cast h.resolve_right hx

omit [CharZero k] in
/-- A weight vector in the span of weight vectors is in the span of those of its weight. -/
private lemma mem_span_setOf_hasWeight {S : Set A}
    (hS : ∀ s ∈ S, ∃ μ, HasWeight D k H μ s) {β : I →₀ ℤ} {x : A}
    (hx : x ∈ Submodule.span k S) (hw : HasWeight D k H β x) :
    x ∈ Submodule.span k {s | s ∈ S ∧ HasWeight D k H β s} := by
  classical
  obtain ⟨T, hTS, hxT⟩ := Submodule.mem_span_finite_of_mem_span hx
  clear hx
  induction T using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.coe_empty, Submodule.span_empty] at hxT
    rw [Submodule.mem_bot] at hxT
    simp [hxT]
  | @insert a T _ ih =>
    rw [Finset.coe_insert] at hTS hxT
    obtain ⟨c, y, hy, rfl⟩ := Submodule.mem_span_insert.1 hxT
    obtain ⟨μ, ha⟩ := hS a (hTS (Set.mem_insert _ _))
    have hT : (T : Set A) ⊆ S := (Set.subset_insert _ _).trans hTS
    by_cases hμ : HasWeight D k H β a
    · refine add_mem (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨hTS (Set.mem_insert _ _), hμ⟩)) (ih ?_ hT hy)
      intro j
      have e := hw j
      rw [lie_add, lie_smul, hμ j, smul_add, smul_comm] at e
      exact add_left_cancel e
    · obtain ⟨j, hj⟩ := not_forall.1 hμ
      have hstable : ⁅H j, y⁆ ∈ Submodule.span k (T : Set A) := by
        clear hw hxT ih
        induction hy using Submodule.span_induction with
        | mem s hs =>
          obtain ⟨ν, hν⟩ := hS s (hT hs)
          rw [hν j]
          exact Submodule.smul_mem _ _ (Submodule.subset_span hs)
        | zero => simp
        | add u v _ _ a b => rw [lie_add]; exact add_mem a b
        | smul r u _ a => rw [lie_smul]; exact Submodule.smul_mem _ r a
      set b := ((D.rootLattice.coroot j β : ℤ) : k)
      set m := ((D.rootLattice.coroot j μ : ℤ) : k)
      have hbm : b - m ≠ 0 := sub_ne_zero.2 fun e =>
          hj (by rw [ha j]; exact congrArg (· • a) e.symm)
      have key : (b - m) • (c • a + y) = ⁅H j, y⁆ - m • y := by
        rw [sub_smul, ← hw j, lie_add, lie_smul, ha j, smul_add, smul_comm c m a]
        abel
      refine ih hw hT ((Submodule.smul_mem_iff _ hbm).1 ?_)
      rw [key]
      exact sub_mem hstable (Submodule.smul_mem _ _ hy)

private lemma degree_nonneg (i : I) (w : List I) : 0 ≤ degree i w := by
  induction w with
  | nil => exact single_nonneg.2 zero_le_one
  | cons j w ih => exact add_nonneg (single_nonneg.2 zero_le_one) ih

private lemma one_le_degree {i j : I} {w : List I} (hj : j ∈ i :: w) : 1 ≤ degree i w j := by
  induction w with
  | nil => simp_all [degree]
  | cons l w ih =>
    change 1 ≤ single l (1 : ℤ) j + degree i w j
    rcases List.mem_cons.1 hj with rfl | hj
    · have := ih List.mem_cons_self
      have h0 : (0 : ℤ) ≤ single l (1 : ℤ) j := (single_nonneg.2 zero_le_one : (0 : I →₀ ℤ) ≤ _) j
      omega
    · rcases List.mem_cons.1 hj with rfl | hj
      · have := degree_nonneg i w j
        rw [single_eq_same]
        simp only [Finsupp.coe_zero, Pi.zero_apply] at this
        omega
      · have := ih (List.mem_cons_of_mem _ hj)
        have h0 : (0 : ℤ) ≤ single l (1 : ℤ) j := (single_nonneg.2 zero_le_one : (0 : I →₀ ℤ) ≤ _) j
        omega

private lemma nested_self_eq_zero (X : I → A) {i : I} :
    ∀ {w : List I}, w ≠ [] → (∀ j ∈ w, j = i) → nested X i w = 0 := by
  intro w
  induction w with
  | nil => exact fun h => absurd rfl h
  | cons j w ih =>
    intro _ hall
    obtain rfl := hall j List.mem_cons_self
    rcases eq_or_ne w [] with rfl | hw
    · simp [nested]
    · change ⁅X j, nested X j w⁆ = 0
      rw [ih hw fun l hl => hall l (List.mem_cons_of_mem _ hl), lie_zero]

/-- The nested brackets and the Cartan generators, all of them weight vectors. -/
private def generators (E F H : I → A) : Set A :=
  (Set.range H ∪ Set.range fun p : I × List I => nested E p.1 p.2) ∪
    Set.range fun p : I × List I => nested F p.1 p.2

omit [CharZero k] in
private lemma span_generators : Submodule.span k (generators E F H) = total k E F H := by
  rw [generators, Submodule.span_union, Submodule.span_union, total, half, half]

omit [CharZero k] in
private lemma exists_hasWeight (h : D.ChevalleyRelations k E F H) {s : A}
    (hs : s ∈ generators E F H) : ∃ μ, HasWeight D k H μ s ∧ (0 ≤ μ ∨ μ ≤ 0) := by
  rcases hs with (⟨i, rfl⟩ | ⟨⟨i, w⟩, rfl⟩) | ⟨⟨i, w⟩, rfl⟩
  · exact ⟨0, hasWeight_H h i, Or.inl le_rfl⟩
  · exact ⟨_, hasWeight_nested h i w, Or.inl (degree_nonneg i w)⟩
  · exact ⟨_, hasWeight_neg_iff.1 (hasWeight_nested h.swap i w),
      Or.inr (neg_nonpos.2 (degree_nonneg i w))⟩

private lemma nonneg_or_nonpos_of_hasWeight (hD : D.IsFiniteType)
    (h : D.ChevalleyRelations k E F H) {β : I →₀ ℤ} {x : A} (hx : x ∈ total k E F H)
    (hx0 : x ≠ 0) (hw : HasWeight D k H β x) : 0 ≤ β ∨ β ≤ 0 := by
  rw [← span_generators] at hx
  have hx' := mem_span_setOf_hasWeight
    (fun s hs => (exists_hasWeight h hs).imp fun _ => And.left) hx hw
  by_contra hβ
  have key : ∀ s ∈ {s | s ∈ generators E F H ∧ HasWeight D k H β s}, s = 0 := by
    rintro s ⟨hs, hsβ⟩
    by_contra hs0
    obtain ⟨μ, hμ, hsign⟩ := exists_hasWeight h hs
    exact hβ (eq_of_hasWeight hD hs0 hsβ hμ ▸ hsign)
  rw [Submodule.span_eq_bot.2 key, Submodule.mem_bot] at hx'
  exact hx0 hx' 

private lemma mem_span_E_of_support (hD : D.IsFiniteType) (h : D.ChevalleyRelations k E F H)
    {β : I →₀ ℤ} {i : I} {x : A} (hx : x ∈ total k E F H) (hw : HasWeight D k H β x)
    (hpos : 0 ≤ β) (hne : β ≠ 0) (hsupp : ∀ j ≠ i, β j ≤ 0) :
    x ∈ Submodule.span k {E i} := by
  rw [← span_generators] at hx
  have hx' := mem_span_setOf_hasWeight
    (fun s hs => (exists_hasWeight h hs).imp fun _ => And.left) hx hw
  refine Submodule.span_le.2 ?_ hx'
  rintro s ⟨hs, hsβ⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · exact zero_mem _
  rcases hs with (⟨j, rfl⟩ | ⟨⟨j, u⟩, rfl⟩) | ⟨⟨j, u⟩, rfl⟩
  · exact absurd (eq_of_hasWeight hD hs0 hsβ (hasWeight_H h j)) hne
  · have e := eq_of_hasWeight hD hs0 hsβ (hasWeight_nested h j u)
    have hall : ∀ l ∈ j :: u, l = i := fun l hl => by
      by_contra hli
      have := hsupp l hli
      have := one_le_degree hl
      rw [e] at *
      omega
    obtain rfl := hall j List.mem_cons_self
    rcases eq_or_ne u [] with rfl | hu
    · exact Submodule.subset_span rfl
    · exact absurd (nested_self_eq_zero E hu fun l hl => hall l (List.mem_cons_of_mem _ hl)) hs0
  · have e := eq_of_hasWeight hD hs0 hsβ (hasWeight_neg_iff.1 (hasWeight_nested h.swap j u))
    exact absurd (le_antisymm (e ▸ neg_nonpos.2 (degree_nonneg j u)) hpos) hne

/-- Automorphisms lifting the simple reflections, composed along a word with the rightmost letter
first, applied to an element. -/
def wordApply (σ : I → (A ≃ₐ[k] A)) (w : List I) (x : A) : A := w.foldr (fun i y => σ i y) x

variable {σ : I → (A ≃ₐ[k] A)}

omit [CharZero k] in
private lemma hasWeight_symm (hσH : ∀ i j, σ i (H j) = H j - (D.a j i : k) • H i) {β : I →₀ ℤ}
    {x : A} (hw : HasWeight D k H β x) (i : I) :
    HasWeight D k H (D.simpleReflection i β) ((σ i).symm x) := fun j => by
  have e : (σ i) ⁅H j, (σ i).symm x⁆ = ⁅H j - (D.a j i : k) • H i, x⁆ := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul, AlgEquiv.apply_symm_apply, hσH]
  rw [← (σ i).injective.eq_iff, e, map_smul, AlgEquiv.apply_symm_apply, sub_lie, smul_lie,
    hw j, hw i, smul_smul, ← sub_smul]
  congr 1
  rw [simpleReflection_eq_sub_single, map_sub, rootLattice_coroot_single]
  push_cast
  ring

omit [CharZero k] in
private lemma wordProd_cons_symm (i : I) (w : List I) (β : I →₀ ℤ) :
    (D.wordProd (i :: w)).symm β = (D.wordProd w).symm (D.simpleReflection i β) := by
  rw [wordProd_cons]
  rfl

omit [CharZero k] in
private lemma exists_hasWeight_wordProd_symm
    (hσH : ∀ i j, σ i (H j) = H j - (D.a j i : k) • H i)
    (hσsymm : ∀ i, ∀ x ∈ total k E F H, (σ i).symm x ∈ total k E F H) :
    ∀ (w : List I) {β : I →₀ ℤ} {x : A}, x ∈ total k E F H → x ≠ 0 → HasWeight D k H β x →
      ∃ y ∈ total k E F H, y ≠ 0 ∧ HasWeight D k H ((D.wordProd w).symm β) y := by
  intro w
  induction w with
  | nil => exact fun {β x} hx hx0 hw => ⟨x, hx, hx0, hw⟩
  | cons i w ih =>
    intro β x hx hx0 hw
    rw [wordProd_cons_symm]
    exact ih (hσsymm i x hx) (by simpa using hx0) (hasWeight_symm hσH hw i)

/-- A weight vector of positive weight that a word makes negative lies in the span of the root
vectors of the word. -/
private lemma mem_span_rootVectors (hD : D.IsFiniteType) (h : D.ChevalleyRelations k E F H)
    (hσH : ∀ i j, σ i (H j) = H j - (D.a j i : k) • H i)
    (hσsymm : ∀ i, ∀ x ∈ total k E F H, (σ i).symm x ∈ total k E F H) :
    ∀ (w : List I) {β : I →₀ ℤ} {x : A}, x ∈ total k E F H → HasWeight D k H β x → 0 ≤ β →
      β ≠ 0 → (D.wordProd w).symm β ≤ 0 →
      x ∈ Submodule.span k
        (Set.range fun r : Fin w.length => wordApply σ (w.take r) (E (w.get r))) := by
  intro w
  induction w with
  | nil => exact fun {β x} _ _ hpos hne hneg => absurd (le_antisymm hneg hpos) hne
  | cons i w ih =>
    intro β x hx hw hpos hne hneg
    rw [wordProd_cons_symm] at hneg
    rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem _
    have hy := hasWeight_symm hσH hw i
    have hy0 : (σ i).symm x ≠ 0 := by simpa using hx0
    rcases nonneg_or_nonpos_of_hasWeight hD h (hσsymm i x hx) hy0 hy with hp | hn
    · have := Submodule.mem_map_of_mem (f := (σ i).toLinearMap)
        (ih (hσsymm i x hx) hy hp ((LinearEquiv.map_ne_zero_iff _).2 hne) hneg)
      rw [Submodule.map_span, ← Set.range_comp] at this
      change (σ i) ((σ i).symm x) ∈ _ at this
      rw [AlgEquiv.apply_symm_apply] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨r, rfl⟩
      exact ⟨r.succ, rfl⟩
    · refine Submodule.span_mono ?_ (mem_span_E_of_support hD h hx hw hpos hne (i := i) ?_)
      · rintro _ rfl
        exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
      · intro j hj
        have := hn j
        rw [simpleReflection_eq_sub_single, Finsupp.sub_apply, single_eq_of_ne hj, sub_zero] at this
        simpa using this

private lemma half_le_span_rootVectors (hD : D.IsFiniteType)
    (h : D.ChevalleyRelations k E F H)
    (hσH : ∀ i j, σ i (H j) = H j - (D.a j i : k) • H i)
    (hσsymm : ∀ i, ∀ x ∈ total k E F H, (σ i).symm x ∈ total k E F H) (w : List I)
    (hw : ∀ i, D.wordProd w (single i 1) ≤ 0) :
    half k E ≤ Submodule.span k
      (Set.range fun r : Fin w.length => wordApply σ (w.take r) (E (w.get r))) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨i, u⟩, rfl⟩
  change nested E i u ∈ _
  have hx : nested E i u ∈ total k E F H :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨(i, u), rfl⟩))
  rcases eq_or_ne (nested E i u) 0 with e | hx0
  · rw [e]; exact zero_mem _
  have hne : degree i u ≠ 0 := fun e => by
    simpa [e] using one_le_degree (i := i) (j := i) (w := u) List.mem_cons_self
  refine mem_span_rootVectors hD h hσH hσsymm w hx (hasWeight_nested h i u) (degree_nonneg i u)
    hne ?_
  obtain ⟨y, hy, hy0, hyw⟩ :=
    exists_hasWeight_wordProd_symm hσH hσsymm w hx hx0 (hasWeight_nested h i u)
  refine (nonneg_or_nonpos_of_hasWeight hD h hy hy0 hyw).resolve_left fun hp => hne ?_
  refine le_antisymm ?_ (degree_nonneg i u)
  set γ := (D.wordProd w).symm (degree i u)
  rw [← (D.wordProd w).apply_symm_apply (degree i u)]
  change D.wordProd w γ ≤ 0
  rw [← Finsupp.sum_single γ, map_finsuppSum]
  refine Finset.sum_nonpos fun j _ => ?_
  change D.wordProd w (single j (γ j)) ≤ 0
  rw [← mul_one (γ j), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  exact smul_nonpos_of_nonneg_of_nonpos (hp j) (hw j)

omit [CharZero k] in
private lemma wordApply_mem (hσmem : ∀ i, ∀ x ∈ total k E F H, σ i x ∈ total k E F H)
    {x : A} (hx : x ∈ total k E F H) : ∀ w : List I, wordApply σ w x ∈ total k E F H
  | [] => hx
  | i :: w => hσmem i _ (wordApply_mem hσmem hx w)

omit [CharZero k] in
/-- The root vector `E` of a position of a word has the weight of that root. -/
lemma H_mul_wordApply_E (h : D.ChevalleyRelations k E F H)
    (hσH : ∀ i j, σ i (H j) = H j - (D.a j i : k) • H i) (w : List I) (r : Fin w.length) (j : I) :
    H j * wordApply σ (w.take r) (E (w.get r)) - wordApply σ (w.take r) (E (w.get r)) * H j =
      ((D.rootLattice.coroot j (D.wordRoot w r) : ℤ) : k) •
        wordApply σ (w.take r) (E (w.get r)) := by
  suffices ∀ u : List I, HasWeight D k H (D.wordProd u (single (w.get r) 1))
      (wordApply σ u (E (w.get r))) from this _ j
  intro u
  induction u with
  | nil => exact hasWeight_nested h (w.get r) []
  | cons i u ih =>
    intro l
    have e : σ i (H l - (D.a l i : k) • H i) = H l := by
      rw [map_sub, map_smul, hσH, hσH, D.a_self, Int.cast_ofNat, two_smul]
      module
    change ⁅H l, σ i (wordApply σ u (E (w.get r)))⁆ = _
    rw [← e, show ⁅σ i (H l - (D.a l i : k) • H i), σ i (wordApply σ u (E (w.get r)))⁆ =
      σ i ⁅H l - (D.a l i : k) • H i, wordApply σ u (E (w.get r))⁆ by simp [Ring.lie_def],
      sub_lie, smul_lie, ih l, ih i, smul_smul, ← sub_smul, map_smul, wordProd_cons]
    refine congrArg₂ (· • ·) ?_ rfl
    change _ = ((D.rootLattice.coroot l (D.simpleReflection i _) : ℤ) : k)
    rw [simpleReflection_eq_sub_single, map_sub, rootLattice_coroot_single]
    push_cast
    ring

omit [CharZero k] in
/-- The root vector `F` of a position of a word has the opposite weight. -/
lemma H_mul_wordApply_F (h : D.ChevalleyRelations k E F H)
    (hσH : ∀ i j, σ i (H j) = H j - (D.a j i : k) • H i) (w : List I) (r : Fin w.length) (j : I) :
    H j * wordApply σ (w.take r) (F (w.get r)) - wordApply σ (w.take r) (F (w.get r)) * H j =
      -(((D.rootLattice.coroot j (D.wordRoot w r) : ℤ) : k) •
        wordApply σ (w.take r) (F (w.get r))) := by
  have e := H_mul_wordApply_E h.swap (σ := σ)
    (fun i j => by rw [map_neg, hσH, smul_neg]; abel) w r j
  simp only [neg_mul, mul_neg] at e
  rw [← e]
  abel

/-- The Chevalley generators of a Cartan datum of finite type, with automorphisms lifting the
simple reflections, give spanning PBW monomials `F^n H^l E^m`, each block in any fixed order,
in the root vectors of a word whose product sends every simple root to a negative one. -/
theorem span_pbw_eq_top (hD : D.IsFiniteType) (h : D.ChevalleyRelations k E F H)
    (hgen : Algebra.adjoin k (Set.range E ∪ Set.range F ∪ Set.range H) = ⊤)
    (hσH : ∀ i j, σ i (H j) = H j - (D.a j i : k) • H i)
    (hσmem : ∀ i, ∀ x ∈ Set.range E ∪ Set.range F ∪ Set.range H,
      σ i x ∈ LieSubalgebra.lieSpan k A (Set.range E ∪ Set.range F ∪ Set.range H) ∧
      (σ i).symm x ∈ LieSubalgebra.lieSpan k A (Set.range E ∪ Set.range F ∪ Set.range H))
    (w : List I) (hw : ∀ i, D.wordProd w (single i 1) ≤ 0) (oF oE : List (Fin w.length))
    (o : List I) (hoF : oF.Nodup) (hallF : ∀ r, r ∈ oF) (hoE : oE.Nodup) (hallE : ∀ r, r ∈ oE)
    (ho : o.Nodup) (hall : ∀ i, i ∈ o) :
    Submodule.span k (Set.range
      fun p : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ) =>
        (oF.map fun r : Fin w.length => wordApply σ (w.take r) (F (w.get r)) ^ p.1 r).prod *
          (o.map fun i => H i ^ p.2.1 i).prod *
          (oE.map fun r : Fin w.length => wordApply σ (w.take r) (E (w.get r)) ^ p.2.2 r).prod) =
              ⊤ := by
  have hmem : ∀ i, ∀ x ∈ total k E F H,
      σ i x ∈ total k E F H ∧ (σ i).symm x ∈ total k E F H := fun i x hx => by
    rw [← lieSpan_eq h] at hx ⊢
    exact ⟨map_mem_lieSpan (σ i).toAlgHom (fun y hy => (hσmem i y hy).1) hx,
      map_mem_lieSpan (σ i).symm.toAlgHom (fun y hy => (hσmem i y hy).2) hx⟩
  let rE := fun r : Fin w.length => wordApply σ (w.take r) (E (w.get r))
  let rF := fun r : Fin w.length => wordApply σ (w.take r) (F (w.get r))
  let x : Fin w.length ⊕ I ⊕ Fin w.length → A := Sum.elim rF (Sum.elim H rE)
  have hleE : half k E ≤ Submodule.span k (Set.range rE) :=
    half_le_span_rootVectors hD h hσH (fun i y hy => (hmem i y hy).2) w hw
  have hleF : half k F ≤ Submodule.span k (Set.range rF) :=
    half_le_span_rootVectors hD h.swap
      (fun i j => by rw [map_neg, hσH, smul_neg]; abel)
      (fun i y hy => by rw [total_swap] at hy ⊢; exact (hmem i y hy).2) w hw
  have hxmem : ∀ a, x a ∈ total k E F H := by
    rintro (r | i | r)
    · exact wordApply_mem (fun i y hy => (hmem i y hy).1)
        (Submodule.mem_sup_right (Submodule.subset_span ⟨(w.get r, []), rfl⟩)) _
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
    · exact wordApply_mem (fun i y hy => (hmem i y hy).1)
        (Submodule.mem_sup_left
          (Submodule.mem_sup_right (Submodule.subset_span ⟨(w.get r, []), rfl⟩))) _
  have htotal : total k E F H ≤ Submodule.span k (Set.range x) :=
    sup_le (sup_le (Submodule.span_mono
        (Set.range_subset_iff.2 fun i => ⟨Sum.inr (Sum.inl i), rfl⟩))
      (hleE.trans (Submodule.span_mono
        (Set.range_subset_iff.2 fun r => ⟨Sum.inr (Sum.inr r), rfl⟩))))
      (hleF.trans (Submodule.span_mono (Set.range_subset_iff.2 fun r => ⟨Sum.inl r, rfl⟩)))
  have hgen' : Algebra.adjoin k (Set.range x) = ⊤ := by
    refine top_le_iff.1 (hgen ▸ Algebra.adjoin_le fun y hy => ?_)
    have hy' : y ∈ total k E F H := by
      rw [← lieSpan_eq h]; exact LieSubalgebra.subset_lieSpan hy
    exact Algebra.span_le_adjoin k _ (htotal hy')
  have key := span_orderedMonomials_eq_top x
    (fun a b => htotal (Ring.lie_def (x a) (x b) ▸ lie_mem_total h (hxmem a) (hxmem b))) hgen'
    (oF.map Sum.inl ++ o.map (Sum.inr ∘ Sum.inl) ++ oE.map (Sum.inr ∘ Sum.inr))
    (by
      simp [List.nodup_append, ho.map (Sum.inr_injective.comp Sum.inl_injective),
        hoF.map Sum.inl_injective, hoE.map (Sum.inr_injective.comp Sum.inr_injective)])
    (by rintro (r | i | r) <;> simp [hall, hallF, hallE])
  rw [← top_le_iff, ← key]
  refine Submodule.span_mono (Set.range_subset_iff.2 fun m => ?_)
  refine ⟨(fun r => m (Sum.inl r), fun i => m (Sum.inr (Sum.inl i)),
    fun r => m (Sum.inr (Sum.inr r))), ?_⟩
  simp [x, rE, rF, Function.comp_def, mul_assoc]

omit [CharZero k] in
/-- Composites of the automorphisms keep the Lie algebra of the generators, so the root vectors
lie in it. -/
lemma wordApply_mem_lieSpan
    (hσmem : ∀ i, ∀ x ∈ Set.range E ∪ Set.range F ∪ Set.range H,
      σ i x ∈ LieSubalgebra.lieSpan k A (Set.range E ∪ Set.range F ∪ Set.range H)) {x : A}
    (hx : x ∈ LieSubalgebra.lieSpan k A (Set.range E ∪ Set.range F ∪ Set.range H)) :
    ∀ w : List I,
      wordApply σ w x ∈ LieSubalgebra.lieSpan k A (Set.range E ∪ Set.range F ∪ Set.range H)
  | [] => hx
  | i :: w => map_mem_lieSpan (σ i).toAlgHom (hσmem i) (wordApply_mem_lieSpan hσmem hx w)

end Weights

end ChevalleyRelations

/-- The generators of the classical limit of the quantum group satisfy the relations of Chevalley
generators. -/
lemma chevalleyRelations_classical (k : Type*) [CommRing k] :
    D.ChevalleyRelations k (FormalQuantumGroup.Classical.E D.a k)
      (FormalQuantumGroup.Classical.F D.a k) (FormalQuantumGroup.Classical.H D.a k) where
  H_H i j := by rw [Ring.lie_def, FormalQuantumGroup.Classical.H_mul_H, sub_self]
  H_E i j := by simpa [Ring.lie_def] using FormalQuantumGroup.Classical.ad_H_E (k := k) i j
  H_F i j := by simpa [Ring.lie_def] using FormalQuantumGroup.Classical.ad_H_F (k := k) i j
  E_F_self i := by
    simpa [Ring.lie_def] using FormalQuantumGroup.Classical.ad_E_F_self (k := k) (a := D.a) i
  E_F_ne i j h := by
    simpa [Ring.lie_def] using FormalQuantumGroup.Classical.ad_E_F_ne (k := k) (a := D.a) h

/-- The generators of the classical limit generate it. -/
lemma adjoin_classical (k : Type*) [CommRing k] :
    Algebra.adjoin k (Set.range (FormalQuantumGroup.Classical.E D.a k) ∪
      Set.range (FormalQuantumGroup.Classical.F D.a k) ∪
      Set.range (FormalQuantumGroup.Classical.H D.a k)) = ⊤ :=
  FormalQuantumGroup.Classical.eq_top_of_generators _
    (fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    (fun i => Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩)))
    (fun i => Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))

end Canon.CartanDatum
