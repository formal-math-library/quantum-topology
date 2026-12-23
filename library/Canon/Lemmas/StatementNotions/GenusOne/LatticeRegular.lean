/-
Weakly regular sequences on submodules of one module.
-/
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Weakly regular sequences on submodules

Lemmas only: weak regularity on a submodule in terms of members of the ambient module, finite
products of submodules, and the localisation of a submodule at a prime, as a submodule.

## Main results

* `StatementNotions.GenusOne.isWeaklyRegular_submodule_iff`: the elementwise criterion.
* `StatementNotions.GenusOne.isWeaklyRegular_pi`: finite products.
* `StatementNotions.GenusOne.atPrime`: the localisation at a prime.
-/

universe u

open RingTheory.Sequence

namespace StatementNotions.GenusOne

variable {R : Type u} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]

theorem mem_smul_top_iff {C : Submodule R W} {I : Ideal R} {w : C} :
    w ∈ I • (⊤ : Submodule R C) ↔ (w : W) ∈ I • C := by
  have h : (I • (⊤ : Submodule R C)).map C.subtype = I • C := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
  rw [← h]
  exact (Function.Injective.mem_set_image C.subtype_injective).symm

/-- A sequence is weakly regular on a submodule if and only if every member that an element of the
sequence brings into the multiples of the previous elements is such a multiple. -/
theorem isWeaklyRegular_submodule_iff {C : Submodule R W} {rs : List R} :
    IsWeaklyRegular C rs ↔ ∀ i (h : i < rs.length), ∀ w ∈ C,
      rs[i] • w ∈ Ideal.ofList (rs.take i) • C → w ∈ Ideal.ofList (rs.take i) • C := by
  rw [isWeaklyRegular_iff]
  refine forall₂_congr fun i h => ?_
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, Subtype.forall]
  refine forall₂_congr fun w hw => ?_
  rw [mem_smul_top_iff, mem_smul_top_iff]
  rfl

/-- Weak regularity passes from a family of submodules to another submodule, if the regularity of
one element modulo an ideal does. -/
theorem isWeaklyRegular_of_forall {α : Type*} {V : α → Type u} [∀ j, AddCommGroup (V j)]
    [∀ j, Module R (V j)] {C : ∀ j, Submodule R (V j)} {D : Submodule R W}
    (h : ∀ (I : Ideal R) (r : R), (∀ j, ∀ w ∈ C j, r • w ∈ I • C j → w ∈ I • C j) →
      ∀ w ∈ D, r • w ∈ I • D → w ∈ I • D) {rs : List R} (hrs : ∀ j, IsWeaklyRegular (C j) rs) :
    IsWeaklyRegular D rs :=
  isWeaklyRegular_submodule_iff.2 fun i hi =>
    h _ _ fun j => isWeaklyRegular_submodule_iff.1 (hrs j) i hi

/-- A sequence that is weakly regular on finitely many submodules is weakly regular on their
product. -/
theorem isWeaklyRegular_pi {α : Type} [Finite α] {V : α → Type u} [∀ j, AddCommGroup (V j)]
    [∀ j, Module R (V j)] {C : ∀ j, Submodule R (V j)} {rs : List R}
    (hrs : ∀ j, IsWeaklyRegular (C j) rs) : IsWeaklyRegular (Submodule.pi Set.univ C) rs := by
  classical
  have := Fintype.ofFinite α
  refine isWeaklyRegular_of_forall (fun I r h w hw hrw => ?_) hrs
  have h₁ : ∀ j, (Submodule.pi Set.univ C).map (LinearMap.proj j) ≤ C j := by
    rintro j _ ⟨v, hv, rfl⟩
    exact hv j trivial
  have h₂ : ∀ j, (C j).map (LinearMap.single R V j) ≤ Submodule.pi Set.univ C := by
    rintro j _ ⟨v, hv, rfl⟩ k -
    obtain rfl | hk := eq_or_ne k j
    · simpa using hv
    · simp [hk]
  rw [← Finset.univ_sum_single w]
  refine sum_mem fun j _ => ?_
  have h₃ := Submodule.mem_map_of_mem (f := LinearMap.proj j) hrw
  rw [Submodule.map_smul''] at h₃
  have h₄ := Submodule.mem_map_of_mem (f := LinearMap.single R V j)
    (h j _ (hw j trivial) (Submodule.smul_mono le_rfl (h₁ j) h₃))
  rw [Submodule.map_smul''] at h₄
  exact Submodule.smul_mono le_rfl (h₂ j) h₄

theorem isWeaklyRegular_bot (rs : List R) : IsWeaklyRegular (⊥ : Submodule R W) rs :=
  isWeaklyRegular_submodule_iff.2 fun _ _ w hw _ => by
    rw [(Submodule.mem_bot R).1 hw]
    exact zero_mem _

/-- What becomes a member of a submodule over the local ring at `ξ`. -/
def atPrime (ξ : Ideal R) [ξ.IsPrime] (C : Submodule R W) : Submodule R W where
  carrier := {w | ∃ a ∉ ξ, a • w ∈ C}
  add_mem' {v w} := by
    rintro ⟨a, ha, hv⟩ ⟨b, hb, hw⟩
    refine ⟨a * b, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim ha hb, ?_⟩
    rw [smul_add, mul_comm, mul_smul, mul_comm, mul_smul]
    exact C.add_mem (C.smul_mem b hv) (C.smul_mem a hw)
  zero_mem' := ⟨1, fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one ξ).2 h), by simp⟩
  smul_mem' r w := by
    rintro ⟨a, ha, hw⟩
    exact ⟨a, ha, by rw [smul_comm]; exact C.smul_mem r hw⟩

theorem le_atPrime (ξ : Ideal R) [ξ.IsPrime] (C : Submodule R W) : C ≤ atPrime ξ C := fun w hw =>
  ⟨1, fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one ξ).2 h), by rwa [one_smul]⟩

theorem atPrime_mono (ξ : Ideal R) [ξ.IsPrime] {C D : Submodule R W} (h : C ≤ D) :
    atPrime ξ C ≤ atPrime ξ D := fun _ ⟨a, ha, hw⟩ => ⟨a, ha, h hw⟩

/-- Finitely many members over a local ring have a common denominator. -/
theorem exists_forall_smul_mem {α : Type*} (s : Finset α) (ξ : Ideal R) [ξ.IsPrime]
    {C : α → Submodule R W} {w : α → W} (h : ∀ i ∈ s, w i ∈ atPrime ξ (C i)) :
    ∃ a ∉ ξ, ∀ i ∈ s, a • w i ∈ C i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one ξ).2 h), by simp⟩
  | insert j s hj ih =>
    obtain ⟨a, ha, haw⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨b, hb, hbw⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨a * b, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim ha hb, fun i hi => ?_⟩
    obtain rfl | hi := Finset.mem_insert.1 hi
    · rw [mul_smul]
      exact (C i).smul_mem a hbw
    · rw [mul_comm, mul_smul]
      exact (C i).smul_mem b (haw i hi)

end StatementNotions.GenusOne
