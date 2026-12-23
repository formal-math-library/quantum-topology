/-
Maps of chains modulo two whose entries are numbers of elements.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Maps of chains that count

The entries of a map of chains modulo two are the numbers of elements of finite sets.  If each
element has a class, the map is the sum of the maps that count the elements of one class.  So it is
a chain map if each of these is, and homotopic to another one if each of these is.

## Main definition

* `WebFoams.countMap M`: the map whose entry from `x` to `y` is the number of elements of `M x y`.

## Main results

* `WebFoams.countMap_comp`: composition counts pairs.
* `WebFoams.countMap_comp_comm`: chain maps for each class.
* `WebFoams.exists_homotopy_countMap`: homotopies for each class.
-/

noncomputable section

namespace WebFoams

open Finset

variable {X Y Z K : Type*}

/-- The map of chains whose entry from `x` to `y` is the number modulo two of the elements of
`M x y`. -/
def countMap (M : X → Y → Type*) : (X →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y (Nat.card (M x y) : ZMod 2)

theorem countMap_single_apply [Finite Y] (M : X → Y → Type*) (x : X) (y : Y) :
    countMap M (Finsupp.single x 1) y = Nat.card (M x y) := by
  have := Fintype.ofFinite Y
  classical
  rw [countMap, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype,
    Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- Maps of chains with the same entries are equal. -/
theorem linearMap_ext_entries {f g : (X →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2}
    (h : ∀ x y, f (Finsupp.single x 1) y = g (Finsupp.single x 1) y) : f = g :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => h x y)

/-- Counting the pairs of equal generators is the identity. -/
theorem countMap_eq_id [Finite X] : countMap (fun x y : X => PLift (x = y)) = LinearMap.id := by
  classical
  refine linearMap_ext_entries fun x y => ?_
  rw [countMap_single_apply, LinearMap.id_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h
    simp
  · have : IsEmpty (PLift (x = y)) := ⟨fun p => h p.down⟩
    simp

/-- The entries of a composition. -/
theorem countMap_comp_apply [Finite Y] [Finite Z] (M : X → Y → Type*) (N : Y → Z → Type*) (x : X)
    (z : Z) : (countMap N ∘ₗ countMap M) (Finsupp.single x 1) z =
      ∑ᶠ y, (Nat.card (M x y) : ZMod 2) * Nat.card (N y z) := by
  have := Fintype.ofFinite Y
  classical
  have h1 : countMap M (Finsupp.single x 1) =
      ∑ y, (Nat.card (M x y) : ZMod 2) • Finsupp.single y 1 := by
    refine Finsupp.ext fun y => ?_
    rw [countMap_single_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  rw [LinearMap.comp_apply, h1, map_sum, Finsupp.finsetSum_apply, finsum_eq_sum_of_fintype]
  simp only [map_smul, Finsupp.smul_apply, countMap_single_apply, smul_eq_mul]

/-- **Composition counts pairs.** -/
theorem countMap_comp [Finite Y] [Finite Z] (M : X → Y → Type*) (N : Y → Z → Type*)
    [∀ x y, Finite (M x y)] [∀ y z, Finite (N y z)] :
    countMap N ∘ₗ countMap M = countMap fun x z => Σ y, M x y × N y z := by
  have := Fintype.ofFinite Y
  refine linearMap_ext_entries fun x z => ?_
  rw [countMap_single_apply, countMap_comp_apply, Nat.card_sigma, finsum_eq_sum_of_fintype]
  simp [Nat.card_prod]

variable [Finite X] [Finite Y] {M N : X → Y → Type*} [∀ x y, Finite (M x y)]

/-- The sum over the classes.  Only finitely many of them count. -/
private theorem exists_countMap_eq_sum (c : ∀ x y, M x y → K) : ∃ s : Finset K, ∀ t, s ⊆ t →
    countMap M = ∑ k ∈ t, countMap fun x y => {q : M x y // c x y q = k} := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := fun x y => Fintype.ofFinite (M x y)
  refine ⟨univ.biUnion fun x => univ.biUnion fun y => univ.image (c x y), fun t ht =>
    linearMap_ext_entries fun x y => ?_⟩
  rw [countMap_single_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  simp only [countMap_single_apply]
  rw [← Nat.cast_sum]
  congr 1
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← card_univ, card_eq_sum_card_fiberwise (t := t) (f := c x y)]
  exact fun q _ => ht (mem_biUnion.2 ⟨x, mem_univ _, mem_biUnion.2 ⟨y, mem_univ _,
    mem_image_of_mem _ (mem_univ _)⟩⟩)

variable {d : (X →₀ ZMod 2) →ₗ[ZMod 2] X →₀ ZMod 2} {d' : (Y →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2}

/-- **A count is a chain map** if the count of the elements of each class is one. -/
theorem countMap_comp_comm (c : ∀ x y, M x y → K)
    (h : ∀ k, countMap (fun x y => {q : M x y // c x y q = k}) ∘ₗ d =
      d' ∘ₗ countMap fun x y => {q : M x y // c x y q = k}) :
    countMap M ∘ₗ d = d' ∘ₗ countMap M := by
  obtain ⟨s, hs⟩ := exists_countMap_eq_sum c
  rw [hs s subset_rfl]
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  exact sum_congr rfl fun k _ => LinearMap.congr_fun (h k) z

/-- **Two counts are homotopic** if the counts of the elements of each class are. -/
theorem exists_homotopy_countMap [∀ x y, Finite (N x y)] (c : ∀ x y, M x y → K)
    (c' : ∀ x y, N x y → K) (h : ∀ k, ∃ H : (X →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2,
      countMap (fun x y => {q : M x y // c x y q = k}) +
        countMap (fun x y => {q : N x y // c' x y q = k}) = d' ∘ₗ H + H ∘ₗ d) :
    ∃ H : (X →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2, countMap M + countMap N = d' ∘ₗ H + H ∘ₗ d := by
  classical
  obtain ⟨s, hs⟩ := exists_countMap_eq_sum c
  obtain ⟨s', hs'⟩ := exists_countMap_eq_sum c'
  choose H hH using h
  refine ⟨∑ k ∈ s ∪ s', H k, ?_⟩
  rw [hs _ subset_union_left, hs' _ subset_union_right, ← sum_add_distrib, sum_congr rfl
    fun k _ => hH k]
  refine LinearMap.ext fun z => ?_
  simp [LinearMap.sum_apply, sum_add_distrib]

end WebFoams
