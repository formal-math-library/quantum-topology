/-
The class of an affine simplex changes sign when two of its vertices are exchanged.
-/
import Canon.Lemmas.SingularHomology.AffineRelative
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# Exchanging two vertices of an affine simplex

In the complex of ordered tuples of a type, the tuple `(a, b, v)` plus the tuple `(b, a, v)` is
the boundary of the tuple `(a, b, a, v)`, up to tuples with fewer distinct entries:
`(a, a, v)` and the tuples `(a, b, a, v')` for the faces `v'` of `v`.  For affine simplices of a
convex set this says that exchanging two vertices of a simplex changes the sign of its class in
relative homology, as soon as the simplices on the proper faces are chains of the subspace.

## Main results

* `TupleComplex.cone_cone_add_cone_cone`: the identity of chains of tuples.
* `AlgebraicTopology.single_add_single_swap_mem_relAffineBoundaries`: for affine simplices,
  the simplex plus the simplex with the first two vertices exchanged is a boundary modulo `B`.
* `AlgebraicTopology.relativeHomology.ofSimplex_affineSimplex_swap`,
  `AlgebraicTopology.relativeHomology.ofSimplex_affine_swap`: the class of the simplex with the
  first two vertices exchanged is the negative of the class of the simplex.
-/

open Finsupp

universe u v w

namespace TupleComplex

variable {V : Type*}

/-- Exchanging the first two entries of a tuple changes the sign, up to a boundary and to tuples
with a repeated first entry: for a chain `c` of tuples, the sum of the cones `a * (b * c)` and
`b * (a * c)` is the boundary of `a * (b * (a * c))` plus `a * (a * c)` plus the cone
`a * (b * c')` over the part `c'` of `c` which the cone from `a` does not return. -/
theorem cone_cone_add_cone_cone (a b : V) (k : ℕ) (c : Chain V k) :
    cone a (k + 1) (cone b k c) + cone b (k + 1) (cone a k c) =
      bdry V (k + 2) (cone a (k + 2) (cone b (k + 1) (cone a k c))) +
        cone a (k + 1) (cone a k c) +
        cone a (k + 1) (cone b k (c - bdry V k (cone a k c))) := by
  rw [bdry_cone, bdry_cone]
  simp only [map_sub]
  abel

/-- The part of a chain of empty tuples which the cone construction does not return is zero. -/
theorem sub_bdry_cone_zero (a : V) (c : Chain V 0) : c - bdry V 0 (cone a 0 c) = 0 := by
  rw [bdry_cone_zero, sub_self]

/-- The part of a chain of nonempty tuples which the cone construction does not return is the
cone over the boundary. -/
theorem sub_bdry_cone_succ (a : V) (k : ℕ) (c : Chain V (k + 1)) :
    c - bdry V (k + 1) (cone a (k + 1) c) = cone a k (bdry V k c) := by
  rw [bdry_cone, sub_sub_cancel]

/-- A tuple with at least two entries is its first entry, its second entry and the rest. -/
theorem cons_cons_tail_tail {k : ℕ} (w : Fin (k + 2) → V) :
    (Fin.cons (w 0) (Fin.cons (w 1) (Fin.tail (Fin.tail w))) : Fin (k + 2) → V) = w := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  rfl

/-- The tuple with the first two entries exchanged is the second entry, the first entry and the
rest. -/
theorem cons_cons_tail_tail_swap {k : ℕ} (w : Fin (k + 2) → V) :
    (Fin.cons (w 1) (Fin.cons (w 0) (Fin.tail (Fin.tail w))) : Fin (k + 2) → V) =
      w ∘ Equiv.swap 0 1 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · have h0 : i.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h1 : i.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
    simp [Fin.tail, Equiv.swap_apply_of_ne_of_ne h0 h1]

end TupleComplex

namespace AlgebraicTopology

open TupleComplex

section Convex

variable {E : Type w} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Q : Set E} {X : Type u} [TopologicalSpace X]
  {hQ : Convex ℝ Q} {Φ : C(Q, X)} {B : Set X} {k : ℕ}

/-- **Exchanging two vertices of a simplex.**  If `Φ` maps into `B` every affine simplex whose
vertices are among the vertices of `w` with one of them left out, then the simplex `w` plus the
simplex with the first two vertices exchanged is a boundary modulo `B`. -/
theorem single_add_single_swap_mem_relAffineBoundaries (w : Fin (k + 2) → Q)
    (hthin : ∀ (j : Fin (k + 2)) (v : Fin (k + 2) → Q), (∀ i, ∃ l, l ≠ j ∧ v i = w l) →
      AffineMapsTo hQ Φ B v) :
    (single w 1 + single (w ∘ Equiv.swap 0 1) 1 : Chain Q (k + 2)) ∈
      relAffineBoundaries hQ Φ B k := by
  have e1 : (single w 1 : Chain Q (k + 2)) =
      cone (w 0) (k + 1) (cone (w 1) k (single (Fin.tail (Fin.tail w)) 1)) := by
    rw [cone_single, cone_single, cons_cons_tail_tail]
  have e2 : (single (w ∘ Equiv.swap 0 1) 1 : Chain Q (k + 2)) =
      cone (w 1) (k + 1) (cone (w 0) k (single (Fin.tail (Fin.tail w)) 1)) := by
    rw [cone_single, cone_single, cons_cons_tail_tail_swap]
  rw [e1, e2, cone_cone_add_cone_cone]
  refine Submodule.add_mem _ (Submodule.add_mem _ (bdry_mem_relAffineBoundaries _) ?_) ?_
  · rw [cone_single, cone_single]
    refine single_mem_relAffineBoundaries (hthin 1 _ fun i => ?_) 1
    refine Fin.cases ⟨0, by simp, rfl⟩ (fun i => ?_) i
    refine Fin.cases ⟨0, by simp, rfl⟩ (fun i => ?_) i
    exact ⟨i.succ.succ, fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h), rfl⟩
  · refine mem_relAffineBoundaries_of_mem_thinChains ?_
    cases k with
    | zero =>
      rw [sub_bdry_cone_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
    | succ k =>
      rw [sub_bdry_cone_succ, bdry_single]
      simp only [map_sum, map_smul, cone_single]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      refine single_mem_thinChains (hthin i.succ.succ _ fun m => ?_) 1
      refine Fin.cases ⟨0, (Fin.succ_ne_zero _).symm, rfl⟩ (fun m => ?_) m
      refine Fin.cases ⟨1, fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h.symm), rfl⟩
        (fun m => ?_) m
      refine Fin.cases ⟨0, (Fin.succ_ne_zero _).symm, rfl⟩ (fun m => ?_) m
      exact ⟨(i.succAbove m).succ.succ,
        fun h => Fin.succAbove_ne i m (Fin.succ_injective _ (Fin.succ_injective _ h)), rfl⟩

variable (R : Type v) [CommRing R] (hQ) {A : Set X} (h : B ⊆ A)

/-- **The class of a simplex changes sign when two vertices are exchanged.**  If `Φ` maps into
`B` every affine simplex whose vertices are among the vertices of `w` with one of them left out,
then in the homology of `A` modulo `B` the class of the simplex `w` with the first two vertices
exchanged is the negative of the class of `w`. -/
theorem relativeHomology.ofSimplex_affineSimplex_swap (hΦ : ∀ x, Φ x ∈ A) (w : Fin (k + 2) → Q)
    (hthin : ∀ (j : Fin (k + 2)) (v : Fin (k + 2) → Q), (∀ i, ∃ l, l ≠ j ∧ v i = w l) →
      AffineMapsTo hQ Φ B v) :
    relativeHomology.ofSimplex R A B h (k + 1)
        (Φ.comp (affineSimplex hQ (w ∘ Equiv.swap 0 1))) =
      -relativeHomology.ofSimplex R A B h (k + 1) (Φ.comp (affineSimplex hQ w)) := by
  rw [← relativeHomology.ofAffineChain_single R hQ h hΦ,
    ← relativeHomology.ofAffineChain_single R hQ h hΦ]
  refine relativeHomology.ofAffineChain_eq_neg_of_add_mem R hQ h ?_
  have hmem := single_add_single_swap_mem_relAffineBoundaries w hthin
  rwa [add_comm (single w 1 : Chain Q (k + 2))] at hmem

end Convex

section Space

variable (R : Type v) [CommRing R] {F : Type u} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F] {B : Set F} {k : ℕ}

/-- **The class of an affine simplex of a vector space changes sign when two vertices are
exchanged.**  Let `a` be a tuple of `k + 2` points of a real topological vector space `F` and
`B` a subset of `F` which contains every affine simplex whose vertices are among the points of
`a` with one of them left out.  In the homology of `F` modulo `B`, the class of the affine
simplex with the first two vertices exchanged is the negative of the class of the affine simplex
of `a`. -/
theorem relativeHomology.ofSimplex_affine_swap (a : Fin (k + 2) → F)
    (hthin : ∀ (j : Fin (k + 2)) (v : Fin (k + 2) → F), (∀ i, ∃ l, l ≠ j ∧ v i = a l) →
      ∀ t, SingularSimplex.affine v t ∈ B) :
    relativeHomology.ofSimplex R Set.univ B (Set.subset_univ _) (k + 1)
        (SingularSimplex.affine (a ∘ Equiv.swap 0 1)) =
      -relativeHomology.ofSimplex R Set.univ B (Set.subset_univ _) (k + 1)
        (SingularSimplex.affine a) := by
  let Φ : C((Set.univ : Set F), F) := ⟨Subtype.val, continuous_subtype_val⟩
  let w : Fin (k + 2) → (Set.univ : Set F) := fun i => ⟨a i, Set.mem_univ _⟩
  exact relativeHomology.ofSimplex_affineSimplex_swap (R := R)
    (hQ := (convex_univ : Convex ℝ (Set.univ : Set F))) (Φ := Φ) (h := Set.subset_univ B)
    (fun _ => Set.mem_univ _) w (fun j v hv t =>
      hthin j (fun i => (v i : F)) (fun i => by
        obtain ⟨l, hl, hvl⟩ := hv i
        exact ⟨l, hl, congrArg Subtype.val hvl⟩) t)

end Space

end AlgebraicTopology
