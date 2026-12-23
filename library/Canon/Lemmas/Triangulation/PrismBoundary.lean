/-
The boundary of the signed sum of the top simplices of the prism over an oriented triangulation.
-/
import Canon.Lemmas.Triangulation.PrismTriangulation

/-!
# The boundary of the prism over an oriented triangulation

Let `T` be a triangulation oriented in dimension `d` by the signs `ε`, with no simplices of
dimension above `d`.  The `(d + 1)`-simplices of the prism over `T` are the sets
`a₀⁰ … aᵢ⁰ aᵢ¹ … a_d¹` over the `d`-simplices `a₀ < ⋯ < a_d` of `T`.  With the sign
`(-1) ^ i * ε (a₀ … a_d)` on this simplex, the boundary of the signed sum is the top copy of the
cycle `∑ ε(s) • s` minus its bottom copy: this is the prism operator of simplicial homology, for
which `∂ P + P ∂ = top - bottom`.

The proof is local.  The coefficient of a set `t` of vertices in the boundary of a chain is
rewritten as a sum over the vertices `v` outside `t`, the simplex `t ∪ {v}` contributing with
the sign `(-1) ^ #{w ∈ t | w < v}`.  A simplex `t` of the prism has a bottom layer `A` and a top
layer `B`, with no element of `B` before an element of `A`.  When `A` and `B` are disjoint, the
only simplices above `t` are obtained by adding the bottom copy of the least element of `B` or
the top copy of the greatest element of `A`, which gives the top copy minus the bottom copy.  When
`A` and `B` share a vertex, the vertices that can be added are those that can be added to `A ∪ B`
in `T`, and the sum vanishes because `ε` is a cycle.

## Main definitions and results

* `TriangulationB.finsum_sum_erase_eq_sum_insert`: the boundary coefficient as a sum over inserted
  vertices.
* `TriangulationB.sum_prismCoeff`: the boundary of the prism over a cycle, coefficient by
  coefficient.
* `TriangulationB.prismSign`: the signs of the top simplices of the prism.
* `TriangulationB.finsum_sum_erase_prismSign`: the boundary of their signed sum is the top copy of
  the cycle of the orientation minus its bottom copy.
-/

namespace TriangulationB

section Insertion

variable {X : Type*} [TopologicalSpace X]

/-- The number of elements of a finite set of a linear order below its `i`-th element is `i`. -/
theorem _root_.Finset.card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α)
    {k : ℕ} (h : s.card = k) (i : Fin k) :
    (s.filter (· < s.orderEmbOfFin h i)).card = i := by
  have h' : s.filter (· < s.orderEmbOfFin h i) =
      (Finset.Iio i).map (s.orderEmbOfFin h).toEmbedding := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hw, hlt⟩
      have hr : w ∈ Set.range (s.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]
        exact hw
      obtain ⟨j, rfl⟩ := hr
      exact ⟨j, (s.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (s.orderEmbOfFin h).lt_iff_lt.2 hj⟩
  rw [h', Finset.card_map, Fin.card_Iio]

open Classical in
/-- The extension by zero, to all sets of vertices, of an integer function on the `k`-simplices
of a triangulation. -/
noncomputable def extendSimplex (W : TriangulationB X) {k : ℕ} (f : W.Simplex k → ℤ)
    (s : Finset (Fin W.numVertices)) : ℤ :=
  if h : s ∈ W.complex.faces ∧ s.card = k + 1 then f ⟨s, h⟩ else 0

/-- The extension by zero of a function on the `k`-simplices has the values of the function on
the `k`-simplices. -/
theorem extendSimplex_coe (W : TriangulationB X) {k : ℕ} (f : W.Simplex k → ℤ) (s : W.Simplex k) :
    W.extendSimplex f s.1 = f s := by
  unfold extendSimplex
  rw [dif_pos s.2]

/-- The extension by zero of a function on the `k`-simplices vanishes outside the
`k`-simplices. -/
theorem extendSimplex_ne_zero (W : TriangulationB X) {k : ℕ} (f : W.Simplex k → ℤ)
    {s : Finset (Fin W.numVertices)} (h : W.extendSimplex f s ≠ 0) :
    s ∈ W.faces ∧ s.card = k + 1 := by
  by_contra h'
  exact h (dif_neg h')

/-- The sum of an integer function on the `k`-simplices over the simplices with a given set of
vertices is the value of its extension by zero. -/
theorem sum_ite_coe_eq_extendSimplex (W : TriangulationB X) {k : ℕ} (f : W.Simplex k → ℤ)
    (S : Finset (Fin W.numVertices)) :
    ∑ s : W.Simplex k, (if s.1 = S then f s else 0) = W.extendSimplex f S := by
  classical
  unfold extendSimplex
  by_cases h : S ∈ W.complex.faces ∧ S.card = k + 1
  · rw [dif_pos h, Finset.sum_eq_single ⟨S, h⟩]
    · rw [if_pos rfl]
    · intro s _ hs
      exact if_neg fun hs' => hs (Subtype.ext hs')
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun s _ => if_neg ?_
    intro hs
    exact h (hs ▸ s.2)

/-- The coefficient of a set `t` of vertices in the boundary of a chain of ordered simplices, as a
sum over the vertices `v` outside `t`: the simplex `t ∪ {v}` contributes with the sign
`(-1) ^ i`, where `i` is the number of vertices of `t` below `v`. -/
theorem finsum_sum_erase_eq_sum_insert (W : TriangulationB X) {k : ℕ} (f : W.Simplex k → ℤ)
    (t : Finset (Fin W.numVertices)) :
    ∑ᶠ s : W.Simplex k, ∑ i : Fin (k + 1),
      (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * f s else 0) =
    ∑ v : Fin W.numVertices, if v ∈ t then 0 else
      (-1) ^ (t.filter (· < v)).card * W.extendSimplex f (insert v t) := by
  classical
  rw [finsum_eq_sum_of_fintype]
  have h1 : ∀ s : W.Simplex k, ∑ i : Fin (k + 1),
      (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * f s else 0) =
      ∑ v : Fin W.numVertices, if v ∈ s.1 ∧ s.1.erase v = t then
        (-1) ^ (t.filter (· < v)).card * f s else 0 := by
    intro s
    have h2 : ∑ v : Fin W.numVertices, (if v ∈ s.1 ∧ s.1.erase v = t then
        (-1) ^ (t.filter (· < v)).card * f s else 0) =
        ∑ v ∈ s.1, if s.1.erase v = t then (-1) ^ (t.filter (· < v)).card * f s else 0 := by
      simp only [ite_and]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h4 : ∀ g : Fin W.numVertices → ℤ,
        ∑ v ∈ s.1, g v = ∑ i : Fin (k + 1), g (s.vertex i) := by
      intro g
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2]
      rw [Finset.sum_map]
      rfl
    rw [h2, h4]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ht : s.1.erase (s.vertex i) = t
    · rw [if_pos ht, if_pos ht]
      have hc : (t.filter (· < s.vertex i)).card = i := by
        rw [← ht, ← Finset.card_filter_lt_orderEmbOfFin s.1 s.2.2 i]
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
      rw [hc]
    · rw [if_neg ht, if_neg ht]
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ t
  · rw [if_pos hv]
    refine Finset.sum_eq_zero fun s _ => if_neg ?_
    rintro ⟨-, h⟩
    rw [← h] at hv
    exact Finset.notMem_erase _ _ hv
  · rw [if_neg hv, ← sum_ite_coe_eq_extendSimplex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h3 : (v ∈ s.1 ∧ s.1.erase v = t) ↔ s.1 = insert v t := by
      constructor
      · rintro ⟨h, rfl⟩
        exact (Finset.insert_erase h).symm
      · intro h
        rw [h]
        exact ⟨Finset.mem_insert_self _ _, Finset.erase_insert hv⟩
    rw [if_congr h3 rfl rfl, mul_ite, mul_zero]

end Insertion

section Layers

variable {n : ℕ}

/-- The vertices whose bottom copies lie in a set of vertices of the prism. -/
def prismBottom (t : Finset (Fin (n + n))) : Finset (Fin n) :=
  Finset.univ.filter fun a => Fin.castAdd n a ∈ t

/-- The vertices whose top copies lie in a set of vertices of the prism. -/
def prismTop (t : Finset (Fin (n + n))) : Finset (Fin n) :=
  Finset.univ.filter fun b => Fin.natAdd n b ∈ t

/-- A vertex is in the bottom layer of a set when its bottom copy is in the set. -/
theorem mem_prismBottom {t : Finset (Fin (n + n))} {a : Fin n} :
    a ∈ prismBottom t ↔ Fin.castAdd n a ∈ t := by
  simp [prismBottom]

/-- A vertex is in the top layer of a set when its top copy is in the set. -/
theorem mem_prismTop {t : Finset (Fin (n + n))} {b : Fin n} :
    b ∈ prismTop t ↔ Fin.natAdd n b ∈ t := by
  simp [prismTop]

/-- A set of vertices of the prism is determined by its two layers. -/
theorem prism_ext {s t : Finset (Fin (n + n))} (h0 : prismBottom s = prismBottom t)
    (h1 : prismTop s = prismTop t) : s = t := by
  ext v
  induction v using Fin.addCases with
  | left a => rw [← mem_prismBottom, ← mem_prismBottom, h0]
  | right b => rw [← mem_prismTop, ← mem_prismTop, h1]

/-- The vertices under a set of vertices of the prism are those of its two layers. -/
theorem image_prismProj (t : Finset (Fin (n + n))) :
    t.image (prismProj n) = prismBottom t ∪ prismTop t := by
  ext i
  rw [Finset.mem_image, Finset.mem_union, mem_prismBottom, mem_prismTop]
  constructor
  · rintro ⟨v, hv, rfl⟩
    induction v using Fin.addCases with
    | left a => rw [prismProj_castAdd]; exact Or.inl hv
    | right b => rw [prismProj_natAdd]; exact Or.inr hv
  · rintro (h | h)
    · exact ⟨_, h, prismProj_castAdd n i⟩
    · exact ⟨_, h, prismProj_natAdd n i⟩

/-- The number of elements of a set of vertices of the prism is the sum over its layers. -/
theorem card_eq_card_prismBottom_add (t : Finset (Fin (n + n))) :
    t.card = (prismBottom t).card + (prismTop t).card := by
  have h : t.card = ∑ v : Fin (n + n), if v ∈ t then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [h, Fin.sum_univ_add, prismBottom, prismTop, Finset.card_filter, Finset.card_filter]

/-- Adding the bottom copy of a vertex adds the vertex to the bottom layer. -/
theorem prismBottom_insert_castAdd (t : Finset (Fin (n + n))) (c : Fin n) :
    prismBottom (insert (Fin.castAdd n c) t) = insert c (prismBottom t) := by
  ext a
  rw [mem_prismBottom, Finset.mem_insert, Finset.mem_insert, mem_prismBottom, Fin.castAdd_inj]

/-- Adding the bottom copy of a vertex does not change the top layer. -/
theorem prismTop_insert_castAdd (t : Finset (Fin (n + n))) (c : Fin n) :
    prismTop (insert (Fin.castAdd n c) t) = prismTop t := by
  ext b
  rw [mem_prismTop, Finset.mem_insert, mem_prismTop]
  exact or_iff_right fun h => castAdd_ne_natAdd c b h.symm

/-- Adding the top copy of a vertex does not change the bottom layer. -/
theorem prismBottom_insert_natAdd (t : Finset (Fin (n + n))) (c : Fin n) :
    prismBottom (insert (Fin.natAdd n c) t) = prismBottom t := by
  ext a
  rw [mem_prismBottom, Finset.mem_insert, mem_prismBottom]
  exact or_iff_right fun h => castAdd_ne_natAdd a c h

/-- Adding the top copy of a vertex adds the vertex to the top layer. -/
theorem prismTop_insert_natAdd (t : Finset (Fin (n + n))) (c : Fin n) :
    prismTop (insert (Fin.natAdd n c) t) = insert c (prismTop t) := by
  ext b
  rw [mem_prismTop, Finset.mem_insert, Finset.mem_insert, mem_prismTop, Fin.natAdd_inj]

/-- The number of elements of a set of vertices of the prism below the bottom copy of `c`. -/
theorem card_filter_lt_castAdd (t : Finset (Fin (n + n))) (c : Fin n) :
    (t.filter (· < Fin.castAdd n c)).card = ((prismBottom t).filter (· < c)).card := by
  have h0 : prismBottom (t.filter (· < Fin.castAdd n c)) = (prismBottom t).filter (· < c) := by
    ext a
    rw [mem_prismBottom, Finset.mem_filter, Finset.mem_filter, mem_prismBottom]
    rfl
  have h1 : prismTop (t.filter (· < Fin.castAdd n c)) = ∅ := by
    ext b
    rw [mem_prismTop, Finset.mem_filter]
    simp only [Finset.notMem_empty, iff_false, not_and, not_lt]
    intro _
    rw [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  rw [card_eq_card_prismBottom_add, h0, h1, Finset.card_empty, add_zero]

/-- The number of elements of a set of vertices of the prism below the top copy of `c`. -/
theorem card_filter_lt_natAdd (t : Finset (Fin (n + n))) (c : Fin n) :
    (t.filter (· < Fin.natAdd n c)).card =
      (prismBottom t).card + ((prismTop t).filter (· < c)).card := by
  have h0 : prismBottom (t.filter (· < Fin.natAdd n c)) = prismBottom t := by
    ext a
    rw [mem_prismBottom, Finset.mem_filter, mem_prismBottom]
    refine and_iff_left ?_
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h1 : prismTop (t.filter (· < Fin.natAdd n c)) = (prismTop t).filter (· < c) := by
    ext b
    rw [mem_prismTop, Finset.mem_filter, Finset.mem_filter, mem_prismTop, Fin.natAdd_lt_natAdd_iff]
  rw [card_eq_card_prismBottom_add, h0, h1]

/-- A set of vertices of the prism is the top copy of `s` when its top layer is `s` and its
bottom layer is empty. -/
theorem map_natAdd_eq_iff (s : Finset (Fin n)) (t : Finset (Fin (n + n))) :
    s.map (Fin.natAddOrderEmb n).toEmbedding = t ↔ prismBottom t = ∅ ∧ prismTop t = s := by
  have h0 : prismBottom (s.map (Fin.natAddOrderEmb n).toEmbedding) = ∅ := by
    ext a
    rw [mem_prismBottom, Finset.mem_map]
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro b _ h
    exact castAdd_ne_natAdd a b h.symm
  have h1 : prismTop (s.map (Fin.natAddOrderEmb n).toEmbedding) = s := by
    ext b
    rw [mem_prismTop, Finset.mem_map]
    constructor
    · rintro ⟨c, hc, h⟩
      rwa [← (Fin.natAdd_inj n).1 h]
    · intro h
      exact ⟨b, h, rfl⟩
  constructor
  · rintro rfl
    exact ⟨h0, h1⟩
  · rintro ⟨h, h'⟩
    exact prism_ext (h0.trans h.symm) (h1.trans h'.symm)

/-- A set of vertices of the prism is the bottom copy of `s` when its bottom layer is `s` and its
top layer is empty. -/
theorem map_castAdd_eq_iff (s : Finset (Fin n)) (t : Finset (Fin (n + n))) :
    s.map (Fin.castAddOrderEmb n).toEmbedding = t ↔ prismBottom t = s ∧ prismTop t = ∅ := by
  have h0 : prismBottom (s.map (Fin.castAddOrderEmb n).toEmbedding) = s := by
    ext b
    rw [mem_prismBottom, Finset.mem_map]
    constructor
    · rintro ⟨c, hc, h⟩
      rwa [← (Fin.castAdd_inj).1 h]
    · intro h
      exact ⟨b, h, rfl⟩
  have h1 : prismTop (s.map (Fin.castAddOrderEmb n).toEmbedding) = ∅ := by
    ext a
    rw [mem_prismTop, Finset.mem_map]
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro b _ h
    exact castAdd_ne_natAdd b a h
  constructor
  · rintro rfl
    exact ⟨h0, h1⟩
  · rintro ⟨h, h'⟩
    exact prism_ext (h0.trans h.symm) (h1.trans h'.symm)

end Layers

section Core

variable {n : ℕ}

/-- A sum over the least element of a finite set. -/
theorem sum_ite_mem_and_forall_le (B : Finset (Fin n)) (x : ℤ) :
    ∑ c : Fin n, (if c ∈ B ∧ ∀ b ∈ B, c ≤ b then x else 0) = if B = ∅ then 0 else x := by
  split_ifs with hB
  · refine Finset.sum_eq_zero fun c _ => if_neg ?_
    rw [hB]
    simp
  · have hne := Finset.nonempty_iff_ne_empty.2 hB
    rw [Finset.sum_eq_single (B.min' hne)]
    · rw [if_pos ⟨Finset.min'_mem _ _, fun b hb => Finset.min'_le _ _ hb⟩]
    · intro c _ hc
      refine if_neg ?_
      rintro ⟨hcB, hle⟩
      exact hc (le_antisymm (hle _ (Finset.min'_mem _ _)) (Finset.min'_le _ _ hcB))
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- A sum over the greatest element of a finite set. -/
theorem sum_ite_mem_and_forall_ge (A : Finset (Fin n)) (x : ℤ) :
    ∑ c : Fin n, (if c ∈ A ∧ ∀ a ∈ A, a ≤ c then x else 0) = if A = ∅ then 0 else x := by
  split_ifs with hA
  · refine Finset.sum_eq_zero fun c _ => if_neg ?_
    rw [hA]
    simp
  · have hne := Finset.nonempty_iff_ne_empty.2 hA
    rw [Finset.sum_eq_single (A.max' hne)]
    · rw [if_pos ⟨Finset.max'_mem _ _, fun a ha => Finset.le_max' _ _ ha⟩]
    · intro c _ hc
      refine if_neg ?_
      rintro ⟨hcA, hle⟩
      exact hc (le_antisymm (Finset.le_max' _ _ hcA) (hle _ (Finset.max'_mem _ _)))
    · intro h
      exact absurd (Finset.mem_univ _) h

open Classical in
/-- The coefficient, in the prism over a chain `E` of sets of `d + 1` vertices, of the set of the
bottom copies of `A` and the top copies of `B`: when no element of `B` comes before an element of
`A` and the set has `d + 2` elements, it is the coefficient of `A ∪ B` with the sign
`(-1) ^ (i + 1)`, where `i` is the number of elements of `A`. -/
noncomputable def prismCoeff (d : ℕ) (E : Finset (Fin n) → ℤ) (A B : Finset (Fin n)) : ℤ :=
  if (∀ a ∈ A, ∀ b ∈ B, a ≤ b) ∧ A.card + B.card = d + 2 then (-1) ^ (A.card + 1) * E (A ∪ B)
  else 0

/-- The boundary of the prism over a cycle `E` is its top copy minus its bottom copy, coefficient
by coefficient, in the form of sums over the inserted vertices. -/
theorem sum_prismCoeff (d : ℕ) (E : Finset (Fin n) → ℤ) (hE : ∀ s, E s ≠ 0 → s.card = d + 1)
    (A B : Finset (Fin n)) (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≤ b)
    (hcyc : ∑ c : Fin n, (if c ∈ A ∪ B then 0 else
      (-1) ^ ((A ∪ B).filter (· < c)).card * E (insert c (A ∪ B))) = 0) :
    ∑ c : Fin n, ((if c ∈ A then 0 else
        (-1) ^ (A.filter (· < c)).card * prismCoeff d E (insert c A) B) +
      (if c ∈ B then 0 else
        (-1) ^ (A.card + (B.filter (· < c)).card) * prismCoeff d E A (insert c B))) =
    (if A = ∅ then E (A ∪ B) else 0) - (if B = ∅ then E (A ∪ B) else 0) := by
  classical
  have hsq : ∀ a : ℕ, (-1 : ℤ) ^ a * (-1) ^ a = 1 := fun a => by
    rw [← mul_pow]
    norm_num
  by_cases hcard : A.card + B.card = d + 1
  swap
  · have hL : ∀ c : Fin n, ((if c ∈ A then 0 else
          (-1) ^ (A.filter (· < c)).card * prismCoeff d E (insert c A) B) +
        (if c ∈ B then 0 else
          (-1) ^ (A.card + (B.filter (· < c)).card) * prismCoeff d E A (insert c B))) = 0 := by
      intro c
      have h1 : (if c ∈ A then 0 else
          (-1) ^ (A.filter (· < c)).card * prismCoeff d E (insert c A) B) = 0 := by
        split_ifs with hc
        · rfl
        · unfold prismCoeff
          rw [if_neg, mul_zero]
          rintro ⟨-, h⟩
          rw [Finset.card_insert_of_notMem hc] at h
          omega
      have h2 : (if c ∈ B then 0 else
          (-1) ^ (A.card + (B.filter (· < c)).card) * prismCoeff d E A (insert c B)) = 0 := by
        split_ifs with hc
        · rfl
        · unfold prismCoeff
          rw [if_neg, mul_zero]
          rintro ⟨-, h⟩
          rw [Finset.card_insert_of_notMem hc] at h
          omega
      rw [h1, h2, add_zero]
    rw [Finset.sum_congr rfl fun c _ => hL c, Finset.sum_const_zero]
    have hA : (if A = ∅ then E (A ∪ B) else 0) = 0 := by
      split_ifs with hA
      · by_contra h
        have h' := hE _ h
        rw [hA, Finset.empty_union] at h'
        rw [hA, Finset.card_empty] at hcard
        omega
      · rfl
    have hB : (if B = ∅ then E (A ∪ B) else 0) = 0 := by
      split_ifs with hB
      · by_contra h
        have h' := hE _ h
        rw [hB, Finset.union_empty] at h'
        rw [hB, Finset.card_empty] at hcard
        omega
      · rfl
    rw [hA, hB, sub_zero]
  by_cases hdisj : Disjoint A B
  · have hU : (A ∪ B).card = d + 1 := by rw [Finset.card_union_of_disjoint hdisj, hcard]
    have h1 : ∀ c, (if c ∈ A then 0 else
        (-1) ^ (A.filter (· < c)).card * prismCoeff d E (insert c A) B) =
        if c ∈ B ∧ ∀ b ∈ B, c ≤ b then E (A ∪ B) else 0 := by
      intro c
      by_cases hcA : c ∈ A
      · rw [if_pos hcA, if_neg]
        rintro ⟨hcB, -⟩
        exact Finset.disjoint_left.1 hdisj hcA hcB
      · rw [if_neg hcA]
        by_cases hc : c ∈ B ∧ ∀ b ∈ B, c ≤ b
        · rw [if_pos hc]
          unfold prismCoeff
          rw [if_pos, Finset.insert_union,
            Finset.insert_eq_of_mem (Finset.mem_union_right _ hc.1),
            Finset.card_insert_of_notMem hcA]
          · have hf : A.filter (· < c) = A := Finset.filter_true_of_mem fun a ha =>
              lt_of_le_of_ne (hAB a ha c hc.1) fun h => hcA (h ▸ ha)
            rw [hf]
            linear_combination E (A ∪ B) * hsq A.card
          · refine ⟨fun a ha b hb => ?_, ?_⟩
            · rcases Finset.mem_insert.1 ha with rfl | ha
              · exact hc.2 b hb
              · exact hAB a ha b hb
            · rw [Finset.card_insert_of_notMem hcA]
              omega
        · rw [if_neg hc]
          unfold prismCoeff
          split_ifs with h
          · have hcB : c ∉ B := fun hcB =>
              hc ⟨hcB, fun b hb => h.1 c (Finset.mem_insert_self _ _) b hb⟩
            have hE0 : E (insert c A ∪ B) = 0 := by
              by_contra h'
              have h'' := hE _ h'
              rw [Finset.insert_union, Finset.card_insert_of_notMem (by simp [hcA, hcB]), hU]
                at h''
              omega
            rw [hE0, mul_zero, mul_zero]
          · rw [mul_zero]
    have h2 : ∀ c, (if c ∈ B then 0 else
        (-1) ^ (A.card + (B.filter (· < c)).card) * prismCoeff d E A (insert c B)) =
        if c ∈ A ∧ ∀ a ∈ A, a ≤ c then -E (A ∪ B) else 0 := by
      intro c
      by_cases hcB : c ∈ B
      · rw [if_pos hcB, if_neg]
        rintro ⟨hcA, -⟩
        exact Finset.disjoint_left.1 hdisj hcA hcB
      · rw [if_neg hcB]
        by_cases hc : c ∈ A ∧ ∀ a ∈ A, a ≤ c
        · rw [if_pos hc]
          unfold prismCoeff
          rw [if_pos, Finset.union_insert,
            Finset.insert_eq_of_mem (Finset.mem_union_left _ hc.1)]
          · have hf : B.filter (· < c) = ∅ := Finset.filter_false_of_mem fun b hb =>
              not_lt.2 (hAB c hc.1 b hb)
            rw [hf, Finset.card_empty, add_zero]
            linear_combination (-E (A ∪ B)) * hsq A.card
          · refine ⟨fun a ha b hb => ?_, ?_⟩
            · rcases Finset.mem_insert.1 hb with rfl | hb
              · exact hc.2 a ha
              · exact hAB a ha b hb
            · rw [Finset.card_insert_of_notMem hcB]
              omega
        · rw [if_neg hc]
          unfold prismCoeff
          split_ifs with h
          · have hcA : c ∉ A := fun hcA =>
              hc ⟨hcA, fun a ha => h.1 a ha c (Finset.mem_insert_self _ _)⟩
            have hE0 : E (A ∪ insert c B) = 0 := by
              by_contra h'
              have h'' := hE _ h'
              rw [Finset.union_insert, Finset.card_insert_of_notMem (by simp [hcA, hcB]), hU]
                at h''
              omega
            rw [hE0, mul_zero, mul_zero]
          · rw [mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun c _ => h1 c,
      Finset.sum_congr rfl fun c _ => h2 c, sum_ite_mem_and_forall_le, sum_ite_mem_and_forall_ge]
    split_ifs <;> ring
  · obtain ⟨a₀, ha₀A, ha₀B⟩ := Finset.not_disjoint_iff.1 hdisj
    have hA0 : ∀ a ∈ A, a ≤ a₀ := fun a ha => hAB a ha a₀ ha₀B
    have hB0 : ∀ b ∈ B, a₀ ≤ b := fun b hb => hAB a₀ ha₀A b hb
    have hL : ∀ c : Fin n, ((if c ∈ A then 0 else
          (-1) ^ (A.filter (· < c)).card * prismCoeff d E (insert c A) B) +
        (if c ∈ B then 0 else
          (-1) ^ (A.card + (B.filter (· < c)).card) * prismCoeff d E A (insert c B))) =
        (-1) ^ A.card * (if c ∈ A ∪ B then 0 else
          (-1) ^ ((A ∪ B).filter (· < c)).card * E (insert c (A ∪ B))) := by
      intro c
      by_cases hcA : c ∈ A
      · rw [if_pos hcA, if_pos (Finset.mem_union_left _ hcA), mul_zero, zero_add]
        split_ifs with hcB
        · rfl
        · unfold prismCoeff
          rw [if_neg, mul_zero]
          rintro ⟨h, -⟩
          exact hcB (le_antisymm (hA0 c hcA) (h a₀ ha₀A c (Finset.mem_insert_self _ _)) ▸ ha₀B)
      · rw [if_neg hcA]
        by_cases hcB : c ∈ B
        · rw [if_pos hcB, if_pos (Finset.mem_union_right _ hcB), mul_zero, add_zero]
          unfold prismCoeff
          rw [if_neg, mul_zero]
          rintro ⟨h, -⟩
          exact hcA (le_antisymm (hB0 c hcB) (h c (Finset.mem_insert_self _ _) a₀ ha₀B) ▸ ha₀A)
        · rw [if_neg hcB, if_neg (by simp [hcA, hcB])]
          have hne : c ≠ a₀ := fun h => hcA (h ▸ ha₀A)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hT2 : prismCoeff d E A (insert c B) = 0 := by
              unfold prismCoeff
              refine if_neg ?_
              rintro ⟨h, -⟩
              exact absurd (h a₀ ha₀A c (Finset.mem_insert_self _ _)) (not_le.2 hlt)
            have hT1 : prismCoeff d E (insert c A) B =
                (-1) ^ (A.card + 2) * E (insert c (A ∪ B)) := by
              unfold prismCoeff
              rw [if_pos, Finset.card_insert_of_notMem hcA, Finset.insert_union]
              refine ⟨fun a ha b hb => ?_, ?_⟩
              · rcases Finset.mem_insert.1 ha with rfl | ha
                · exact hlt.le.trans (hB0 b hb)
                · exact hAB a ha b hb
              · rw [Finset.card_insert_of_notMem hcA]
                omega
            have hf : (A ∪ B).filter (· < c) = A.filter (· < c) := by
              rw [Finset.filter_union, Finset.filter_false_of_mem (s := B) fun b hb =>
                not_lt.2 (hlt.le.trans (hB0 b hb)), Finset.union_empty]
            rw [hT1, hT2, hf, mul_zero, add_zero]
            ring
          · have hT1 : prismCoeff d E (insert c A) B = 0 := by
              unfold prismCoeff
              refine if_neg ?_
              rintro ⟨h, -⟩
              exact absurd (h c (Finset.mem_insert_self _ _) a₀ ha₀B) (not_le.2 hgt)
            have hT2 : prismCoeff d E A (insert c B) =
                (-1) ^ (A.card + 1) * E (insert c (A ∪ B)) := by
              unfold prismCoeff
              rw [if_pos, Finset.union_insert]
              refine ⟨fun a ha b hb => ?_, ?_⟩
              · rcases Finset.mem_insert.1 hb with rfl | hb
                · exact (hA0 a ha).trans hgt.le
                · exact hAB a ha b hb
              · rw [Finset.card_insert_of_notMem hcB]
                omega
            have hf : ((A ∪ B).filter (· < c)).card + 1 = A.card + (B.filter (· < c)).card := by
              have h1 : (A ∪ B).filter (· < c) = A ∪ B.filter (· < c) := by
                rw [Finset.filter_union, Finset.filter_true_of_mem (s := A) fun a ha =>
                  lt_of_le_of_lt (hA0 a ha) hgt]
              have h2 : A ∩ B.filter (· < c) = {a₀} := by
                ext x
                rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun h => le_antisymm (hA0 x h.1) (hB0 x h.2.1),
                  fun h => h ▸ ⟨ha₀A, ha₀B, hgt⟩⟩
              rw [h1, ← Finset.card_union_add_card_inter, h2, Finset.card_singleton]
            rw [hT1, hT2, ← hf, mul_zero, zero_add]
            ring
    rw [Finset.sum_congr rfl fun c _ => hL c, ← Finset.mul_sum, hcyc, mul_zero,
      if_neg (Finset.ne_empty_of_mem ha₀A), if_neg (Finset.ne_empty_of_mem ha₀B), sub_zero]

end Core

section Orientation

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

open Classical in
/-- The sign of a `(d + 1)`-simplex of the prism over a triangulation oriented in dimension `d`,
as a function of its set of vertices: the sign of the `d`-simplex under it, times
`(-1) ^ (i + 1)`, where `i` is the number of its bottom vertices. -/
noncomputable def prismSign (o : T.Orientation d)
    (S : Finset (Fin (T.numVertices + T.numVertices))) : ℤˣ :=
  (-1) ^ ((prismBottom S).card + 1) *
    (if h : S.image (prismProj T.numVertices) ∈ T.complex.faces ∧
        (S.image (prismProj T.numVertices)).card = d + 1 then o.sign ⟨_, h⟩ else 1)

/-- The vertices under a `(d + 1)`-simplex of the prism over a triangulation without
`(d + 1)`-simplices are those of a `d`-simplex. -/
theorem card_image_prismProj (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    {S : Finset (Fin (T.numVertices + T.numVertices))} (hS : S ∈ T.prismFaces)
    (hc : S.card = d + 2) : (S.image (prismProj T.numVertices)).card = d + 1 := by
  refine le_antisymm (hT _ hS.1) ?_
  rw [card_eq_card_prismBottom_add] at hc
  rw [image_prismProj]
  have hi : (prismBottom S ∩ prismTop S).card ≤ 1 := by
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    rw [Finset.mem_inter, mem_prismBottom, mem_prismTop] at hx hy
    exact le_antisymm (hS.2 y x hy.2 hx.1) (hS.2 x y hx.2 hy.1)
  have hu := Finset.card_union_add_card_inter (prismBottom S) (prismTop S)
  omega

/-- The sign of a `(d + 1)`-simplex of the prism, as an integer, is its coefficient in the prism
over the chain of the orientation. -/
theorem coe_prismSign (o : T.Orientation d) (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    {S : Finset (Fin (T.numVertices + T.numVertices))} (hS : S ∈ T.prismFaces)
    (hc : S.card = d + 2) :
    ((prismSign o S : ℤˣ) : ℤ) =
      prismCoeff d (T.extendSimplex fun s => ((o.sign s : ℤˣ) : ℤ)) (prismBottom S)
        (prismTop S) := by
  have h : S.image (prismProj T.numVertices) ∈ T.complex.faces ∧
      (S.image (prismProj T.numVertices)).card = d + 1 := ⟨hS.1, card_image_prismProj hT hS hc⟩
  unfold prismSign prismCoeff
  rw [dif_pos h, if_pos ⟨fun a ha b hb => hS.2 b a (mem_prismTop.1 hb) (mem_prismBottom.1 ha),
    (card_eq_card_prismBottom_add S).symm.trans hc⟩, ← image_prismProj]
  unfold extendSimplex
  rw [dif_pos h, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- The boundary of the signed sum of the `(d + 1)`-simplices of the prism over a triangulation
oriented in dimension `d`, without `(d + 1)`-simplices: the top copy of the cycle of the
orientation minus its bottom copy. -/
theorem finsum_sum_erase_prismSign {Z : Type*} [TopologicalSpace Z]
    (e : T.prismComplex.stdRealization ≃ₜ Z) (o : T.Orientation d)
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) (t : Finset (Fin (T.numVertices + T.numVertices)))
    (ht : t ∈ T.prismFaces) :
    ∑ᶠ s : (TriangulationB.ofHomeomorph T.prismComplex e).Simplex (d + 1), ∑ i : Fin (d + 2),
      (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * ((prismSign o s.1 : ℤˣ) : ℤ)
        else 0) =
    ∑ᶠ s : T.Simplex d,
      ((if s.1.map (Fin.natAddOrderEmb T.numVertices).toEmbedding = t then
          ((o.sign s : ℤˣ) : ℤ) else 0) -
        (if s.1.map (Fin.castAddOrderEmb T.numVertices).toEmbedding = t then
          ((o.sign s : ℤˣ) : ℤ) else 0)) := by
  classical
  have hF : ∀ S : Finset (Fin (T.numVertices + T.numVertices)),
      (TriangulationB.ofHomeomorph T.prismComplex e).extendSimplex (k := d + 1)
        (fun s => ((prismSign o s.1 : ℤˣ) : ℤ)) S =
      prismCoeff d (T.extendSimplex fun s => ((o.sign s : ℤˣ) : ℤ)) (prismBottom S)
        (prismTop S) := by
    intro S
    by_cases hS : S ∈ T.prismFaces ∧ S.card = d + 2
    · exact (extendSimplex_coe (TriangulationB.ofHomeomorph T.prismComplex e) (k := d + 1)
        (fun s => ((prismSign o s.1 : ℤˣ) : ℤ)) ⟨S, hS⟩).trans (coe_prismSign o hT hS.1 hS.2)
    · have h0 : (TriangulationB.ofHomeomorph T.prismComplex e).extendSimplex (k := d + 1)
          (fun s => ((prismSign o s.1 : ℤˣ) : ℤ)) S = 0 := dif_neg hS
      rw [h0]
      unfold prismCoeff
      split_ifs with h
      · have hE : T.extendSimplex (fun s => ((o.sign s : ℤˣ) : ℤ))
            (prismBottom S ∪ prismTop S) = 0 := by
          by_contra hne
          refine hS ⟨⟨?_, fun a b ha hb => h.1 b (mem_prismBottom.2 hb) a (mem_prismTop.2 ha)⟩,
            (card_eq_card_prismBottom_add S).trans h.2⟩
          rw [image_prismProj]
          exact (T.extendSimplex_ne_zero _ hne).1
        rw [hE, mul_zero]
      · rfl
  have hL := finsum_sum_erase_eq_sum_insert (TriangulationB.ofHomeomorph T.prismComplex e)
    (k := d + 1) (fun s => ((prismSign o s.1 : ℤˣ) : ℤ)) t
  refine hL.trans ?_
  have hsum : ∀ g : Fin (T.numVertices + T.numVertices) → ℤ,
      ∑ v : Fin (TriangulationB.ofHomeomorph T.prismComplex e).numVertices, g v =
        ∑ c : Fin T.numVertices, (g (Fin.castAdd T.numVertices c) +
          g (Fin.natAdd T.numVertices c)) := by
    intro g
    rw [Finset.sum_add_distrib]
    exact Fin.sum_univ_add g
  rw [hsum]
  have hcyc := (finsum_sum_erase_eq_sum_insert T (fun s => ((o.sign s : ℤˣ) : ℤ))
    (prismBottom t ∪ prismTop t)).symm.trans
    (o.boundary_eq_zero _ (by rw [← image_prismProj]; exact ht.1))
  have hcore := sum_prismCoeff d (T.extendSimplex fun s => ((o.sign s : ℤˣ) : ℤ))
    (fun s hs => (T.extendSimplex_ne_zero _ hs).2) (prismBottom t) (prismTop t)
    (fun a ha b hb => ht.2 b a (mem_prismTop.1 hb) (mem_prismBottom.1 ha)) hcyc
  have hterm : ∀ c : Fin T.numVertices,
      ((if Fin.castAdd T.numVertices c ∈ t then 0 else
          (-1) ^ (t.filter (· < Fin.castAdd T.numVertices c)).card *
            (TriangulationB.ofHomeomorph T.prismComplex e).extendSimplex (k := d + 1)
              (fun s => ((prismSign o s.1 : ℤˣ) : ℤ)) (insert (Fin.castAdd T.numVertices c) t)) +
        (if Fin.natAdd T.numVertices c ∈ t then 0 else
          (-1) ^ (t.filter (· < Fin.natAdd T.numVertices c)).card *
            (TriangulationB.ofHomeomorph T.prismComplex e).extendSimplex (k := d + 1)
              (fun s => ((prismSign o s.1 : ℤˣ) : ℤ)) (insert (Fin.natAdd T.numVertices c) t))) =
      ((if c ∈ prismBottom t then 0 else
          (-1) ^ ((prismBottom t).filter (· < c)).card *
            prismCoeff d (T.extendSimplex fun s => ((o.sign s : ℤˣ) : ℤ))
              (insert c (prismBottom t)) (prismTop t)) +
        (if c ∈ prismTop t then 0 else
          (-1) ^ ((prismBottom t).card + ((prismTop t).filter (· < c)).card) *
            prismCoeff d (T.extendSimplex fun s => ((o.sign s : ℤˣ) : ℤ))
              (prismBottom t) (insert c (prismTop t)))) := by
    intro c
    rw [hF, hF, card_filter_lt_castAdd, card_filter_lt_natAdd, prismBottom_insert_castAdd,
      prismTop_insert_castAdd, prismBottom_insert_natAdd, prismTop_insert_natAdd]
    simp only [mem_prismBottom, mem_prismTop]
  refine (Finset.sum_congr rfl fun c _ => hterm c).trans (hcore.trans ?_)
  rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib]
  have htop : ∑ s : T.Simplex d,
      (if s.1.map (Fin.natAddOrderEmb T.numVertices).toEmbedding = t then
        ((o.sign s : ℤˣ) : ℤ) else 0) =
      if prismBottom t = ∅ then T.extendSimplex (fun s => ((o.sign s : ℤˣ) : ℤ))
        (prismBottom t ∪ prismTop t) else 0 := by
    simp only [map_natAdd_eq_iff]
    split_ifs with h
    · rw [h, Finset.empty_union, ← sum_ite_coe_eq_extendSimplex]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [true_and, eq_comm]
    · simp only [h, false_and, if_false, Finset.sum_const_zero]
  have hbot : ∑ s : T.Simplex d,
      (if s.1.map (Fin.castAddOrderEmb T.numVertices).toEmbedding = t then
        ((o.sign s : ℤˣ) : ℤ) else 0) =
      if prismTop t = ∅ then T.extendSimplex (fun s => ((o.sign s : ℤˣ) : ℤ))
        (prismBottom t ∪ prismTop t) else 0 := by
    simp only [map_castAdd_eq_iff]
    split_ifs with h
    · rw [h, Finset.union_empty, ← sum_ite_coe_eq_extendSimplex]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [and_true, eq_comm]
    · simp only [h, and_false, if_false, Finset.sum_const_zero]
  rw [htop, hbot]

end Orientation

end TriangulationB
