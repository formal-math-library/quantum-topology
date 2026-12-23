import Canon.LinearAlgebra.SuperVectorSpace.Homogeneous
import Canon.LinearAlgebra.SuperVectorSpace.Decomposition.Sanity
import Mathlib.Algebra.GradedMonoid
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Tests for homogeneous vectors, degrees and the superdimension

* Homogeneous vectors: the vectors of either part, and zero, are homogeneous; homogeneity is
  Mathlib's homogeneity for the family of the two parts; it is kept by scalar multiples; the sum
  of a nonzero even and a nonzero odd vector is not homogeneous.  In `k^{1|1}` the vectors
  `(1, 0)` and `(0, 1)` are homogeneous and `(1, 1)` is not.
* Degree: the degree of a nonzero homogeneous vector is `i` exactly when the vector lies in the
  part `V_i`; it is kept by nonzero scalar multiples and shifted by parity reversal.  In `k^{1|1}`
  the vector `(1, 0)` has degree `0` and `(0, 1)` has degree `1`.
* Superdimension: `k^{m|n}` has superdimension `(m | n)`, so `k^{1|2}` and `k^{2|1}` differ
  though both have dimension `3`; the two entries add up to the dimension; parity reversal
  exchanges them; a purely even space has superdimension `(dim V | 0)`.
-/

namespace SuperVectorSpace

universe u v

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-! ### Homogeneous vectors -/

/-- A vector of the even part or of the odd part is homogeneous. -/
theorem isHomogeneous_of_mem_part (S : SuperVectorSpace k V) {i : ZMod 2} {x : V}
    (h : x ∈ S.part i) : S.IsHomogeneous x := by
  fin_cases i
  · exact Or.inl h
  · exact Or.inr h

/-- The zero vector is homogeneous. -/
theorem isHomogeneous_zero (S : SuperVectorSpace k V) : S.IsHomogeneous (0 : V) :=
  Or.inl (Submodule.zero_mem _)

/-- Homogeneity is Mathlib's homogeneity with respect to the family of the two parts. -/
theorem isHomogeneous_iff_isHomogeneousElem (S : SuperVectorSpace k V) (x : V) :
    S.IsHomogeneous x ↔ SetLike.IsHomogeneousElem S.part x := by
  constructor
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨i, h⟩
    exact S.isHomogeneous_of_mem_part h

/-- A scalar multiple of a homogeneous vector is homogeneous. -/
theorem IsHomogeneous.smul {S : SuperVectorSpace k V} {x : V} (h : S.IsHomogeneous x) (c : k) :
    S.IsHomogeneous (c • x) :=
  h.imp (Submodule.smul_mem _ c) (Submodule.smul_mem _ c)

/-- The sum of a nonzero even vector and a nonzero odd vector is not homogeneous. -/
theorem not_isHomogeneous_add (S : SuperVectorSpace k V) {x y : V} (hx : x ∈ S.part 0)
    (hy : y ∈ S.part 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : ¬S.IsHomogeneous (x + y) := by
  rintro (h | h)
  · have hy' : y ∈ S.part 0 := by
      have := Submodule.sub_mem _ h hx
      rwa [add_sub_cancel_left] at this
    exact zero_ne_one (S.degree_unique hy0 hy' hy)
  · have hx' : x ∈ S.part 1 := by
      have := Submodule.sub_mem _ h hy
      rwa [add_sub_cancel_right] at this
    exact zero_ne_one (S.degree_unique hx0 hx hx')

/-- In `k^{1|1}` the vectors `(1, 0)` and `(0, 1)` are homogeneous. -/
theorem isHomogeneous_standard :
    (standard k 1 1).IsHomogeneous ((fun _ ↦ 1, 0) : (Fin 1 → k) × (Fin 1 → k)) ∧
      (standard k 1 1).IsHomogeneous ((0, fun _ ↦ 1) : (Fin 1 → k) × (Fin 1 → k)) :=
  ⟨Or.inl mem_part_standard.1, Or.inr mem_part_standard.2⟩

/-- In `k^{1|1}` the vector `(1, 1)` is not homogeneous. -/
theorem not_isHomogeneous_standard :
    ¬(standard k 1 1).IsHomogeneous ((fun _ ↦ 1, fun _ ↦ 1) : (Fin 1 → k) × (Fin 1 → k)) :=
  not_mem_part_standard

/-! ### Degree -/

/-- The degree of a nonzero homogeneous vector is `i` exactly when the vector lies in the part
of index `i`. -/
theorem degree_eq_iff (S : SuperVectorSpace k V) {x : V} (hx : S.IsHomogeneous x) (hx0 : x ≠ 0)
    (i : ZMod 2) : S.degree x hx hx0 = i ↔ x ∈ S.part i := by
  unfold degree
  by_cases h0 : x ∈ S.part 0
  · rw [if_pos h0]
    exact ⟨fun h => h ▸ h0, fun hi => S.degree_unique hx0 h0 hi⟩
  · rw [if_neg h0]
    have h1 : x ∈ S.part 1 := hx.resolve_left h0
    exact ⟨fun h => h ▸ h1, fun hi => S.degree_unique hx0 h1 hi⟩

/-- A nonzero homogeneous vector lies in the part indexed by its degree. -/
theorem mem_part_degree (S : SuperVectorSpace k V) {x : V} (hx : S.IsHomogeneous x)
    (hx0 : x ≠ 0) : x ∈ S.part (S.degree x hx hx0) :=
  (S.degree_eq_iff hx hx0 _).1 rfl

/-- A nonzero scalar multiple has the same degree. -/
theorem degree_smul (S : SuperVectorSpace k V) {x : V} (hx : S.IsHomogeneous x) (hx0 : x ≠ 0)
    {c : k} (hc : c ≠ 0) :
    S.degree (c • x) (hx.smul c) (smul_ne_zero hc hx0) = S.degree x hx hx0 :=
  (S.degree_eq_iff _ _ _).2 (Submodule.smul_mem _ c (S.mem_part_degree hx hx0))

/-- Parity reversal adds `1` to the degree of every nonzero homogeneous vector. -/
theorem degree_parityReversal (S : SuperVectorSpace k V) {x : V} (hx : S.IsHomogeneous x)
    (hx0 : x ≠ 0) :
    S.parityReversal.degree x (Or.symm hx) hx0 = S.degree x hx hx0 + 1 := by
  refine (S.parityReversal.degree_eq_iff _ hx0 _).2 ?_
  change x ∈ S.part (S.degree x hx hx0 + 1 + 1)
  rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
  exact S.mem_part_degree hx hx0

/-- In `k^{1|1}` the vector `(1, 0)` has degree `0`. -/
theorem degree_standard_even (h0 : ((fun _ ↦ 1, 0) : (Fin 1 → k) × (Fin 1 → k)) ≠ 0) :
    (standard k 1 1).degree (fun _ ↦ 1, 0) isHomogeneous_standard.1 h0 = 0 :=
  (degree_eq_iff _ _ h0 0).2 mem_part_standard.1

/-- In `k^{1|1}` the vector `(0, 1)` has degree `1`. -/
theorem degree_standard_odd (h0 : ((0, fun _ ↦ 1) : (Fin 1 → k) × (Fin 1 → k)) ≠ 0) :
    (standard k 1 1).degree (0, fun _ ↦ 1) isHomogeneous_standard.2 h0 = 1 :=
  (degree_eq_iff _ _ h0 1).2 mem_part_standard.2

/-! ### Superdimension -/

/-- The two entries of the superdimension add up to the dimension of the space. -/
theorem superdim_fst_add_snd (S : SuperVectorSpace k V) :
    S.superdim.1 + S.superdim.2 = Module.rank k V := by
  have h := Submodule.rank_sup_add_rank_inf_eq (S.part 0) (S.part 1)
  rw [S.isCompl.sup_eq_top, S.isCompl.inf_eq_bot, rank_top, rank_bot, add_zero] at h
  exact h.symm

/-- The superdimension of a finite-dimensional super vector space is the pair of the dimensions
of its parts as natural numbers. -/
theorem superdim_eq_finrank [FiniteDimensional k V] (S : SuperVectorSpace k V) :
    S.superdim = ((Module.finrank k (S.part 0) : Cardinal), (Module.finrank k (S.part 1) :
      Cardinal)) := by
  unfold superdim
  rw [Module.finrank_eq_rank, Module.finrank_eq_rank]

/-- The standard super vector space `k^{m|n}` has superdimension `(m | n)`. -/
theorem superdim_standard (m n : ℕ) : (standard k m n).superdim = ((m : Cardinal), (n : Cardinal)) := by
  rw [superdim_eq_finrank, (finrank_part_standard (k := k) m n).1,
    (finrank_part_standard (k := k) m n).2]

/-- The superdimension is a pair and not a sum: `k^{1|2}` and `k^{2|1}` have different
superdimensions, though both have dimension `3`. -/
theorem superdim_standard_one_two_ne :
    (standard k 1 2).superdim ≠ (standard k 2 1).superdim := by
  rw [superdim_standard, superdim_standard]
  intro h
  have h1 : ((1 : ℕ) : Cardinal.{u}) = ((2 : ℕ) : Cardinal.{u}) := congrArg Prod.fst h
  exact absurd (Nat.cast_injective h1) (by decide)

/-- Parity reversal exchanges the two entries of the superdimension. -/
theorem superdim_parityReversal (S : SuperVectorSpace k V) :
    S.parityReversal.superdim = S.superdim.swap :=
  rfl

/-- If the even part is the whole space, the superdimension is `(dim V | 0)`. -/
theorem superdim_of_part_zero_eq_top (S : SuperVectorSpace k V) (h : S.part 0 = ⊤) :
    S.superdim = (Module.rank k V, 0) := by
  have h1 : S.part 1 = ⊥ := by
    have := S.isCompl.inf_eq_bot
    rwa [h, top_inf_eq] at this
  unfold superdim
  rw [h, h1, rank_top, rank_bot]

end SuperVectorSpace
