/-
Matrices preserving tensor products and tensor powers of lattices.
-/
import Canon.Lemmas.QuantumInvariant.TensorLattice
import Canon.QuantumInvariant.LinkValue
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Matrices preserving tensor products and tensor powers of lattices

Let `A` be a commutative ring, `K` a field that is an `A`-algebra, and `M`, `N` lattices, that is
`A`-submodules of coordinate spaces over `K`.  This file shows that the operators out of which the
state sum of a closed braid is built preserve the tensor products `QuantumInvariant.tmul M N` and
the tensor powers `QuantumInvariant.tpow M n` as soon as their ingredients preserve the lattices:

* `QuantumInvariant.Preserves.kronecker`: the Kronecker product of two matrices;
* `QuantumInvariant.Preserves.submatrix_swap`, `QuantumInvariant.Preserves.swap_submatrix`: a
  matrix on pairs composed on either side with the exchange of the two factors;
* `QuantumInvariant.Preserves.powOp`: the tensor power of a matrix, which is moreover
  multiplicative (`QuantumInvariant.powOp_mul`, `QuantumInvariant.powOp_one`) and acts factor by
  factor on pure tensors (`QuantumInvariant.powOp_mulVec_pure`);
* `QuantumInvariant.preserves_diagonal_prod`: a diagonal matrix whose entries are products over
  the slots;
* `QuantumInvariant.Preserves.siteOp`: a matrix on pairs acting on two neighbouring slots.

All of them rest on `QuantumInvariant.preserves_span`: a matrix preserves a span once it maps the
spanning vectors into the span.
-/

open scoped Kronecker

namespace QuantumInvariant

open IsLinkValue

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {M : Submodule A (ι → K)} {N : Submodule A (κ → K)}

/-- A matrix preserves the `A`-span of a set of vectors as soon as it maps every vector of the
set into the span. -/
theorem preserves_span {G : Set (ι → K)} {T : Matrix ι ι K}
    (h : ∀ z ∈ G, T.mulVec z ∈ Submodule.span A G) : Preserves (Submodule.span A G) T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero =>
    rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ hu hv
  | smul a u _ hu =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ a hu

/-! ### Kronecker products and the exchange of the two factors -/

/-- The Kronecker product of two matrices acts on a product of two vectors factor by factor. -/
theorem kronecker_mulVec_pure {R : Type*} [CommSemiring R] (S : Matrix ι ι R) (T : Matrix κ κ R)
    (x : ι → R) (y : κ → R) :
    (S ⊗ₖ T).mulVec (fun p : ι × κ => x p.1 * y p.2) =
      fun p : ι × κ => S.mulVec x p.1 * T.mulVec y p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- If `S` preserves the lattice `M` and `T` preserves the lattice `N`, then the Kronecker product
of `S` and `T` preserves the tensor product of `M` and `N`. -/
theorem Preserves.kronecker {S : Matrix ι ι K} {T : Matrix κ κ K} (hS : Preserves M S)
    (hT : Preserves N T) : Preserves (tmul M N) (S ⊗ₖ T) := by
  refine preserves_span ?_
  rintro z ⟨x, hx, y, hy, rfl⟩
  rw [kronecker_mulVec_pure]
  exact Submodule.subset_span ⟨S.mulVec x, hS x hx, T.mulVec y, hT y hy, rfl⟩

omit [Fintype ι] [Fintype κ] in
/-- Exchanging the two arguments of a function on pairs carries the tensor product of two
lattices into their tensor product taken in the other order. -/
theorem comp_swap_mem_tmul {z : ι × κ → K} (hz : z ∈ tmul M N) :
    (fun p : κ × ι => z p.swap) ∈ tmul N M := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact Submodule.subset_span ⟨y, hy, x, hx, funext fun p => mul_comm _ _⟩
  | zero => exact Submodule.zero_mem _
  | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
  | smul a u _ hu => exact Submodule.smul_mem _ a hu

/-- Exchanging the two factors in the column index of a matrix on pairs amounts to exchanging
the two arguments of the vector it is applied to. -/
theorem submatrix_id_swap_mulVec (X : Matrix (ι × ι) (ι × ι) K) (z : ι × ι → K) :
    (X.submatrix id Prod.swap).mulVec z = X.mulVec fun p => z p.swap := by
  funext p
  exact Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun q => rfl

/-- A matrix preserving the tensor square of a lattice still preserves it after the two factors
of its column index are exchanged. -/
theorem Preserves.submatrix_swap {X : Matrix (ι × ι) (ι × ι) K} (hX : Preserves (tmul M M) X) :
    Preserves (tmul M M) (X.submatrix id Prod.swap) := fun z hz => by
  rw [submatrix_id_swap_mulVec]
  exact hX _ (comp_swap_mem_tmul hz)

/-- A matrix preserving the tensor square of a lattice still preserves it after the two factors
of its row index are exchanged. -/
theorem Preserves.swap_submatrix {X : Matrix (ι × ι) (ι × ι) K} (hX : Preserves (tmul M M) X) :
    Preserves (tmul M M) (X.submatrix Prod.swap id) := fun z hz =>
  comp_swap_mem_tmul (hX z hz)

/-! ### Tensor powers of a matrix -/

/-- The tensor power of a product of two matrices is the product of their tensor powers. -/
theorem powOp_mul {n : ℕ} (G H : Matrix ι ι K) :
    (powOp G * powOp H : Matrix (Fin n → ι) (Fin n → ι) K) = powOp (G * H) := by
  ext f g
  simp only [Matrix.mul_apply, powOp, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]

omit [Fintype ι] in
/-- The tensor power of the identity matrix is the identity matrix. -/
theorem powOp_one [DecidableEq ι] {n : ℕ} :
    (powOp (1 : Matrix ι ι K) : Matrix (Fin n → ι) (Fin n → ι) K) = 1 := by
  ext f g
  simp only [powOp, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  by_cases h : f = g
  · rw [if_pos h, if_pos fun j => congrFun h j]
  · rw [if_neg h, if_neg fun h' => h (funext h')]

/-- The tensor power of a matrix acts on a pure tensor factor by factor. -/
theorem powOp_mulVec_pure {n : ℕ} (G : Matrix ι ι K) (x : Fin n → ι → K) :
    (powOp G : Matrix (Fin n → ι) (Fin n → ι) K).mulVec (fun f => ∏ j, x j (f j)) =
      fun f => ∏ j, G.mulVec (x j) (f j) := by
  funext f
  simp only [Matrix.mulVec, dotProduct, powOp, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]

/-- The tensor power of a matrix preserving a lattice preserves the tensor power of the
lattice. -/
theorem Preserves.powOp {n : ℕ} {G : Matrix ι ι K} (hG : Preserves M G) :
    Preserves (tpow M n) (powOp G : Matrix (Fin n → ι) (Fin n → ι) K) := by
  refine preserves_span ?_
  rintro z ⟨x, hx, rfl⟩
  rw [powOp_mulVec_pure]
  exact Submodule.subset_span ⟨fun j => G.mulVec (x j), fun j => hG _ (hx j), rfl⟩

/-- A diagonal matrix on the tensor power whose entry at a state is a product, over the slots,
of entries of diagonal matrices preserving a lattice preserves the tensor power of the
lattice. -/
theorem preserves_diagonal_prod [DecidableEq ι] {n : ℕ} (d : Fin n → ι → K)
    (hd : ∀ j, Preserves M (Matrix.diagonal (d j))) :
    Preserves (tpow M n) (Matrix.diagonal fun f : Fin n → ι => ∏ j, d j (f j)) := by
  refine preserves_span ?_
  rintro z ⟨x, hx, rfl⟩
  refine Submodule.subset_span
    ⟨fun j => (Matrix.diagonal (d j)).mulVec (x j), fun j => hd j _ (hx j), ?_⟩
  funext f
  rw [Matrix.mulVec_diagonal, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (Matrix.mulVec_diagonal _ _ _).symm

/-! ### Operators on two neighbouring slots -/

/-- A product over all the slots splits off the factors of two different slots. -/
theorem prod_eq_mul_mul_prod_erase_erase {n : ℕ} (F : Fin n → K) {p p' : Fin n} (hne : p ≠ p') :
    ∏ j, F j = F p * F p' * ∏ j ∈ (Finset.univ.erase p).erase p', F j := by
  rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ p),
    ← Finset.mul_prod_erase (Finset.univ.erase p) F
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ p'⟩), mul_assoc]

omit [Fintype ι] in
/-- The value of a pure tensor at a state that was changed in two different slots: the two
factors of these slots are evaluated at the new values, the others are unchanged. -/
theorem prod_update_update {n : ℕ} (x : Fin n → ι → K) (f : Fin n → ι) {p p' : Fin n}
    (hne : p ≠ p') (a a' : ι) :
    ∏ j, x j (Function.update (Function.update f p a) p' a' j) =
      x p a * x p' a' * ∏ j ∈ (Finset.univ.erase p).erase p', x j (f j) := by
  rw [prod_eq_mul_mul_prod_erase_erase _ hne, Function.update_of_ne hne, Function.update_self,
    Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hj
  rw [Function.update_of_ne hj.1, Function.update_of_ne hj.2.1]

/-- The action of an operator on the slots `i` and `i + 1`, here called `p` and `p'`: the
coordinate of the image at a state `f` is a sum over the pairs `q` of values, of the entry of the
matrix between the values of `f` in the two slots and `q`, times the coordinate of the vector at
the state obtained from `f` by putting the values `q` in the two slots. -/
theorem siteOp_mulVec_apply [DecidableEq ι] {n : ℕ} (i : Fin (n - 1))
    (X : Matrix (ι × ι) (ι × ι) K) (z : (Fin n → ι) → K) (f : Fin n → ι) {p p' : Fin n}
    (hp : p.val = i.val) (hp' : p'.val = i.val + 1) :
    (siteOp i X).mulVec z f =
      ∑ q : ι × ι, X (f p, f p') q * z (Function.update (Function.update f p q.1) p' q.2) := by
  have e1 : (⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n) = p := Fin.ext hp.symm
  have e2 : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n) = p' := Fin.ext hp'.symm
  have hne : p ≠ p' := fun h => by
    have h1 : p.val = p'.val := congrArg Fin.val h
    rw [hp, hp'] at h1
    exact (Nat.lt_succ_self _).ne h1
  -- a state agreeing with `f` away from the two slots is `f` changed in the two slots
  have hleft : ∀ g : Fin n → ι, (∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val + 1 → f j = g j) →
      Function.update (Function.update f p (g p)) p' (g p') = g := by
    intro g hg
    funext j
    by_cases h' : j = p'
    · rw [h', Function.update_self]
    · rw [Function.update_of_ne h']
      by_cases h : j = p
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]
        exact hg j (fun hv => h (Fin.ext (hv.trans hp.symm)))
          (fun hv => h' (Fin.ext (hv.trans hp'.symm)))
  have key : ∀ g : Fin n → ι, siteOp i X f g * z g =
      if ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val + 1 → f j = g j then
        X (f p, f p') (g p, g p') * z g else 0 := by
    intro g
    rw [← e1, ← e2]
    simp only [siteOp, Matrix.of_apply, ite_mul, zero_mul]
  change ∑ g : Fin n → ι, siteOp i X f g * z g = _
  rw [Finset.sum_congr rfl fun g _ => key g, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun g => (g p, g p'))
    (fun q => Function.update (Function.update f p q.1) p' q.2) ?_ ?_ ?_ ?_ ?_
  · exact fun g _ => Finset.mem_univ _
  · intro q _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j hj hj' => ?_⟩
    rw [Function.update_of_ne fun h => hj' ((congrArg Fin.val h).trans hp'),
      Function.update_of_ne fun h => hj ((congrArg Fin.val h).trans hp)]
  · intro g hg
    exact hleft g (Finset.mem_filter.1 hg).2
  · intro q _
    refine Prod.ext ?_ ?_
    · change Function.update (Function.update f p q.1) p' q.2 p = q.1
      rw [Function.update_of_ne hne, Function.update_self]
    · change Function.update (Function.update f p q.1) p' q.2 p' = q.2
      rw [Function.update_self]
  · intro g hg
    change X (f p, f p') (g p, g p') * z g =
      X (f p, f p') (g p, g p') * z (Function.update (Function.update f p (g p)) p' (g p'))
    rw [hleft g (Finset.mem_filter.1 hg).2]

/-- Putting a vector of the tensor square of a lattice into two different slots, next to vectors
of the lattice in the other slots, gives a vector of the tensor power of the lattice. -/
theorem insert_mem_tpow {n : ℕ} {x : Fin n → ι → K} (hx : ∀ j, x j ∈ M) {p p' : Fin n}
    (hne : p ≠ p') {b : ι × ι → K} (hb : b ∈ tmul M M) :
    (fun f : Fin n → ι => b (f p, f p') * ∏ j ∈ (Finset.univ.erase p).erase p', x j (f j)) ∈
      tpow M n := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨y, hy, y', hy', rfl⟩ := hb
    refine Submodule.subset_span ⟨Function.update (Function.update x p y) p' y', ?_, ?_⟩
    · intro j
      by_cases h' : j = p'
      · rw [h', Function.update_self]
        exact hy'
      · rw [Function.update_of_ne h']
        by_cases h : j = p
        · rw [h, Function.update_self]
          exact hy
        · rw [Function.update_of_ne h]
          exact hx j
    · funext f
      rw [prod_eq_mul_mul_prod_erase_erase _ hne, Function.update_of_ne hne,
        Function.update_self, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      rw [Function.update_of_ne hj.1, Function.update_of_ne hj.2.1]
  | zero =>
    have h0 : (fun f : Fin n → ι => (0 : ι × ι → K) (f p, f p') *
        ∏ j ∈ (Finset.univ.erase p).erase p', x j (f j)) = 0 := funext fun f => zero_mul _
    rw [h0]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    have h0 : (fun f : Fin n → ι => (u + v) (f p, f p') *
        ∏ j ∈ (Finset.univ.erase p).erase p', x j (f j)) =
        (fun f : Fin n → ι => u (f p, f p') *
          ∏ j ∈ (Finset.univ.erase p).erase p', x j (f j)) +
        fun f : Fin n → ι => v (f p, f p') *
          ∏ j ∈ (Finset.univ.erase p).erase p', x j (f j) := funext fun f => add_mul _ _ _
    rw [h0]
    exact Submodule.add_mem _ hu hv
  | smul a u _ hu =>
    have h0 : (fun f : Fin n → ι => (a • u) (f p, f p') *
        ∏ j ∈ (Finset.univ.erase p).erase p', x j (f j)) =
        a • fun f : Fin n → ι => u (f p, f p') *
          ∏ j ∈ (Finset.univ.erase p).erase p', x j (f j) :=
      funext fun f => smul_mul_assoc _ _ _
    rw [h0]
    exact Submodule.smul_mem _ a hu

/-- A matrix on pairs that preserves the tensor square of a lattice, made to act on the slots
`i` and `i + 1` of the tensor power, preserves the tensor power of the lattice. -/
theorem Preserves.siteOp [DecidableEq ι] {n : ℕ} {X : Matrix (ι × ι) (ι × ι) K}
    (hX : Preserves (tmul M M) X) (i : Fin (n - 1)) : Preserves (tpow M n) (siteOp i X) := by
  refine preserves_span ?_
  rintro z ⟨x, hx, rfl⟩
  have hne : (⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n) ≠
      ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := fun h =>
    (Nat.lt_succ_self _).ne (congrArg Fin.val h)
  have hb : X.mulVec (fun q : ι × ι =>
      x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ q.1 *
        x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ q.2) ∈ tmul M M :=
    hX _ (Submodule.subset_span ⟨_, hx _, _, hx _, rfl⟩)
  have hz : (IsLinkValue.siteOp i X).mulVec (fun f => ∏ j, x j (f j)) = fun f =>
      X.mulVec (fun q : ι × ι => x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ q.1 *
        x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ q.2)
        (f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩,
          f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) *
      ∏ j ∈ (Finset.univ.erase (⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)).erase
        ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩, x j (f j) := by
    funext f
    rw [siteOp_mulVec_apply i X _ f (p := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)
      (p' := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) rfl rfl]
    change _ = (∑ q : ι × ι, _ * _) * _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [prod_update_update x f hne]
    exact (mul_assoc _ _ _).symm
  rw [hz]
  exact insert_mem_tpow hx hne hb

end QuantumInvariant
