/-
The action of a quantum group on a tensor power of a module in matrix form, and the operator of a
long knot.
-/
import Canon.Lemmas.QuantumInvariant.LongKnotTrace
import Canon.Lemmas.QuantumInvariant.TensorLatticeOps
import Canon.Lemmas.QuantumInvariant.TwistedTrace
import Canon.Lemmas.QuantumGroup.HighestWeight.Weights

/-!
# The quantum group on a tensor power, and the operator of a long knot

Let `ρ` be a module of the quantum group of a Cartan datum of finite type, in matrix form.  The
quantum group acts on the tensor powers of `ρ` through the iterated coproduct
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `Δ K_γ = K_γ ⊗ K_γ`.  An operator
on the `(m + 1)`-st tensor power that commutes with this action has a partial trace over all
factors but the first, twisted by `K_{-2ρ}`, that commutes with the action on `ρ`; on an
irreducible module it is a scalar.  The operator of a braid word, a product of braidings on
neighbouring factors, commutes with the action.

## Main definitions

* `QuantumInvariant.slotE C s ρ i m`, `QuantumInvariant.slotF C s ρ i m`: the matrices of `E_i`
  and `F_i` on the `m`-th tensor power; `K_γ` acts by `powOp (ρ (K γ))`.
* `QuantumInvariant.IsIntertwiner C s ρ m Z`: the operator `Z` on the `m`-th tensor power
  commutes with these matrices.

## Main results

* `SiteMatrix.commute_pair_last_extend_extend`: an operator on the last two factors commutes with
  an operator on the other factors.
* `QuantumInvariant.pair_commute_slotE`, `QuantumInvariant.pair_commute_slotF`: an operator on two
  neighbouring factors whose matrix commutes with the action on the tensor square commutes with
  the action on the tensor power.
* `QuantumInvariant.isIntertwiner_wordOp`: the operator of a braid word commutes with the action.
* `QuantumInvariant.longTrace_mul_map`: the twisted partial trace over all factors but the first
  of an operator that commutes with the action commutes with the action on `ρ`.
* `QuantumInvariant.exists_eq_smul_one_of_mul_map`: Schur's lemma for an irreducible highest
  weight module in matrix form.
* `QuantumInvariant.exists_longTrace_wordOp_eq_smul_one`: the operator of a long knot is a
  scalar, and the trace of the closed braid is this scalar times the trace of `K_{-2ρ}`.
-/

open scoped Kronecker

namespace SiteMatrix

variable {k I : Type*} [Fintype I] [DecidableEq I]

section Pair

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype I] in
/-- The operator on two sites is additive in the matrix. -/
theorem pair_add [AddZeroClass k] (i j : ι) (M N : Matrix (I × I) (I × I) k) :
    pair i j (M + N) = pair i j M + pair i j N := by
  ext b a
  rw [Matrix.add_apply, pair_apply, pair_apply, pair_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- The product of operators at two different sites is the operator on the two sites of the
Kronecker product. -/
theorem single_mul_single_eq_pair [CommRing k] {i j : ι} (hij : i ≠ j) (X Y : Matrix I I k) :
    single i X * single j Y = pair i j (X ⊗ₖ Y) := by
  ext b a
  rw [single_mul_single_apply hij, pair_apply, Matrix.kroneckerMap_apply]

end Pair

section LastTwo

variable [CommRing k] {m : ℕ}

omit [Fintype I] in
/-- The entries of an operator on the last two factors, at a column given by its last two
labels. -/
theorem pair_last_apply_snoc (X : Matrix (I × I) (I × I) k) (b : Fin (m + 2) → I)
    (c : Fin m → I) (x y : I) :
    pair (Fin.last m).castSucc (Fin.last (m + 1)) X b
        (Fin.snoc (Fin.snoc c x : Fin (m + 1) → I) y) =
      if Fin.init (Fin.init b) = c then
        X (b (Fin.last m).castSucc, b (Fin.last (m + 1))) (x, y) else 0 := by
  rw [pair_apply, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
  by_cases h : Fin.init (Fin.init b) = c
  · rw [if_pos h, if_pos]
    intro l hl1 hl2
    induction l using Fin.lastCases with
    | last => exact absurd rfl hl2
    | cast l =>
      induction l using Fin.lastCases with
      | last => exact absurd rfl hl1
      | cast l =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← h]
        rfl
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    funext l
    have h1 := h' l.castSucc.castSucc
      (fun hh => (Fin.castSucc_lt_last l).ne (Fin.castSucc_injective _ hh))
      (Fin.castSucc_lt_last _).ne
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h1
    exact h1

omit [Fintype I] in
/-- The entries of an operator on the last two factors, at a row given by its last two
labels. -/
theorem pair_last_snoc_apply (X : Matrix (I × I) (I × I) k) (c : Fin m → I) (x y : I)
    (a : Fin (m + 2) → I) :
    pair (Fin.last m).castSucc (Fin.last (m + 1)) X
        (Fin.snoc (Fin.snoc c x : Fin (m + 1) → I) y) a =
      if c = Fin.init (Fin.init a) then
        X (x, y) (a (Fin.last m).castSucc, a (Fin.last (m + 1))) else 0 := by
  rw [pair_apply, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
  by_cases h : c = Fin.init (Fin.init a)
  · rw [if_pos h, if_pos]
    intro l hl1 hl2
    induction l using Fin.lastCases with
    | last => exact absurd rfl hl2
    | cast l =>
      induction l using Fin.lastCases with
      | last => exact absurd rfl hl1
      | cast l =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, h]
        rfl
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    funext l
    have h1 := h' l.castSucc.castSucc
      (fun hh => (Fin.castSucc_lt_last l).ne (Fin.castSucc_injective _ hh))
      (Fin.castSucc_lt_last _).ne
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h1
    exact h1

/-- An operator on the last two factors commutes with an operator on the other factors. -/
theorem commute_pair_last_extend_extend (X : Matrix (I × I) (I × I) k)
    (Y : Matrix (Fin m → I) (Fin m → I) k) :
    Commute (pair (Fin.last m).castSucc (Fin.last (m + 1)) X) (extend (extend Y)) := by
  show pair (Fin.last m).castSucc (Fin.last (m + 1)) X * extend (extend Y) =
    extend (extend Y) * pair (Fin.last m).castSucc (Fin.last (m + 1)) X
  ext b a
  have h1 : (pair (Fin.last m).castSucc (Fin.last (m + 1)) X * extend (extend Y)) b a =
      X (b (Fin.last m).castSucc, b (Fin.last (m + 1)))
          (a (Fin.last m).castSucc, a (Fin.last (m + 1))) *
        Y (Fin.init (Fin.init b)) (Fin.init (Fin.init a)) := by
    rw [mul_extend_apply, sum_snoc, Finset.sum_eq_single (Fin.init (Fin.init b))]
    · rw [Finset.sum_eq_single (Fin.init a (Fin.last m))]
      · rw [pair_last_apply_snoc, if_pos rfl, extend_apply, Fin.snoc_last, if_pos rfl,
          Fin.init_snoc]
        rfl
      · intro x _ hx
        rw [extend_apply, Fin.snoc_last, if_neg hx, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [pair_last_apply_snoc, if_neg (Ne.symm hc), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : (extend (extend Y) * pair (Fin.last m).castSucc (Fin.last (m + 1)) X) b a =
      Y (Fin.init (Fin.init b)) (Fin.init (Fin.init a)) *
        X (b (Fin.last m).castSucc, b (Fin.last (m + 1)))
          (a (Fin.last m).castSucc, a (Fin.last (m + 1))) := by
    rw [extend_mul_apply, sum_snoc, Finset.sum_eq_single (Fin.init (Fin.init a))]
    · rw [Finset.sum_eq_single (Fin.init b (Fin.last m))]
      · rw [pair_last_snoc_apply, if_pos rfl, extend_apply, Fin.snoc_last, if_pos rfl,
          Fin.init_snoc]
        rfl
      · intro x _ hx
        rw [extend_apply, Fin.snoc_last, if_neg (Ne.symm hx), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [pair_last_snoc_apply, if_neg hc, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1, h2, mul_comm]

end LastTwo

end SiteMatrix

namespace SiteMatrix

variable {k I : Type*} [Fintype I] [DecidableEq I]

section Commute

variable [CommRing k] {m : ℕ}

/-- Operators on the first `m` factors that commute give commuting operators on `m + 1`
factors. -/
theorem commute_extend {A B : Matrix (Fin m → I) (Fin m → I) k} (h : Commute A B) :
    Commute (extend A) (extend B) := by
  show extend A * extend B = extend B * extend A
  rw [← extend_mul, ← extend_mul, h.eq]

/-- The partial trace over all factors but the first of an operator on one factor that commutes
with an operator at that factor commutes with the matrix of the latter. -/
theorem longTrace_zero_commute (G : Matrix I I k) {Z : Matrix (Fin 1 → I) (Fin 1 → I) k}
    {X : Matrix I I k} (h : Commute Z (single 0 X)) : Commute (longTrace G 0 Z) X := by
  have hX : (single (0 : Fin 1) X).submatrix (Equiv.funUnique (Fin 1) I).symm
      (Equiv.funUnique (Fin 1) I).symm = X := by
    ext a b
    rw [Matrix.submatrix_apply, single_apply, if_pos]
    · rfl
    · intro l hl
      exact absurd (Subsingleton.elim l 0) hl
  have hZ : longTrace G 0 Z = Z.submatrix (Equiv.funUnique (Fin 1) I).symm
      (Equiv.funUnique (Fin 1) I).symm := rfl
  show longTrace G 0 Z * X = X * longTrace G 0 Z
  rw [hZ]
  conv_lhs => rw [← hX]
  conv_rhs => rw [← hX]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h.eq]

end Commute

end SiteMatrix

namespace QuantumInvariant

open IsLinkValue SiteMatrix QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The matrix of `E_i` on the `m`-th tensor power of the module `ρ`, for the coproduct
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`: the sum over the factors `j` of `K_i` on the factors before `j`
and `E_i` on the factor `j`. -/
noncomputable def slotE (i : I) : (m : ℕ) → Matrix (Fin m → ι) (Fin m → ι) K
  | 0 => 0
  | m + 1 => extend (slotE i m) +
      extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)))) *
        single (Fin.last m) (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i))

/-- The matrix of `F_i` on the `m`-th tensor power of the module `ρ`, for the coproduct
`Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`: the sum over the factors `j` of `F_i` on the factor `j` and
`K_i⁻¹` on the factors after `j`. -/
noncomputable def slotF (i : I) : (m : ℕ) → Matrix (Fin m → ι) (Fin m → ι) K
  | 0 => 0
  | m + 1 => extend (slotF i m) *
        single (Fin.last m)
          (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) +
      single (Fin.last m) (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i))

/-- The recursion for the matrix of `E_i` on a tensor power. -/
theorem slotE_succ (i : I) (m : ℕ) :
    slotE C s ρ i (m + 1) = extend (slotE C s ρ i m) +
      extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)))) *
        single (Fin.last m) (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)) :=
  rfl

/-- The recursion for the matrix of `F_i` on a tensor power. -/
theorem slotF_succ (i : I) (m : ℕ) :
    slotF C s ρ i (m + 1) = extend (slotF C s ρ i m) *
        single (Fin.last m)
          (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) +
      single (Fin.last m) (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) :=
  rfl

omit [Fintype ι] in
/-- The tensor power of a matrix on no factor is the identity. -/
theorem powOp_fin_zero (G : Matrix ι ι K) :
    (powOp G : Matrix (Fin 0 → ι) (Fin 0 → ι) K) = 1 := by
  ext f g
  rw [powOp_apply, Subsingleton.elim f g, Matrix.one_apply_eq, Finset.univ_eq_empty,
    Finset.prod_empty]

/-- On one factor `E_i` acts by its matrix. -/
theorem slotE_one (i : I) :
    slotE C s ρ i 1 = single 0 (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)) := by
  rw [slotE_succ, powOp_fin_zero, extend_one, one_mul]
  change extend 0 + _ = _
  rw [extend_zero]
  exact zero_add _

/-- On one factor `F_i` acts by its matrix. -/
theorem slotF_one (i : I) :
    slotF C s ρ i 1 = single 0 (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) := by
  rw [slotF_succ]
  change extend 0 * _ + _ = _
  rw [extend_zero, zero_mul]
  exact zero_add _

/-- On one factor the tensor power of a matrix is the matrix. -/
theorem powOp_fin_one (G : Matrix ι ι K) :
    (powOp G : Matrix (Fin 1 → ι) (Fin 1 → ι) K) = single 0 G := by
  rw [powOp_eq_extend_mul_single, powOp_fin_zero, extend_one, one_mul]
  rfl

/-- On `m + 2` factors, `E_i` acts by its action on the first `m` factors and by `K_i` there
followed by its action on the last two factors. -/
theorem slotE_succ_succ (i : I) (m : ℕ) :
    slotE C s ρ i (m + 2) = extend (extend (slotE C s ρ i m)) +
      extend (extend (powOp
          (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))))) *
        pair (Fin.last m).castSucc (Fin.last (m + 1)) (tensorE C s ρ i) := by
  have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
  rw [slotE_succ, slotE_succ, extend_add, extend_mul, extend_single,
    powOp_eq_extend_mul_single (m := m), extend_mul, extend_single, tensorE, pair_add,
    ← single_mul_single_eq_pair hne, ← single_mul_single_eq_pair hne, single_one, mul_one]
  noncomm_ring

/-- On `m + 2` factors, `F_i` acts by its action on the first `m` factors followed by `K_i⁻¹`
on the last two, and by its action on the last two factors. -/
theorem slotF_succ_succ (i : I) (m : ℕ) :
    slotF C s ρ i (m + 2) = extend (extend (slotF C s ρ i m)) *
        pair (Fin.last m).castSucc (Fin.last (m + 1))
          (tensorK C s ρ (-Finsupp.single i 1)) +
      pair (Fin.last m).castSucc (Fin.last (m + 1)) (tensorF C s ρ i) := by
  have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
  rw [slotF_succ, slotF_succ, extend_add, extend_mul, extend_single, extend_single, tensorF,
    tensorK, pair_add, ← single_mul_single_eq_pair hne, ← single_mul_single_eq_pair hne,
    ← single_mul_single_eq_pair hne, single_one, one_mul]
  noncomm_ring

variable {C s ρ}

/-- An operator on two neighbouring factors, whose matrix commutes with the actions of `E_i` and
of `K_i` on the tensor square, commutes with the action of `E_i` on the tensor power. -/
theorem pair_commute_slotE {X : Matrix (ι × ι) (ι × ι) K} {i : I}
    (hE : X * tensorE C s ρ i = tensorE C s ρ i * X)
    (hK : X * tensorK C s ρ (Finsupp.single i 1) = tensorK C s ρ (Finsupp.single i 1) * X) :
    ∀ (n : ℕ) (p q : Fin n), q.val = p.val + 1 → Commute (pair p q X) (slotE C s ρ i n)
  | 0, p, _, _ => p.elim0
  | 1, p, q, h => by
    have hp := p.isLt
    have hq := q.isLt
    omega
  | m + 2, p, q, h => by
    by_cases hq : q = Fin.last (m + 1)
    · have hp : p = (Fin.last m).castSucc := by
        rw [hq, Fin.val_last] at h
        exact Fin.ext (by rw [Fin.val_castSucc, Fin.val_last]; omega)
      have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
      rw [hp, hq, slotE_succ_succ]
      refine ((commute_pair_last_extend_extend X _).add_right ?_)
      refine (commute_pair_last_extend_extend X _).mul_right ?_
      show pair _ _ X * pair _ _ (tensorE C s ρ i) = pair _ _ (tensorE C s ρ i) * pair _ _ X
      rw [← pair_mul hne, ← pair_mul hne, hE]
    · have hq' : q.val < m + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ q.isLt) fun hh =>
        hq (Fin.ext (by rw [Fin.val_last]; exact hh))
      have hpq : (⟨p.val, by omega⟩ : Fin (m + 1)) ≠ ⟨q.val, hq'⟩ := fun hh => by
        have := congrArg Fin.val hh
        simp only at this
        omega
      have e : pair p q X =
          extend (pair (⟨p.val, by omega⟩ : Fin (m + 1)) ⟨q.val, hq'⟩ X) := by
        rw [extend_pair]
        rfl
      rw [e, slotE_succ]
      refine ((commute_extend (pair_commute_slotE hE hK (m + 1) _ _ h)).add_right ?_)
      refine (commute_extend ?_).mul_right (commute_extend_single_last _ _)
      exact (powOp_commute_pair hK hpq).symm

/-- An operator on two neighbouring factors, whose matrix commutes with the actions of `F_i` and
of `K_i⁻¹` on the tensor square, commutes with the action of `F_i` on the tensor power. -/
theorem pair_commute_slotF {X : Matrix (ι × ι) (ι × ι) K} {i : I}
    (hF : X * tensorF C s ρ i = tensorF C s ρ i * X)
    (hK : X * tensorK C s ρ (-Finsupp.single i 1) = tensorK C s ρ (-Finsupp.single i 1) * X) :
    ∀ (n : ℕ) (p q : Fin n), q.val = p.val + 1 → Commute (pair p q X) (slotF C s ρ i n)
  | 0, p, _, _ => p.elim0
  | 1, p, q, h => by
    have hp := p.isLt
    have hq := q.isLt
    omega
  | m + 2, p, q, h => by
    by_cases hq : q = Fin.last (m + 1)
    · have hp : p = (Fin.last m).castSucc := by
        rw [hq, Fin.val_last] at h
        exact Fin.ext (by rw [Fin.val_castSucc, Fin.val_last]; omega)
      have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
      rw [hp, hq, slotF_succ_succ]
      refine Commute.add_right ((commute_pair_last_extend_extend X _).mul_right ?_) ?_
      · show pair _ _ X * pair _ _ (tensorK C s ρ (-Finsupp.single i 1)) =
          pair _ _ (tensorK C s ρ (-Finsupp.single i 1)) * pair _ _ X
        rw [← pair_mul hne, ← pair_mul hne, hK]
      · show pair _ _ X * pair _ _ (tensorF C s ρ i) = pair _ _ (tensorF C s ρ i) * pair _ _ X
        rw [← pair_mul hne, ← pair_mul hne, hF]
    · have hq' : q.val < m + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ q.isLt) fun hh =>
        hq (Fin.ext (by rw [Fin.val_last]; exact hh))
      have e : pair p q X =
          extend (pair (⟨p.val, by omega⟩ : Fin (m + 1)) ⟨q.val, hq'⟩ X) := by
        rw [extend_pair]
        rfl
      rw [e, slotF_succ]
      exact ((commute_extend (pair_commute_slotF hF hK (m + 1) _ _ h)).mul_right
        (commute_extend_single_last _ _)).add_right (commute_extend_single_last _ _)

variable (C s ρ) in
/-- The operator `Z` on the `m`-th tensor power of the module `ρ` commutes with the action of
the quantum group: with the matrices of the `E_i`, of the `F_i` and of the `K_γ`. -/
def IsIntertwiner (m : ℕ) (Z : Matrix (Fin m → ι) (Fin m → ι) K) : Prop :=
  (∀ i, Commute Z (slotE C s ρ i m)) ∧ (∀ i, Commute Z (slotF C s ρ i m)) ∧
    ∀ γ, Commute Z (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ)))

/-- The identity commutes with the action of the quantum group. -/
theorem isIntertwiner_one (m : ℕ) : IsIntertwiner C s ρ m 1 :=
  ⟨fun _ => Commute.one_left _, fun _ => Commute.one_left _, fun _ => Commute.one_left _⟩

/-- A product of operators that commute with the action of the quantum group commutes with
it. -/
theorem IsIntertwiner.mul {m : ℕ} {Z Z' : Matrix (Fin m → ι) (Fin m → ι) K}
    (hZ : IsIntertwiner C s ρ m Z) (hZ' : IsIntertwiner C s ρ m Z') :
    IsIntertwiner C s ρ m (Z * Z') :=
  ⟨fun i => (hZ.1 i).mul_left (hZ'.1 i), fun i => (hZ.2.1 i).mul_left (hZ'.2.1 i),
    fun γ => (hZ.2.2 γ).mul_left (hZ'.2.2 γ)⟩

/-- An operator on two neighbouring factors whose matrix commutes with the action of the
quantum group on the tensor square commutes with its action on the tensor power. -/
theorem isIntertwiner_pair {X : Matrix (ι × ι) (ι × ι) K}
    (hE : ∀ i, X * tensorE C s ρ i = tensorE C s ρ i * X)
    (hF : ∀ i, X * tensorF C s ρ i = tensorF C s ρ i * X)
    (hK : ∀ γ, X * tensorK C s ρ γ = tensorK C s ρ γ * X) {n : ℕ} (p q : Fin n)
    (h : q.val = p.val + 1) : IsIntertwiner C s ρ n (pair p q X) := by
  have hpq : p ≠ q := fun hh => by
    rw [hh] at h
    omega
  exact ⟨fun i => pair_commute_slotE (hE i) (hK _) n p q h,
    fun i => pair_commute_slotF (hF i) (hK _) n p q h,
    fun γ => (powOp_commute_pair (hK γ) hpq).symm⟩

/-- The inverse of a square matrix commutes with the matrices that the matrix commutes with,
also when the matrix is not invertible and its inverse is zero. -/
theorem inv_mul_eq_mul_inv {α : Type*} [Fintype α] [DecidableEq α] {c T : Matrix α α K}
    (h : c * T = T * c) : c⁻¹ * T = T * c⁻¹ := by
  by_cases hu : IsUnit c.det
  · calc c⁻¹ * T = c⁻¹ * (T * c) * c⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv c hu, Matrix.mul_one]
      _ = T * c⁻¹ := by
          rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul c hu, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.zero_mul, Matrix.mul_zero]

/-- The operator of a braid word, built on a matrix that commutes with the action of the
quantum group on the tensor square, commutes with its action on the tensor power. -/
theorem isIntertwiner_wordOp {c : Matrix (ι × ι) (ι × ι) K}
    (hE : ∀ i, c * tensorE C s ρ i = tensorE C s ρ i * c)
    (hF : ∀ i, c * tensorF C s ρ i = tensorF C s ρ i * c)
    (hK : ∀ γ, c * tensorK C s ρ γ = tensorK C s ρ γ * c) {n : ℕ} :
    ∀ w : List (Fin (n - 1) × Bool), IsIntertwiner C s ρ n (wordOp c w)
  | [] => isIntertwiner_one n
  | l :: w => by
    refine (isIntertwiner_wordOp hE hF hK w).mul ?_
    rw [siteOp_eq_pair]
    rcases l.2 with _ | _
    · exact isIntertwiner_pair (fun i => inv_mul_eq_mul_inv (hE i))
        (fun i => inv_mul_eq_mul_inv (hF i)) (fun γ => inv_mul_eq_mul_inv (hK γ)) _ _ rfl
    · exact isIntertwiner_pair hE hF hK _ _ rfl

/-- The twisted partial trace over the last factor of an operator that commutes with the action
of the quantum group on the `(m + 1)`-st tensor power commutes with its action on the `m`-th
tensor power. -/
theorem isIntertwiner_ptraceLast (hC : C.IsFiniteType) {m : ℕ}
    {Z : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K} (hZ : IsIntertwiner C s ρ (m + 1) Z) :
    IsIntertwiner C s ρ m (ptraceLast
      (single (Fin.last m) (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
        Z)) := by
  have hKγ : ∀ γ, Commute (ptraceLast
      (single (Fin.last m) (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
        Z)) (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ))) := by
    intro γ
    refine ptraceLast_single_mul_comm (A' := 0)
      (B := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ))
      (B' := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-γ))) ?_ ?_ ?_ ?_
    · rw [← map_mul, Uq.K_mul_K_neg, map_one]
    · rw [← map_mul, ← map_mul, Uq.K_mul_K, Uq.K_mul_K]
      congr 2
      abel
    · rw [mul_zero, zero_mul, zero_mul]
    · rw [single_zero, add_zero, ← powOp_eq_extend_mul_single]
      exact (hZ.2.2 γ).eq
  have hGB : ∀ i : I, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) *
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) *
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) =
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) := by
    intro i
    rw [← map_mul, ← map_mul, Uq.K_mul_K, Uq.K_mul_K]
    congr 2
    abel
  refine ⟨fun i => ?_, fun i => ?_, hKγ⟩
  · -- `E_i`: first for `K_i⁻¹ E_i`, whose coproduct is `K_i⁻¹ E_i ⊗ K_i⁻¹ + 1 ⊗ K_i⁻¹ E_i`
    have h1 : single (Fin.last m)
          (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) *
        extend (slotE C s ρ i m) = extend (slotE C s ρ i m) * single (Fin.last m)
          (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) :=
      (commute_extend_single_last _ _).eq.symm
    have h2 : single (Fin.last m)
          (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) *
        extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
          (Finsupp.single i 1)))) =
        extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
          (Finsupp.single i 1)))) * single (Fin.last m)
          (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) :=
      (commute_extend_single_last _ _).eq.symm
    have h3 : (extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
          (-Finsupp.single i 1)))) *
        extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
          (Finsupp.single i 1)))) : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K) = 1 := by
      rw [← extend_mul, powOp_mul, ← map_mul, Uq.K_neg_mul_K, map_one, powOp_one, extend_one]
    have hP : (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
          (-Finsupp.single i 1))) : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K) *
        slotE C s ρ i (m + 1) =
        extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
            (-Finsupp.single i 1))) * slotE C s ρ i m) *
          single (Fin.last m)
            (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) +
        single (Fin.last m)
          (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
            Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)) := by
      rw [powOp_eq_extend_mul_single, slotE_succ, map_mul, single_mul, extend_mul]
      calc extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
              (-Finsupp.single i 1)))) *
            single (Fin.last m)
              (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) *
            (extend (slotE C s ρ i m) +
              extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
                (Finsupp.single i 1)))) *
              single (Fin.last m) (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)))
          = extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
              (-Finsupp.single i 1)))) *
            (single (Fin.last m)
              (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) *
              extend (slotE C s ρ i m)) +
            extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
              (-Finsupp.single i 1)))) *
            (single (Fin.last m)
              (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) *
              extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
                (Finsupp.single i 1))))) *
            single (Fin.last m) (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)) := by
            noncomm_ring
        _ = extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
              (-Finsupp.single i 1)))) * extend (slotE C s ρ i m) *
            single (Fin.last m)
              (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) +
            extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
              (-Finsupp.single i 1)))) *
            extend (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
              (Finsupp.single i 1)))) *
            (single (Fin.last m)
              (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) *
              single (Fin.last m) (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i))) := by
            rw [h1, h2]
            noncomm_ring
        _ = _ := by rw [h3, one_mul]
    have hU : Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1) *
        Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho) *
        (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
          Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) =
        Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
          Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i *
          Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1) *
          Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho) := by
      calc _ = Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
              (Finsupp.single i 1 + -C.twoRho + -Finsupp.single i 1) *
            Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i := by
            rw [← mul_assoc, Uq.K_mul_K, Uq.K_mul_K]
        _ = Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
              (-Finsupp.single i 1 + (Finsupp.single i 1 - C.twoRho)) *
            Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i := by
            congr 2
            abel
        _ = Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
            (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i *
              Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
                (Finsupp.single i 1 - C.twoRho)) := by
            rw [← Uq.K_mul_K, mul_assoc, K_single_sub_twoRho_mul_E C s hC]
        _ = _ := by
            rw [sub_eq_add_neg, ← Uq.K_mul_K]
            simp only [mul_assoc]
    have key : Commute (ptraceLast
        (single (Fin.last m) (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
          Z))
        (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) *
          slotE C s ρ i m) := by
      refine ptraceLast_single_mul_comm
        (A' := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) *
          Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i))
        (B := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)))
        (B' := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)))
        ?_ (hGB i) ?_ ?_
      · rw [← map_mul, Uq.K_neg_mul_K, map_one]
      · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hU]
      · rw [← hP]
        exact ((hZ.2.2 _).mul_right (hZ.1 i)).eq
    have hS : slotE C s ρ i m =
        powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))) *
          (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) *
            slotE C s ρ i m) := by
      rw [← mul_assoc, powOp_mul, ← map_mul, Uq.K_mul_K_neg, map_one, powOp_one, one_mul]
    rw [hS]
    exact (hKγ _).mul_right key
  · refine ptraceLast_single_mul_comm
      (A' := ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i))
      (B := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)))
      (B' := ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)))
      ?_ (hGB i) ?_ ?_
    · rw [← map_mul, Uq.K_neg_mul_K, map_one]
    · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, Uq.K_mul_K, mul_assoc, Uq.K_mul_K,
        ← sub_eq_add_neg, K_single_sub_twoRho_mul_F C s hC]
    · rw [← slotF_succ]
      exact (hZ.2.1 i).eq

/-- The twisted partial trace over all factors but the first of an operator that commutes with
the action of the quantum group on the tensor power commutes with the matrices of the
generators. -/
theorem longTrace_commute_generators (hC : C.IsFiniteType) :
    ∀ (m : ℕ) {Z : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K},
      IsIntertwiner C s ρ (m + 1) Z →
      (∀ i, Commute
        (longTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) m Z)
        (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i))) ∧
      (∀ i, Commute
        (longTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) m Z)
        (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i))) ∧
      ∀ γ, Commute
        (longTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) m Z)
        (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ))
  | 0, Z, hZ => by
    refine ⟨fun i => longTrace_zero_commute _ ?_, fun i => longTrace_zero_commute _ ?_,
      fun γ => longTrace_zero_commute _ ?_⟩
    · rw [← slotE_one]
      exact hZ.1 i
    · rw [← slotF_one]
      exact hZ.2.1 i
    · rw [← powOp_fin_one]
      exact hZ.2.2 γ
  | m + 1, Z, hZ => by
    rw [longTrace_succ]
    exact longTrace_commute_generators hC m (isIntertwiner_ptraceLast hC hZ)

/-- The twisted partial trace over all factors but the first of an operator that commutes with
the action of the quantum group on the tensor power commutes with the action of the quantum
group on the module. -/
theorem longTrace_mul_map (hC : C.IsFiniteType) {m : ℕ}
    {Z : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K} (hZ : IsIntertwiner C s ρ (m + 1) Z)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    longTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) m Z * ρ u =
      ρ u * longTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) m Z := by
  obtain ⟨hE, hF, hK⟩ := longTrace_commute_generators hC m hZ
  induction u using Uq.induction_on with
  | algebraMap r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, one_mul]
  | E i => exact (hE i).eq
  | F i => exact (hF i).eq
  | K μ => exact (hK μ).eq
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  | mul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]

/-- **Schur's lemma** for an irreducible highest weight module in matrix form: a matrix that
commutes with the action of the quantum group is a scalar.  The highest weight space is a line
that the matrix preserves. -/
theorem exists_eq_smul_one_of_mul_map (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {wt : I → ℤ}
    (hρ : IsHighestWeightSum C s ρ fun _ => wt) {X : Matrix ι ι K}
    (hX : ∀ u, X * ρ u = ρ u * X) : ∃ c : K, X = c • (1 : Matrix ι ι K) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, Matrix.ext fun a => isEmptyElim a⟩
  let _ : Module (Uq K (s ^ C.index) (RootDatum.rootLattice C)) (ι → K) :=
    Module.compHom (ι → K)
      (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →+* Matrix ι ι K)
  have hsmul : ∀ (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) (x : ι → K),
      u • x = (ρ u).mulVec x := fun _ _ => rfl
  have : IsScalarTower K (Uq K (s ^ C.index) (RootDatum.rootLattice C)) (ι → K) :=
    ⟨fun c u x => by
      rw [hsmul, hsmul, map_smul]
      exact Matrix.smul_mulVec c (ρ u) x⟩
  obtain ⟨⟨z, hz0, -, hzwt, hzsing⟩, hirr⟩ := hρ.2 (Classical.arbitrary ι)
  have hzw : z ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) (ι → K) (C.weight wt) := by
    intro μ
    rw [hsmul, K_mulVec_of_mem_weightVectors (ρ := ρ) (μ := wt) hzwt μ, CartanDatum.weight_apply,
      Finsupp.sum_fintype _ _ fun i => zero_mul _]
  have hspan : Submodule.span (Uq K (s ^ C.index) (RootDatum.rootLattice C)) {z} = ⊤ := by
    rw [eq_top_iff]
    intro t _
    obtain ⟨u, hu⟩ := hirr z hz0 (fun b hb => absurd rfl hb) t fun b hb => absurd rfl hb
    rw [← hu]
    exact Submodule.smul_mem _ u (Submodule.subset_span rfl)
  have hXz : X.mulVec z ∈
      weightSpace (s ^ C.index) (RootDatum.rootLattice C) (ι → K) (C.weight wt) := by
    intro μ
    rw [hsmul, Matrix.mulVec_mulVec, ← hX, ← Matrix.mulVec_mulVec, ← hsmul, hzw μ,
      Matrix.mulVec_smul]
  rw [Uq.weightSpace_highest_eq_span hC hq hzw (fun i => hzsing i) hspan,
    Submodule.mem_span_singleton] at hXz
  obtain ⟨c, hc⟩ := hXz
  exact ⟨c, eq_smul_one_of_mul_map hρ hX hz0 hc.symm⟩

/-- **The operator of a long knot is a scalar.**  For an irreducible highest weight module `ρ`
and a matrix `c` on its tensor square that commutes with the action of the quantum group, the
partial trace over all tensor factors but the first of the operator of a braid word, twisted by
`K_{-2ρ}` on the factors that are traced out, is a scalar `J`, and the trace of the operator
twisted by `K_{-2ρ}` on all factors is `J` times the trace of `K_{-2ρ}`. -/
theorem exists_longTrace_wordOp_eq_smul_one (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {wt : I → ℤ}
    (hρ : IsHighestWeightSum C s ρ fun _ => wt) {c : Matrix (ι × ι) (ι × ι) K}
    (hE : ∀ i, c * tensorE C s ρ i = tensorE C s ρ i * c)
    (hF : ∀ i, c * tensorF C s ρ i = tensorF C s ρ i * c)
    (hK : ∀ γ, c * tensorK C s ρ γ = tensorK C s ρ γ * c) {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool)) :
    ∃ J : K,
      longTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) m
          (wordOp c w) = J • (1 : Matrix ι ι K) ∧
        (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) * wordOp c w :
            Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K).trace =
          J * (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))).trace := by
  obtain ⟨J, hJ⟩ := exists_eq_smul_one_of_mul_map hC hq hρ
    (longTrace_mul_map hC (isIntertwiner_wordOp hE hF hK w))
  refine ⟨J, hJ, ?_⟩
  rw [trace_powOp_mul, hJ, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul]

end QuantumInvariant
