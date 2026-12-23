/-
The partial trace over all tensor factors but the first of an operator on a tensor power.
-/
import Canon.Lemmas.QuantumInvariant.MarkovTrace
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPower

/-!
# The partial trace over all tensor factors but the first

An operator `Z` on the `(m + 1)`-st tensor power of a space with basis `I`, written as a matrix
indexed by the labellings of the sites `0, …, m`, has a partial trace over the last factor
(`SiteMatrix.ptraceLast`).  Tracing out the factors `m, …, 1` one after the other, each time
after multiplying by a matrix `G` on the factor that is traced out, gives an operator on the
first factor: the operator of the long knot, when `Z` is the operator of a braid whose closure
is a knot and `G` is the matrix that closes a strand.

## Main definitions

* `SiteMatrix.longTrace G m Z`: the partial trace of `(1 ⊗ G ⊗ ⋯ ⊗ G) Z` over all factors but
  the first.

## Main results

* `SiteMatrix.ptraceLast_extend_mul`, `SiteMatrix.ptraceLast_mul_extend`,
  `SiteMatrix.ptraceLast_single_last_mul`: an operator on the first factors comes out of the
  partial trace over the last factor, and an operator on the last factor moves around it.
* `SiteMatrix.ptraceLast_single_mul_comm`: if `Z` commutes with `A ⊗ B + 1 ⊗ A'`, its partial
  trace over the last factor, twisted by `G`, commutes with `A`, under the conditions on `G`,
  `B`, `A'` that hold for the generators of a quantum group and `G = K_{-2ρ}`.
* `QuantumInvariant.trace_powOp_mul`: the trace of `G ^ ⊗(m + 1) * Z` is the trace of
  `G * longTrace G m Z`.
-/

namespace SiteMatrix

variable {k I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

section PtraceLast

variable [CommRing k]

omit [DecidableEq I] in
/-- The partial trace over the last factor is additive. -/
theorem ptraceLast_add (Z Z' : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k) :
    ptraceLast (Z + Z') = ptraceLast Z + ptraceLast Z' := by
  ext b a
  simp only [ptraceLast_apply, Matrix.add_apply, Finset.sum_add_distrib]

omit [DecidableEq I] in
/-- The partial trace over the last factor of a difference. -/
theorem ptraceLast_sub (Z Z' : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k) :
    ptraceLast (Z - Z') = ptraceLast Z - ptraceLast Z' := by
  ext b a
  simp only [ptraceLast_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

omit [DecidableEq I] in
/-- The partial trace over the last factor of a finite sum. -/
theorem ptraceLast_sum {α : Type*} (s : Finset α)
    (Z : α → Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k) :
    ptraceLast (∑ j ∈ s, Z j) = ∑ j ∈ s, ptraceLast (Z j) := by
  ext b a
  simp only [ptraceLast_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- The entries of an operator on the first `m` factors times any operator. -/
theorem extend_mul_apply (A : Matrix (Fin m → I) (Fin m → I) k)
    (Z : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k) (b a : Fin (m + 1) → I) :
    (extend A * Z) b a =
      ∑ c : Fin m → I, A (Fin.init b) c * Z (Fin.snoc c (b (Fin.last m))) a := by
  rw [Matrix.mul_apply, sum_snoc]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (b (Fin.last m))]
  · rw [extend_apply, Fin.snoc_last, if_pos rfl, Fin.init_snoc]
  · intro x _ hx
    rw [extend_apply, Fin.snoc_last, if_neg (Ne.symm hx), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entries of any operator times an operator on the first `m` factors. -/
theorem mul_extend_apply (Z : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k)
    (A : Matrix (Fin m → I) (Fin m → I) k) (b a : Fin (m + 1) → I) :
    (Z * extend A) b a =
      ∑ c : Fin m → I, Z b (Fin.snoc c (a (Fin.last m))) * A c (Fin.init a) := by
  rw [Matrix.mul_apply, sum_snoc]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (a (Fin.last m))]
  · rw [extend_apply, Fin.snoc_last, if_pos rfl, Fin.init_snoc]
  · intro x _ hx
    rw [extend_apply, Fin.snoc_last, if_neg hx, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entries of an operator at the last site times any operator. -/
theorem single_last_mul_apply (B : Matrix I I k)
    (Z : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k) (b a : Fin (m + 1) → I) :
    (single (Fin.last m) B * Z) b a =
      ∑ x : I, B (b (Fin.last m)) x * Z (Fin.snoc (Fin.init b) x) a := by
  rw [Matrix.mul_apply, sum_snoc, Finset.sum_eq_single (Fin.init b)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [single_apply, Fin.snoc_last, if_pos]
    intro l hl
    induction l using Fin.lastCases with
    | last => exact absurd rfl hl
    | cast l =>
      rw [Fin.snoc_castSucc]
      rfl
  · intro c _ hc
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [single_apply, if_neg, zero_mul]
    intro h
    apply hc
    funext l
    have := h l.castSucc (Fin.castSucc_lt_last l).ne
    rw [Fin.snoc_castSucc] at this
    exact this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entries of any operator times an operator at the last site. -/
theorem mul_single_last_apply (Z : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k)
    (B : Matrix I I k) (b a : Fin (m + 1) → I) :
    (Z * single (Fin.last m) B) b a =
      ∑ x : I, Z b (Fin.snoc (Fin.init a) x) * B x (a (Fin.last m)) := by
  rw [Matrix.mul_apply, sum_snoc, Finset.sum_eq_single (Fin.init a)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [single_apply, Fin.snoc_last, if_pos]
    intro l hl
    induction l using Fin.lastCases with
    | last => exact absurd rfl hl
    | cast l =>
      rw [Fin.snoc_castSucc]
      rfl
  · intro c _ hc
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [single_apply, if_neg, mul_zero]
    intro h
    apply hc
    funext l
    have := h l.castSucc (Fin.castSucc_lt_last l).ne
    rwa [Fin.snoc_castSucc] at this
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An operator on the first `m` factors comes out of the partial trace over the last factor on
the left. -/
theorem ptraceLast_extend_mul (A : Matrix (Fin m → I) (Fin m → I) k)
    (Z : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k) :
    ptraceLast (extend A * Z) = A * ptraceLast Z := by
  ext b a
  rw [ptraceLast_apply, Matrix.mul_apply]
  simp only [extend_mul_apply, Fin.init_snoc, Fin.snoc_last, ptraceLast_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- An operator on the first `m` factors comes out of the partial trace over the last factor on
the right. -/
theorem ptraceLast_mul_extend (Z : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k)
    (A : Matrix (Fin m → I) (Fin m → I) k) :
    ptraceLast (Z * extend A) = ptraceLast Z * A := by
  ext b a
  rw [ptraceLast_apply, Matrix.mul_apply]
  simp only [mul_extend_apply, Fin.init_snoc, Fin.snoc_last, ptraceLast_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- An operator at the last site moves around the partial trace over the last factor. -/
theorem ptraceLast_single_last_mul (B : Matrix I I k)
    (Z : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k) :
    ptraceLast (single (Fin.last m) B * Z) = ptraceLast (Z * single (Fin.last m) B) := by
  ext b a
  simp only [ptraceLast_apply, single_last_mul_apply, mul_single_last_apply, Fin.init_snoc,
    Fin.snoc_last]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- An operator on the first `m` factors commutes with an operator at the last site. -/
theorem commute_extend_single_last (Y : Matrix (Fin m → I) (Fin m → I) k) (G : Matrix I I k) :
    Commute (extend Y) (single (Fin.last m) G) := by
  show extend Y * single (Fin.last m) G = single (Fin.last m) G * extend Y
  ext b a
  rw [extend_mul_single_last_apply, single_last_mul_extend_apply, mul_comm]

/-- The partial trace of `Z` over the last factor, twisted by `G`, commutes with `A` when `Z`
commutes with `A ⊗ B + 1 ⊗ A'`, `B` is invertible and commutes with `G`, and `B⁻¹ G` commutes
with `A'`. -/
theorem ptraceLast_single_mul_comm {G A' B B' : Matrix I I k}
    {A : Matrix (Fin m → I) (Fin m → I) k} {Z : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k}
    (hBB' : B * B' = 1) (hGB : B' * G * B = G) (hGA : B' * G * A' = A' * B' * G)
    (hZ : Z * (extend A * single (Fin.last m) B + single (Fin.last m) A') =
      (extend A * single (Fin.last m) B + single (Fin.last m) A') * Z) :
    ptraceLast (single (Fin.last m) G * Z) * A = A * ptraceLast (single (Fin.last m) G * Z) := by
  have hes : ∀ X : Matrix I I k,
      single (Fin.last m) X * extend A = extend A * single (Fin.last m) X :=
    fun X => (commute_extend_single_last A X).eq.symm
  have hB1 : single (Fin.last m) B * single (Fin.last m) B' =
      (1 : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k) := by
    rw [← single_mul, hBB', single_one]
  have h1 : Z * extend A =
      extend A * (single (Fin.last m) B * Z) * single (Fin.last m) B' +
        single (Fin.last m) A' * Z * single (Fin.last m) B' -
          Z * single (Fin.last m) (A' * B') := by
    have h2 : Z * extend A =
        Z * (extend A * single (Fin.last m) B) * single (Fin.last m) B' := by
      rw [mul_assoc, mul_assoc, hB1, mul_one]
    have h3 : Z * (extend A * single (Fin.last m) B) =
        (extend A * single (Fin.last m) B + single (Fin.last m) A') * Z -
          Z * single (Fin.last m) A' := by
      rw [← hZ, mul_add, add_sub_cancel_right]
    rw [h2, h3, single_mul]
    noncomm_ring
  have hes' : ∀ (X : Matrix I I k) (Y : Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k),
      single (Fin.last m) X * (extend A * Y) = extend A * (single (Fin.last m) X * Y) :=
    fun X Y => by rw [← mul_assoc, hes, mul_assoc]
  -- an operator at the last site on the right of `Z` moves around the partial trace
  have key : ∀ P Q : Matrix I I k,
      ptraceLast (single (Fin.last m) P * Z * single (Fin.last m) Q) =
        ptraceLast (single (Fin.last m) (Q * P) * Z) := by
    intro P Q
    rw [← ptraceLast_single_last_mul, ← mul_assoc, ← single_mul]
  have t1 : ptraceLast (single (Fin.last m) G *
      (extend A * (single (Fin.last m) B * Z) * single (Fin.last m) B')) =
      A * ptraceLast (single (Fin.last m) G * Z) := by
    have e1 : single (Fin.last m) G *
        (extend A * (single (Fin.last m) B * Z) * single (Fin.last m) B') =
        extend A * (single (Fin.last m) (G * B) * Z * single (Fin.last m) B') := by
      rw [single_mul]
      simp only [mul_assoc]
      rw [hes']
    rw [e1, ptraceLast_extend_mul, key, ← mul_assoc, hGB]
  have t2 : ptraceLast (single (Fin.last m) G *
      (single (Fin.last m) A' * Z * single (Fin.last m) B')) =
      ptraceLast (single (Fin.last m) (B' * G * A') * Z) := by
    have e2 : single (Fin.last m) G * (single (Fin.last m) A' * Z * single (Fin.last m) B') =
        single (Fin.last m) (G * A') * Z * single (Fin.last m) B' := by
      rw [single_mul]
      simp only [mul_assoc]
    rw [e2, key, ← mul_assoc]
  have t3 : ptraceLast (single (Fin.last m) G * (Z * single (Fin.last m) (A' * B'))) =
      ptraceLast (single (Fin.last m) (A' * B' * G) * Z) := by
    rw [← mul_assoc, key]
  rw [← ptraceLast_mul_extend, mul_assoc, h1, mul_sub, mul_add, ptraceLast_sub, ptraceLast_add,
    t1, t2, t3, hGA, add_sub_cancel_right]

end PtraceLast

section LongTrace

variable [CommRing k]

/-- The partial trace over all tensor factors but the first of an operator `Z` on the
`(m + 1)`-st tensor power, twisted by `G` on each factor that is traced out: the factors
`m, …, 1` are traced out one after the other, after multiplication by `G` at the factor. -/
def longTrace (G : Matrix I I k) :
    (m : ℕ) → Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k → Matrix I I k
  | 0, Z => Z.submatrix (fun a _ => a) (fun a _ => a)
  | m + 1, Z => longTrace G m (ptraceLast (single (Fin.last (m + 1)) G * Z))

/-- On one factor nothing is traced out. -/
theorem longTrace_zero (G : Matrix I I k) (Z : Matrix (Fin 1 → I) (Fin 1 → I) k) (a b : I) :
    longTrace G 0 Z a b = Z (fun _ => a) (fun _ => b) :=
  rfl

/-- The recursion for the partial trace over all factors but the first. -/
theorem longTrace_succ (G : Matrix I I k) (m : ℕ)
    (Z : Matrix (Fin (m + 2) → I) (Fin (m + 2) → I) k) :
    longTrace G (m + 1) Z = longTrace G m (ptraceLast (single (Fin.last (m + 1)) G * Z)) :=
  rfl

/-- The partial trace over all factors but the first of a finite sum. -/
theorem longTrace_sum (G : Matrix I I k) {α : Type*} (s : Finset α) :
    ∀ (m : ℕ) (Z : α → Matrix (Fin (m + 1) → I) (Fin (m + 1) → I) k),
      longTrace G m (∑ j ∈ s, Z j) = ∑ j ∈ s, longTrace G m (Z j)
  | 0, Z => by
    ext a b
    simp only [longTrace_zero, Matrix.sum_apply]
  | m + 1, Z => by
    simp only [longTrace_succ]
    rw [Finset.mul_sum, ptraceLast_sum, longTrace_sum G s m]

end LongTrace

end SiteMatrix

namespace QuantumInvariant

open IsLinkValue SiteMatrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tensor power of a matrix on `m + 1` factors is its tensor power on the first `m` factors
times the matrix at the last factor. -/
theorem powOp_eq_extend_mul_single {m : ℕ} (G : Matrix ι ι K) :
    (powOp G : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K) =
      extend (powOp G) * single (Fin.last m) G := by
  ext f g
  rw [extend_mul_single_last_apply, powOp_apply, powOp_apply, Fin.prod_univ_castSucc]
  rfl

/-- The trace of `G ^ ⊗(m + 1) * Z` is the trace of `G` times the partial trace of `Z` over all
factors but the first, twisted by `G`. -/
theorem trace_powOp_mul (G : Matrix ι ι K) :
    ∀ (m : ℕ) (Z : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K),
      (powOp G * Z).trace = (G * longTrace G m Z).trace
  | 0, Z => by
    have hc : ∀ f : Fin 1 → ι, (fun _ : Fin 1 => f 0) = f := fun f =>
      funext fun j => by rw [Subsingleton.elim j 0]
    change (powOp G * (Z : Matrix (Fin 1 → ι) (Fin 1 → ι) K)).trace =
      (G * longTrace G 0 (Z : Matrix (Fin 1 → ι) (Fin 1 → ι) K)).trace
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, longTrace_zero, powOp_apply]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun f => ?_
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun g => ?_
    simp only [Equiv.funUnique_apply, Fin.default_eq_zero, hc]
    exact congrArg (· * Z g f) (Fin.prod_univ_one _)
  | m + 1, Z => by
    rw [powOp_eq_extend_mul_single, Matrix.mul_assoc, trace_extend_mul, trace_powOp_mul G m,
      longTrace_succ]

end QuantumInvariant
