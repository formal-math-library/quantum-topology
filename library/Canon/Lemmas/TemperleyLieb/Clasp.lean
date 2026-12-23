import Canon.Lemmas.TemperleyLieb.GeneratorAlgebra
import Canon.Lemmas.TemperleyLieb.WenzlRecursion
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Clasps and Wenzl's recursion in the Temperley–Lieb algebras

An element of the Temperley–Lieb algebra with coefficient `1` at the identity diagram that is
annihilated by the other basis diagrams from one side absorbs multiplication from both sides, is
unique, idempotent, and differs from `1` by an element of the ideal of the generators. Any family
of elements that satisfies Wenzl's recursion consists of such elements as long as the
denominators of the recursion are invertible.

The statements are about arbitrary elements and families, so that they apply to every notion
defined on top of them.
-/

namespace TemperleyLiebB

namespace TL

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- If the basis vector of a diagram other than the identity is the unit, the ring of scalars is
trivial and every element vanishes. -/
theorem eq_zero_of_basis_eq_one {D : Diagram n n} (hD : D ≠ Diagram.id n)
    (h : basis k δ n D = 1) (x : TL k δ n) : x = 0 := by
  have h1 := congrArg (eps k δ n) h
  rw [eps_basis, if_neg hD, eps_one] at h1
  rw [← one_smul k x, ← h1, zero_smul]

/-- The basis vector of a diagram is the unit only for the identity diagram, unless everything
vanishes: a basis vector different from the unit belongs to a diagram other than the identity. -/
theorem ne_id_of_basis_ne_one {D : Diagram n n} (h : basis k δ n D ≠ 1) : D ≠ Diagram.id n := by
  rintro rfl
  exact h basis_id

/-- An element annihilated on the right by the generators is annihilated on the right by every
basis diagram other than the identity. -/
theorem mul_basis_eq_zero_of_mul_gen {P : TL k δ n} (h : ∀ i hi, P * gen k δ i hi = 0)
    {D : Diagram n n} (hD : D ≠ Diagram.id n) : P * basis k δ n D = 0 := by
  obtain ⟨i, hi, x, hx⟩ := exists_gen_mul_eq_basis (k := k) (δ := δ) hD
  rw [hx, ← mul_assoc, h i hi, zero_mul]

/-- An element annihilated on the left by the generators is annihilated on the left by every
basis diagram other than the identity. -/
theorem basis_mul_eq_zero_of_gen_mul {P : TL k δ n} (h : ∀ i hi, gen k δ i hi * P = 0)
    {D : Diagram n n} (hD : D ≠ Diagram.id n) : basis k δ n D * P = 0 := by
  obtain ⟨i, hi, x, hx⟩ := exists_mul_gen_eq_basis (k := k) (δ := δ) hD
  rw [hx, mul_assoc, h i hi, mul_zero]

/-- Every element differs from its coefficient at the identity diagram by an element of the
two-sided ideal spanned by the generators. -/
theorem sub_eps_smul_one_mem_span (x : TL k δ n) :
    x - eps k δ n x • (1 : TL k δ n) ∈
      TwoSidedIdeal.span {y : TL k δ n | ∃ i hi, y = gen k δ i hi} := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy =>
    have : x + y - eps k δ n (x + y) • (1 : TL k δ n) =
        (x - eps k δ n x • (1 : TL k δ n)) + (y - eps k δ n y • (1 : TL k δ n)) := by
      rw [map_add, add_smul]; abel
    rw [this]
    exact TwoSidedIdeal.add_mem _ hx hy
  | smul r x hx =>
    have : r • x - eps k δ n (r • x) • (1 : TL k δ n) =
        algebraMap k (TL k δ n) r * (x - eps k δ n x • (1 : TL k δ n)) := by
      rw [map_smul, smul_eq_mul, mul_smul, mul_sub, ← Algebra.smul_def, ← Algebra.smul_def]
    rw [this]
    exact TwoSidedIdeal.mul_mem_left _ _ _ hx
  | basis D =>
    by_cases hD : D = Diagram.id n
    · rw [eps_basis, if_pos hD, hD, basis_id, one_smul, sub_self]
      exact TwoSidedIdeal.zero_mem _
    · rw [eps_basis, if_neg hD, zero_smul, sub_zero]
      obtain ⟨i, hi, y, hy⟩ := exists_gen_mul_eq_basis (k := k) (δ := δ) hD
      rw [hy]
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span ⟨i, hi, rfl⟩)

section Clasp

variable {P : TL k δ n}

/-- A clasp absorbs right multiplication. -/
theorem clasp_mul (hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0) (x : TL k δ n) :
    P * x = eps k δ n x • P :=
  Absorbing.mul_eq_coord_smul (basis k δ n) (Diagram.id n) basis_id P hkill x

/-- The left-handed form of `clasp_mul`. -/
theorem mul_clasp (hkill : ∀ D, D ≠ Diagram.id n → basis k δ n D * P = 0) (x : TL k δ n) :
    x * P = eps k δ n x • P :=
  Absorbing.mul_eq_coord_smul_left (basis k δ n) (Diagram.id n) basis_id P hkill x

/-- A clasp is annihilated from the left as well by the basis diagrams other than the
identity. -/
theorem basis_mul_clasp (hP : eps k δ n P = 1)
    (hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0) {D : Diagram n n}
    (hD : D ≠ Diagram.id n) : basis k δ n D * P = 0 :=
  Absorbing.left_kill (basis k δ n) (Diagram.id n) (flip (k := k) (δ := δ) (n := n)).toLinearMap
    Diagram.flip basis_id flip_mul flip_basis (Diagram.flip_id n) Diagram.flip_flip P hP hkill D hD

/-- Two clasps are equal. -/
theorem clasp_unique (hP : eps k δ n P = 1)
    (hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0) {Q : TL k δ n}
    (hQ : eps k δ n Q = 1) (hQkill : ∀ D, D ≠ Diagram.id n → Q * basis k δ n D = 0) : Q = P :=
  Absorbing.unique (basis k δ n) (Diagram.id n) (flip (k := k) (δ := δ) (n := n)).toLinearMap
    Diagram.flip basis_id flip_mul flip_basis (Diagram.flip_id n) Diagram.flip_flip P Q hP hkill
    hQ hQkill

/-- A clasp is idempotent. -/
theorem clasp_idempotent (hP : eps k δ n P = 1)
    (hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0) : P * P = P :=
  Absorbing.idempotent (basis k δ n) (Diagram.id n) basis_id P hP hkill

/-- A clasp is fixed by the reflection. -/
theorem flip_clasp (hP : eps k δ n P = 1)
    (hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0) : flip P = P :=
  Absorbing.anti_eq_self (basis k δ n) (Diagram.id n)
    (flip (k := k) (δ := δ) (n := n)).toLinearMap Diagram.flip basis_id flip_mul flip_basis
    (Diagram.flip_id n) Diagram.flip_flip P hP hkill

/-- A clasp differs from `1` by an element of the two-sided ideal spanned by the generators. -/
theorem clasp_sub_one_mem_span (hP : eps k δ n P = 1) :
    P - 1 ∈ TwoSidedIdeal.span {y : TL k δ n | ∃ i hi, y = gen k δ i hi} := by
  have := sub_eps_smul_one_mem_span P
  rwa [hP, one_smul] at this

/-- An element annihilated on the right by every basis vector other than the unit is
annihilated by the basis vector of every diagram other than the identity (the two conditions
differ only when the ring of scalars is trivial, and then everything vanishes). -/
theorem mul_basis_eq_zero_of_ne_one
    (h : ∀ D : Diagram n n, basis k δ n D ≠ 1 → P * basis k δ n D = 0) {D : Diagram n n}
    (hD : D ≠ Diagram.id n) : P * basis k δ n D = 0 := by
  by_cases h1 : basis k δ n D = 1
  · exact eq_zero_of_basis_eq_one hD h1 _
  · exact h D h1

/-- The two descriptions of a clasp agree: coefficient `1` at the identity diagram and
annihilation on the right by the other basis vectors, or an idempotent that differs from `1` by
an element of the ideal of the generators and is annihilated by the generators on both sides. -/
theorem clasp_iff (P : TL k δ n) :
    (eps k δ n P = 1 ∧ ∀ D : Diagram n n, basis k δ n D ≠ 1 → P * basis k δ n D = 0) ↔
      (P * P = P ∧ P - 1 ∈ TwoSidedIdeal.span {x : TL k δ n | ∃ i hi, x = gen k δ i hi} ∧
        ∀ i hi, gen k δ i hi * P = 0 ∧ P * gen k δ i hi = 0) := by
  constructor
  · rintro ⟨hε, h⟩
    have hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0 :=
      fun D hD => mul_basis_eq_zero_of_ne_one h hD
    refine ⟨clasp_idempotent hε hkill, clasp_sub_one_mem_span hε, fun i hi => ⟨?_, ?_⟩⟩
    · rw [gen_eq]
      exact basis_mul_clasp hε hkill (Diagram.cupCap_ne_id i hi)
    · rw [gen_eq]
      exact hkill _ (Diagram.cupCap_ne_id i hi)
  · rintro ⟨-, h2, h3⟩
    refine ⟨?_, fun D hD =>
      mul_basis_eq_zero_of_mul_gen (fun i hi => (h3 i hi).2) (ne_id_of_basis_ne_one hD)⟩
    have h := eps_eq_zero_of_mem_span h2
    rwa [map_sub, eps_one, sub_eq_zero] at h

end Clasp

section Wenzl

variable (f : ∀ n, TL k δ n) (c : ℕ → k)

/-- The elements of a family that satisfies Wenzl's recursion differ from `1` by an element of
the two-sided ideal spanned by the generators; no invertibility is needed. -/
theorem wenzl_sub_one_mem_span (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hf : ∀ n, f (n + 2) = addStrand k δ (n + 1) (f (n + 1)) -
      c n • (addStrand k δ (n + 1) (f (n + 1)) * gen k δ n (Nat.lt_succ_self (n + 1)) *
        addStrand k δ (n + 1) (f (n + 1))))
    (m : ℕ) : f m - 1 ∈ TwoSidedIdeal.span {y : TL k δ m | ∃ i hi, y = gen k δ i hi} := by
  rw [← gens_eq]
  exact WenzlRecursion.sub_one_mem_span (addStrandHom k δ)
    (fun m => gen k δ m (Nat.lt_succ_self (m + 1))) f c hf0 hf1 hf m

/-- The elements of a family that satisfies Wenzl's recursion have coefficient `1` at the
identity diagram; no invertibility is needed. -/
theorem wenzl_eps (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hf : ∀ n, f (n + 2) = addStrand k δ (n + 1) (f (n + 1)) -
      c n • (addStrand k δ (n + 1) (f (n + 1)) * gen k δ n (Nat.lt_succ_self (n + 1)) *
        addStrand k δ (n + 1) (f (n + 1))))
    (m : ℕ) : eps k δ m (f m) = 1 := by
  have h := eps_eq_zero_of_mem_span (wenzl_sub_one_mem_span f c hf0 hf1 hf m)
  rwa [map_sub, eps_one, sub_eq_zero] at h

/-- **Wenzl's recursion.** If the coefficients of the recursion are the quotients
`Δ j / Δ (j + 1)` of consecutive values of the Chebyshev polynomials `S` at the loop value, and
`Δ 1, …, Δ (m - 1)` are invertible, then the `m`-th element is an idempotent annihilated on both
sides by every generator. -/
theorem wenzl_idempotent_and_annihilated (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hf : ∀ n, f (n + 2) = addStrand k δ (n + 1) (f (n + 1)) -
      c n • (addStrand k δ (n + 1) (f (n + 1)) * gen k δ n (Nat.lt_succ_self (n + 1)) *
        addStrand k δ (n + 1) (f (n + 1))))
    (m : ℕ)
    (hc : ∀ j : ℕ, j + 1 < m → IsUnit ((Polynomial.Chebyshev.S k ((j + 1 : ℕ) : ℤ)).eval δ) ∧
      c j * (Polynomial.Chebyshev.S k ((j + 1 : ℕ) : ℤ)).eval δ =
        (Polynomial.Chebyshev.S k (j : ℤ)).eval δ) :
    f m * f m = f m ∧ ∀ i hi, f m * gen k δ i hi = 0 ∧ gen k δ i hi * f m = 0 := by
  have key := WenzlRecursion.idempotent_and_annihilated (addStrandHom k δ)
    (fun m => gen k δ m (Nat.lt_succ_self (m + 1))) δ
    (fun j : ℕ => (Polynomial.Chebyshev.S k (j : ℤ)).eval δ) f c
    (fun n => gen_mul_self n _)
    (fun n => by
      rw [addStrandHom_apply, addStrand_gen]
      exact gen_mul_gen_mul_gen (n + 1) n _ _ (Or.inr rfl))
    (fun n x => gen_mul_addStrand_addStrand x)
    (by simp) (by simp)
    (fun n => by
      have e : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; exact rfl
      have e' : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; exact rfl
      rw [e, e', Polynomial.Chebyshev.S_add_two]
      simp)
    hf0 hf1 hf m hc
  rw [gens_eq] at key
  exact ⟨key.1, fun i hi => key.2 _ ⟨i, hi, rfl⟩⟩

end Wenzl

end TL

end TemperleyLiebB
