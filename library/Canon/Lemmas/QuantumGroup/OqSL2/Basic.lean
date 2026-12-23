import Canon.QuantumGroup.OqSL2
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

section

section

/-!
# Basic lemmas on `O_q(SL(2))`

The defining relations among the generators `a`, `b`, `c`, `d` of `QuantumGroup.OqSL2 R q`, its
universal property (`OqSL2.lift`), extensionality of algebra maps out of it and an induction
principle.
-/

namespace QuantumGroup

namespace OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- In `O_q(SL(2))`, `c a = q a c`. -/
theorem c_mul_a : (c * a : OqSL2 R q) = q • (a * c) := Presented.c_mul_a

/-- In `O_q(SL(2))`, `d b = q b d`. -/
theorem d_mul_b : (d * b : OqSL2 R q) = q • (b * d) := Presented.d_mul_b

/-- In `O_q(SL(2))`, `b a = q a b`. -/
theorem b_mul_a : (b * a : OqSL2 R q) = q • (a * b) := Presented.b_mul_a

/-- In `O_q(SL(2))`, `d c = q c d`. -/
theorem d_mul_c : (d * c : OqSL2 R q) = q • (c * d) := Presented.d_mul_c

/-- In `O_q(SL(2))`, `b c = c b`. -/
theorem b_mul_c : (b * c : OqSL2 R q) = c * b := Presented.b_mul_c

/-- In `O_q(SL(2))`, `a d - q⁻¹ b c = 1`. -/
theorem a_mul_d_sub : (a * d - q⁻¹ • (b * c) : OqSL2 R q) = 1 := Presented.a_mul_d_sub

/-- In `O_q(SL(2))`, `d a - q c b = 1`. -/
theorem d_mul_a_sub : (d * a - q • (c * b) : OqSL2 R q) = 1 := Presented.d_mul_a_sub

section lift

variable {B : Type*} [Ring B] [Algebra R B]

variable (q) in
/-- The universal property of `O_q(SL(2))`: four elements of an `R`-algebra that satisfy the
defining relations determine an algebra map out of `O_q(SL(2))`. -/
def lift (a' b' c' d' : B) (hca : c' * a' = q • (a' * c')) (hdb : d' * b' = q • (b' * d'))
    (hba : b' * a' = q • (a' * b')) (hdc : d' * c' = q • (c' * d')) (hbc : b' * c' = c' * b')
    (had : a' * d' - q⁻¹ • (b' * c') = 1) (hda : d' * a' - q • (c' * b') = 1) :
    OqSL2 R q →ₐ[R] B :=
  Presented.lift (Presented.liftFun a' b' c' d')
    (Presented.lift_rel a' b' c' d' hca hdb hba hdc hbc had hda)

variable (a' b' c' d' : B) (hca : c' * a' = q • (a' * c')) (hdb : d' * b' = q • (b' * d'))
    (hba : b' * a' = q • (a' * b')) (hdc : d' * c' = q • (c' * d')) (hbc : b' * c' = c' * b')
    (had : a' * d' - q⁻¹ • (b' * c') = 1) (hda : d' * a' - q • (c' * b') = 1)

@[simp]
theorem lift_a : lift q a' b' c' d' hca hdb hba hdc hbc had hda a = a' :=
  Presented.lift_a ..

@[simp]
theorem lift_b : lift q a' b' c' d' hca hdb hba hdc hbc had hda b = b' :=
  Presented.lift_b ..

@[simp]
theorem lift_c : lift q a' b' c' d' hca hdb hba hdc hbc had hda c = c' :=
  Presented.lift_c ..

@[simp]
theorem lift_d : lift q a' b' c' d' hca hdb hba hdc hbc had hda d = d' :=
  Presented.lift_d ..

end lift

section ext

variable {B : Type*} [Semiring B] [Algebra R B]

/-- Two algebra maps out of `O_q(SL(2))` that agree on the four generators are equal. -/
theorem algHom_ext {f g : OqSL2 R q →ₐ[R] B} (ha : f a = g a) (hb : f b = g b) (hc : f c = g c)
    (hd : f d = g d) : f = g :=
  Presented.algHom_ext ha hb hc hd

/-- Induction principle for `O_q(SL(2))`: a property that holds for scalars and the four
generators and is preserved by sums and products holds for every element. -/
theorem induction_on {P : OqSL2 R q → Prop} (x : OqSL2 R q)
    (algebraMap : ∀ r : R, P (algebraMap R (OqSL2 R q) r)) (a : P a) (b : P b) (c : P c)
    (d : P d) (add : ∀ x y, P x → P y → P (x + y)) (mul : ∀ x y, P x → P y → P (x * y)) :
    P x :=
  Presented.induction_on x algebraMap a b c d add mul

end ext

end OqSL2

end QuantumGroup


end

section

/-!
# Monomials in `O_q(SL(2))`

The commutation rules between powers of the generators of `QuantumGroup.OqSL2 R q`, the
monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ (m + 1) b ^ n`, and the formulas for the product of a
generator with such a monomial: it is a combination of at most two monomials whose coefficients
are powers of `q` or of `q⁻¹`.
-/

namespace QuantumGroup

namespace OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- In `O_q(SL(2))`, `a c = q⁻¹ c a`. -/
theorem a_mul_c : (a * c : OqSL2 R q) = q⁻¹ • (c * a) := by
  rw [c_mul_a, smul_smul, inv_mul_cancel, one_smul]

/-- In `O_q(SL(2))`, `b d = q⁻¹ d b`. -/
theorem b_mul_d : (b * d : OqSL2 R q) = q⁻¹ • (d * b) := by
  rw [d_mul_b, smul_smul, inv_mul_cancel, one_smul]

/-- In `O_q(SL(2))`, `a d = 1 + q⁻¹ c b`. -/
theorem a_mul_d : (a * d : OqSL2 R q) = 1 + q⁻¹ • (c * b) := by
  rw [← b_mul_c, ← a_mul_d_sub (q := q)]; abel

/-- In `O_q(SL(2))`, `d a = 1 + q c b`. -/
theorem d_mul_a : (d * a : OqSL2 R q) = 1 + q • (c * b) := by
  rw [← d_mul_a_sub (q := q)]; abel

/-- If `x y = u y x` for a unit scalar `u`, then `x yⁿ = uⁿ yⁿ x`. -/
theorem mul_pow_eq_smul {A : Type*} [Ring A] [Algebra R A] {x y : A} {u : Rˣ}
    (h : x * y = u • (y * x)) (n : ℕ) : x * y ^ n = u ^ n • (y ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ, ← pow_succ]

/-- In `O_q(SL(2))`, `a c ^ l = q⁻¹ ^ l c ^ l a`. -/
theorem a_mul_c_pow (l : ℕ) : (a * c ^ l : OqSL2 R q) = q⁻¹ ^ l • (c ^ l * a) :=
  mul_pow_eq_smul a_mul_c l

/-- In `O_q(SL(2))`, `d c ^ l = q ^ l c ^ l d`. -/
theorem d_mul_c_pow (l : ℕ) : (d * c ^ l : OqSL2 R q) = q ^ l • (c ^ l * d) :=
  mul_pow_eq_smul d_mul_c l

/-- In `O_q(SL(2))`, `b` commutes with the powers of `c`. -/
theorem b_mul_c_pow (l : ℕ) : (b * c ^ l : OqSL2 R q) = c ^ l * b := by
  have h : (b * c : OqSL2 R q) = (1 : Rˣ) • (c * b) := by rw [one_smul, b_mul_c]
  simpa using mul_pow_eq_smul h l

/-- In `O_q(SL(2))`, `b a ^ m = q ^ m a ^ m b`. -/
theorem b_mul_a_pow (m : ℕ) : (b * a ^ m : OqSL2 R q) = q ^ m • (a ^ m * b) :=
  mul_pow_eq_smul b_mul_a m

/-- In `O_q(SL(2))`, `b d ^ m = q⁻¹ ^ m d ^ m b`. -/
theorem b_mul_d_pow (m : ℕ) : (b * d ^ m : OqSL2 R q) = q⁻¹ ^ m • (d ^ m * b) :=
  mul_pow_eq_smul b_mul_d m

/-- If `x y = u y x` for a unit scalar `u`, then `x (yⁿ z) = uⁿ yⁿ (x z)`. -/
theorem mul_pow_mul_eq_smul {A : Type*} [Ring A] [Algebra R A] {x y : A} {u : Rˣ}
    (h : x * y = u • (y * x)) (n : ℕ) (z : A) : x * (y ^ n * z) = u ^ n • (y ^ n * (x * z)) := by
  rw [← mul_assoc, mul_pow_eq_smul h, smul_mul_assoc, mul_assoc]

/-- Left multiplication by `a` on the monomials `c ^ l a ^ m b ^ n`. -/
theorem a_mul_monomial (l m n : ℕ) :
    (a * (c ^ l * a ^ m * b ^ n) : OqSL2 R q) = q⁻¹ ^ l • (c ^ l * a ^ (m + 1) * b ^ n) := by
  rw [mul_assoc, mul_pow_mul_eq_smul a_mul_c, ← mul_assoc a, ← pow_succ', mul_assoc]

/-- Left multiplication by `a` on the monomials `c ^ l d ^ (m + 1) b ^ n`. -/
theorem a_mul_monomial_d (l m n : ℕ) :
    (a * (c ^ l * d ^ (m + 1) * b ^ n) : OqSL2 R q) =
      q⁻¹ ^ l • (c ^ l * d ^ m * b ^ n) +
        (q⁻¹ ^ l * q⁻¹ * q⁻¹ ^ m) • (c ^ (l + 1) * d ^ m * b ^ (n + 1)) := by
  have h : (a * (d ^ (m + 1) * b ^ n) : OqSL2 R q) =
      d ^ m * b ^ n + (q⁻¹ * q⁻¹ ^ m) • (c * (d ^ m * b ^ (n + 1))) := by
    rw [pow_succ', mul_assoc, ← mul_assoc a, a_mul_d, add_mul, one_mul, smul_mul_assoc,
      mul_assoc c, mul_pow_mul_eq_smul b_mul_d, mul_smul_comm, smul_smul,
      ← pow_succ' (b : OqSL2 R q)]
  rw [mul_assoc, mul_pow_mul_eq_smul a_mul_c, h, mul_add, smul_add, mul_smul_comm, smul_smul,
    ← mul_assoc (c ^ l) c, ← pow_succ, mul_assoc, mul_assoc, mul_assoc]

/-- Left multiplication by `b` on the monomials `c ^ l a ^ m b ^ n`. -/
theorem b_mul_monomial (l m n : ℕ) :
    (b * (c ^ l * a ^ m * b ^ n) : OqSL2 R q) = q ^ m • (c ^ l * a ^ m * b ^ (n + 1)) := by
  have h : (b * c : OqSL2 R q) = (1 : Rˣ) • (c * b) := by rw [one_smul, b_mul_c]
  rw [mul_assoc, mul_pow_mul_eq_smul h, one_pow, one_smul, mul_pow_mul_eq_smul b_mul_a,
    mul_smul_comm, ← pow_succ', mul_assoc]

/-- Left multiplication by `b` on the monomials `c ^ l d ^ m b ^ n`. -/
theorem b_mul_monomial_d (l m n : ℕ) :
    (b * (c ^ l * d ^ m * b ^ n) : OqSL2 R q) = q⁻¹ ^ m • (c ^ l * d ^ m * b ^ (n + 1)) := by
  have h : (b * c : OqSL2 R q) = (1 : Rˣ) • (c * b) := by rw [one_smul, b_mul_c]
  rw [mul_assoc, mul_pow_mul_eq_smul h, one_pow, one_smul, mul_pow_mul_eq_smul b_mul_d,
    mul_smul_comm, ← pow_succ', mul_assoc]

/-- Left multiplication by `c` on the monomials `c ^ l x`. -/
theorem c_mul_monomial (l : ℕ) (x : OqSL2 R q) : c * (c ^ l * x) = c ^ (l + 1) * x := by
  rw [← mul_assoc, ← pow_succ']

/-- Left multiplication by `d` on the monomials `c ^ l b ^ n`. -/
theorem d_mul_monomial_zero (l n : ℕ) :
    (d * (c ^ l * a ^ 0 * b ^ n) : OqSL2 R q) = q ^ l • (c ^ l * d ^ 1 * b ^ n) := by
  rw [pow_zero, mul_one, pow_one, mul_pow_mul_eq_smul d_mul_c, mul_assoc]

/-- Left multiplication by `d` on the monomials `c ^ l a ^ (m + 1) b ^ n`. -/
theorem d_mul_monomial (l m n : ℕ) :
    (d * (c ^ l * a ^ (m + 1) * b ^ n) : OqSL2 R q) =
      q ^ l • (c ^ l * a ^ m * b ^ n) +
        (q ^ l * q * q ^ m) • (c ^ (l + 1) * a ^ m * b ^ (n + 1)) := by
  have h : (d * (a ^ (m + 1) * b ^ n) : OqSL2 R q) =
      a ^ m * b ^ n + (q * q ^ m) • (c * (a ^ m * b ^ (n + 1))) := by
    rw [pow_succ', mul_assoc, ← mul_assoc d, d_mul_a, add_mul, one_mul, smul_mul_assoc,
      mul_assoc c, mul_pow_mul_eq_smul b_mul_a, mul_smul_comm, smul_smul,
      ← pow_succ' (b : OqSL2 R q)]
  rw [mul_assoc, mul_pow_mul_eq_smul d_mul_c, h, mul_add, smul_add, mul_smul_comm, smul_smul,
    ← mul_assoc (c ^ l) c, ← pow_succ, mul_assoc, mul_assoc, mul_assoc]

/-- Left multiplication by `d` on the monomials `c ^ l d ^ m b ^ n`. -/
theorem d_mul_monomial_d (l m n : ℕ) :
    (d * (c ^ l * d ^ m * b ^ n) : OqSL2 R q) = q ^ l • (c ^ l * d ^ (m + 1) * b ^ n) := by
  rw [mul_assoc, mul_pow_mul_eq_smul d_mul_c, ← mul_assoc d, ← pow_succ', mul_assoc]

variable (R q) in
/-- The monomial `c ^ l a ^ m b ^ n` of `O_q(SL(2))`, for `(l, m, n) : ℕ × ℕ × ℕ`. -/
def monA (p : ℕ × ℕ × ℕ) : OqSL2 R q := c ^ p.1 * a ^ p.2.1 * b ^ p.2.2

variable (R q) in
/-- The monomial `c ^ l d ^ (m + 1) b ^ n` of `O_q(SL(2))`, for `(l, m, n) : ℕ × ℕ × ℕ`. -/
def monD (p : ℕ × ℕ × ℕ) : OqSL2 R q := c ^ p.1 * d ^ (p.2.1 + 1) * b ^ p.2.2

variable (R q) in
/-- The family of the monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ (m + 1) b ^ n`. -/
def monomial : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) → OqSL2 R q := Sum.elim (monA R q) (monD R q)

section span

variable (M : AddSubmonoid (OqSL2 R q))

/-- An additive submonoid stable under multiplication by a scalar is stable under multiplication
by its powers. -/
theorem pow_smul_mem {u : Rˣ} (hu : ∀ x ∈ M, u • x ∈ M) (k : ℕ) {x : OqSL2 R q} (hx : x ∈ M) :
    u ^ k • x ∈ M := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', mul_smul]; exact hu _ ih

variable (hq : ∀ x ∈ M, q • x ∈ M) (hq' : ∀ x ∈ M, q⁻¹ • x ∈ M)
  (hmon : ∀ i, monomial R q i ∈ M)

include hq' hmon in
/-- The product of `a` with a monomial is a combination of monomials with coefficients powers
of `q⁻¹`. -/
theorem a_mul_monomial_mem (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) : a * monomial R q i ∈ M := by
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩
  · change a * (c ^ l * a ^ m * b ^ n) ∈ M
    rw [a_mul_monomial]
    exact pow_smul_mem M hq' l (hmon (Sum.inl (l, m + 1, n)))
  · change a * (c ^ l * d ^ (m + 1) * b ^ n) ∈ M
    rw [a_mul_monomial_d, mul_smul, mul_smul]
    cases m with
    | zero =>
      have e : ∀ l n : ℕ, (c ^ l * d ^ 0 * b ^ n : OqSL2 R q) = monomial R q (Sum.inl (l, 0, n)) :=
        fun l n => by simp [monomial, monA]
      rw [e, e]
      exact M.add_mem (pow_smul_mem M hq' l (hmon (Sum.inl (l, 0, n))))
        (pow_smul_mem M hq' l (hq' _ (pow_smul_mem M hq' 0 (hmon (Sum.inl (l + 1, 0, n + 1))))))
    | succ m =>
      exact M.add_mem (pow_smul_mem M hq' l (hmon (Sum.inr (l, m, n))))
        (pow_smul_mem M hq' l (hq' _ (pow_smul_mem M hq' (m + 1)
          (hmon (Sum.inr (l + 1, m, n + 1))))))

include hq hq' hmon in
/-- The product of `b` with a monomial is a multiple of a monomial by a power of `q` or of
`q⁻¹`. -/
theorem b_mul_monomial_mem (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) : b * monomial R q i ∈ M := by
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩
  · change b * (c ^ l * a ^ m * b ^ n) ∈ M
    rw [b_mul_monomial]
    exact pow_smul_mem M hq m (hmon (Sum.inl (l, m, n + 1)))
  · change b * (c ^ l * d ^ (m + 1) * b ^ n) ∈ M
    rw [b_mul_monomial_d]
    exact pow_smul_mem M hq' (m + 1) (hmon (Sum.inr (l, m, n + 1)))

include hmon in
/-- The product of `c` with a monomial is a monomial. -/
theorem c_mul_monomial_mem (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) : c * monomial R q i ∈ M := by
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩
  · change c * (c ^ l * a ^ m * b ^ n) ∈ M
    rw [mul_assoc, c_mul_monomial, ← mul_assoc]
    exact hmon (Sum.inl (l + 1, m, n))
  · change c * (c ^ l * d ^ (m + 1) * b ^ n) ∈ M
    rw [mul_assoc, c_mul_monomial, ← mul_assoc]
    exact hmon (Sum.inr (l + 1, m, n))

include hq hmon in
/-- The product of `d` with a monomial is a combination of monomials with coefficients powers
of `q`. -/
theorem d_mul_monomial_mem (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) : d * monomial R q i ∈ M := by
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩
  · change d * (c ^ l * a ^ m * b ^ n) ∈ M
    cases m with
    | zero =>
      rw [d_mul_monomial_zero]
      exact pow_smul_mem M hq l (hmon (Sum.inr (l, 0, n)))
    | succ m =>
      rw [d_mul_monomial, mul_smul, mul_smul]
      exact M.add_mem (pow_smul_mem M hq l (hmon (Sum.inl (l, m, n))))
        (pow_smul_mem M hq l (hq _ (pow_smul_mem M hq m (hmon (Sum.inl (l + 1, m, n + 1))))))
  · change d * (c ^ l * d ^ (m + 1) * b ^ n) ∈ M
    rw [d_mul_monomial_d]
    exact pow_smul_mem M hq l (hmon (Sum.inr (l, m + 1, n)))

end span

/-! ### Kashiwara's basis: products and words in the generators -/

/-- The monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ (m + 1) b ^ n` are the elements of
Kashiwara's basis. -/
theorem monomial_mem_kashiwaraBasis (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :
    monomial R q i ∈ kashiwaraBasis R q := by
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩
  · exact Or.inl ⟨l, m, n, rfl⟩
  · exact Or.inr ⟨l, m + 1, n, Nat.le_add_left 1 m, rfl⟩

/-- Every element of Kashiwara's basis is one of the monomials. -/
theorem exists_monomial_eq_of_mem_kashiwaraBasis {x : OqSL2 R q} (hx : x ∈ kashiwaraBasis R q) :
    ∃ i, monomial R q i = x := by
  rcases hx with ⟨l, m, n, rfl⟩ | ⟨l, m, n, hm, rfl⟩
  · exact ⟨Sum.inl (l, m, n), rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact ⟨Sum.inr (l, k, n), rfl⟩

section positivity

variable (S : Subsemiring R) (hq : (q : R) ∈ S) (hq' : ((q⁻¹ : Rˣ) : R) ∈ S)

include hq hq' in
/-- Left multiplication by a generator preserves the combinations of elements of Kashiwara's
basis with coefficients in a subsemiring containing `q` and `q⁻¹`. -/
theorem generator_mul_mem_span_kashiwaraBasis {z : OqSL2 R q}
    (hz : z ∈ Submodule.span S (kashiwaraBasis R q)) :
    a * z ∈ Submodule.span S (kashiwaraBasis R q) ∧ b * z ∈ Submodule.span S (kashiwaraBasis R q) ∧
      c * z ∈ Submodule.span S (kashiwaraBasis R q) ∧
      d * z ∈ Submodule.span S (kashiwaraBasis R q) := by
  set M : AddSubmonoid (OqSL2 R q) := (Submodule.span S (kashiwaraBasis R q)).toAddSubmonoid
    with hM
  have hqM : ∀ x ∈ M, q • x ∈ M := fun x hx =>
    (Submodule.span S (kashiwaraBasis R q)).smul_mem (⟨(q : R), hq⟩ : S) hx
  have hqM' : ∀ x ∈ M, q⁻¹ • x ∈ M := fun x hx =>
    (Submodule.span S (kashiwaraBasis R q)).smul_mem (⟨((q⁻¹ : Rˣ) : R), hq'⟩ : S) hx
  have hmon : ∀ i, monomial R q i ∈ M := fun i =>
    Submodule.subset_span (monomial_mem_kashiwaraBasis i)
  have key : ∀ g : OqSL2 R q, (∀ i, g * monomial R q i ∈ M) →
      g * z ∈ Submodule.span S (kashiwaraBasis R q) := by
    intro g hg
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := exists_monomial_eq_of_mem_kashiwaraBasis hx
      exact hg i
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul s x _ hx =>
      rw [show g * s • x = s • (g * x) from mul_smul_comm (s : R) g x]
      exact Submodule.smul_mem _ s hx
  exact ⟨key a (a_mul_monomial_mem M hqM' hmon), key b (b_mul_monomial_mem M hqM hqM' hmon),
    key c (c_mul_monomial_mem M hmon), key d (d_mul_monomial_mem M hqM hmon)⟩

include hq hq' in
/-- **Positivity of Kashiwara's basis for the product.**  The product of two elements of
Kashiwara's basis of `O_q(SL(2))` is a combination of elements of the basis with coefficients
in any subsemiring containing `q` and `q⁻¹`, for instance the Laurent polynomials in `q` with
natural coefficients. -/
theorem mul_mem_span_kashiwaraBasis {x y : OqSL2 R q} (hx : x ∈ kashiwaraBasis R q)
    (hy : y ∈ Submodule.span S (kashiwaraBasis R q)) :
    x * y ∈ Submodule.span S (kashiwaraBasis R q) := by
  have hpow : ∀ g : OqSL2 R q, (∀ z ∈ Submodule.span S (kashiwaraBasis R q),
      g * z ∈ Submodule.span S (kashiwaraBasis R q)) → ∀ (k : ℕ),
      ∀ z ∈ Submodule.span S (kashiwaraBasis R q),
      g ^ k * z ∈ Submodule.span S (kashiwaraBasis R q) := by
    intro g hg k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih => intro z hz; rw [pow_succ, mul_assoc]; exact ih _ (hg z hz)
  have ha := hpow a fun z hz => (generator_mul_mem_span_kashiwaraBasis S hq hq' hz).1
  have hb := hpow b fun z hz => (generator_mul_mem_span_kashiwaraBasis S hq hq' hz).2.1
  have hc := hpow c fun z hz => (generator_mul_mem_span_kashiwaraBasis S hq hq' hz).2.2.1
  have hd := hpow d fun z hz => (generator_mul_mem_span_kashiwaraBasis S hq hq' hz).2.2.2
  rcases hx with ⟨l, m, n, rfl⟩ | ⟨l, m, n, -, rfl⟩
  · rw [mul_assoc, mul_assoc]
    exact hc l _ (ha m _ (hb n _ hy))
  · rw [mul_assoc, mul_assoc]
    exact hc l _ (hd m _ (hb n _ hy))

end positivity

/-! ### Words in the generators indexed by sequences of signs -/

/-- The generator of `O_q(SL(2))` attached to a pair of signs: `a`, `b`, `c`, `d` for the pairs
`(1, 1)`, `(1, -1)`, `(-1, 1)`, `(-1, -1)`; the sign `1` stands for the first row or column. -/
def signGen (s t : ℤˣ) : OqSL2 R q := gen (if s = 1 then 0 else 1) (if t = 1 then 0 else 1)

theorem signGen_one_one : (signGen 1 1 : OqSL2 R q) = a := rfl

theorem signGen_one_neg_one : (signGen 1 (-1) : OqSL2 R q) = b := rfl

theorem signGen_neg_one_one : (signGen (-1) 1 : OqSL2 R q) = c := rfl

theorem signGen_neg_one_neg_one : (signGen (-1) (-1) : OqSL2 R q) = d := rfl

/-- The word in the generators attached to two sequences of signs of the same length: the
product of the generators `signGen (η j) (μ j)`, the factors with larger index first. -/
def signWord {n : ℕ} (η μ : Fin n → ℤˣ) : OqSL2 R q :=
  (List.ofFn fun j => (signGen (η j) (μ j) : OqSL2 R q)).reverse.prod

theorem signWord_zero (η μ : Fin 0 → ℤˣ) : (signWord η μ : OqSL2 R q) = 1 := by
  simp [signWord]

theorem signWord_succ {n : ℕ} (η μ : Fin (n + 1) → ℤˣ) :
    (signWord η μ : OqSL2 R q) =
      signGen (η (Fin.last n)) (μ (Fin.last n)) *
        signWord (fun j => η j.castSucc) fun j => μ j.castSucc := by
  rw [signWord, List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.prod_cons]
  rfl

/-- The generator attached to a pair of signs, by cases. -/
theorem signGen_eq_ite (s t : ℤˣ) :
    (signGen s t : OqSL2 R q) =
      if s = 1 then (if t = 1 then a else b) else if t = 1 then c else d := by
  unfold signGen
  split_ifs <;> rfl

/-- The word attached to two sequences of signs as a product of generators chosen by cases. -/
theorem signWord_eq_prod_ite {n : ℕ} (η μ : Fin n → ℤˣ) :
    (signWord η μ : OqSL2 R q) =
      (List.ofFn fun j => if η j = 1 then (if μ j = 1 then (a : OqSL2 R q) else b)
        else if μ j = 1 then c else d).reverse.prod := by
  simp only [signWord, signGen_eq_ite]

/-- A unit of `ℤ` that is at least `1` is `1`. -/
theorem units_eq_one_of_one_le {x : ℤˣ} (h : 1 ≤ x) : x = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl
  · rfl
  · exact absurd h (by decide)

/-- A unit of `ℤ` that is at most `-1` is `-1`. -/
theorem units_eq_neg_one_of_le_neg_one {x : ℤˣ} (h : x ≤ -1) : x = -1 := by
  rcases Int.units_eq_one_or x with rfl | rfl
  · exact absurd h (by decide)
  · rfl

/-- The words of a decreasing sequence `η` and an increasing sequence `μ` of signs, with the
refinements used in the induction: if all `η j` are `1` the word is `a ^ m b ^ k`, if all `μ j`
are `-1` it is `d ^ m b ^ k`, and in both cases together it is a power of `b`. -/
theorem signWord_mem_kashiwaraBasis_aux :
    ∀ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η → Monotone μ →
      (signWord η μ : OqSL2 R q) ∈ kashiwaraBasis R q ∧
      ((∀ j, η j = 1) → ∃ m k : ℕ, (signWord η μ : OqSL2 R q) = a ^ m * b ^ k) ∧
      ((∀ j, μ j = -1) → ∃ m k : ℕ, (signWord η μ : OqSL2 R q) = d ^ m * b ^ k) ∧
      ((∀ j, η j = 1) → (∀ j, μ j = -1) → ∃ k : ℕ, (signWord η μ : OqSL2 R q) = b ^ k) := by
  intro n
  induction n with
  | zero =>
    intro η μ _ _
    rw [signWord_zero]
    exact ⟨Or.inl ⟨0, 0, 0, by simp⟩, fun _ => ⟨0, 0, by simp⟩, fun _ => ⟨0, 0, by simp⟩,
      fun _ _ => ⟨0, by simp⟩⟩
  | succ n ih =>
    intro η μ hη hμ
    have hη' : Antitone fun j : Fin n => η j.castSucc := fun i j hij =>
      hη (Fin.castSucc_le_castSucc_iff.2 hij)
    have hμ' : Monotone fun j : Fin n => μ j.castSucc := fun i j hij =>
      hμ (Fin.castSucc_le_castSucc_iff.2 hij)
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih _ _ hη' hμ'
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    rw [signWord_succ]
    rcases Int.units_eq_one_or (η (Fin.last n)) with he | he <;>
      rcases Int.units_eq_one_or (μ (Fin.last n)) with hf | hf
    · -- the top generator is `a`
      have h1 : ∀ j : Fin n, η j.castSucc = 1 := fun j =>
        units_eq_one_of_one_le (he ▸ hη (Fin.le_last _))
      obtain ⟨m, k, e⟩ := ih2 h1
      rw [he, hf, e, signGen_one_one, ← mul_assoc, ← pow_succ']
      exact ⟨Or.inl ⟨0, m + 1, k, by simp⟩, fun _ => ⟨m + 1, k, rfl⟩,
        fun h => absurd ((h (Fin.last n)).symm.trans hf).symm hne,
        fun _ h => absurd ((h (Fin.last n)).symm.trans hf).symm hne⟩
    · -- the top generator is `b`
      have h1 : ∀ j : Fin n, η j.castSucc = 1 := fun j =>
        units_eq_one_of_one_le (he ▸ hη (Fin.le_last _))
      have h2 : ∀ j : Fin n, μ j.castSucc = -1 := fun j =>
        units_eq_neg_one_of_le_neg_one (hf ▸ hμ (Fin.le_last _))
      obtain ⟨k, e⟩ := ih4 h1 h2
      rw [he, hf, e, signGen_one_neg_one, ← pow_succ']
      exact ⟨Or.inl ⟨0, 0, k + 1, by simp⟩, fun _ => ⟨0, k + 1, by simp⟩,
        fun _ => ⟨0, k + 1, by simp⟩, fun _ _ => ⟨k + 1, rfl⟩⟩
    · -- the top generator is `c`
      rw [he, hf, signGen_neg_one_one]
      refine ⟨?_, fun h => absurd ((h (Fin.last n)).symm.trans he) hne,
        fun h => absurd ((h (Fin.last n)).symm.trans hf).symm hne,
        fun h => absurd ((h (Fin.last n)).symm.trans he) hne⟩
      rcases ih1 with ⟨l, m, k, e⟩ | ⟨l, m, k, hm, e⟩
      · exact Or.inl ⟨l + 1, m, k, by rw [e, pow_succ', mul_assoc, mul_assoc, mul_assoc]⟩
      · exact Or.inr ⟨l + 1, m, k, hm, by rw [e, pow_succ', mul_assoc, mul_assoc, mul_assoc]⟩
    · -- the top generator is `d`
      have h2 : ∀ j : Fin n, μ j.castSucc = -1 := fun j =>
        units_eq_neg_one_of_le_neg_one (hf ▸ hμ (Fin.le_last _))
      obtain ⟨m, k, e⟩ := ih3 h2
      rw [he, hf, e, signGen_neg_one_neg_one, ← mul_assoc, ← pow_succ']
      exact ⟨Or.inr ⟨0, m + 1, k, Nat.le_add_left 1 m, by simp⟩,
        fun h => absurd ((h (Fin.last n)).symm.trans he) hne, fun _ => ⟨m + 1, k, rfl⟩,
        fun h => absurd ((h (Fin.last n)).symm.trans he) hne⟩

/-- The word of a decreasing sequence and an increasing sequence of signs is an element of
Kashiwara's basis. -/
theorem signWord_mem_kashiwaraBasis {n : ℕ} {η μ : Fin n → ℤˣ} (hη : Antitone η)
    (hμ : Monotone μ) : (signWord η μ : OqSL2 R q) ∈ kashiwaraBasis R q :=
  (signWord_mem_kashiwaraBasis_aux n η μ hη hμ).1

/-- The decreasing sequence of signs of length `n` with `1` at the indices below `p` and `-1`
from `p` on. -/
def signsBelow (n p : ℕ) (j : Fin n) : ℤˣ := if (j : ℕ) < p then 1 else -1

theorem antitone_signsBelow (n p : ℕ) : Antitone (signsBelow n p) := by
  intro i j hij
  simp only [signsBelow]
  by_cases hj : (j : ℕ) < p
  · rw [if_pos hj, if_pos (lt_of_le_of_lt (Fin.le_def.1 hij) hj)]
  · rw [if_neg hj]
    split_ifs
    · decide
    · exact le_rfl

theorem monotone_neg_signsBelow (n s : ℕ) : Monotone fun j => -signsBelow n s j := by
  intro i j hij
  simp only [signsBelow]
  by_cases hj : (j : ℕ) < s
  · rw [if_pos hj, if_pos (lt_of_le_of_lt (Fin.le_def.1 hij) hj)]
  · rw [if_neg hj]
    split_ifs
    · decide
    · exact le_rfl

/-- The word of the sequences of length `n` with `1` on the left below `p` and `-1` on the right
below `s`: it is `c ^ (n - p) a ^ (p - s) b ^ s` when `s ≤ p ≤ n` and
`c ^ (n - s) d ^ (s - p) b ^ p` when `p ≤ s ≤ n`; the formula holds for all `n`, `p`, `s`. -/
theorem signWord_signsBelow (n p s : ℕ) :
    (signWord (signsBelow n p) (fun j => -signsBelow n s j) : OqSL2 R q) =
      c ^ (n - max p s) * a ^ (min n p - min n s) * d ^ (min n s - min n p) *
        b ^ min n (min p s) := by
  induction n with
  | zero => simp [signWord_zero]
  | succ n ih =>
    rw [signWord_succ]
    have e1 : (fun j : Fin n => signsBelow (n + 1) p j.castSucc) = signsBelow n p := rfl
    have e2 : (fun j : Fin n => -signsBelow (n + 1) s j.castSucc) = fun j => -signsBelow n s j :=
      rfl
    rw [e1, e2, ih]
    simp only [signsBelow, Fin.val_last]
    by_cases hp : n < p <;> by_cases hs : n < s
    · -- the top generator is `b`
      rw [if_pos hp, if_pos hs, signGen_one_neg_one]
      have h1 : n - max p s = 0 := by omega
      have h2 : n + 1 - max p s = 0 := by omega
      have h3 : min n p - min n s = 0 := by omega
      have h4 : min (n + 1) p - min (n + 1) s = 0 := by omega
      have h5 : min n s - min n p = 0 := by omega
      have h6 : min (n + 1) s - min (n + 1) p = 0 := by omega
      have h7 : min n (min p s) = n := by omega
      have h8 : min (n + 1) (min p s) = n + 1 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      simp [pow_succ']
    · -- the top generator is `a`
      rw [if_pos hp, if_neg hs, neg_neg, signGen_one_one]
      have h1 : n - max p s = 0 := by omega
      have h2 : n + 1 - max p s = 0 := by omega
      have h4 : min (n + 1) p - min (n + 1) s = (min n p - min n s) + 1 := by omega
      have h5 : min n s - min n p = 0 := by omega
      have h6 : min (n + 1) s - min (n + 1) p = 0 := by omega
      have h8 : min (n + 1) (min p s) = min n (min p s) := by omega
      rw [h1, h2, h4, h5, h6, h8]
      simp [pow_succ', mul_assoc]
    · -- the top generator is `d`
      rw [if_neg hp, if_pos hs, signGen_neg_one_neg_one]
      have h1 : n - max p s = 0 := by omega
      have h2 : n + 1 - max p s = 0 := by omega
      have h3 : min n p - min n s = 0 := by omega
      have h4 : min (n + 1) p - min (n + 1) s = 0 := by omega
      have h6 : min (n + 1) s - min (n + 1) p = (min n s - min n p) + 1 := by omega
      have h8 : min (n + 1) (min p s) = min n (min p s) := by omega
      rw [h1, h2, h3, h4, h6, h8]
      simp [pow_succ', mul_assoc]
    · -- the top generator is `c`
      rw [if_neg hp, if_neg hs, neg_neg, signGen_neg_one_one]
      have h2 : n + 1 - max p s = (n - max p s) + 1 := by omega
      have h4 : min (n + 1) p - min (n + 1) s = min n p - min n s := by omega
      have h6 : min (n + 1) s - min (n + 1) p = min n s - min n p := by omega
      have h8 : min (n + 1) (min p s) = min n (min p s) := by omega
      rw [h2, h4, h6, h8]
      simp [pow_succ', mul_assoc]

/-- Every element of Kashiwara's basis is the word of a decreasing sequence and an increasing
sequence of signs. -/
theorem exists_signWord_eq_of_mem_kashiwaraBasis {x : OqSL2 R q} (hx : x ∈ kashiwaraBasis R q) :
    ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧ (signWord η μ : OqSL2 R q) = x := by
  rcases hx with ⟨l, m, k, rfl⟩ | ⟨l, m, k, -, rfl⟩
  · refine ⟨k + m + l, signsBelow _ (k + m), fun j => -signsBelow _ k j, antitone_signsBelow _ _,
      monotone_neg_signsBelow _ _, ?_⟩
    rw [signWord_signsBelow]
    have h1 : k + m + l - max (k + m) k = l := by omega
    have h2 : min (k + m + l) (k + m) - min (k + m + l) k = m := by omega
    have h3 : min (k + m + l) k - min (k + m + l) (k + m) = 0 := by omega
    have h4 : min (k + m + l) (min (k + m) k) = k := by omega
    rw [h1, h2, h3, h4, pow_zero, mul_one]
  · refine ⟨k + m + l, signsBelow _ k, fun j => -signsBelow _ (k + m) j, antitone_signsBelow _ _,
      monotone_neg_signsBelow _ _, ?_⟩
    rw [signWord_signsBelow]
    have h1 : k + m + l - max k (k + m) = l := by omega
    have h2 : min (k + m + l) k - min (k + m + l) (k + m) = 0 := by omega
    have h3 : min (k + m + l) (k + m) - min (k + m + l) k = m := by omega
    have h4 : min (k + m + l) (min k (k + m)) = k := by omega
    rw [h1, h2, h3, h4, pow_zero, mul_one]

end OqSL2

end QuantumGroup


end



end

section

section

/-!
# A representation of `O_q(SL(2))` by weighted shifts

`O_q(SL(2))` acts on the free module with basis `e (i, j, k)`, `(i, j, k) ∈ ℤ × ℕ × ℕ`, through
the quantum Gauss decomposition `a = x`, `b = x u`, `c = v x`, `d = v x u + x⁻¹`, where
`x e (i, j, k) = e (i + 1, j, k)`, `u e (i, j, k) = q ^ i e (i, j + 1, k)` and
`v e (i, j, k) = q ^ i e (i, j, k + 1)`. The monomials `c ^ l a ^ m b ^ n` send `e (0, 0, 0)` to
unit multiples of distinct basis vectors, which is the source of their linear independence.
-/

namespace QuantumGroup

namespace OqSL2

namespace Model

open Finsupp

variable {R : Type*} [CommRing R] (q : Rˣ) {ι : Type*}

/-- The weighted shift `e p ↦ q ^ (n p) e (f p)` on the free module with basis `e p`. -/
noncomputable def opT (f : ι → ι) (n : ι → ℤ) : Module.End R (ι →₀ R) :=
  Finsupp.linearCombination R (fun p => Finsupp.single (f p) ((q ^ n p : Rˣ) : R))

/-- The value of a weighted shift on a multiple of a basis vector. -/
theorem opT_single (f : ι → ι) (n : ι → ℤ) (p : ι) (r : R) :
    opT q f n (single p r) = single (f p) (r * ((q ^ n p : Rˣ) : R)) := by
  simp [opT, linearCombination_single]

/-- The composite of two weighted shifts is a weighted shift. -/
theorem opT_mul (f g : ι → ι) (n m : ι → ℤ) :
    opT q f n * opT q g m = opT (R := R) q (f ∘ g) (fun p => m p + n (g p)) := by
  apply Finsupp.lhom_ext
  intro p r
  simp [Module.End.mul_apply, opT_single, zpow_add, mul_assoc]

/-- The weighted shift with trivial shift and weight is the identity. -/
theorem opT_id : opT (R := R) q (id : ι → ι) (fun _ => 0) = 1 := by
  apply Finsupp.lhom_ext
  intro p r
  simp [opT_single]

/-- Multiplying a weighted shift by a power of `q` adds to the weight. -/
theorem zpow_smul_opT (f : ι → ι) (n : ι → ℤ) (k : ℤ) :
    (q ^ k : Rˣ) • opT q f n = opT (R := R) q f (fun p => n p + k) := by
  apply Finsupp.lhom_ext
  intro p r
  simp [opT_single, Units.smul_def, zpow_add, mul_comm, mul_left_comm]

/-- Multiplying a weighted shift by `q` raises the weight by one. -/
theorem unit_smul_opT (f : ι → ι) (n : ι → ℤ) :
    q • opT q f n = opT (R := R) q f (fun p => n p + 1) := by
  simpa using zpow_smul_opT (R := R) q f n 1

/-- Multiplying a weighted shift by `q⁻¹` lowers the weight by one. -/
theorem inv_smul_opT (f : ι → ι) (n : ι → ℤ) :
    q⁻¹ • opT q f n = opT (R := R) q f (fun p => n p - 1) := by
  simpa [sub_eq_add_neg] using zpow_smul_opT (R := R) q f n (-1)

/-- Weighted shifts with pointwise equal data are equal. -/
theorem opT_congr {f f' : ι → ι} {n n' : ι → ℤ} (hf : ∀ p, f p = f' p) (hn : ∀ p, n p = n' p) :
    opT (R := R) q f n = opT q f' n' := by
  rw [funext hf, funext hn]

/-- A power of a weighted shift sends a unit multiple of a basis vector to a unit multiple of
a basis vector. -/
theorem opT_pow_single (f : ι → ι) (n : ι → ℤ) (m : ℕ) (p : ι) (u : Rˣ) :
    ∃ v : Rˣ, (opT q f n ^ m) (single p (u : R)) = single (f^[m] p) (v : R) := by
  induction m generalizing p u with
  | zero => exact ⟨u, by simp⟩
  | succ m ih =>
    obtain ⟨v, hv⟩ := ih (f p) (u * q ^ n p)
    refine ⟨v, ?_⟩
    rw [pow_succ, Module.End.mul_apply, opT_single, Function.iterate_succ_apply, ← hv]
    simp

/-- A weighted shift maps the vectors supported on `s` to vectors supported on `t` when its
shift maps `s` into `t`. -/
theorem opT_mem_supported (f : ι → ι) (n : ι → ℤ) {s t : Set ι} (h : ∀ p ∈ s, f p ∈ t)
    {x : ι →₀ R} (hx : x ∈ supported R R s) : opT q f n x ∈ supported R R t := by
  rw [opT, linearCombination_apply]
  refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
  exact single_mem_supported R _ (h p (hx hp))

/-- The index set `ℤ × ℕ × ℕ` of the basis of the representation space. -/
abbrev Idx : Type := ℤ × ℕ × ℕ

/-- The translation of the index set by `(x, y, z)`. -/
def sh (x : ℤ) (y z : ℕ) : Idx → Idx := fun p => (p.1 + x, p.2.1 + y, p.2.2 + z)

/-- Iterating a translation of the index set. -/
theorem sh_iterate (x : ℤ) (y z m : ℕ) (p : Idx) :
    (sh x y z)^[m] p = (p.1 + m * x, p.2.1 + m * y, p.2.2 + m * z) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [sh, Prod.mk.injEq]
    push_cast
    refine ⟨by ring, by ring, by ring⟩

/-- The degree `i - j - k` of the basis vector `e (i, j, k)`. -/
def deg (p : Idx) : ℤ := p.1 - p.2.1 - p.2.2

/-- A translation of the index set shifts the degree by a constant. -/
theorem deg_sh (x : ℤ) (y z : ℕ) (p : Idx) : deg (sh x y z p) = deg p + (x - y - z) := by
  simp only [deg, sh]
  push_cast
  ring

/-- The operator of the generator `a`. -/
noncomputable def opA : Module.End R (Idx →₀ R) := opT q (sh 1 0 0) (fun _ => 0)

/-- The operator of the generator `b`. -/
noncomputable def opB : Module.End R (Idx →₀ R) := opT q (sh 1 1 0) (fun p => p.1)

/-- The operator of the generator `c`. -/
noncomputable def opC : Module.End R (Idx →₀ R) := opT q (sh 1 0 1) (fun p => p.1 + 1)

/-- The first summand of the operator of the generator `d`. -/
noncomputable def opD₁ : Module.End R (Idx →₀ R) := opT q (sh 1 1 1) (fun p => 2 * p.1 + 1)

/-- The second summand of the operator of the generator `d`. -/
noncomputable def opD₂ : Module.End R (Idx →₀ R) := opT q (sh (-1) 0 0) (fun _ => 0)

/-- The operator of the generator `d`. -/
noncomputable def opD : Module.End R (Idx →₀ R) := opD₁ q + opD₂ q

/-- The operators satisfy `c a = q a c`. -/
theorem opC_mul_opA : (opC q * opA q : Module.End R (Idx →₀ R)) = q • (opA q * opC q) := by
  simp only [opC, opA, opT_mul, unit_smul_opT]
  apply opT_congr
  · rintro ⟨i, j, k⟩; simp [sh]
  · rintro ⟨i, j, k⟩; simp [sh]

/-- The operators satisfy `b a = q a b`. -/
theorem opB_mul_opA : (opB q * opA q : Module.End R (Idx →₀ R)) = q • (opA q * opB q) := by
  simp only [opB, opA, opT_mul, unit_smul_opT]
  apply opT_congr
  · rintro ⟨i, j, k⟩; simp [sh]
  · rintro ⟨i, j, k⟩; simp [sh]

/-- The operators satisfy `b c = c b`. -/
theorem opB_mul_opC : (opB q * opC q : Module.End R (Idx →₀ R)) = opC q * opB q := by
  simp only [opB, opC, opT_mul]
  apply opT_congr
  · rintro ⟨i, j, k⟩; simp [sh]
  · rintro ⟨i, j, k⟩; simp [sh]; ring

/-- The operators satisfy `d b = q b d`. -/
theorem opD_mul_opB : (opD q * opB q : Module.End R (Idx →₀ R)) = q • (opB q * opD q) := by
  simp only [opD, opD₁, opD₂, opB, add_mul, mul_add, smul_add, opT_mul, unit_smul_opT]
  congr 1
  · apply opT_congr
    · rintro ⟨i, j, k⟩; simp [sh]
    · rintro ⟨i, j, k⟩; simp [sh]; ring
  · apply opT_congr
    · rintro ⟨i, j, k⟩; simp [sh]
    · rintro ⟨i, j, k⟩; simp [sh]

/-- The operators satisfy `d c = q c d`. -/
theorem opD_mul_opC : (opD q * opC q : Module.End R (Idx →₀ R)) = q • (opC q * opD q) := by
  simp only [opD, opD₁, opD₂, opC, add_mul, mul_add, smul_add, opT_mul, unit_smul_opT]
  congr 1
  · apply opT_congr
    · rintro ⟨i, j, k⟩; simp [sh]
    · rintro ⟨i, j, k⟩; simp [sh]; ring
  · apply opT_congr
    · rintro ⟨i, j, k⟩; simp [sh]
    · rintro ⟨i, j, k⟩; simp [sh]

/-- An elementary identity in an additive commutative group. -/
theorem add_sub_eq_of_eq {M : Type*} [AddCommGroup M] {x y z w : M} (h₁ : x = z) (h₂ : y = w) :
    x + y - z = w := by
  subst h₁ h₂; abel

/-- The operators satisfy `a d - q⁻¹ b c = 1`. -/
theorem opA_mul_opD :
    (opA q * opD q - q⁻¹ • (opB q * opC q) : Module.End R (Idx →₀ R)) = 1 := by
  simp only [opD, opD₁, opD₂, opA, opB, opC, mul_add, opT_mul, inv_smul_opT]
  rw [← opT_id q]
  refine add_sub_eq_of_eq (opT_congr q ?_ ?_) (opT_congr q ?_ ?_)
  · rintro ⟨i, j, k⟩; simp [sh]
  · rintro ⟨i, j, k⟩; simp [sh]; ring
  · rintro ⟨i, j, k⟩; simp [sh]
  · rintro ⟨i, j, k⟩; simp

/-- The operators satisfy `d a - q c b = 1`. -/
theorem opD_mul_opA :
    (opD q * opA q - q • (opC q * opB q) : Module.End R (Idx →₀ R)) = 1 := by
  simp only [opD, opD₁, opD₂, opA, opB, opC, add_mul, opT_mul, unit_smul_opT]
  rw [← opT_id q]
  refine add_sub_eq_of_eq (opT_congr q ?_ ?_) (opT_congr q ?_ ?_)
  · rintro ⟨i, j, k⟩; simp [sh]
  · rintro ⟨i, j, k⟩; simp [sh]; ring
  · rintro ⟨i, j, k⟩; simp [sh]
  · rintro ⟨i, j, k⟩; simp

/-- The representation of `O_q(SL(2))` on the free module with basis `ℤ × ℕ × ℕ`. -/
noncomputable def rep : OqSL2 R q →ₐ[R] Module.End R (Idx →₀ R) :=
  lift q (opA q) (opB q) (opC q) (opD q) (opC_mul_opA q) (opD_mul_opB q) (opB_mul_opA q)
    (opD_mul_opC q) (opB_mul_opC q) (opA_mul_opD q) (opD_mul_opA q)

@[simp]
theorem rep_a : rep q (a : OqSL2 R q) = opA q := lift_a ..

@[simp]
theorem rep_b : rep q (b : OqSL2 R q) = opB q := lift_b ..

@[simp]
theorem rep_c : rep q (c : OqSL2 R q) = opC q := lift_c ..

@[simp]
theorem rep_d : rep q (d : OqSL2 R q) = opD q := lift_d ..

/-- The monomial `c ^ l a ^ m b ^ n` sends the basis vector `e (0, 0, 0)` to a unit multiple
of the basis vector `e (l + m + n, n, l)`. -/
theorem rep_monomial_single (l m n : ℕ) :
    ∃ u : Rˣ, rep q (c ^ l * a ^ m * b ^ n : OqSL2 R q) (single (0, 0, 0) 1) =
      single ((l : ℤ) + m + n, n, l) (u : R) := by
  obtain ⟨u₁, h₁⟩ := opT_pow_single (R := R) q (sh 1 1 0) (fun p => p.1) n (0, 0, 0) 1
  obtain ⟨u₂, h₂⟩ := opT_pow_single (R := R) q (sh 1 0 0) (fun _ => 0) m ((sh 1 1 0)^[n] (0, 0, 0)) u₁
  obtain ⟨u₃, h₃⟩ := opT_pow_single (R := R) q (sh 1 0 1) (fun p => p.1 + 1) l
    ((sh 1 0 0)^[m] ((sh 1 1 0)^[n] (0, 0, 0))) u₂
  refine ⟨u₃, ?_⟩
  simp only [map_mul, map_pow, rep_a, rep_b, rep_c, Module.End.mul_apply, opA, opB, opC]
  rw [Units.val_one] at h₁
  rw [h₁, h₂, h₃, sh_iterate, sh_iterate, sh_iterate]
  congr 1
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The monomial `c ^ l d ^ m b ^ n` sends the basis vector `e (0, 0, 0)` into the span of the
basis vectors of degree `-m`. -/
theorem rep_monomial_d_mem (l m n : ℕ) :
    rep q (c ^ l * d ^ m * b ^ n : OqSL2 R q) (single (0, 0, 0) 1) ∈
      supported R R {p : Idx | deg p = -(m : ℤ)} := by
  have hB : ∀ (s : ℤ) (x : Idx →₀ R), x ∈ supported R R {p : Idx | deg p = s} →
      opB q x ∈ supported R R {p : Idx | deg p = s} := fun s x hx =>
    opT_mem_supported q _ _ (fun p hp => by simpa [deg_sh] using hp) hx
  have hC : ∀ (s : ℤ) (x : Idx →₀ R), x ∈ supported R R {p : Idx | deg p = s} →
      opC q x ∈ supported R R {p : Idx | deg p = s} := fun s x hx =>
    opT_mem_supported q _ _ (fun p hp => by simpa [deg_sh] using hp) hx
  have hD : ∀ (s : ℤ) (x : Idx →₀ R), x ∈ supported R R {p : Idx | deg p = s} →
      opD q x ∈ supported R R {p : Idx | deg p = s - 1} := fun s x hx => by
    rw [opD, LinearMap.add_apply]
    refine Submodule.add_mem _ ?_ ?_
    · exact opT_mem_supported q _ _ (fun p hp => by
        simp only [Set.mem_ofPred_eq] at hp ⊢; rw [deg_sh, hp]; push_cast; ring) hx
    · exact opT_mem_supported q _ _ (fun p hp => by
        simp only [Set.mem_ofPred_eq] at hp ⊢; rw [deg_sh, hp]; push_cast; ring) hx
  have hBn : ∀ k : ℕ, (opB q ^ k) (single (0, 0, 0) (1 : R)) ∈
      supported R R {p : Idx | deg p = 0} := by
    intro k
    induction k with
    | zero => exact single_mem_supported R _ (by simp [deg])
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hB _ _ ih
  have hDm : ∀ (k : ℕ) (x : Idx →₀ R), x ∈ supported R R {p : Idx | deg p = 0} →
      (opD q ^ k) x ∈ supported R R {p : Idx | deg p = -(k : ℤ)} := by
    intro k x hx
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      have := hD _ _ ih
      have e : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [e] at this
  have hCl : ∀ (k : ℕ) (s : ℤ) (x : Idx →₀ R), x ∈ supported R R {p : Idx | deg p = s} →
      (opC q ^ k) x ∈ supported R R {p : Idx | deg p = s} := by
    intro k s x hx
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hC _ _ ih
  simp only [map_mul, map_pow, rep_b, rep_c, rep_d, Module.End.mul_apply]
  exact hCl _ _ _ (hDm _ _ (hBn _))

end Model

end OqSL2

end QuantumGroup


end

section

/-!
# The monomial basis of `O_q(SL(2))`

Over any commutative ring `R` and for any unit `q`, the monomials `c ^ l a ^ m b ^ n` and
`c ^ l d ^ (m + 1) b ^ n` (`l`, `m`, `n` natural numbers) form a basis of the `R`-module
`QuantumGroup.OqSL2 R q`: `QuantumGroup.OqSL2.monomialBasis`.

They span because the product of a generator with a monomial is a combination of monomials.
They are linearly independent because the weighted-shift representation sends the monomials
`c ^ l a ^ m b ^ n` to unit multiples of distinct basis vectors of nonnegative degree and the
other monomials to vectors of negative degree, and the anti-automorphism exchanging `a` with `d`
and `b` with `c` exchanges the two families.
-/

namespace QuantumGroup

namespace OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

open MulOpposite Finsupp

variable (R q) in
/-- The anti-automorphism of `O_q(SL(2))` exchanging `a` with `d` and `b` with `c`, as an algebra
map to the opposite algebra. -/
def flipOp : OqSL2 R q →ₐ[R] (OqSL2 R q)ᵐᵒᵖ :=
  lift q (op d) (op c) (op b) (op a)
    (by rw [← op_mul, ← op_mul, d_mul_b, op_smul])
    (by rw [← op_mul, ← op_mul, c_mul_a, op_smul])
    (by rw [← op_mul, ← op_mul, d_mul_c, op_smul])
    (by rw [← op_mul, ← op_mul, b_mul_a, op_smul])
    (by rw [← op_mul, ← op_mul, b_mul_c])
    (by rw [← op_mul, ← op_mul, ← op_smul, ← op_sub, a_mul_d_sub, op_one])
    (by rw [← op_mul, ← op_mul, ← op_smul, ← op_sub, d_mul_a_sub, op_one])

/-- The anti-automorphism `flipOp` sends `a` to `d`. -/
@[simp]
theorem flipOp_a : flipOp R q a = op d := lift_a ..

/-- The anti-automorphism `flipOp` sends `b` to `c`. -/
@[simp]
theorem flipOp_b : flipOp R q b = op c := lift_b ..

/-- The anti-automorphism `flipOp` sends `c` to `b`. -/
@[simp]
theorem flipOp_c : flipOp R q c = op b := lift_c ..

/-- The anti-automorphism `flipOp` sends `d` to `a`. -/
@[simp]
theorem flipOp_d : flipOp R q d = op a := lift_d ..

/-- The anti-automorphism `flipOp` sends `c ^ l d ^ m b ^ n` to `c ^ n a ^ m b ^ l`. -/
theorem flipOp_monomial_d (l m n : ℕ) :
    flipOp R q (c ^ l * d ^ m * b ^ n) = op (c ^ n * a ^ m * b ^ l) := by
  simp [mul_assoc]

variable (R q) in
/-- Evaluation of the weighted-shift representation at the basis vector `e (0, 0, 0)`. -/
noncomputable def evalZero : OqSL2 R q →ₗ[R] (Model.Idx →₀ R) :=
  (LinearMap.applyₗ (single (0, 0, 0) (1 : R))).comp (Model.rep q).toLinearMap

/-- The value of `evalZero` at an element. -/
theorem evalZero_apply (x : OqSL2 R q) : evalZero R q x = Model.rep q x (single (0, 0, 0) 1) := rfl

/-- The monomials `c ^ l a ^ m b ^ n` are sent to linearly independent vectors by evaluation at
`e (0, 0, 0)`. -/
theorem linearIndependent_evalZero_monA : LinearIndependent R (evalZero R q ∘ monA R q) := by
  choose u hu using fun p : ℕ × ℕ × ℕ => Model.rep_monomial_single (R := R) q p.1 p.2.1 p.2.2
  have hinj : Function.Injective
      (fun p : ℕ × ℕ × ℕ => (((p.1 : ℤ) + p.2.1 + p.2.2, p.2.2, p.1) : Model.Idx)) := by
    rintro ⟨l, m, n⟩ ⟨l', m', n'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl, rfl⟩ := h
    simp only [Prod.mk.injEq, true_and, and_true]
    omega
  have h1 := ((Finsupp.linearIndependent_single_one R Model.Idx).comp _ hinj).units_smul u
  convert h1 using 1
  funext p
  obtain ⟨l, m, n⟩ := p
  rw [Function.comp_apply, evalZero_apply, monA, hu, Pi.smul_apply', Function.comp_apply,
    Units.smul_def, smul_single, smul_eq_mul, mul_one]

/-- The monomials `c ^ l a ^ m b ^ n` are linearly independent. -/
theorem linearIndependent_monA : LinearIndependent R (monA R q) :=
  LinearIndependent.of_comp _ linearIndependent_evalZero_monA

variable (R q) in
/-- Evaluation at `e (0, 0, 0)` after the anti-automorphism `flipOp`. -/
noncomputable def evalZeroFlip : OqSL2 R q →ₗ[R] (Model.Idx →₀ R) :=
  (evalZero R q).comp ((opLinearEquiv R).symm.toLinearMap.comp (flipOp R q).toLinearMap)

/-- The monomials `c ^ l d ^ (m + 1) b ^ n` are linearly independent. -/
theorem linearIndependent_monD : LinearIndependent R (monD R q) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ × ℕ => (p.2.2, p.2.1 + 1, p.1)) := by
    rintro ⟨l, m, n⟩ ⟨l', m', n'⟩ h
    simp only [Prod.mk.injEq, add_left_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  have h := (linearIndependent_evalZero_monA (R := R) (q := q)).comp _ hinj
  refine LinearIndependent.of_comp (evalZeroFlip R q) ?_
  convert h using 1
  funext p
  simp [evalZeroFlip, monD, monA, flipOp_monomial_d]

/-- Evaluation at `e (0, 0, 0)` sends the span of the monomials `c ^ l a ^ m b ^ n` into the span
of the basis vectors of nonnegative degree. -/
theorem evalZero_mem_of_mem_span_monA {x : OqSL2 R q}
    (hx : x ∈ Submodule.span R (Set.range (monA R q))) :
    evalZero R q x ∈ supported R R {p : Model.Idx | 0 ≤ Model.deg p} := by
  have h : Submodule.span R (Set.range (monA R q)) ≤
      (supported R R {p : Model.Idx | 0 ≤ Model.deg p}).comap (evalZero R q) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨l, m, n⟩, rfl⟩
    obtain ⟨u, hu⟩ := Model.rep_monomial_single (R := R) q l m n
    simp only [SetLike.mem_coe, Submodule.mem_comap, evalZero_apply, monA, hu]
    exact single_mem_supported R _ (by simp [Model.deg])
  exact h hx

/-- Evaluation at `e (0, 0, 0)` sends the span of the monomials `c ^ l d ^ (m + 1) b ^ n` into the
span of the basis vectors of negative degree. -/
theorem evalZero_mem_of_mem_span_monD {x : OqSL2 R q}
    (hx : x ∈ Submodule.span R (Set.range (monD R q))) :
    evalZero R q x ∈ supported R R {p : Model.Idx | Model.deg p < 0} := by
  have h : Submodule.span R (Set.range (monD R q)) ≤
      (supported R R {p : Model.Idx | Model.deg p < 0}).comap (evalZero R q) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨l, m, n⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, evalZero_apply, monD]
    refine supported_mono ?_ (Model.rep_monomial_d_mem (R := R) q l (m + 1) n)
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [hp]
    push_cast
    omega
  exact h hx

/-- The spans of the basis vectors of nonnegative and of negative degree meet trivially. -/
theorem disjoint_deg : Disjoint (supported R R {p : Model.Idx | 0 ≤ Model.deg p})
      (supported R R {p : Model.Idx | Model.deg p < 0}) := by
  refine Finsupp.disjoint_supported_supported ?_
  rw [Set.disjoint_left]
  intro p hp hp'
  simp only [Set.mem_ofPred_eq] at hp hp'
  omega

/-- The spans of the two families of monomials meet trivially. -/
theorem disjoint_span_monA_span_monD : Disjoint (Submodule.span R (Set.range (monA R q)))
    (Submodule.span R (Set.range (monD R q))) := by
  rw [Submodule.disjoint_def]
  intro x hxA hxD
  have h0 : evalZero R q x = 0 :=
    (Submodule.disjoint_def.mp disjoint_deg) _ (evalZero_mem_of_mem_span_monA hxA)
      (evalZero_mem_of_mem_span_monD hxD)
  rw [← Finsupp.range_linearCombination] at hxA
  obtain ⟨f, hf⟩ := hxA
  have h1 : Finsupp.linearCombination R (evalZero R q ∘ monA R q) f = 0 := by
    rw [← Finsupp.apply_linearCombination, hf, h0]
  have h2 : f = 0 := by
    have h3 := linearIndependent_evalZero_monA (R := R) (q := q)
    rw [linearIndependent_iff] at h3
    exact h3 f h1
  rw [← hf, h2]
  exact map_zero _

/-- The monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ (m + 1) b ^ n` are linearly independent. -/
theorem linearIndependent_monomial : LinearIndependent R (monomial R q) :=
  LinearIndependent.sum_type linearIndependent_monA linearIndependent_monD
    disjoint_span_monA_span_monD

/-- The monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ (m + 1) b ^ n` span `O_q(SL(2))`. -/
theorem span_monomial : Submodule.span R (Set.range (monomial R q)) = ⊤ := by
  set S := Submodule.span R (Set.range (monomial R q)) with hS
  have hmon : ∀ i, monomial R q i ∈ S.toAddSubmonoid := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hq : ∀ (u : Rˣ), ∀ x ∈ S.toAddSubmonoid, u • x ∈ S.toAddSubmonoid :=
    fun u x hx => S.smul_mem (u : R) hx
  have hgen : ∀ g : OqSL2 R q, (∀ i, g * monomial R q i ∈ S) → ∀ x ∈ S, g * x ∈ S := by
    intro g hg x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hg i
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact S.smul_mem r hx
  have hall : ∀ y x : OqSL2 R q, x ∈ S → y * x ∈ S := by
    intro y
    induction y using induction_on with
    | algebraMap r => intro x hx; rw [← Algebra.smul_def]; exact S.smul_mem r hx
    | a => exact hgen a (a_mul_monomial_mem _ (hq q⁻¹) hmon)
    | b => exact hgen b (b_mul_monomial_mem _ (hq q) (hq q⁻¹) hmon)
    | c => exact hgen c (c_mul_monomial_mem _ hmon)
    | d => exact hgen d (d_mul_monomial_mem _ (hq q) hmon)
    | add y z hy hz => intro x hx; rw [add_mul]; exact S.add_mem (hy x hx) (hz x hx)
    | mul y z hy hz => intro x hx; rw [mul_assoc]; exact hy _ (hz x hx)
  rw [eq_top_iff]
  intro y _
  have h1 : (1 : OqSL2 R q) ∈ S := by simpa [monomial, monA] using hmon (Sum.inl (0, 0, 0))
  simpa using hall y 1 h1

variable (R q) in
/-- The basis of `O_q(SL(2))` formed by the monomials `c ^ l a ^ m b ^ n` and
`c ^ l d ^ (m + 1) b ^ n`. -/
noncomputable def monomialBasis : Module.Basis ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) R (OqSL2 R q) :=
  Module.Basis.mk linearIndependent_monomial (by rw [span_monomial])

/-- The vectors of the monomial basis are the monomials. -/
@[simp]
theorem coe_monomialBasis : ⇑(monomialBasis R q) = monomial R q := Module.Basis.coe_mk _ _

/-- The monomial `c ^ l a ^ m b ^ n` is the basis vector with index `inl (l, m, n)`. -/
theorem monomialBasis_inl (l m n : ℕ) :
    monomialBasis R q (Sum.inl (l, m, n)) = c ^ l * a ^ m * b ^ n := by
  simp [monomial, monA]

/-- The monomial `c ^ l d ^ (m + 1) b ^ n` is the basis vector with index `inr (l, m, n)`. -/
theorem monomialBasis_inr (l m n : ℕ) :
    monomialBasis R q (Sum.inr (l, m, n)) = c ^ l * d ^ (m + 1) * b ^ n := by
  simp [monomial, monD]

end OqSL2

end QuantumGroup


end


end
