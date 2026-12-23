import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The tensor square of a ring over the fixed subring of an endomorphism

For a commutative ring `R` with a ring endomorphism `s`, this file studies `R ⊗ R` over the
subring `RingHom.eqLocus s (RingHom.id R)` of the elements fixed by `s`: the two ring maps
`a ⊗ b ↦ a * b` and `a ⊗ b ↦ a * s b` to `R`, and, when `s` is an involution sending an element
`α` to `-α` that divides every `r - s r`, the structure of `R ⊗ R` as a free module of rank two on
`1 ⊗ 1` and `½(α ⊗ 1 + 1 ⊗ α)`.
-/

open TensorProduct

namespace FixedTensor

variable {R : Type*} [CommRing R] (s : R →+* R)

/-- The ring map `a ⊗ b ↦ a * b`. -/
noncomputable def mulHom : R ⊗[RingHom.eqLocus s (RingHom.id R)] R →+* R :=
  (Algebra.TensorProduct.lmul' (S := R) (RingHom.eqLocus s (RingHom.id R))).toRingHom

@[simp]
theorem mulHom_tmul (a b : R) :
    mulHom s (a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] b) = a * b :=
  Algebra.TensorProduct.lmul'_apply_tmul a b

/-- The ring map `a ⊗ b ↦ a * s b`. -/
noncomputable def twistHom : R ⊗[RingHom.eqLocus s (RingHom.id R)] R →+* R :=
  (Algebra.TensorProduct.lift (AlgHom.id (RingHom.eqLocus s (RingHom.id R)) R)
    ({ s with commutes' := fun c => c.2 } : R →ₐ[RingHom.eqLocus s (RingHom.id R)] R)
    fun _ _ => Commute.all _ _).toRingHom

@[simp]
theorem twistHom_tmul (a b : R) :
    twistHom s (a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] b) = a * s b :=
  Algebra.TensorProduct.lift_tmul _ _ _ a b

variable {s}

/-- An element fixed by `s` passes across the tensor sign. -/
theorem mul_tmul_of_fixed {c : R} (hc : s c = c) (a b : R) :
    (c * a) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] b = a ⊗ₜ (c * b) :=
  TensorProduct.smul_tmul (⟨c, hc⟩ : RingHom.eqLocus s (RingHom.id R)) a b

theorem tmul_one_of_fixed {c : R} (hc : s c = c) :
    c ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) = 1 ⊗ₜ c := by
  simpa using mul_tmul_of_fixed hc 1 1

variable (s) in
/-- `c ⊗ 1 = 1 ⊗ c` exactly when `c` is fixed by `s`. -/
theorem tmul_one_eq_one_tmul_iff (c : R) :
    c ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) = 1 ⊗ₜ c ↔ s c = c := by
  refine ⟨fun h => ?_, tmul_one_of_fixed⟩
  simpa using (congrArg (twistHom s) h).symm

variable (s) in
theorem smul_eq_tmul_one_mul (r : R) (x : R ⊗[RingHom.eqLocus s (RingHom.id R)] R) :
    r • x = (r ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R)) * x := by
  rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
  rfl

@[simp]
theorem mulHom_smul (r : R) (x : R ⊗[RingHom.eqLocus s (RingHom.id R)] R) :
    mulHom s (r • x) = r * mulHom s x := by
  rw [smul_eq_tmul_one_mul, map_mul, mulHom_tmul, mul_one]

@[simp]
theorem twistHom_smul (r : R) (x : R ⊗[RingHom.eqLocus s (RingHom.id R)] R) :
    twistHom s (r • x) = r * twistHom s x := by
  rw [smul_eq_tmul_one_mul, map_mul, twistHom_tmul, map_one, mul_one]

section Reflection

variable [Invertible (2 : R)] {α : R}

variable (s α) in
/-- The element `½(α ⊗ 1 + 1 ⊗ α)`. -/
noncomputable def half : R ⊗[RingHom.eqLocus s (RingHom.id R)] R :=
  ⅟(2 : R) • (α ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) +
    (1 : R) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] α)

theorem mulHom_half : mulHom s (half s α) = α := by
  rw [half, mulHom_smul, map_add, mulHom_tmul, mulHom_tmul, mul_one, one_mul, ← two_mul,
    ← mul_assoc,
    invOf_mul_self, one_mul]

theorem twistHom_half (hα : s α = -α) : twistHom s (half s α) = 0 := by
  rw [half, twistHom_smul, map_add, twistHom_tmul, twistHom_tmul, map_one, mul_one, one_mul, hα,
    add_neg_cancel, mul_zero]

variable (s) in
theorem map_invOf_two : s ⅟2 = ⅟2 := by
  have h : s ⅟2 * 2 = 1 := by
    have h0 := congrArg s (invOf_mul_self (2 : R))
    rwa [map_mul, map_ofNat, map_one] at h0
  calc s ⅟2 = s ⅟2 * (2 * ⅟2) := by rw [mul_invOf_self, mul_one]
    _ = ⅟2 := by rw [← mul_assoc, h, one_mul]

omit [Invertible (2 : R)] in
/-- The quotient `(r - s r) / α` is fixed by `s`. -/
theorem map_quot (hs : ∀ r, s (s r) = r) (hα : s α = -α) (hreg : ∀ r, α * r = 0 → r = 0)
    {r q : R} (h : r - s r = α * q) : s q = q := by
  have h1 : s (r - s r) = s (α * q) := congrArg s h
  rw [map_sub, hs, map_mul, hα] at h1
  refine sub_eq_zero.mp (hreg _ ?_)
  rw [mul_sub, ← h]
  linear_combination h1

/-- Moving `p + e * α` across the tensor sign, for `p` and `e` fixed by `s`. -/
theorem add_mul_tmul_one {p e : R} (hp : s p = p) (he : s e = e) :
    (p + e * α) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) =
      1 ⊗ₜ (p - e * α) + (2 * e) • half s α := by
  have h1 : (2 * e) • half s α =
      (e * α) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) + 1 ⊗ₜ (e * α) := by
    rw [half, smul_smul, mul_comm 2 e, mul_assoc, mul_invOf_self, mul_one, smul_add, smul_tmul',
      smul_tmul', smul_eq_mul, smul_eq_mul, mul_tmul_of_fixed he 1 α]
  rw [h1, add_tmul, tmul_sub, tmul_one_of_fixed hp]
  abel

/-- Relation (3.3): `r ⊗ 1 = 1 ⊗ s r + q · ½(α ⊗ 1 + 1 ⊗ α)` when `r - s r = α * q`. -/
theorem tmul_one_eq (hs : ∀ r, s (s r) = r) (hα : s α = -α) (hreg : ∀ r, α * r = 0 → r = 0)
    {r q : R} (h : r - s r = α * q) :
    r ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) = 1 ⊗ₜ s r + q • half s α := by
  have hp : s (⅟2 * (r + s r)) = ⅟2 * (r + s r) := by
    rw [map_mul, map_add, hs, map_invOf_two, add_comm]
  have he : s (⅟2 * q) = ⅟2 * q := by rw [map_mul, map_invOf_two, map_quot hs hα hreg h]
  have h2 : (2 : R) * (⅟2 * q) = q := by rw [← mul_assoc, mul_invOf_self, one_mul]
  have hr : r = ⅟2 * (r + s r) + ⅟2 * q * α := by
    have : ⅟2 * q * α = ⅟2 * (r - s r) := by rw [h]; ring
    rw [this, ← mul_add, add_add_sub_cancel, ← two_mul, ← mul_assoc, invOf_mul_self, one_mul]
  have hsr : s r = ⅟2 * (r + s r) - ⅟2 * q * α := by
    have : ⅟2 * q * α = ⅟2 * (r - s r) := by rw [h]; ring
    rw [this, ← mul_sub, add_sub_sub_cancel, ← two_mul, ← mul_assoc, invOf_mul_self, one_mul]
  have key := add_mul_tmul_one (α := α) hp he
  rw [h2, ← hr, ← hsr] at key
  exact key

/-- The mirror relation: `1 ⊗ r = s r ⊗ 1 + q · ½(α ⊗ 1 + 1 ⊗ α)` when `r - s r = α * q`. -/
theorem one_tmul_eq (hs : ∀ r, s (s r) = r) (hα : s α = -α) (hreg : ∀ r, α * r = 0 → r = 0)
    {r q : R} (h : r - s r = α * q) :
    (1 : R) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] r = s r ⊗ₜ 1 + q • half s α := by
  have h' : s r - s (s r) = α * (-q) := by rw [hs, mul_neg, ← h, neg_sub]
  have key := tmul_one_eq hs hα hreg h'
  rw [hs] at key
  rw [key, neg_smul]
  abel

/-- Every element is a left combination of `1 ⊗ 1` and `½(α ⊗ 1 + 1 ⊗ α)`. -/
theorem exists_left (hs : ∀ r, s (s r) = r) (hα : s α = -α) (hreg : ∀ r, α * r = 0 → r = 0)
    (hdiv : ∀ r, α ∣ r - s r) (x : R ⊗[RingHom.eqLocus s (RingHom.id R)] R) :
    ∃ a b : R, x = a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) + b • half s α := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [zero_tmul, zero_smul, add_zero]⟩
  | tmul r r' =>
    obtain ⟨q, hq⟩ := hdiv r'
    refine ⟨r * s r', r * q, ?_⟩
    have : r ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] r' = r • ((1 : R) ⊗ₜ r') := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [this, one_tmul_eq hs hα hreg hq, smul_add, smul_tmul', smul_eq_mul, smul_smul]
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by rw [add_tmul, add_smul]; abel⟩

theorem mulHom_left (a b : R) :
    mulHom s (a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) + b • half s α) = a + b * α := by
  rw [map_add, mulHom_smul, mulHom_half, mulHom_tmul, mul_one]

theorem twistHom_left (hα : s α = -α) (a b : R) :
    twistHom s (a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) + b • half s α) = a := by
  rw [map_add, twistHom_smul, twistHom_half hα, twistHom_tmul, map_one, mul_one, mul_zero,
    add_zero]

theorem mulHom_right (a b : R) :
    mulHom s ((1 : R) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] a + (1 ⊗ₜ b) * half s α) =
      a + b * α := by
  rw [map_add, map_mul, mulHom_half, mulHom_tmul, mulHom_tmul, one_mul, one_mul]

theorem twistHom_right (hα : s α = -α) (a b : R) :
    twistHom s ((1 : R) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] a + (1 ⊗ₜ b) * half s α) = s a := by
  rw [map_add, map_mul, twistHom_half hα, twistHom_tmul, one_mul, mul_zero, add_zero]

/-- The two ring maps `a ⊗ b ↦ a * b` and `a ⊗ b ↦ a * s b` separate the elements. -/
theorem eq_of_mulHom_eq_of_twistHom_eq (hs : ∀ r, s (s r) = r) (hα : s α = -α)
    (hreg : ∀ r, α * r = 0 → r = 0) (hdiv : ∀ r, α ∣ r - s r)
    {x y : R ⊗[RingHom.eqLocus s (RingHom.id R)] R} (hμ : mulHom s x = mulHom s y)
    (hψ : twistHom s x = twistHom s y) : x = y := by
  obtain ⟨a, b, hab⟩ := exists_left hs hα hreg hdiv (x - y)
  have h1 : twistHom s (x - y) = a := by rw [hab, twistHom_left hα]
  have h2 : mulHom s (x - y) = a + b * α := by rw [hab, mulHom_left]
  rw [map_sub, hψ, sub_self] at h1
  rw [map_sub, hμ, sub_self, ← h1, zero_add, mul_comm] at h2
  rw [← sub_eq_zero, hab, ← h1, hreg b h2.symm, zero_tmul, zero_smul, add_zero]

/-- Relation (3.2): left and right multiplication agree on `½(α ⊗ 1 + 1 ⊗ α)`. -/
theorem tmul_one_mul_half (hs : ∀ r, s (s r) = r) (hα : s α = -α)
    (hreg : ∀ r, α * r = 0 → r = 0) (hdiv : ∀ r, α ∣ r - s r) (r : R) :
    (r ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R)) * half s α = (1 ⊗ₜ r) * half s α := by
  refine eq_of_mulHom_eq_of_twistHom_eq hs hα hreg hdiv ?_ ?_
  · rw [map_mul, map_mul, mulHom_tmul, mulHom_tmul, mul_one, one_mul]
  · rw [map_mul, map_mul, twistHom_half hα, mul_zero, mul_zero]

/-- Relation (3.6): the square of `½(α ⊗ 1 + 1 ⊗ α)`. -/
theorem half_mul_half (hs : ∀ r, s (s r) = r) (hα : s α = -α)
    (hreg : ∀ r, α * r = 0 → r = 0) (hdiv : ∀ r, α ∣ r - s r) :
    half s α * half s α = (1 ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] α) * half s α := by
  refine eq_of_mulHom_eq_of_twistHom_eq hs hα hreg hdiv ?_ ?_
  · rw [map_mul, map_mul, mulHom_tmul, mulHom_half, one_mul]
  · rw [map_mul, map_mul, twistHom_half hα, mul_zero, mul_zero]

/-- Every element is a right combination of `1 ⊗ 1` and `½(α ⊗ 1 + 1 ⊗ α)`. -/
theorem exists_right (hs : ∀ r, s (s r) = r) (hα : s α = -α) (hreg : ∀ r, α * r = 0 → r = 0)
    (hdiv : ∀ r, α ∣ r - s r) (x : R ⊗[RingHom.eqLocus s (RingHom.id R)] R) :
    ∃ a b : R, x = (1 : R) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] a + (1 ⊗ₜ b) * half s α := by
  obtain ⟨a, b, rfl⟩ := exists_left hs hα hreg hdiv x
  obtain ⟨q, hq⟩ := hdiv a
  refine ⟨s a, q + b, ?_⟩
  rw [tmul_one_eq hs hα hreg hq, ← tmul_one_mul_half hs hα hreg hdiv, ← smul_eq_tmul_one_mul,
    add_smul]
  abel

/-- Uniqueness of the left coordinates. -/
theorem left_unique (hα : s α = -α) (hreg : ∀ r, α * r = 0 → r = 0) {a b a' b' : R}
    (h : a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) + b • half s α = a' ⊗ₜ 1 + b' • half s α) :
    a = a' ∧ b = b' := by
  have h1 := congrArg (twistHom s) h
  have h2 := congrArg (mulHom s) h
  rw [twistHom_left hα, twistHom_left hα] at h1
  rw [mulHom_left, mulHom_left, h1] at h2
  refine ⟨h1, sub_eq_zero.mp (hreg _ ?_)⟩
  linear_combination h2

/-- Uniqueness of the right coordinates. -/
theorem right_unique (hs : ∀ r, s (s r) = r) (hα : s α = -α) (hreg : ∀ r, α * r = 0 → r = 0)
    {a b a' b' : R}
    (h : (1 : R) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] a + (1 ⊗ₜ b) * half s α =
      1 ⊗ₜ a' + (1 ⊗ₜ b') * half s α) :
    a = a' ∧ b = b' := by
  have h1 := congrArg (twistHom s) h
  have h2 := congrArg (mulHom s) h
  rw [twistHom_right hα, twistHom_right hα] at h1
  have ha : a = a' := by rw [← hs a, h1, hs]
  rw [mulHom_right, mulHom_right, ha] at h2
  refine ⟨ha, sub_eq_zero.mp (hreg _ ?_)⟩
  linear_combination h2

end Reflection

end FixedTensor
