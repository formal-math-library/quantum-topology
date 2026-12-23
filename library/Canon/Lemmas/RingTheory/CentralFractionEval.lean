/-
Evaluation of fractions with central denominators along a representation.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Ring.Regular
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Evaluating non-commutative fractions along a representation

Let an algebra `A` be embedded by `j` in a division algebra `K`, and let `ρ : A → B` be an
algebra homomorphism, for instance a finite-dimensional representation.  An element `x` of `K`
takes the value `M` along `ρ` when `x = a z⁻¹` with `z` central in `A`, `ρ z` invertible and
`M * ρ z = ρ a`.  The value is unique and compatible with sums and products; the elements with a
value form a subalgebra.

The representation has enough central denominators when every `t` with `ρ t` invertible
divides, on both sides, a central `z` with `ρ z` invertible.  Then the value extends to all
fractions `a t⁻¹` and `t⁻¹ a` with `ρ t` invertible, and an element with an invertible value has
the inverse value at its inverse.  In this form a representation is carried along a map
between fraction algebras as soon as the images of algebra generators have values, and such maps
compose.  This is the ground of the compatibility of representations of the polynomial core
(Bonahon–Liu, Lemmas 25 and 26).

## Main results

* `CentralFractionEval.TakesValue`: the relation, with `TakesValue.unique`, `add`, `mul`, `inv`.
* `CentralFractionEval.takesValue_of_mul_eq`: right fractions with invertible denominators.
* `CentralFractionEval.HasCentralDenominators.of_basis`: a criterion by a basis over the centre.
* `CentralFractionEval.TakesValue.map`: transport along a map given on algebra generators.
-/

namespace CentralFractionEval

variable {k A K B : Type*} [CommRing k] [Ring A] [Algebra k A] [DivisionRing K] [Algebra k K]
  [Ring B] [Algebra k B]

/-- The element `x` of `K` takes the value `M` along `ρ`: it is a fraction `a z⁻¹` with `z`
central in `A` and `ρ z` invertible, and `M * ρ z = ρ a`. -/
def TakesValue (j : A →ₐ[k] K) (ρ : A →ₐ[k] B) (x : K) (M : B) : Prop :=
  ∃ a z, z ∈ Subalgebra.center k A ∧ IsUnit (ρ z) ∧ x * j z = j a ∧ M * ρ z = ρ a

/-- The representation `ρ` has enough central denominators: every element with invertible image
divides, on both sides, a central element with invertible image. -/
def HasCentralDenominators (ρ : A →ₐ[k] B) : Prop :=
  ∀ t, IsUnit (ρ t) → ∃ t' z, z ∈ Subalgebra.center k A ∧ IsUnit (ρ z) ∧
    t * t' = z ∧ t' * t = z

variable {j : A →ₐ[k] K} {ρ : A →ₐ[k] B} {x y : K} {M M' : B}

/-- An element of the algebra takes its image as value. -/
theorem takesValue_self (j : A →ₐ[k] K) (ρ : A →ₐ[k] B) (a : A) :
    TakesValue j ρ (j a) (ρ a) :=
  ⟨a, 1, Subalgebra.one_mem _, by simp, by simp, by simp⟩

/-- A scalar takes itself as value. -/
theorem takesValue_algebraMap (j : A →ₐ[k] K) (ρ : A →ₐ[k] B) (c : k) :
    TakesValue j ρ (algebraMap k K c) (algebraMap k B c) := by
  simpa using takesValue_self j ρ (algebraMap k A c)

/-- One takes the value one. -/
theorem takesValue_one (j : A →ₐ[k] K) (ρ : A →ₐ[k] B) : TakesValue j ρ 1 1 := by
  simpa using takesValue_self j ρ 1

/-- A sum takes the sum of the values. -/
theorem TakesValue.add (hx : TakesValue j ρ x M) (hy : TakesValue j ρ y M') :
    TakesValue j ρ (x + y) (M + M') := by
  obtain ⟨a, z, hz, hzu, hxa, hMa⟩ := hx
  obtain ⟨b, w, hw, hwu, hyb, hMb⟩ := hy
  have hzw : z * w = w * z := (Subalgebra.mem_center_iff.1 hz w).symm
  refine ⟨a * w + b * z, z * w, mul_mem hz hw, by rw [map_mul]; exact hzu.mul hwu, ?_, ?_⟩
  · rw [add_mul, map_add, map_mul j a, map_mul j b, ← hxa, ← hyb, mul_assoc, mul_assoc,
      ← map_mul, ← map_mul, hzw]
  · rw [add_mul, map_add, map_mul ρ a, map_mul ρ b, ← hMa, ← hMb, mul_assoc, mul_assoc,
      ← map_mul, ← map_mul, hzw]

/-- A product takes the product of the values. -/
theorem TakesValue.mul (hx : TakesValue j ρ x M) (hy : TakesValue j ρ y M') :
    TakesValue j ρ (x * y) (M * M') := by
  obtain ⟨a, z, hz, hzu, hxa, hMa⟩ := hx
  obtain ⟨b, w, hw, hwu, hyb, hMb⟩ := hy
  have hzw : z * w = w * z := (Subalgebra.mem_center_iff.1 hz w).symm
  have hzb : z * b = b * z := (Subalgebra.mem_center_iff.1 hz b).symm
  refine ⟨a * b, w * z, mul_mem hw hz, by rw [map_mul]; exact hwu.mul hzu, ?_, ?_⟩
  · rw [map_mul j a, ← hxa, map_mul j w, mul_assoc x, ← mul_assoc y, hyb, ← map_mul, ← hzb,
      map_mul, mul_assoc]
  · rw [map_mul ρ a, ← hMa, map_mul ρ w, mul_assoc M, ← mul_assoc M', hMb, ← map_mul, ← hzb,
      map_mul, mul_assoc]

/-- A multiple takes the multiple of the value. -/
theorem TakesValue.smul (hx : TakesValue j ρ x M) (c : k) :
    TakesValue j ρ (c • x) (c • M) := by
  simpa [Algebra.smul_def] using (takesValue_algebraMap j ρ c).mul hx

/-- A power takes the power of the value. -/
theorem TakesValue.pow (hx : TakesValue j ρ x M) (n : ℕ) : TakesValue j ρ (x ^ n) (M ^ n) := by
  induction n with
  | zero => simpa using takesValue_one j ρ
  | succ n ih => simpa [pow_succ] using ih.mul hx

/-- The value is unique. -/
theorem TakesValue.unique (hj : Function.Injective j) (hx : TakesValue j ρ x M)
    (hx' : TakesValue j ρ x M') : M = M' := by
  obtain ⟨a, z, hz, hzu, hxa, hMa⟩ := hx
  obtain ⟨b, w, hw, hwu, hxb, hMb⟩ := hx'
  have hzw : z * w = w * z := (Subalgebra.mem_center_iff.1 hz w).symm
  have h1 : a * w = b * z := by
    apply hj
    rw [map_mul, map_mul, ← hxa, ← hxb, mul_assoc, mul_assoc, ← map_mul, ← map_mul, hzw]
  have h2 : M * (ρ z * ρ w) = M' * (ρ z * ρ w) := by
    rw [← mul_assoc, hMa, ← map_mul, ← map_mul, h1, map_mul, ← hMb, mul_assoc, ← map_mul, hzw]
  exact (hzu.mul hwu).mul_left_inj.1 h2

/-- A left fraction with invertible denominator takes the corresponding value. -/
theorem takesValue_of_mul_eq (h : HasCentralDenominators ρ) {a t : A} (ht : IsUnit (ρ t))
    (hx : x * j t = j a) (hM : M * ρ t = ρ a) : TakesValue j ρ x M := by
  obtain ⟨t', z, hz, hzu, htt', -⟩ := h t ht
  refine ⟨a * t', z, hz, hzu, ?_, ?_⟩
  · rw [← htt', map_mul, map_mul, ← mul_assoc, hx]
  · rw [← htt', map_mul, map_mul, ← mul_assoc, hM]

/-- An element whose value is invertible has the inverse value at its inverse. -/
theorem TakesValue.inv [Nontrivial B] (hj : Function.Injective j) (h : HasCentralDenominators ρ)
    (hx : TakesValue j ρ x M) {N : B} (hMN : M * N = 1) (hNM : N * M = 1) :
    TakesValue j ρ x⁻¹ N := by
  obtain ⟨a, z, hz, hzu, hxa, hMa⟩ := hx
  have hau : IsUnit (ρ a) := hMa ▸ (IsUnit.mul ⟨⟨M, N, hMN, hNM⟩, rfl⟩ hzu)
  have ha0 : j a ≠ 0 := by
    intro h0
    have : a = 0 := hj (by rw [h0, map_zero])
    exact hau.ne_zero (by rw [this, map_zero])
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hxa
    exact ha0 hxa.symm
  refine takesValue_of_mul_eq h (a := z) hau ?_ ?_
  · rw [← hxa, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  · rw [← hMa, ← mul_assoc, hNM, one_mul]

/-- The elements of `K` which have a value along `ρ` form a subalgebra. -/
def valued (j : A →ₐ[k] K) (ρ : A →ₐ[k] B) : Subalgebra k K where
  carrier := {x | ∃ M, TakesValue j ρ x M}
  mul_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ => ⟨_, hx.mul hy⟩
  add_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ => ⟨_, hx.add hy⟩
  algebraMap_mem' := fun c => ⟨_, takesValue_algebraMap j ρ c⟩

/-- A criterion for enough central denominators: the algebra has a finite basis over a central
subring acting by scalars, whose image under `ρ` is linearly independent and spans. -/
theorem HasCentralDenominators.of_basis {k A B : Type*} [Field k] [Ring A] [NoZeroDivisors A]
    [Algebra k A] [Ring B] [Nontrivial B] [Algebra k B] {ρ : A →ₐ[k] B} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (Subring.center A) A) (hb : LinearIndependent k fun i => ρ (b i))
    (hscalar : ∀ z ∈ Subalgebra.center k A, ∃ μ : k, ρ z = algebraMap k B μ) :
    HasCentralDenominators ρ := by
  classical
  intro t ht
  have hmem : ∀ z : Subring.center A, (z : A) ∈ Subalgebra.center k A := fun z =>
    Subalgebra.mem_center_iff.2 fun y => Subring.mem_center_iff.1 z.2 y
  choose μ hμ using fun z : Subring.center A => hscalar _ (hmem z)
  let χ : Subring.center A →+* k :=
    { toFun := μ
      map_one' := (algebraMap k B).injective (by rw [← hμ]; simp)
      map_mul' := fun z w => (algebraMap k B).injective (by simp [← hμ])
      map_zero' := (algebraMap k B).injective (by rw [← hμ]; simp)
      map_add' := fun z w => (algebraMap k B).injective (by simp [← hμ]) }
  have hρ : ∀ z : Subring.center A, ρ (z : A) = algebraMap k B (χ z) := hμ
  -- the matrix of left multiplication by `t` over the centre
  set m : Matrix ι ι (Subring.center A) := Matrix.of fun g i => b.repr (t * b i) g with hm
  have hmul : ∀ c : ι → Subring.center A, t * ∑ i, c i • b i = ∑ g, (m.mulVec c) g • b g := by
    intro c
    apply b.repr.injective
    ext g
    rw [b.repr_sum_self, Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    simp only [Matrix.mulVec, dotProduct, hm, Matrix.of_apply]
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : t * c i • b i = c i • (t * b i) := by
      rw [Subring.smul_def, Subring.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Subring.mem_center_iff.1 (c i).2 t, mul_assoc]
    rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  -- its determinant does not vanish at the character of `ρ`
  have hdet : χ m.det ≠ 0 := by
    rw [RingHom.map_det]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsum : ρ t * ∑ i, v i • ρ (b i) = 0 := by
      have hcol : ∀ i, ρ t * ρ (b i) = ∑ g, χ (m g i) • ρ (b g) := by
        intro i
        conv_lhs => rw [← map_mul, ← b.sum_repr (t * b i), map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Subring.smul_def, smul_eq_mul, map_mul, hρ, Algebra.smul_def]
        rfl
      rw [Finset.mul_sum]
      simp only [mul_smul_comm, hcol, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [← Finset.sum_smul]
      have := congrFun hv0 g
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply] at this
      rw [Finset.sum_congr rfl fun i _ => mul_comm (v i) (χ (m g i)), this, zero_smul]
    have h2 := (ht.mul_right_eq_zero).1 hsum
    exact hv (funext (Fintype.linearIndependent_iff.1 hb v h2))
  set z : A := (m.det : A) with hz
  set t' : A := ∑ i, (m.adjugate.mulVec fun g => b.repr (1 : A) g) i • b i with ht'
  have htt' : t * t' = z := by
    rw [ht', hmul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    simp only [Pi.smul_apply, smul_assoc]
    rw [← Finset.smul_sum, b.sum_repr, Subring.smul_def, smul_eq_mul, mul_one]
  refine ⟨t', z, hmem _, ?_, htt', ?_⟩
  · rw [hz, hρ]
    exact (isUnit_iff_ne_zero.2 hdet).map _
  · have ht0 : t ≠ 0 := by
      rintro rfl
      exact ht.ne_zero (map_zero ρ)
    refine mul_left_cancel₀ ht0 ?_
    rw [← mul_assoc, htt']
    exact (Subring.mem_center_iff.1 (m.det).2 t).symm

section Map

variable {A' K' : Type*} [Ring A'] [Algebra k A'] [DivisionRing K'] [Algebra k K']
  {j' : A' →ₐ[k] K'} {ρ' : A' →ₐ[k] B}

/-- A map of fraction algebras which gives the values of `ρ'` on algebra generators gives them
on the whole algebra. -/
theorem takesValue_map_of_mem_adjoin (φ : K' →ₐ[k] K) {s : Set A'}
    (hs : ∀ a ∈ s, TakesValue j ρ (φ (j' a)) (ρ' a)) {a : A'} (ha : a ∈ Algebra.adjoin k s) :
    TakesValue j ρ (φ (j' a)) (ρ' a) := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hs a ha
  | algebraMap c => simpa using takesValue_algebraMap j ρ c
  | add a b _ _ iha ihb => simpa using iha.add ihb
  | mul a b _ _ iha ihb => simpa using iha.mul ihb

/-- **Composition.**  If a map `φ` of fraction algebras gives the values of `ρ'` on algebra
generators, it carries an element with a value along `ρ'` to one with the same value along
`ρ`. -/
theorem TakesValue.map [Nontrivial B] (hj : Function.Injective j)
    (h : HasCentralDenominators ρ) (φ : K' →ₐ[k] K) {s : Set A'}
    (hgen : Algebra.adjoin k s = ⊤) (hs : ∀ a ∈ s, TakesValue j ρ (φ (j' a)) (ρ' a))
    {x : K'} {M : B} (hx : TakesValue j' ρ' x M) : TakesValue j ρ (φ x) M := by
  have hall : ∀ a, TakesValue j ρ (φ (j' a)) (ρ' a) := fun a =>
    takesValue_map_of_mem_adjoin φ hs (hgen ▸ Algebra.mem_top)
  obtain ⟨a, z, -, ⟨u, hu⟩, hxa, hMa⟩ := hx
  have hz0 : φ (j' z) ≠ 0 := by
    intro h0
    have h1 := hall z
    rw [h0] at h1
    have h2 := h1.unique hj (by simpa using takesValue_self j ρ 0)
    exact u.isUnit.ne_zero (hu.trans h2)
  have h1 := (hall a).mul ((hall z).inv hj h (N := (↑u⁻¹ : B)) (by rw [← hu, u.mul_inv])
    (by rw [← hu, u.inv_mul]))
  rwa [← hMa, ← hu, mul_assoc, u.mul_inv, mul_one, ← hxa, map_mul, mul_assoc,
    mul_inv_cancel₀ hz0, mul_one] at h1

end Map

end CentralFractionEval
