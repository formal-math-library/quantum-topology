import Canon.Quantum.LocalOperator
import Canon.Lemmas.Quantum.PauliString
import Mathlib.Algebra.Module.ZMod

/-!
# Operators supported on a set of qubits: matrix entries and closure properties

An operator on a register of qubits is supported on `S` exactly when its matrix in the basis of
bit strings vanishes at the pairs of bit strings that differ outside `S` and is invariant under
translating both bit strings by a pattern that vanishes on `S`. From this description, supports
behave as expected under adjoints, products and enlarging the set, and a `z`-string of Pauli
operators is supported on every set of qubits that contains the qubits marked by its bit pattern.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of `localOp S A` in the basis of bit strings. -/
theorem toEuclideanCLM_symm_localOp (S : Finset ι) (A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (localOp S A) =
      Matrix.of fun x y : ι → ZMod 2 =>
        if ∀ i, i ∉ S → x i = y i then A (fun i => x i) (fun i => y i) else 0 := by
  simp [localOp]

/-- An operator is supported on `S` if and only if its matrix vanishes at the pairs of bit
strings that differ outside `S` and is invariant under translating both bit strings by a pattern
vanishing on `S`. -/
theorem supportedOn_iff (S : Finset ι)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    SupportedOn S O ↔
      (∀ x y : ι → ZMod 2, ¬(∀ i, i ∉ S → x i = y i) →
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y = 0) ∧
      ∀ x y t : ι → ZMod 2, (∀ i ∈ S, t i = 0) →
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O (x + t) (y + t) =
          (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y := by
  constructor
  · rintro ⟨A, rfl⟩
    rw [toEuclideanCLM_symm_localOp]
    refine ⟨fun x y h => by simp [h], fun x y t ht => ?_⟩
    have h1 : (∀ i, i ∉ S → (x + t) i = (y + t) i) ↔ ∀ i, i ∉ S → x i = y i := by
      simp only [Pi.add_apply, add_left_inj]
    have h2 : ∀ w : ι → ZMod 2, (fun i : S => (w + t) i) = fun i : S => w i := by
      intro w
      funext i
      simp [ht i i.2]
    simp only [Matrix.of_apply, h1, h2]
  · rintro ⟨h0, ht⟩
    set M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O with hM
    have ext : ∀ x : ι → ZMod 2,
        (fun i => if h : i ∈ S then x i else 0) + (fun i => if i ∈ S then 0 else x i) = x := by
      intro x
      funext i
      by_cases h : i ∈ S <;> simp [h]
    refine ⟨Matrix.of fun u v => M (fun i => if h : i ∈ S then u ⟨i, h⟩ else 0)
      (fun i => if h : i ∈ S then v ⟨i, h⟩ else 0), ?_⟩
    have hO : O = Matrix.toEuclideanCLM (𝕜 := ℂ) M := by
      rw [hM]
      exact (StarAlgEquiv.apply_symm_apply _ O).symm
    rw [hO, localOp]
    congr 1
    funext x y
    simp only [Matrix.of_apply]
    by_cases hxy : ∀ i, i ∉ S → x i = y i
    · rw [if_pos hxy]
      have hy : (fun i => if h : i ∈ S then y i else 0) + (fun i => if i ∈ S then 0 else x i)
          = y := by
        funext i
        by_cases h : i ∈ S
        · simp [h]
        · simp [h, hxy i h]
      have key := ht (fun i => if h : i ∈ S then x i else 0) (fun i => if h : i ∈ S then y i else 0)
        (fun i => if i ∈ S then 0 else x i) (fun i hi => by simp [hi])
      rw [ext x, hy] at key
      rw [key]
    · rw [if_neg hxy]
      exact h0 x y hxy

/-- An operator supported on `S` is supported on every larger set. -/
theorem SupportedOn.mono {S T : Finset ι} (hST : S ⊆ T)
    {O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : SupportedOn S O) : SupportedOn T O := by
  rw [supportedOn_iff] at h ⊢
  refine ⟨fun x y hxy => h.1 x y fun hS => hxy fun i hi => hS i fun hiS => hi (hST hiS),
    fun x y t ht => h.2 x y t fun i hi => ht i (hST hi)⟩

/-- The adjoint of an operator supported on `S` is supported on `S`. -/
theorem SupportedOn.star {S : Finset ι}
    {O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : SupportedOn S O) : SupportedOn S (star O) := by
  rw [supportedOn_iff] at h ⊢
  simp only [map_star, Matrix.star_apply]
  refine ⟨fun x y hxy => ?_, fun x y t ht => ?_⟩
  · rw [h.1 y x fun hS => hxy fun i hi => (hS i hi).symm, star_zero]
  · rw [h.2 y x t ht]

/-- The product of operators supported on `S` and on `T` is supported on `S ∪ T`. -/
theorem SupportedOn.mul {S T : Finset ι}
    {O O' : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : SupportedOn S O) (h' : SupportedOn T O') : SupportedOn (S ∪ T) (O * O') := by
  rw [supportedOn_iff] at h h' ⊢
  simp only [map_mul, Matrix.mul_apply]
  refine ⟨fun x y hxy => Finset.sum_eq_zero fun w _ => ?_, fun x y t ht => ?_⟩
  · by_cases hxw : ∀ i, i ∉ S → x i = w i
    · have hwy : ¬∀ i, i ∉ T → w i = y i := fun hwy => hxy fun i hi => by
        rw [Finset.notMem_union] at hi
        rw [hxw i hi.1, hwy i hi.2]
      rw [h'.1 w y hwy, mul_zero]
    · rw [h.1 x w hxw, zero_mul]
  · rw [← Fintype.sum_equiv (Equiv.addRight t) (fun w =>
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O (x + t) (w + t) *
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O' (w + t) (y + t)) _ fun w => rfl]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [h.2 x w t fun i hi => ht i (Finset.mem_union_left T hi),
      h'.2 w y t fun i hi => ht i (Finset.mem_union_right S hi)]

/-- The matrix element `⟪φ, O ψ⟫` of an operator as a double sum over bit strings, in terms of
the matrix of `O`. -/
theorem inner_apply_eq_sum
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2))
    (φ ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    inner ℂ φ (O ψ) = ∑ x, ∑ y, starRingEnd ℂ (φ.ofLp x) *
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y * ψ.ofLp y := by
  conv_lhs => rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply O]
  simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    RCLike.inner_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The identity operator is supported on every set of qubits. -/
theorem supportedOn_one (S : Finset ι) :
    SupportedOn S (1 : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) := by
  rw [supportedOn_iff]
  simp only [map_one]
  refine ⟨fun x y hxy => ?_, fun x y t _ => ?_⟩
  · rw [Matrix.one_apply_ne]
    rintro rfl
    exact hxy fun i _ => rfl
  · simp only [Matrix.one_apply, add_left_inj]

/-- Every operator is supported on the set of all qubits. -/
theorem supportedOn_univ
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    SupportedOn Finset.univ O := by
  rw [supportedOn_iff]
  refine ⟨fun x y hxy => absurd (fun i hi => absurd (Finset.mem_univ i) hi) hxy,
    fun x y t ht => ?_⟩
  have h0 : t = 0 := funext fun i => ht i (Finset.mem_univ i)
  rw [h0, add_zero, add_zero]

/-- An operator is supported on the empty set of qubits if and only if it is a scalar multiple of
the identity. -/
theorem supportedOn_empty_iff
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    SupportedOn ∅ O ↔ ∃ c : ℂ, O = c • 1 := by
  constructor
  · intro h
    obtain ⟨h0, ht⟩ := (supportedOn_iff ∅ O).mp h
    refine ⟨(Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O 0 0, ?_⟩
    have hM : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O =
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O 0 0 •
          (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
      ext x y
      rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        have h1 := ht 0 0 x fun i hi => absurd hi (Finset.notMem_empty i)
        rw [zero_add] at h1
        rw [h1, if_pos rfl, mul_one]
      · rw [if_neg hxy, mul_zero]
        exact h0 x y fun h => hxy (funext fun i => h i (Finset.notMem_empty i))
    have hO := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) hM
    rw [StarAlgEquiv.apply_symm_apply, map_smul, map_one] at hO
    exact hO
  · rintro ⟨c, rfl⟩
    rw [supportedOn_iff]
    simp only [map_smul, map_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    refine ⟨fun x y hxy => ?_, fun x y t _ => ?_⟩
    · rw [if_neg, mul_zero]
      rintro rfl
      exact hxy fun i _ => rfl
    · simp only [add_left_inj]

/-! ### The support of a `z`-string -/

/-- A `z`-string is supported on every set of qubits outside which its bit pattern vanishes. -/
theorem supportedOn_pauliZString (S : Finset ι) (b : ι → ZMod 2) (hb : ∀ i, i ∉ S → b i = 0) :
    SupportedOn S (pauliZString b) := by
  rw [supportedOn_iff]
  simp only [pauliZString, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_apply]
  refine ⟨fun x y hxy => ?_, fun x y t ht => ?_⟩
  · rw [if_neg]
    rintro rfl
    exact hxy fun i _ => rfl
  · have h0 : b ⬝ᵥ t = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases hi : i ∈ S
      · rw [ht i hi, mul_zero]
      · rw [hb i hi, zero_mul]
    rw [dotProduct_add, h0, add_zero]
    exact if_congr (add_left_inj t) rfl rfl

/-! ### Local operators -/

/-- The `0`-local operators are the scalar multiples of the identity. -/
theorem isLocal_zero_iff
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    IsLocal 0 O ↔ ∃ c : ℂ, O = c • 1 := by
  constructor
  · rintro ⟨S, hS, h⟩
    rw [Finset.card_eq_zero.mp hS] at h
    exact (supportedOn_empty_iff O).mp h
  · exact fun h => ⟨∅, Finset.card_empty, (supportedOn_empty_iff O).mpr h⟩

/-- On a register of `n` qubits every operator is `n`-local. -/
theorem isLocal_card
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    IsLocal (Fintype.card ι) O :=
  ⟨Finset.univ, Finset.card_univ, supportedOn_univ O⟩

/-- The product of the adjoint of an operator supported on `S₁` and an operator supported on `S₂`
is `k`-local, where `k` is the number of qubits in `S₁ ∪ S₂`. -/
theorem isLocal_star_mul {S₁ S₂ : Finset ι}
    {O₁ O₂ : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h₁ : SupportedOn S₁ O₁) (h₂ : SupportedOn S₂ O₂) :
    IsLocal (S₁ ∪ S₂).card (star O₁ * O₂) :=
  ⟨S₁ ∪ S₂, rfl, h₁.star.mul h₂⟩

end Quantum
