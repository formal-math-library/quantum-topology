import Canon.Lemmas.Quantum.NLTS.Depth.WidthBound
import Canon.Quantum.CSSCode
import Canon.Quantum.CircuitDepth
import Canon.Quantum.DensityMatrix

/-!
# The energy of a circuit state for the Hamiltonian of a CSS code

The energy of the state left by a circuit on the physical qubits is the expected number of violated
`Z` checks in the computational basis plus that of violated `X` checks in the Hadamard basis. With
the width bound, low energy for a clustered code forces logarithmic depth.
-/

namespace Quantum.NLTS

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign of a bit. -/
lemma sign_add (s t : ZMod 2) :
    (if s + t = 0 then (1 : ℂ) else -1) =
      (if s = 0 then (1 : ℂ) else -1) * (if t = 0 then (1 : ℂ) else -1) := by
  rcases bit_eq_zero_or_one s with rfl | rfl <;> rcases bit_eq_zero_or_one t with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

/-- The sign of a sum of bits is the product of their signs. -/
lemma sign_sum {α : Type*} (s : Finset α) (t : α → ZMod 2) :
    (if ∑ i ∈ s, t i = 0 then (1 : ℂ) else -1) = ∏ i ∈ s, (if t i = 0 then (1 : ℂ) else -1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sign_add, ih]

variable {n : ℕ} {a : ℕ}

/-- The inclusion of the physical qubits in a register with ancillas. -/
def physical (n a : ℕ) : Fin n ↪ Fin n ⊕ Fin a := Function.Embedding.inl

/-- The Hadamard transform turns a flip of physical qubits into a sign. -/
lemma hadamard_flip (c : Fin n → ZMod 2) (χ : QubitSpace (Fin n ⊕ Fin a))
    (x : Fin n ⊕ Fin a → ZMod 2) :
    (((hadamardOn (physical n a) : unitary _) :
        QubitSpace (Fin n ⊕ Fin a) →L[ℂ] QubitSpace (Fin n ⊕ Fin a))
        (pauliXString (Sum.elim c 0) χ)).ofLp x =
      (if c ⬝ᵥ (fun j ↦ x (.inl j)) = 0 then 1 else -1) *
        (((hadamardOn (physical n a) : unitary _) :
          QubitSpace (Fin n ⊕ Fin a) →L[ℂ] QubitSpace (Fin n ⊕ Fin a)) χ).ofLp x := by
  set u := hadamardFactors (physical n a) with hu
  simp only [hadamardOn, tensorOp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Matrix.of_apply, pauliXString_apply, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (Sum.elim c 0)) _ _ fun y ↦ ?_
  simp only [Equiv.coe_addRight, ← mul_assoc]
  congr 1
  rw [sign_sum, Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc, ← prod_mul_distrib]
  refine congrArg₂ (· * ·) (prod_congr rfl fun j _ ↦ ?_) (prod_congr rfl fun j _ ↦ ?_)
  · have hj : (.inl j : Fin n ⊕ Fin a) ∈ univ.map (physical n a) :=
      mem_map.2 ⟨j, mem_univ j, rfl⟩
    simp only [hadamardFactors, if_pos hj, hadamardBit, Matrix.of_apply, Pi.add_apply,
      Sum.elim_inl]
    rcases bit_eq_zero_or_one (c j) with h | h <;>
      rcases bit_eq_zero_or_one (x (.inl j)) with h' | h' <;>
      rcases bit_eq_zero_or_one (y (.inl j)) with h'' | h'' <;>
      simp [h, h', h'', show (1 : ZMod 2) + 1 = 0 from rfl]
  · simp

/-- The vector on the physical qubits at a fixed configuration of the ancillas. -/
noncomputable def slice (ψ : QubitSpace (Fin n ⊕ Fin a)) (z : Fin a → ZMod 2) :
    QubitSpace (Fin n) :=
  WithLp.toLp 2 fun x ↦ ψ.ofLp (Sum.elim x z)

/-- The state left on the physical qubits gives every operator the sum over the slices of its
expectations. -/
lemma energy_reduced (ψ : QubitSpace (Fin n ⊕ Fin a))
    (O : QubitSpace (Fin n) →L[ℂ] QubitSpace (Fin n)) :
    energy O ((reducedState (L := fun _ ↦ ZMod 2) (univ.map Function.Embedding.inl) ψ).submatrix
        (fun x q ↦ Sum.elim x 0 q.1) (fun x q ↦ Sum.elim x 0 q.1)) =
      ∑ z, (inner ℂ (slice ψ z) (O (slice ψ z))).re := by
  set A : Finset (Fin n ⊕ Fin a) := univ.map Function.Embedding.inl with hA
  have memA : ∀ q, q ∈ A ↔ ∃ j, q = .inl j := fun q ↦ by simp [hA, eq_comm]
  have houtA : ∀ q : {q // q ∉ A}, ∃ i, q.1 = .inr i := fun ⟨q, hq⟩ ↦ by
    rcases q with j | i
    · exact absurd ((memA _).2 ⟨j, rfl⟩) hq
    · exact ⟨i, rfl⟩
  let e : (Fin a → ZMod 2) ≃ ({q // q ∉ A} → ZMod 2) :=
    { toFun := fun z q ↦ Sum.elim 0 z q.1
      invFun := fun w i ↦ w ⟨.inr i, by simp [hA]⟩
      left_inv := fun z ↦ rfl
      right_inv := fun w ↦ funext fun q ↦ by
        obtain ⟨i, hi⟩ := houtA q
        simp only [hi, Sum.elim_inr]
        exact congrArg w (Subtype.ext hi.symm) }
  have join : ∀ (x : Fin n → ZMod 2) (z : Fin a → ZMod 2),
      (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ ZMod 2).symm
        (fun q ↦ Sum.elim x 0 q.1, e z) = Sum.elim x z := fun x z ↦ by
    funext q
    rcases q with j | i
    · simp [Equiv.piEquivPiSubtypeProd, hA]
    · simp [Equiv.piEquivPiSubtypeProd, hA]
      rfl
  have hrank : ∀ u v, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (InnerProductSpace.rankOne ℂ ψ ψ) u v =
      ψ.ofLp u * starRingEnd ℂ (ψ.ofLp v) := fun u v ↦ by
    have h : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (InnerProductSpace.rankOne ℂ ψ ψ) =
        Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
      rw [StarAlgEquiv.symm_apply_eq]
      ext v i
      simp [Matrix.vecMulVec, Matrix.mulVec, dotProduct, PiLp.inner_apply, sum_mul]
      exact sum_congr rfl fun j _ ↦ by ring
    simp [h, Matrix.vecMulVec_apply]
  simp only [energy, ← Complex.re_sum, inner_apply_eq_sum]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    reducedState, partialTraceOut, Matrix.of_apply, hrank, ← e.sum_comp, join, mul_sum, slice]
  rw [sum_comm (s := (univ : Finset (Fin a → ZMod 2)))]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm (s := (univ : Finset (Fin a → ZMod 2)))]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
  ring

/-- A sum over slices is a sum over the whole register. -/
lemma sum_slices (F : (Fin n ⊕ Fin a → ZMod 2) → ℂ) :
    ∑ z : Fin a → ZMod 2, ∑ x : Fin n → ZMod 2, F (Sum.elim x z) = ∑ q, F q := by
  rw [sum_comm, ← Fintype.sum_prod_type']
  exact (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp F

/-- The expectation of a `z`-string on the physical qubits. -/
lemma sum_inner_pauliZString (ψ : QubitSpace (Fin n ⊕ Fin a)) (c : Fin n → ZMod 2) :
    ∑ z, (inner ℂ (slice ψ z) (pauliZString c (slice ψ z))).re =
      ∑ q, (if c ⬝ᵥ (fun j ↦ q (.inl j)) = 0 then (1 : ℝ) else -1) * ‖ψ.ofLp q‖ ^ 2 := by
  set F : (Fin n ⊕ Fin a → ZMod 2) → ℂ := fun q ↦
    (if c ⬝ᵥ (fun j ↦ q (.inl j)) = 0 then (1 : ℂ) else -1) * (‖ψ.ofLp q‖ : ℂ) ^ 2 with hF
  have e : ∀ z, inner ℂ (slice ψ z) (pauliZString c (slice ψ z)) = ∑ x, F (Sum.elim x z) :=
    fun z ↦ by
      simp only [PiLp.inner_apply, pauliZString_apply, slice, RCLike.inner_apply]
      refine sum_congr rfl fun x _ ↦ ?_
      have hx : (fun j ↦ Sum.elim x z (.inl j)) = x := rfl
      rw [hF]
      simp only [hx, ← Complex.mul_conj']
      ring
  rw [← Complex.re_sum, sum_congr rfl fun z _ ↦ e z, sum_slices, Complex.re_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [hF]
  dsimp only
  split_ifs <;> simp [← Complex.ofReal_pow]

/-- The expectation of an `x`-string on the physical qubits, in the Hadamard basis. -/
lemma sum_inner_pauliXString (ψ : QubitSpace (Fin n ⊕ Fin a)) (c : Fin n → ZMod 2) :
    ∑ z, (inner ℂ (slice ψ z) (pauliXString c (slice ψ z))).re =
      ∑ q, (if c ⬝ᵥ (fun j ↦ q (.inl j)) = 0 then (1 : ℝ) else -1) *
        ‖(((hadamardOn (physical n a) : unitary _) :
          QubitSpace (Fin n ⊕ Fin a) →L[ℂ] QubitSpace (Fin n ⊕ Fin a)) ψ).ofLp q‖ ^ 2 := by
  set W := ((hadamardOn (physical n a) : unitary _) :
    QubitSpace (Fin n ⊕ Fin a) →L[ℂ] QubitSpace (Fin n ⊕ Fin a)) with hW
  have h₁ : ∑ z, inner ℂ (slice ψ z) (pauliXString c (slice ψ z)) =
      inner ℂ ψ (pauliXString (Sum.elim c 0) ψ) := by
    simp only [PiLp.inner_apply, pauliXString_apply, slice, RCLike.inner_apply]
    rw [← sum_slices fun q ↦ ψ.ofLp (q + Sum.elim c 0) * starRingEnd ℂ (ψ.ofLp q)]
    refine sum_congr rfl fun z _ ↦ sum_congr rfl fun x _ ↦ ?_
    simp only [← Sum.elim_add_add, add_zero]
  have h₂ : inner ℂ ψ (pauliXString (Sum.elim c 0) ψ) =
      inner ℂ (W ψ) (W (pauliXString (Sum.elim c 0) ψ)) :=
    (ContinuousLinearMap.inner_map_map_of_mem_unitary (hadamardOn (physical n a)).2 _ _).symm
  rw [← Complex.re_sum, h₁, h₂]
  simp only [PiLp.inner_apply, RCLike.inner_apply, hW, hadamard_flip, Complex.re_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [mul_assoc, Complex.mul_conj']
  split_ifs <;> simp [← Complex.ofReal_pow]

/-- The energy of a circuit state for a code Hamiltonian counts the violated checks in both
bases. -/
theorem energy_hamiltonian_reduced {mX mZ : ℕ} (C : CSSCode n mX mZ)
    (ψ : QubitSpace (Fin n ⊕ Fin a)) (hψ : ‖ψ‖ = 1) :
    energy C.hamiltonian
        ((reducedState (L := fun _ ↦ ZMod 2) (univ.map Function.Embedding.inl) ψ).submatrix
          (fun x q ↦ Sum.elim x 0 q.1) (fun x q ↦ Sum.elim x 0 q.1)) =
      (∑ q, (hammingNorm (C.HX.mulVec fun j ↦ q (.inl j)) : ℝ) *
        ‖(((hadamardOn (physical n a) : unitary _) :
          QubitSpace (Fin n ⊕ Fin a) →L[ℂ] QubitSpace (Fin n ⊕ Fin a)) ψ).ofLp q‖ ^ 2) +
      ∑ q, (hammingNorm (C.HZ.mulVec fun j ↦ q (.inl j)) : ℝ) * ‖ψ.ofLp q‖ ^ 2 := by
  set W := ((hadamardOn (physical n a) : unitary _) :
    QubitSpace (Fin n ⊕ Fin a) →L[ℂ] QubitSpace (Fin n ⊕ Fin a)) with hW
  have htot : ∀ χ : QubitSpace (Fin n ⊕ Fin a), ‖χ‖ = 1 → ∑ q, ‖χ.ofLp q‖ ^ 2 = 1 := fun χ h ↦ by
    rw [← EuclideanSpace.norm_sq_eq, h, one_pow]
  have hslices : ∑ z, (inner ℂ (slice ψ z) (slice ψ z)).re = 1 := by
    have h := sum_inner_pauliZString ψ (0 : Fin n → ZMod 2)
    simp only [pauliZString_zero, one_apply_eq_self, zero_dotProduct, if_true,
      one_mul] at h
    rw [h, htot ψ hψ]
  have half : ∀ (P : QubitSpace (Fin n) →L[ℂ] QubitSpace (Fin n)) (c : Fin n → ZMod 2)
      (χ : QubitSpace (Fin n ⊕ Fin a)), ‖χ‖ = 1 →
      ∑ z, (inner ℂ (slice ψ z) (P (slice ψ z))).re =
        ∑ q, (if c ⬝ᵥ (fun j ↦ q (.inl j)) = 0 then (1 : ℝ) else -1) * ‖χ.ofLp q‖ ^ 2 →
      ∑ z, (inner ℂ (slice ψ z) (((2⁻¹ : ℂ) • (1 - P)) (slice ψ z))).re =
        ∑ q, (if c ⬝ᵥ (fun j ↦ q (.inl j)) = 0 then (0 : ℝ) else 1) * ‖χ.ofLp q‖ ^ 2 := by
    intro P c χ hχ h
    simp only [smul_apply, sub_apply, one_apply_eq_self, inner_smul_right, inner_sub_right]
    have e : ∀ w : ℂ, ((2⁻¹ : ℂ) * w).re = 2⁻¹ * w.re := fun w ↦ by simp [Complex.mul_re]
    simp only [e, Complex.sub_re, ← mul_sum, sum_sub_distrib, hslices, h]
    have key : ∑ q, (if c ⬝ᵥ (fun j ↦ q (.inl j)) = 0 then (0 : ℝ) else 1) * ‖χ.ofLp q‖ ^ 2 =
        2⁻¹ * (∑ q, ‖χ.ofLp q‖ ^ 2 - ∑ q, (if c ⬝ᵥ (fun j ↦ q (.inl j)) = 0 then (1 : ℝ) else -1) *
          ‖χ.ofLp q‖ ^ 2) := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring
    rw [key, htot χ hχ]
  have count : ∀ {r : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) (q : Fin n ⊕ Fin a → ZMod 2),
      (hammingNorm (H.mulVec fun j ↦ q (.inl j)) : ℝ) =
        ∑ i, (if H i ⬝ᵥ (fun j ↦ q (.inl j)) = 0 then (0 : ℝ) else 1) := fun H q ↦ by
    rw [hammingNorm, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h : H i ⬝ᵥ (fun j ↦ q (.inl j)) = 0
    · rw [if_pos h, if_neg (show ¬(H.mulVec (fun j ↦ q (.inl j)) i ≠ 0) from not_not.2 h),
        Nat.cast_zero]
    · rw [if_neg h, if_pos (show H.mulVec (fun j ↦ q (.inl j)) i ≠ 0 from h), Nat.cast_one]
  simp only [energy_reduced, CSSCode.hamiltonian, _root_.sum_apply, inner_sum,
    Complex.re_sum, Fintype.sum_sum_type, sum_add_distrib, _root_.add_apply, inner_add_right,
    Complex.add_re]
  simp only [CSSCode.term, Sum.elim_inl, Sum.elim_inr]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_comm, sum_congr rfl fun i _ ↦ half _ (C.HX i) (W ψ)
      (by rw [hW, norm_unitary_apply, hψ]) (sum_inner_pauliXString ψ _), sum_comm]
    exact sum_congr rfl fun q _ ↦ by rw [count, sum_mul]
  · rw [sum_comm, sum_congr rfl fun i _ ↦ half _ (C.HZ i) ψ hψ (sum_inner_pauliZString ψ _),
      sum_comm]
    exact sum_congr rfl fun q _ ↦ by rw [count, sum_mul]

/-- A circuit of two-qubit gates of depth `d` has width `2 ^ d`. -/
theorem hasCone_circuit {d : ℕ} {U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (h : IsTwoQubitCircuit d U) : HasCone U (2 ^ d) := by
  obtain ⟨L, hL, rfl⟩ := h
  have := hasCone_list_prod (K := 2) (List.ofFn L).reverse fun u hu ↦ by
    rw [List.mem_reverse, List.mem_ofFn] at hu
    obtain ⟨j, rfl⟩ := hu
    obtain ⟨m, g, A, hA, hcard, hg, e⟩ := hL j
    rw [e]
    exact hasCone_layer (by norm_num) g A hA hg hcard
  simpa using this

/-- **Low energy for a clustered code forces depth.** -/
theorem exists_depth_bound {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ ε K : ℝ, 0 < ε ∧ 1 < K ∧ ∀ {n mX mZ : ℕ} (C : CSSCode n mX mZ),
      4 * (mX + mZ) ≤ 3 * n →
      (∀ x : Fin n → ZMod 2, (hammingNorm x : ℝ) ≤ c₂ * n →
        ∃ u, (hammingNorm (x + Matrix.vecMul u C.HZ) : ℝ) ≤ c₁ * hammingNorm (C.HX.mulVec x)) →
      (∀ x : Fin n → ZMod 2, (hammingNorm x : ℝ) ≤ c₂ * n →
        ∃ u, (hammingNorm (x + Matrix.vecMul u C.HX) : ℝ) ≤ c₁ * hammingNorm (C.HZ.mulVec x)) →
      ∀ (d : ℕ) (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ), IsPreparableInDepth d ρ →
        energy C.hamiltonian ρ ≤ ε * n → (n : ℝ) ≤ K * (4 : ℝ) ^ d := by
  obtain ⟨ε, K, hε, hK, h⟩ := exists_width_bound hc₁ hc₂
  refine ⟨ε, K, hε, hK, fun {n mX mZ} C hrate hX hZ d ρ hρ hE ↦ ?_⟩
  obtain ⟨a, U, hU, rfl⟩ := hρ
  set ψ := (U : QubitSpace (Fin n ⊕ Fin a) →L[ℂ] QubitSpace (Fin n ⊕ Fin a))
    (EuclideanSpace.single 0 1) with hψ
  have hψn : ‖ψ‖ = 1 := by rw [hψ, norm_unitary_apply, PiLp.norm_single]; simp
  rw [energy_hamiltonian_reduced C ψ hψn] at hE
  have pos : ∀ (r : ℕ) (H : Matrix (Fin r) (Fin n) (ZMod 2)) (χ : QubitSpace (Fin n ⊕ Fin a)),
      0 ≤ ∑ q, (hammingNorm (H.mulVec fun j ↦ q (.inl j)) : ℝ) * ‖χ.ofLp q‖ ^ 2 :=
    fun r H χ ↦ sum_nonneg fun q _ ↦ by positivity
  have hb := h C.HX C.HZ C.orthogonal hrate hX hZ (physical n a) U (2 ^ d) Nat.one_le_two_pow
    (hasCone_circuit hU) (le_trans (le_add_of_nonneg_left (pos _ C.HX _)) hE)
    (le_trans (le_add_of_nonneg_right (pos _ C.HZ ψ)) hE)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm d 2, pow_mul] at hb
  norm_num at hb
  exact hb

end Quantum.NLTS
