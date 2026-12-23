/-
The sign functional and the sign vector of the tensor-space representation on words.
-/
import Canon.Lemmas.QuantumMatrix.WordMonomial
import Canon.Lemmas.Hecke.TensorSign

/-!
# The sign functional on words and the quantum determinant

Let `q` be a unit of a commutative ring `R`. On the free module on the words of length `n` in
`n` letters the Hecke algebra with parameter `q ^ 2` acts by the exchange operators
`HeckeAlgebraB.TensorRep.op (q ^ 2) q (fun _ => q ^ 2)` at neighbouring positions.

* `QuantumGroup.FRT.signCoeff q w` is `(-q)⁻¹ ^ ℓ(w)` for a word `w` with distinct letters, `ℓ(w)`
  its number of inversions, and `0` for a word with a repeated letter.
* `QuantumGroup.FRT.signFn q n` is the linear functional with these values on the basis vectors,
  and `QuantumGroup.FRT.signVec q n` the vector with these coefficients. Every exchange operator at
  neighbouring positions multiplies both by `-1` (`signFn_comp_op`, `op_signVec`).
* The values of the sign functional on the permutation words are the coefficients of the quantum
  determinant: `qdet q X = ∑ σ, signFn q n (bas σ) • wordMonomial X σ id`
  (`qdet_eq_sum_signFn`).
* If `R` has no zero divisors and `1 + q ^ 2 ≠ 0`, a vector multiplied by `-1` by all the exchange
  operators at neighbouring positions is the multiple of `signVec q n` by its coefficient at the
  identity word (`eq_smul_signVec`), and a functional with this property is the multiple of
  `signFn q n` by its value at the identity word (`eq_smul_signFn`). Hence an element `ε` of the
  Hecke algebra with `T j * ε = -ε = ε * T j` for all `j` acts on words by
  `x ↦ (c * signFn q n x) • signVec q n` for a scalar `c` (`rep_eq_smul_signVec_of_sign`).
-/

open HeckeAlgebraB.TensorRep (bas op posL posR)

namespace QuantumGroup

section Inversions

variable {n : ℕ}

/-- The exchange of two neighbouring positions keeps the order of every other pair of
positions. -/
theorem swap_lt_swap_of_ne {u v : Fin n} (huv : v.val = u.val + 1) {a b : Fin n} (hab : a < b)
    (hne : ¬(a = u ∧ b = v)) : Equiv.swap u v a < Equiv.swap u v b := by
  have hne' : ¬(a.val = u.val ∧ b.val = v.val) := fun h => hne ⟨Fin.ext h.1, Fin.ext h.2⟩
  rw [Fin.lt_def] at hab
  simp only [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

/-- Exchanging two neighbouring entries of a sequence that are in increasing order adds one
inversion. -/
theorem inversions_comp_swap_of_lt (w : Fin n → Fin n) {u v : Fin n} (huv : v.val = u.val + 1)
    (h : w u < w v) : inversions (w ∘ Equiv.swap u v) = inversions w + 1 := by
  classical
  have hu : u < v := by
    rw [Fin.lt_def]
    omega
  have key : (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ (w ∘ Equiv.swap u v) p.2 < (w ∘ Equiv.swap u v) p.1) =
      insert (u, v) ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).image
        (Prod.map (Equiv.swap u v) (Equiv.swap u v))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
      Prod.mk.injEq, Function.comp_apply, Prod.exists, Prod.map_apply]
    constructor
    · rintro ⟨hab, hw⟩
      by_cases hne : a = u ∧ b = v
      · exact Or.inl hne
      · exact Or.inr ⟨Equiv.swap u v a, Equiv.swap u v b,
          ⟨swap_lt_swap_of_ne huv hab hne, hw⟩, Equiv.swap_apply_self u v a,
          Equiv.swap_apply_self u v b⟩
    · rintro (⟨rfl, rfl⟩ | ⟨a', b', ⟨hab', hw'⟩, rfl, rfl⟩)
      · refine ⟨hu, ?_⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact h
      · have hne : ¬(a' = u ∧ b' = v) := by
          rintro ⟨rfl, rfl⟩
          exact lt_asymm h hw'
        refine ⟨swap_lt_swap_of_ne huv hab' hne, ?_⟩
        rw [Equiv.swap_apply_self, Equiv.swap_apply_self]
        exact hw'
  have hnot : (u, v) ∉ (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ w p.2 < w p.1).image (Prod.map (Equiv.swap u v) (Equiv.swap u v)) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
      Prod.map_apply, Prod.mk.injEq, not_exists, not_and]
    rintro a b ⟨hab, -⟩ ha hb
    have ha' : a = v := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at ha
      exact ha
    have hb' : b = u := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hb
      exact hb
    rw [ha', hb'] at hab
    exact lt_asymm hab hu
  rw [inversions, key, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _
    ((Equiv.swap u v).injective.prodMap (Equiv.swap u v).injective)]
  rfl

end Inversions

namespace FRT

section Coefficients

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The coefficient of a word of length `n` in `n` letters in the sign functional and in the sign
vector: `(-q)⁻¹` to the number of inversions if the letters of the word are distinct, and `0` if a
letter repeats. -/
def signCoeff (q : Rˣ) (w : Fin n → Fin n) : R :=
  open Classical in if Function.Injective w then (-(↑q⁻¹ : R)) ^ inversions w else 0

/-- The sign coefficient of a word with distinct letters. -/
theorem signCoeff_of_injective (q : Rˣ) {w : Fin n → Fin n} (hw : Function.Injective w) :
    signCoeff q w = (-(↑q⁻¹ : R)) ^ inversions w :=
  if_pos hw

/-- The sign coefficient of a word with a repeated letter is zero. -/
theorem signCoeff_of_not_injective (q : Rˣ) {w : Fin n → Fin n} (hw : ¬Function.Injective w) :
    signCoeff q w = 0 :=
  if_neg hw

/-- The sign coefficient of the identity word is `1`. -/
theorem signCoeff_id (q : Rˣ) : signCoeff q (id : Fin n → Fin n) = 1 := by
  rw [signCoeff_of_injective q Function.injective_id, inversions_id, pow_zero]

/-- The sign coefficient of the word of a permutation. -/
theorem signCoeff_perm (q : Rˣ) (σ : Equiv.Perm (Fin n)) :
    signCoeff q (σ : Fin n → Fin n) = (-(↑q⁻¹ : R)) ^ inversions σ :=
  signCoeff_of_injective q σ.injective

/-- A word has distinct letters exactly when the word with two letters exchanged has. -/
theorem injective_comp_swap_iff (w : Fin n → Fin n) (u v : Fin n) :
    Function.Injective (w ∘ Equiv.swap u v) ↔ Function.Injective w :=
  ⟨fun h => by
    have h' := h.comp (Equiv.swap u v).injective
    rwa [HeckeAlgebraB.TensorRep.comp_swap_swap] at h',
   fun h => h.comp (Equiv.swap u v).injective⟩

/-- Exchanging two neighbouring letters in increasing order multiplies the sign coefficient by
`(-q)⁻¹`. -/
theorem signCoeff_comp_swap_of_lt (q : Rˣ) (w : Fin n → Fin n) {u v : Fin n}
    (huv : v.val = u.val + 1) (h : w u < w v) :
    signCoeff q (w ∘ Equiv.swap u v) = -(↑q⁻¹ : R) * signCoeff q w := by
  by_cases hw : Function.Injective w
  · rw [signCoeff_of_injective q hw,
      signCoeff_of_injective q ((injective_comp_swap_iff w u v).2 hw),
      inversions_comp_swap_of_lt w huv h, pow_succ']
  · rw [signCoeff_of_not_injective q hw,
      signCoeff_of_not_injective q (mt (injective_comp_swap_iff w u v).1 hw), mul_zero]

/-- The sign coefficients are an eigenvector, for the eigenvalue `-1`, of the matrix of every
exchange operator at two neighbouring positions. -/
theorem al_mul_signCoeff_add (q : Rˣ) (w : Fin n → Fin n) {u v : Fin n}
    (huv : v.val = u.val + 1) :
    al q (w u) (w v) * signCoeff q w + be q (w u) (w v) * signCoeff q (w ∘ Equiv.swap u v) =
      -signCoeff q w := by
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  have hne : u ≠ v := by
    rintro rfl
    omega
  rcases lt_trichotomy (w u) (w v) with h | h | h
  · rw [al, be, HeckeAlgebraB.TensorRep.alpha_of_lt _ _ h, HeckeAlgebraB.TensorRep.beta_of_lt _ h,
      signCoeff_comp_swap_of_lt q w huv h]
    linear_combination (-signCoeff q w) * hq
  · have hw : ¬Function.Injective w := fun hinj => hne (hinj h)
    rw [signCoeff_of_not_injective q hw,
      signCoeff_of_not_injective q (mt (injective_comp_swap_iff w u v).1 hw)]
    ring
  · have h' : (w ∘ Equiv.swap u v) u < (w ∘ Equiv.swap u v) v := by
      simpa using h
    have e := signCoeff_comp_swap_of_lt q (w ∘ Equiv.swap u v) huv h'
    rw [HeckeAlgebraB.TensorRep.comp_swap_swap] at e
    rw [al, be, HeckeAlgebraB.TensorRep.alpha_of_gt _ _ h, HeckeAlgebraB.TensorRep.beta_of_gt _ h,
      e]
    linear_combination (-(q : R) * signCoeff q (w ∘ Equiv.swap u v)) * hq

end Coefficients

section Functional

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The sign functional on the free module on the words of length `n` in `n` letters: its value
on the basis vector of a word is the sign coefficient of the word. -/
noncomputable def signFn (q : Rˣ) (n : ℕ) : ((Fin n → Fin n) →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R (signCoeff q)

/-- The sign functional on a basis vector. -/
theorem signFn_bas (q : Rˣ) (w : Fin n → Fin n) : signFn q n (bas w) = signCoeff q w := by
  simp [signFn, bas]

/-- The sign functional is `1` on the identity word. -/
theorem signFn_bas_id (q : Rˣ) : signFn q n (bas (id : Fin n → Fin n)) = 1 := by
  rw [signFn_bas, signCoeff_id]

/-- The sign functional vanishes on the words with a repeated letter. -/
theorem signFn_bas_of_not_injective (q : Rˣ) {w : Fin n → Fin n} (hw : ¬Function.Injective w) :
    signFn q n (bas w) = 0 := by
  rw [signFn_bas, signCoeff_of_not_injective q hw]

/-- The sign functional in coordinates. -/
theorem signFn_apply (q : Rˣ) (x : (Fin n → Fin n) →₀ R) :
    signFn q n x = ∑ w, x w * signCoeff q w := by
  rw [signFn, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype x (fun w a => a • signCoeff q w) fun w => zero_smul R _]
  simp only [smul_eq_mul]

/-- Every exchange operator at two neighbouring positions changes the sign of the sign
functional. -/
theorem signFn_comp_op (q : Rˣ) {u v : Fin n} (huv : v.val = u.val + 1) :
    signFn q n ∘ₗ op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) u v = -signFn q n := by
  apply HeckeAlgebraB.TensorRep.hom_ext_bas
  intro w
  rw [LinearMap.comp_apply, HeckeAlgebraB.TensorRep.op_bas, map_add, map_smul, map_smul,
    LinearMap.neg_apply, signFn_bas, signFn_bas, smul_eq_mul, smul_eq_mul]
  exact al_mul_signCoeff_add q w huv

/-- Every generator of the Hecke algebra changes the sign of the sign functional. -/
theorem signFn_rep_T (q : Rˣ) (j : Fin (n - 1)) (x : (Fin n → Fin n) →₀ R) :
    signFn q n (HeckeAlgebraB.TensorRep.rep ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2)
      (sq (q : R)).symm (fun _ => Or.inl rfl) n (HeckeAlgebraB.T _ _ j) x) = -signFn q n x := by
  rw [HeckeAlgebraB.TensorRep.rep_T]
  exact congrArg (fun φ : ((Fin n → Fin n) →₀ R) →ₗ[R] R => φ x)
    (signFn_comp_op q (u := posL j) (v := posR j) rfl)

/-- The coefficients of the quantum determinant are the values of the sign functional on the
permutation words: `det_q X = ∑ σ, signFn (e_σ) • X (σ 0) 0 * ⋯ * X (σ (n-1)) (n-1)`. -/
theorem qdet_eq_sum_signFn {B : Type*} [Ring B] [Algebra R B] (q : Rˣ)
    (X : Fin n → Fin n → B) :
    qdet q X = ∑ σ : Equiv.Perm (Fin n),
      signFn q n (bas (σ : Fin n → Fin n)) • wordMonomial X (σ : Fin n → Fin n) id := by
  unfold qdet
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [signFn_bas, signCoeff_perm]
  rfl

/-- The quantum determinant as a sum over all words, with the values of the sign functional as
coefficients. -/
theorem qdet_eq_sum_signFn_words {B : Type*} [Ring B] [Algebra R B] (q : Rˣ)
    (X : Fin n → Fin n → B) :
    qdet q X = ∑ w : Fin n → Fin n, signFn q n (bas w) • wordMonomial X w id := by
  rw [qdet_eq_sum_signFn]
  exact sum_perm_eq_sum_fun (fun w => signFn q n (bas w) • wordMonomial X w id) fun w hw => by
    rw [signFn_bas_of_not_injective q hw, zero_smul]

end Functional

section Vector

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The sign vector in the free module on the words of length `n` in `n` letters: the coefficient
of a word is its sign coefficient. -/
noncomputable def signVec (q : Rˣ) (n : ℕ) : (Fin n → Fin n) →₀ R :=
  Finsupp.equivFunOnFinite.symm (signCoeff q)

/-- The coefficients of the sign vector. -/
theorem signVec_apply (q : Rˣ) (w : Fin n → Fin n) : signVec q n w = signCoeff q w :=
  rfl

/-- Every exchange operator at two neighbouring positions changes the sign of the sign vector. -/
theorem op_signVec (q : Rˣ) {u v : Fin n} (huv : v.val = u.val + 1) :
    op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) u v (signVec q n) = -signVec q n := by
  ext w
  rw [HeckeAlgebraB.TensorRep.op_apply, Finsupp.neg_apply, signVec_apply, signVec_apply]
  exact al_mul_signCoeff_add q w huv

/-- The value of the sign functional on the sign vector is the sum of the squares of the sign
coefficients. -/
theorem signFn_signVec (q : Rˣ) :
    signFn q n (signVec q n) = ∑ w : Fin n → Fin n, signCoeff q w ^ 2 := by
  rw [signFn_apply]
  exact Finset.sum_congr rfl fun w _ => by rw [signVec_apply, sq]

end Vector

section Unique

variable {R : Type*} [CommRing R] [NoZeroDivisors R] {n : ℕ}

/-- For a vector multiplied by `-1` by all the exchange operators at neighbouring positions, the
words whose coefficient vanishes are stable under the permutations of the positions. -/
theorem apply_comp_perm_eq_zero {q : Rˣ} (hq1 : 1 + (q : R) ^ 2 ≠ 0) {x : (Fin n → Fin n) →₀ R}
    (hx : ∀ i : Fin (n - 1),
      op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) (posL i) (posR i) x = -x)
    (π : Equiv.Perm (Fin n)) {f : Fin n → Fin n} (hf : x f = 0) : x (f ∘ π) = 0 := by
  have : Nontrivial R := ⟨⟨_, _, hq1⟩⟩
  have hq0 : (q : R) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
  cases n with
  | zero =>
    rw [Subsingleton.elim π 1, Equiv.Perm.coe_one, Function.comp_id]
    exact hf
  | succ m =>
    induction π using Submonoid.induction_of_closure_eq_top_right
      (Equiv.Perm.mclosure_swap_castSucc_succ m) with
    | one =>
      rw [Equiv.Perm.coe_one, Function.comp_id]
      exact hf
    | mul_right π σ hσ ih =>
      obtain ⟨i, rfl⟩ := hσ
      refine HeckeAlgebraB.TensorRep.apply_eq_zero_of_op_eq_neg_of_swap hq0 hq1
        (hx (i : Fin (m + 1 - 1))) (f := f ∘ ⇑(π * Equiv.swap i.castSucc i.succ)) ?_
      have e : (f ∘ ⇑(π * Equiv.swap i.castSucc i.succ)) ∘
          Equiv.swap (posL (n := m + 1) i) (posR (n := m + 1) i) = f ∘ π := by
        funext p
        change f (π (Equiv.swap i.castSucc i.succ (Equiv.swap i.castSucc i.succ p))) = f (π p)
        rw [Equiv.swap_apply_self]
      rw [e]
      exact ih

/-- A vector multiplied by `-1` by all the exchange operators at neighbouring positions has no
coefficient at the words with a repeated letter. -/
theorem apply_eq_zero_of_not_injective {q : Rˣ} (hq1 : 1 + (q : R) ^ 2 ≠ 0)
    {x : (Fin n → Fin n) →₀ R}
    (hx : ∀ i : Fin (n - 1),
      op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) (posL i) (posR i) x = -x)
    {f : Fin n → Fin n} (hf : ¬Function.Injective f) : x f = 0 := by
  obtain ⟨a, b, hfab, hab⟩ := Function.not_injective_iff.1 hf
  have hn : 2 ≤ n := by
    have ha := a.isLt
    have hb := b.isLt
    have := Fin.val_ne_of_ne hab
    omega
  -- a permutation of the positions that brings the two equal letters to the first two positions
  let i : Fin (n - 1) := ⟨0, by omega⟩
  have huv : (posL i : Fin n) ≠ posR i := by
    simp [posL, posR, Fin.ext_iff]
  let π : Equiv.Perm (Fin n) :=
    Equiv.swap (Equiv.swap (posL i) a (posR i)) b * Equiv.swap (posL i) a
  have h1 : π (posL i) = a := by
    change Equiv.swap (Equiv.swap (posL i) a (posR i)) b (Equiv.swap (posL i) a (posL i)) = a
    rw [Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hab
    intro h
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
    exact huv h.symm
  have h2 : π (posR i) = b := by
    change Equiv.swap (Equiv.swap (posL i) a (posR i)) b (Equiv.swap (posL i) a (posR i)) = b
    rw [Equiv.swap_apply_left]
  have h3 : x (f ∘ π) = 0 :=
    HeckeAlgebraB.TensorRep.apply_eq_zero_of_op_eq_neg_of_eq hq1 (hx i) (f := f ∘ π) (by
      rw [Function.comp_apply, Function.comp_apply, h1, h2, hfab])
  have h4 := apply_comp_perm_eq_zero hq1 hx π⁻¹ h3
  have e : (f ∘ π) ∘ ⇑π⁻¹ = f := by
    funext p
    simp
  rwa [e] at h4

/-- A vector multiplied by `-1` by all the exchange operators at neighbouring positions is zero as
soon as its coefficient at the identity word is zero. -/
theorem eq_zero_of_apply_id_eq_zero {q : Rˣ} (hq1 : 1 + (q : R) ^ 2 ≠ 0)
    {x : (Fin n → Fin n) →₀ R}
    (hx : ∀ i : Fin (n - 1),
      op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) (posL i) (posR i) x = -x)
    (h0 : x id = 0) : x = 0 := by
  ext f
  rw [Finsupp.zero_apply]
  by_cases hf : Function.Injective f
  · have h := apply_comp_perm_eq_zero hq1 hx
      (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)) h0
    exact h
  · exact apply_eq_zero_of_not_injective hq1 hx hf

/-- **Sign vectors on words.** A vector multiplied by `-1` by all the exchange operators at
neighbouring positions is the multiple of the sign vector by its coefficient at the identity
word. -/
theorem eq_smul_signVec {q : Rˣ} (hq1 : 1 + (q : R) ^ 2 ≠ 0) {x : (Fin n → Fin n) →₀ R}
    (hx : ∀ i : Fin (n - 1),
      op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) (posL i) (posR i) x = -x) :
    x = x id • signVec q n := by
  have hy : ∀ i : Fin (n - 1),
      op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) (posL i) (posR i)
        (x - x id • signVec q n) = -(x - x id • signVec q n) := by
    intro i
    rw [map_sub, map_smul, hx i, op_signVec q (u := posL i) (v := posR i) rfl]
    module
  have h0 : (x - x id • signVec q n) id = 0 := by
    rw [Finsupp.sub_apply, Finsupp.smul_apply, signVec_apply, signCoeff_id, smul_eq_mul, mul_one,
      sub_self]
  exact sub_eq_zero.1 (eq_zero_of_apply_id_eq_zero hq1 hy h0)

/-- **Sign functionals on words.** A linear functional whose sign is changed by all the exchange
operators at neighbouring positions is the multiple of the sign functional by its value at the
identity word. -/
theorem eq_smul_signFn {q : Rˣ} (hq1 : 1 + (q : R) ^ 2 ≠ 0)
    {φ : ((Fin n → Fin n) →₀ R) →ₗ[R] R}
    (hφ : ∀ i : Fin (n - 1),
      φ ∘ₗ op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) (posL i) (posR i) = -φ) :
    φ = φ (bas id) • signFn q n := by
  -- the vector of the values of `φ` is a sign vector
  have hx : ∀ i : Fin (n - 1),
      op ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2) (posL i) (posR i)
        (Finsupp.equivFunOnFinite.symm fun w : Fin n → Fin n => φ (bas w)) =
      -(Finsupp.equivFunOnFinite.symm fun w : Fin n → Fin n => φ (bas w)) := by
    intro i
    ext w
    have h := congrArg (fun ψ : ((Fin n → Fin n) →₀ R) →ₗ[R] R => ψ (bas w)) (hφ i)
    simp only [LinearMap.comp_apply, HeckeAlgebraB.TensorRep.op_bas, map_add, map_smul,
      smul_eq_mul, LinearMap.neg_apply] at h
    rw [HeckeAlgebraB.TensorRep.op_apply, Finsupp.neg_apply]
    exact h
  have h := eq_smul_signVec hq1 hx
  apply HeckeAlgebraB.TensorRep.hom_ext_bas
  intro w
  have hw := congrArg (fun y : (Fin n → Fin n) →₀ R => y w) h
  rw [LinearMap.smul_apply, signFn_bas, smul_eq_mul]
  exact hw

/-- **Sign elements act with rank at most one.** An element `ε` of the Hecke algebra on `n`
strands with `T j * ε = -ε = ε * T j` for every generator acts on the words of length `n` in `n`
letters by `x ↦ (c * signFn x) • signVec`, where `c` is the coefficient of the identity word in
the image of the identity word. -/
theorem rep_eq_smul_signVec_of_sign {q : Rˣ} (hq1 : 1 + (q : R) ^ 2 ≠ 0)
    (ε : HeckeAlgebraB R ((q : R) ^ 2 - 1) ((q : R) ^ 2) n)
    (h1 : ∀ j : Fin (n - 1), HeckeAlgebraB.T _ _ j * ε = -ε)
    (h2 : ∀ j : Fin (n - 1), ε * HeckeAlgebraB.T _ _ j = -ε) (x : (Fin n → Fin n) →₀ R) :
    HeckeAlgebraB.TensorRep.rep ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2)
        (sq (q : R)).symm (fun _ => Or.inl rfl) n ε x =
      (HeckeAlgebraB.TensorRep.rep ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2)
        (sq (q : R)).symm (fun _ => Or.inl rfl) n ε (bas id) id * signFn q n x) •
          signVec q n := by
  set ρ := HeckeAlgebraB.TensorRep.rep ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2)
    (sq (q : R)).symm (fun _ => Or.inl rfl) n with hρ
  -- the image of any vector is a sign vector
  have hvec : ∀ y : (Fin n → Fin n) →₀ R, ρ ε y = ρ ε y id • signVec q n := by
    intro y
    refine eq_smul_signVec hq1 fun i => ?_
    rw [← HeckeAlgebraB.TensorRep.rep_T ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2)
      (sq (q : R)).symm (fun _ => Or.inl rfl) i, ← hρ, ← Module.End.mul_apply, ← map_mul, h1 i,
      map_neg, LinearMap.neg_apply]
  -- the coefficient at the identity word is a sign functional
  have hfn : (Finsupp.lapply (id : Fin n → Fin n)) ∘ₗ ρ ε =
      ((Finsupp.lapply (id : Fin n → Fin n)) ∘ₗ ρ ε) (bas id) • signFn q n := by
    refine eq_smul_signFn hq1 fun i => ?_
    rw [← HeckeAlgebraB.TensorRep.rep_T ((q : R) ^ 2) (q : R) (fun _ : Fin n => (q : R) ^ 2)
      (sq (q : R)).symm (fun _ => Or.inl rfl) i, ← hρ, LinearMap.comp_assoc,
      ← Module.End.mul_eq_comp, ← map_mul, h2 i, map_neg, LinearMap.comp_neg]
  have hx := congrArg (fun φ : ((Fin n → Fin n) →₀ R) →ₗ[R] R => φ x) hfn
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, LinearMap.smul_apply, smul_eq_mul] at hx
  rw [hvec x, hx]

end Unique

end FRT

end QuantumGroup
