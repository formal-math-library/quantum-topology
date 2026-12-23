/-
The kernel of the quantum antisymmetriser on words with as many letters as positions.
-/
import Canon.Lemmas.QuantumMatrix.SignFunctional
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The kernel of the quantum antisymmetriser

On the words of length `n` in `n` letters the exchange operator of parameter `q ^ 2`, divided by
`q`, is the braiding `T i` of the vector representation of quantum `sl(n)`. For any choice of a
word of least length for each permutation, the sum over the permutations of the operators
`(-q⁻¹) ^ ℓ(σ) • T_σ` has the matrix `signCoeff q w * signCoeff q w'`: it is the tensor product of
the sign vector and the sign functional. This is the identity behind the relation that joins a
sink and a source in the skein theory of quantum `sl(n)`.

## Main results

* `SLnSkein.adjWord_apply_id`: a word of least length sends the identity word to a power of `q`
  times the word of the inverse permutation.
* `SLnSkein.sum_smul_adjWord_apply`: the kernel of the antisymmetriser.
-/

open HeckeAlgebraB.TensorRep (bas op posL posR)
open QuantumGroup (inversions)
open QuantumGroup.FRT (signCoeff signVec)

noncomputable section

namespace SLnSkein

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- The permutation of the product of the adjacent transpositions of a word. -/
def adjPerm (L : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  (L.map fun i => Equiv.swap (posL i) (posR i)).prod

/-- The product of the exchange operators along a word. -/
def adjWord (q : R) (L : List (Fin (m - 1))) : Module.End R ((Fin m → Fin n) →₀ R) :=
  (L.map fun i => op (q ^ 2) q (fun _ : Fin n => q ^ 2) (posL i) (posR i)).prod

/-- The word of the empty list. -/
theorem adjWord_nil (q : R) :
    (adjWord q ([] : List (Fin (m - 1))) : Module.End R ((Fin m → Fin n) →₀ R)) = 1 := rfl

/-- The operator of a word with a letter put in front. -/
theorem adjWord_cons (q : R) (i : Fin (m - 1)) (L : List (Fin (m - 1))) :
    (adjWord q (i :: L) : Module.End R ((Fin m → Fin n) →₀ R)) =
      op (q ^ 2) q (fun _ : Fin n => q ^ 2) (posL i) (posR i) * adjWord q L := rfl

/-- The operator of a word with a letter put at the end. -/
theorem adjWord_concat (q : R) (L : List (Fin (m - 1))) (i : Fin (m - 1)) :
    (adjWord q (L ++ [i]) : Module.End R ((Fin m → Fin n) →₀ R)) =
      adjWord q L * op (q ^ 2) q (fun _ : Fin n => q ^ 2) (posL i) (posR i) := by
  simp [adjWord]

/-- The permutation of a reversed word is the inverse permutation. -/
theorem adjPerm_reverse (L : List (Fin (n - 1))) : adjPerm L.reverse = (adjPerm L)⁻¹ := by
  simp [adjPerm, List.prod_inv_reverse, List.map_reverse, Function.comp_def]

/-- An adjacent transposition adds at most one inversion. -/
theorem inversions_comp_adj_le (f : Fin n → Fin n) (hf : Function.Injective f)
    (i : Fin (n - 1)) :
    inversions (f ∘ Equiv.swap (posL i) (posR i)) ≤ inversions f + 1 := by
  have huv : (posR i : Fin n).val = (posL i : Fin n).val + 1 := rfl
  rcases lt_trichotomy (f (posL i)) (f (posR i)) with h | h | h
  · exact (QuantumGroup.inversions_comp_swap_of_lt f huv h).le
  · exact absurd (congrArg Fin.val (hf h)) (by simp [posL, posR])
  · have h' := QuantumGroup.inversions_comp_swap_of_lt (f ∘ Equiv.swap (posL i) (posR i)) huv
      (by simpa using h)
    rw [HeckeAlgebraB.TensorRep.comp_swap_swap] at h'
    omega

/-- The inversions of the word of the inverse permutation are at most the length of a word. -/
theorem inversions_adjPerm_inv_le : ∀ L : List (Fin (n - 1)),
    inversions (⇑(adjPerm L)⁻¹) ≤ L.length
  | [] => by simp [adjPerm, QuantumGroup.inversions_id]
  | i :: L => by
    have h : ⇑(adjPerm (i :: L))⁻¹ = ⇑(adjPerm L)⁻¹ ∘ Equiv.swap (posL i) (posR i) := by
      funext p
      simp [adjPerm]
    rw [h, List.length_cons]
    exact (inversions_comp_adj_le _ (adjPerm L)⁻¹.injective i).trans
      (Nat.succ_le_succ (inversions_adjPerm_inv_le L))

/-- A word of least length sends the identity word to a power of `q` times the word of the
inverse permutation. -/
theorem adjWord_apply_id (q : R) : ∀ L : List (Fin (n - 1)),
    inversions (⇑(adjPerm L)⁻¹) = L.length →
      adjWord q L (bas id) = q ^ L.length • bas (⇑(adjPerm L)⁻¹)
  | [], _ => by simp [adjWord, adjPerm]
  | i :: L, hL => by
    have h : ⇑(adjPerm (i :: L))⁻¹ = ⇑(adjPerm L)⁻¹ ∘ Equiv.swap (posL i) (posR i) := by
      funext p
      simp [adjPerm]
    have hinj : Function.Injective ⇑(adjPerm L)⁻¹ := (adjPerm L)⁻¹.injective
    have h1 := inversions_adjPerm_inv_le L
    have h2 := inversions_comp_adj_le _ hinj i
    rw [h, List.length_cons] at hL
    have hlt : (adjPerm L)⁻¹ (posL i) < (adjPerm L)⁻¹ (posR i) := by
      rcases lt_trichotomy ((adjPerm L)⁻¹ (posL i)) ((adjPerm L)⁻¹ (posR i)) with h' | h' | h'
      · exact h'
      · exact absurd (congrArg Fin.val (hinj h')) (by simp [posL, posR])
      · have h3 := QuantumGroup.inversions_comp_swap_of_lt
          (⇑(adjPerm L)⁻¹ ∘ Equiv.swap (posL i) (posR i))
          (u := posL i) (v := posR i) rfl (by simpa using h')
        rw [HeckeAlgebraB.TensorRep.comp_swap_swap] at h3
        omega
    rw [adjWord_cons, Module.End.mul_apply, adjWord_apply_id q L (by omega), map_smul,
      HeckeAlgebraB.TensorRep.op_bas, HeckeAlgebraB.TensorRep.alpha_of_lt _ _ hlt,
      HeckeAlgebraB.TensorRep.beta_of_lt _ hlt, zero_smul, zero_add, smul_smul, List.length_cons,
      pow_succ, h]

/-- The matrix of an exchange operator is symmetric. -/
theorem op_bas_apply_comm (q : R) (u v : Fin m) (f g : Fin m → Fin n) :
    op (q ^ 2) q (fun _ : Fin n => q ^ 2) u v (bas f) g =
      op (q ^ 2) q (fun _ : Fin n => q ^ 2) u v (bas g) f := by
  classical
  rw [HeckeAlgebraB.TensorRep.op_apply, HeckeAlgebraB.TensorRep.op_apply]
  simp only [HeckeAlgebraB.TensorRep.bas_apply]
  by_cases h1 : f = g
  · subst h1; rfl
  rw [if_neg h1, if_neg (Ne.symm h1)]
  by_cases h2 : f = g ∘ Equiv.swap u v
  · subst h2
    simp [HeckeAlgebraB.TensorRep.comp_swap_swap, HeckeAlgebraB.TensorRep.beta_comm]
  · rw [if_neg h2, if_neg]
    · simp
    · rintro rfl
      exact h2 (HeckeAlgebraB.TensorRep.comp_swap_swap _ _ _).symm

/-- The matrix of a word is the transpose of that of the reversed word. -/
theorem adjWord_bas_apply_reverse (q : R) : ∀ (L : List (Fin (m - 1))) (f g : Fin m → Fin n),
    adjWord q L (bas f) g = adjWord q L.reverse (bas g) f
  | [], f, g => by classical simp [adjWord, HeckeAlgebraB.TensorRep.bas_apply, eq_comm]
  | i :: L, f, g => by
    classical
    have hexp : ∀ x : (Fin m → Fin n) →₀ R, x = ∑ h, x h • bas h := fun x => by
      ext h
      simp [HeckeAlgebraB.TensorRep.bas_apply]
    rw [adjWord_cons, Module.End.mul_apply, List.reverse_cons, adjWord_concat,
      Module.End.mul_apply]
    conv_lhs => rw [hexp (adjWord q L (bas f))]
    conv_rhs =>
      rw [hexp (op (q ^ 2) q (fun _ : Fin n => q ^ 2) (posL i) (posR i) (bas g))]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [op_bas_apply_comm q _ _ h g, adjWord_bas_apply_reverse q L f h, mul_comm]

/-- The operators of words commute with homomorphisms of the ring of scalars. -/
theorem map_adjWord_bas_apply {S : Type*} [CommRing S] (φ : R →+* S) (q : R) :
    ∀ (L : List (Fin (m - 1))) (f g : Fin m → Fin n),
      φ (adjWord q L (bas f) g) = adjWord (φ q) L (bas f) g
  | [], f, g => by classical simp [adjWord, HeckeAlgebraB.TensorRep.bas_apply, apply_ite φ]
  | i :: L, f, g => by
    rw [adjWord_cons, adjWord_cons, Module.End.mul_apply, Module.End.mul_apply,
      HeckeAlgebraB.TensorRep.op_apply, HeckeAlgebraB.TensorRep.op_apply, map_add, map_mul,
      map_mul, map_adjWord_bas_apply φ q L, map_adjWord_bas_apply φ q L]
    simp only [HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, apply_ite φ, map_zero,
      map_sub, map_pow, map_one]

/-- The sum over the permutations of the signed operators of their words. -/
def antisymmetrizer (q : Rˣ) (L : Equiv.Perm (Fin n) → List (Fin (n - 1))) :
    Module.End R ((Fin n → Fin n) →₀ R) :=
  ∑ σ, ((-(↑q⁻¹ : R)) * (↑q⁻¹ : R)) ^ (L σ).length • adjWord (q : R) (L σ)

/-- The sign coefficient commutes with homomorphisms of the ring of scalars. -/
theorem map_signCoeff {S : Type*} [CommRing S] (φ : R →+* S) (q : Rˣ) (w : Fin n → Fin n) :
    φ (signCoeff q w) = signCoeff (Units.map φ.toMonoidHom q) w := by
  simp only [signCoeff, ← map_inv, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  split_ifs <;> simp [map_pow, map_neg]

/-- The matrix of the antisymmetriser commutes with homomorphisms of the ring of scalars. -/
theorem map_antisymmetrizer_bas_apply {S : Type*} [CommRing S] (φ : R →+* S) (q : Rˣ)
    (L : Equiv.Perm (Fin n) → List (Fin (n - 1))) (f g : Fin n → Fin n) :
    φ (antisymmetrizer q L (bas f) g) =
      antisymmetrizer (Units.map φ.toMonoidHom q) L (bas f) g := by
  simp only [antisymmetrizer, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, map_neg, map_adjWord_bas_apply,
    ← map_inv, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]

variable {L : Equiv.Perm (Fin n) → List (Fin (n - 1))}

/-- The antisymmetriser of a choice of least words sends the identity word to the sign vector,
when the permutation of the word of `σ` is `σ⁻¹` read on positions. -/
theorem antisymmetrizer_apply_id (q : Rˣ) (hperm : ∀ σ, adjPerm (L σ) = σ)
    (hlen : ∀ σ : Equiv.Perm (Fin n), (L σ).length = inversions ⇑σ⁻¹) :
    antisymmetrizer q L (bas id) = signVec q n := by
  classical
  simp only [antisymmetrizer, LinearMap.sum_apply, LinearMap.smul_apply]
  ext w
  rw [QuantumGroup.FRT.signVec_apply, Finsupp.finsetSum_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (((-(↑q⁻¹ : R)) * (↑q⁻¹ : R)) ^ (L σ).length • adjWord (q : R) (L σ) (bas id)) w =
        if ⇑σ⁻¹ = w then signCoeff q w else 0 := by
    intro σ
    rw [adjWord_apply_id (q : R) (L σ) (by rw [hperm, hlen]), smul_smul, Finsupp.smul_apply,
      HeckeAlgebraB.TensorRep.bas_apply, hperm, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · subst h
      rw [QuantumGroup.FRT.signCoeff_perm, ← mul_pow, mul_assoc, Units.inv_mul, mul_one, hlen]
    · rfl
  simp only [hterm]
  by_cases hw : Function.Injective w
  · obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin n), ⇑τ = w :=
      ⟨Equiv.ofBijective w (Finite.injective_iff_bijective.1 hw), rfl⟩
    rw [Finset.sum_eq_single τ⁻¹]
    · simp
    · intro σ _ hσ
      rw [if_neg]
      intro h
      exact hσ (by rw [← DFunLike.coe_injective h, inv_inv])
    · simp
  · rw [QuantumGroup.FRT.signCoeff_of_not_injective q hw]
    simp

/-- The inverse of a permutation has as many inversions as the permutation. -/
theorem inversions_perm_inv (σ : Equiv.Perm (Fin n)) : inversions ⇑σ⁻¹ = inversions ⇑σ := by
  refine Finset.card_bij (fun p _ => (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · intro p _ p' _ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.2 h.1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(σ p.2, σ p.1), by simpa using ⟨hp.2, hp.1⟩, by simp⟩

/-- The kernel of the antisymmetriser over a field in which `q ^ 2 ≠ -1`. -/
theorem antisymmetrizer_apply_of_field {K : Type*} [Field K] (q : Kˣ)
    (hq1 : 1 + (q : K) ^ 2 ≠ 0) (hperm : ∀ σ, adjPerm (L σ) = σ)
    (hlen : ∀ σ : Equiv.Perm (Fin n), (L σ).length = inversions σ) (w w' : Fin n → Fin n) :
    antisymmetrizer q L (bas w') w = signCoeff q w * signCoeff q w' := by
  classical
  have hs : (q : K) * q = (q : K) ^ 2 := (sq (q : K)).symm
  set ρ := HeckeAlgebraB.TensorRep.rep ((q : K) ^ 2) (q : K) (fun _ : Fin n => (q : K) ^ 2)
    hs (fun _ => Or.inl rfl) n with hρ
  set ε : HeckeAlgebraB K ((q : K) ^ 2 - 1) ((q : K) ^ 2) n :=
    ∑ σ, ((-(↑q⁻¹ : K)) * (↑q⁻¹ : K)) ^ (L σ).length •
      ((L σ).map (HeckeAlgebraB.T ((q : K) ^ 2 - 1) ((q : K) ^ 2))).prod with hε
  have hX : ρ ε = antisymmetrizer q L := by
    rw [hε, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, map_list_prod, List.map_map]
    congr 2
    exact List.map_congr_left fun i _ => HeckeAlgebraB.TensorRep.rep_T _ _ _ _ _ i
  have hlen' : ∀ σ : Equiv.Perm (Fin n), (L σ).length = inversions ⇑σ⁻¹ := fun σ => by
    rw [hlen, inversions_perm_inv]
  have hid := antisymmetrizer_apply_id q hperm hlen'
  -- left absorption, by faithfulness on the identity word
  have habs : ∀ i, HeckeAlgebraB.T ((q : K) ^ 2 - 1) ((q : K) ^ 2) i * ε = -ε := by
    intro i
    apply HeckeAlgebraB.TensorRep.orbit_injective ((q : K) ^ 2) (q : K)
      (fun _ : Fin n => (q : K) ^ 2) hs (fun _ => Or.inl rfl) q.ne_zero id Function.injective_id
    rw [HeckeAlgebraB.TensorRep.orbit_apply, HeckeAlgebraB.TensorRep.orbit_apply, ← hρ, map_mul,
      map_neg, hρ, HeckeAlgebraB.TensorRep.rep_T, ← hρ, Module.End.mul_apply,
      LinearMap.neg_apply, hX, hid]
    exact QuantumGroup.FRT.op_signVec q rfl
  have hcol : antisymmetrizer q L (bas w') =
      antisymmetrizer q L (bas w') id • signVec q n := by
    refine QuantumGroup.FRT.eq_smul_signVec hq1 fun i => ?_
    rw [← hX, ← HeckeAlgebraB.TensorRep.rep_T ((q : K) ^ 2) (q : K)
      (fun _ : Fin n => (q : K) ^ 2) hs (fun _ => Or.inl rfl) i, ← hρ, ← Module.End.mul_apply,
      ← map_mul, habs i, map_neg, LinearMap.neg_apply]
  -- the row of the identity word, by the transpose
  have hrow : antisymmetrizer q L (bas w') id = signCoeff q w' := by
    have hrev := antisymmetrizer_apply_id q
      (L := fun σ : Equiv.Perm (Fin n) => (L σ⁻¹).reverse)
      (fun σ => by rw [adjPerm_reverse, hperm, inv_inv])
      (fun σ => by rw [List.length_reverse, hlen])
    have hrev' := congrArg (fun y : (Fin n → Fin n) →₀ K => y w') hrev
    rw [QuantumGroup.FRT.signVec_apply] at hrev'
    rw [← hrev']
    simp only [antisymmetrizer, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, List.length_reverse]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
    rw [Equiv.inv_apply, inv_inv, adjWord_bas_apply_reverse]
  have h := congrArg (fun y : (Fin n → Fin n) →₀ K => y w) hcol
  rw [Finsupp.smul_apply, QuantumGroup.FRT.signVec_apply, hrow, smul_eq_mul] at h
  rw [h, mul_comm]

/-- **The kernel of the quantum antisymmetriser.** For a word `L σ` of least length for each
permutation `σ` of `n` letters, the operator `∑ σ, (-q⁻¹) ^ ℓ(σ) • T_σ` on the words of length
`n` in `n` letters, where `T_σ` is the product of the exchange operators along `L σ` divided by
`q ^ ℓ(σ)`, has the entry `signCoeff q w * signCoeff q w'` in the row `w` and the column `w'`. -/
theorem sum_smul_adjWord_apply (q : Rˣ) (hperm : ∀ σ, adjPerm (L σ) = σ)
    (hlen : ∀ σ : Equiv.Perm (Fin n), (L σ).length = inversions σ) (w w' : Fin n → Fin n) :
    antisymmetrizer q L (bas w') w = signCoeff q w * signCoeff q w' := by
  let P := LaurentPolynomial ℤ
  let ι := algebraMap P (FractionRing P)
  let t : Pˣ := ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩
  have hne : 1 + (Units.map ι.toMonoidHom t : FractionRing P) ^ 2 ≠ 0 := by
    have h1 : (1 + (t : P) ^ 2) ≠ 0 := by
      intro h
      have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (1 : ℚˣ)) h
      norm_num [t, LaurentPolynomial.eval₂_T] at h2
    simpa [ι] using (IsFractionRing.injective P (FractionRing P)).ne h1
  have huniv : antisymmetrizer t L (bas w') w = signCoeff t w * signCoeff t w' := by
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_antisymmetrizer_bas_apply ι, map_mul, map_signCoeff ι, map_signCoeff ι]
    exact antisymmetrizer_apply_of_field _ hne hperm hlen w w'
  have hq : Units.map (LaurentPolynomial.eval₂ (Int.castRingHom R) q).toMonoidHom t = q := by
    ext
    simp [t, LaurentPolynomial.eval₂_T]
  have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom R) q) huniv
  rwa [map_antisymmetrizer_bas_apply, map_mul, map_signCoeff, map_signCoeff, hq] at h

end SLnSkein
