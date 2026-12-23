/-
The weight of the standard vectors and the commutator relation for the two rightmost strands.
-/
import Canon.Lemmas.QuantumGroup.StandardVector

/-!
# Weights of the standard vectors

The standard vector of a double Stendhal triple is a weight vector: `K_i ⊗ ⋯ ⊗ K_i` multiplies
it by `q` to the power `(α_i, λ₁ + ⋯ + λ_ℓ)` plus `i · i_a` for each black strand oriented
upwards and minus `i · i_a` for each black strand oriented downwards.  With the relation
`E_i F_j - F_j E_i = δ_ij (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` this gives the commutator relation of
the source for two black strands on the right of all other strands.

## Main results

* `map_mul_raiseGen`: a factor-wise operator passes `E_j` on the first `r` factors.
* `map_opK_orientedFold`, `map_opKInv_orientedFold`: the weight of the fold.
* `standardVector_addStrand_addStrand_oriented`: two more black strands on the right.
* `standardVector_addStrand_addStrand_up_down_of_ne`,
  `standardVector_addStrand_addStrand_up_down_self`: the commutator relation.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I)

section Weight

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- If each `g_m'` with `m' < r` satisfies `g_m' E_j = a E_j g_m'` and commutes with `K_j`, the
factor-wise operator `g` passes `E_j` on the first `r` factors with the factor `a`. -/
theorem map_mul_raiseGen
    (g : ∀ m : Fin l, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) (a : RatFunc ℚ)
    (j : I) (r : ℕ)
    (hE : ∀ m' : Fin l, (m' : ℕ) < r →
      g m' * opE C (lam m') j = a • (opE C (lam m') j * g m'))
    (hK : ∀ m' : Fin l, (m' : ℕ) < r → Commute (g m') (opK C (lam m') j)) :
    (PiTensorProduct.map g : Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) * raiseGen C lam r j =
      a • (raiseGen C lam r j * PiTensorProduct.map g) := by
  rw [raiseGen, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_filter] at hm
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  have h : (fun m' => g m' *
        (if m' < m then opK C (lam m') j else if m' = m then opE C (lam m') j else 1)) =
      Function.update (fun m' =>
        (if m' < m then opK C (lam m') j else if m' = m then opE C (lam m') j else 1) * g m') m
        (a • (opE C (lam m) j * g m)) := by
    funext m'
    by_cases h1 : m' = m
    · subst h1
      rw [Function.update_self, if_neg (lt_irrefl _), if_pos rfl]
      exact hE m' hm.2
    · rw [Function.update_of_ne h1]
      by_cases h2 : m' < m
      · rw [if_pos h2]
        exact (hK m' (lt_trans (Fin.lt_def.mp h2) hm.2)).eq
      · rw [if_neg h2, if_neg h1, mul_one, one_mul]
  rw [h, PiTensorProduct.map_update_smul]
  congr 2
  refine Function.update_eq_self_iff.mpr ?_
  rw [if_neg (lt_irrefl _), if_pos rfl]

/-- `K_i ⊗ ⋯ ⊗ K_i` passes `F_j` on the first `r` factors with the factor `q^(-i·j)`. -/
theorem map_opK_mul_lowerGen (i j : I) (r : ℕ) :
    (PiTensorProduct.map (fun m => opK C (lam m) i) : Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) * lowerGen C lam r j =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) •
        (lowerGen C lam r j * PiTensorProduct.map fun m => opK C (lam m) i) :=
  map_mul_lowerGen C lam _ _ j r
    (fun m' _ => LinearMap.ext fun x => opK_opF_general C (lam m') i j x)
    (fun m' _ => LinearMap.ext fun x => opK_opKInv_comm C (lam m') i j x)

/-- `K_i ⊗ ⋯ ⊗ K_i` passes `E_j` on the first `r` factors with the factor `q^(i·j)`. -/
theorem map_opK_mul_raiseGen (i j : I) (r : ℕ) :
    (PiTensorProduct.map (fun m => opK C (lam m) i) : Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m))) * raiseGen C lam r j =
      ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) •
        (raiseGen C lam r j * PiTensorProduct.map fun m => opK C (lam m) i) :=
  map_mul_raiseGen C lam _ _ j r
    (fun m' _ => opK_mul_opE_pair C (lam m') i j)
    (fun m' _ => LinearMap.ext fun x => opK_comm C (lam m') i j x)

/-- The fold is a weight vector: `K_i ⊗ ⋯ ⊗ K_i` multiplies it by `q` to the power
`(α_i, λ₁ + ⋯ + λ_ℓ)` plus `i · i_a` for each strand oriented upwards and minus `i · i_a` for
each strand oriented downwards. -/
theorem map_opK_orientedFold (i : I) (n : ℕ) (seq : Fin n → I) (κ : Fin l → ℕ)
    (up : Fin n → Bool) :
    PiTensorProduct.map (fun m => opK C (lam m) i) (orientedFold C lam n seq κ up) =
      (RatFunc.X : RatFunc ℚ) ^ (((C.d i * ∑ m, lam m i : ℕ) : ℤ) +
          ∑ a, (if up a then 1 else -1) * C.pairing i (seq a)) •
        orientedFold C lam n seq κ up := by
  induction n with
  | zero =>
    rw [orientedFold_zero, map_opK_tprod_vector, Fin.sum_univ_zero, add_zero, zpow_natCast]
  | succ n ih =>
    rw [orientedFold_succ, Fin.sum_univ_castSucc, ← add_assoc]
    by_cases hup : up (Fin.last n) = true
    · have h := LinearMap.congr_fun (map_opK_mul_raiseGen C lam i (seq (Fin.last n))
        (Finset.card {m : Fin l | κ m ≤ n}))
        (orientedFold C lam n (fun a => seq a.castSucc) κ fun a => up a.castSucc)
      rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply] at h
      rw [if_pos hup, if_pos hup, one_mul, h, ih, map_smul, smul_smul,
        ← zpow_add₀ RatFunc.X_ne_zero, add_comm]
    · have h := LinearMap.congr_fun (map_opK_mul_lowerGen C lam i (seq (Fin.last n))
        (Finset.card {m : Fin l | κ m ≤ n}))
        (orientedFold C lam n (fun a => seq a.castSucc) κ fun a => up a.castSucc)
      rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply] at h
      rw [if_neg hup, if_neg hup, neg_one_mul, h, ih, map_smul, smul_smul,
        ← zpow_add₀ RatFunc.X_ne_zero, add_comm]

/-- `K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹` multiplies the fold by the inverse scalar. -/
theorem map_opKInv_orientedFold (i : I) (n : ℕ) (seq : Fin n → I) (κ : Fin l → ℕ)
    (up : Fin n → Bool) :
    PiTensorProduct.map (fun m => opKInv C (lam m) i) (orientedFold C lam n seq κ up) =
      ((RatFunc.X : RatFunc ℚ) ^ (((C.d i * ∑ m, lam m i : ℕ) : ℤ) +
          ∑ a, (if up a then 1 else -1) * C.pairing i (seq a)))⁻¹ •
        orientedFold C lam n seq κ up := by
  have h := congrArg (PiTensorProduct.map fun m => opKInv C (lam m) i)
    (map_opK_orientedFold C lam i n seq κ up)
  rw [← Module.End.mul_apply, (map_opK_mul_map_opKInv C lam i).2, Module.End.one_apply,
    map_smul] at h
  rw [eq_inv_smul_iff₀ (zpow_ne_zero _ RatFunc.X_ne_zero)]
  exact h.symm

end Weight

section Commutator

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- Two more black strands on the right of all strands, the first with label `j` and the second
with label `i`, oriented upwards if `b`, respectively `c`, is true: the standard vector is the
standard vector of the triple without them under `E_j` or `F_j` and then `E_i` or `F_i`. -/
theorem standardVector_addStrand_addStrand_oriented {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) (j i : I) (up : ℕ → Bool) (b c : Bool) :
    Carrier.standardVector C lam ((s.addStrand j).addStrand i)
        (fun a => if a.val = Multiset.card ν then b
          else if a.val = Multiset.card ν + 1 then c else up a.val) =
      (if c then Carrier.piTensorE C lam i else Carrier.piTensorF C lam i)
        ((if b then Carrier.piTensorE C lam j else Carrier.piTensorF C lam j)
          (Carrier.standardVector C lam s fun a => up a.val)) := by
  have hcard : Multiset.card (ν + {j}) = Multiset.card ν + 1 := by
    rw [Multiset.card_add, Multiset.card_singleton]
  rw [standardVector_addStrand_oriented C lam (s.addStrand j) i
    (fun a => if a.val = Multiset.card ν then b else up a.val) _ c
    (fun a a' h => ?_) (fun a' h => ?_),
    standardVector_addStrand_oriented C lam s j (fun a => up a.val) _ b
    (fun a a' h => ?_) (fun a' h => ?_)]
  · have ha : a.val < Multiset.card ν := a.isLt
    show (if a'.val = Multiset.card ν then b else up a'.val) = up a.val
    rw [if_neg (by omega), h]
  · show (if a'.val = Multiset.card ν then b else up a'.val) = b
    rw [if_pos h]
  · have ha : a.val < Multiset.card ν + 1 := lt_of_lt_of_eq a.isLt hcard
    show (if a'.val = Multiset.card ν then b
      else if a'.val = Multiset.card ν + 1 then c else up a'.val) =
      if a.val = Multiset.card ν then b else up a.val
    rw [h, if_neg (show ¬ a.val = Multiset.card ν + 1 by omega)]
  · have h' : a'.val = Multiset.card ν + 1 := h.trans hcard
    show (if a'.val = Multiset.card ν then b
      else if a'.val = Multiset.card ν + 1 then c else up a'.val) = c
    rw [if_neg (by omega), if_pos h']

/-- The commutator relation for different labels: on the right of all strands, a black strand
with label `j` oriented downwards followed by one with label `i ≠ j` oriented upwards gives the
same standard vector as the two strands in the other order, `E_i F_j p = F_j E_i p`. -/
theorem standardVector_addStrand_addStrand_up_down_of_ne {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) {i j : I} (hij : j ≠ i) (up : ℕ → Bool) :
    Carrier.standardVector C lam ((s.addStrand j).addStrand i)
        (fun a => if a.val = Multiset.card ν then false
          else if a.val = Multiset.card ν + 1 then true else up a.val) =
      Carrier.standardVector C lam ((s.addStrand i).addStrand j)
        (fun a => if a.val = Multiset.card ν then true
          else if a.val = Multiset.card ν + 1 then false else up a.val) := by
  rw [standardVector_addStrand_addStrand_oriented, standardVector_addStrand_addStrand_oriented]
  have h := LinearMap.congr_fun (piTensorE_mul_piTensorF_of_ne C lam hij)
    (Carrier.standardVector C lam s fun a => up a.val)
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  simpa using h

/-- The commutator relation for equal labels: on the right of all strands, a black strand with
label `j` oriented downwards followed by one with label `j` oriented upwards gives the standard
vector of the two strands in the other order plus `[⟨h_j, μ⟩]_{q_j}` times the standard vector
`p` without the two strands, `μ` the weight of `p`: `E_j F_j p = F_j E_j p + [⟨h_j, μ⟩] p`. -/
theorem standardVector_addStrand_addStrand_up_down_self {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) (j : I) (up : ℕ → Bool) :
    Carrier.standardVector C lam ((s.addStrand j).addStrand j)
        (fun a => if a.val = Multiset.card ν then false
          else if a.val = Multiset.card ν + 1 then true else up a.val) =
      Carrier.standardVector C lam ((s.addStrand j).addStrand j)
          (fun a => if a.val = Multiset.card ν then true
            else if a.val = Multiset.card ν + 1 then false else up a.val) +
        (((RatFunc.X : RatFunc ℚ) ^ C.d j - ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ (((C.d j * ∑ m, lam m j : ℕ) : ℤ) +
              ∑ a : Fin (Multiset.card ν),
                (if up a.val then 1 else -1) * C.pairing j (s.seq a)) -
            ((RatFunc.X : RatFunc ℚ) ^ (((C.d j * ∑ m, lam m j : ℕ) : ℤ) +
              ∑ a : Fin (Multiset.card ν),
                (if up a.val then 1 else -1) * C.pairing j (s.seq a)))⁻¹)) •
          Carrier.standardVector C lam s (fun a => up a.val) := by
  rw [standardVector_addStrand_addStrand_oriented, standardVector_addStrand_addStrand_oriented]
  have h := LinearMap.congr_fun (piTensorE_mul_piTensorF_sub C lam j)
    (Carrier.standardVector C lam s fun a => up a.val)
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, standardVector_eq_orientedFold, map_opK_orientedFold,
    map_opKInv_orientedFold, ← sub_smul, smul_smul, ← standardVector_eq_orientedFold,
    sub_eq_iff_eq_add'] at h
  simpa using h

end Commutator

end IntegrableModule.RootForm

end QuantumGroup
