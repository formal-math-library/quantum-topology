/-
Lusztig's substitution `T'_{i,-1}` in a quantum group of finite type: the conjugate of the braid
automorphism by the anti-involution, and the ordered products of its root vectors.
-/
import Canon.Lemmas.QuantumGroup.PBW.Theorem
import Canon.Lemmas.QuantumGroup.PBW.MonomialForm
import Canon.Lemmas.QuantumGroup.PBW.DividedBasis
import Canon.Lemmas.QuantumGroup.LusztigRootVector
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Lemmas.QuantumGroup.RMatrix.Transport

/-!
# The substitution `T'_{i,-1}` and the braid automorphism `T_i`

Let `U` be the quantized enveloping algebra of a Cartan datum of finite type over a field `k`,
at a unit `q` that is not a root of unity, with torus part indexed by the root lattice; let
`T_i = Uq.braid` be Lusztig's braid automorphism `T''_{i,1}` and `σ = Uq.sigma` the
anti-involution that fixes the `E_j`, `F_j` and inverts the `K_μ`.

* `Uq.sigma_dividedPower`: `σ` commutes with divided powers.
* `Uq.lift_braidSubstInv`: the substitution `braidSubstInv` of Lusztig's operator `T'_{i,-1}` on
  the free algebra is carried by the evaluation map to `σ ∘ T_i ∘ σ`.
* `Uq.rootVectorInv_cons_succ`, `Uq.prod_dividedPower_rootVectorInv_cons`: the root vectors of a
  word `i :: u` after the first are the images under `σ T_i σ` of those of `u`, and the ordered
  products of divided powers of the root vectors of `i :: u` are the products
  `E_i^(c) · σ T_i σ (p)` with `p` an ordered product of `u`.
* `Uq.prod_dividedPower_rootVectorInv_eq_sigma`: the ordered products, in increasing order, of
  the divided powers of the root vectors of `T'_{i,-1}` are the images under `σ` of the
  monomials `pbwDividedE` of the operators `T_i`.
* `Uq.pbwDividedE_mem_kerL`: if `i :: u` is a reduced word, the monomials `pbwDividedE` of `u`
  lie in the kernel of the skew derivation `derL i` of the positive part.
-/

namespace QuantumGroup

section First

variable {I : Type*} {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]

/-- The root vector of `T'_{i,-1}` of the first letter `i` of a word is `e i`. -/
theorem rootVectorInv_cons_zero (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (C : CartanDatum I)
    (e f g ginv : I → B) (i : I) (u : List I) :
    rootVectorInv v hv C e f g ginv (i :: u) ⟨0, Nat.succ_pos _⟩ = e i := by
  simp [rootVectorInv]

end First

namespace Uq

open Finsupp

section Sigma

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The anti-involution `σ` commutes with divided powers. -/
theorem sigma_dividedPower (v : kˣ) (x : Uq k q R) (n : ℕ) :
    sigma k q R (dividedPowerB v x n) = dividedPowerB v (sigma k q R x) n := by
  rw [dividedPowerB, dividedPowerB, map_smul, sigma_pow]

end Sigma

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- **The substitution `T'_{i,-1}` and the braid automorphism.**  In finite type and for `q` not
a root of unity, the substitution `braidSubstInv` on the free algebra is carried, by the
evaluation map that sends the four families of symbols to `E_j`, `F_j`, `K_j`, `K_j⁻¹`, to the
conjugate `σ ∘ T_i ∘ σ` of Lusztig's braid automorphism `T_i` by the anti-involution `σ`. -/
theorem lift_braidSubstInv (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))))
        (braidSubstInv k q hq C i x) =
      sigma k q (RootDatum.rootLattice C) (braid k q hC hq i
        (sigma k q (RootDatum.rootLattice C)
          (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
            (Sum.elim (F k q (RootDatum.rootLattice C))
              (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
                (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))))) x))) := by
  set gens : I ⊕ I ⊕ I ⊕ I → Uq k q (RootDatum.rootLattice C) :=
    Sum.elim (E k q (RootDatum.rootLattice C))
      (Sum.elim (F k q (RootDatum.rootLattice C))
        (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))))) with hgens
  -- the exponents of `K_i` in the image of `K_j`
  have hexp : ∀ a : ℤ, ((-a).toNat : ℤ) - (a.toNat : ℤ) = -a := fun a => by omega
  have hKK : ∀ (j : I) (ε : ℤ),
      K k q (RootDatum.rootLattice C) (single j ε) *
          K k q (RootDatum.rootLattice C) (single i ε) ^ (-C.cartan i j).toNat *
          K k q (RootDatum.rootLattice C) (single i (-ε)) ^ (C.cartan i j).toNat =
        K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i (single j ε)) := by
    intro j ε
    rw [← K_nsmul, ← K_nsmul, K_mul_K, K_mul_K, C.rootLatticeReflection_single, smul_single,
      smul_single, add_assoc, ← single_add, sub_eq_add_neg, ← single_neg]
    congr 3
    rw [nsmul_eq_mul, nsmul_eq_mul]
    linear_combination ε * hexp (C.cartan i j)
  have key : (FreeAlgebra.lift k gens).comp (braidSubstInv k q hq C i) =
      (braidHomConj k q hC hq i).comp (FreeAlgebra.lift k gens) := by
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, braidSubstInv,
      braidHomConj_apply]
    rcases s with j | j | j | j
    · simp only [Sum.elim_inl, hgens]
      rw [sigma_E, braidHom_E]
      by_cases hji : j = i
      · subst hji
        simp [braidE, sigma_mul, single_neg]
      · rw [if_neg hji, braidE_eq_sum hq hji]
        simp [map_sum, map_dividedPower, sigma_mul, sigma_dividedPower, mul_assoc]
    · simp only [Sum.elim_inl, Sum.elim_inr, hgens]
      rw [sigma_F, braidHom_F]
      by_cases hji : j = i
      · subst hji
        simp [braidF, sigma_mul, single_neg]
      · rw [if_neg hji, braidF_eq_sum hq hji]
        simp [map_sum, map_dividedPower, sigma_mul, sigma_dividedPower, mul_assoc]
    · simp only [Sum.elim_inl, Sum.elim_inr, hgens, map_mul, map_pow, FreeAlgebra.lift_ι_apply]
      rw [sigma_K, braidHom_K, sigma_K, ← map_neg, neg_neg]
      exact hKK j 1
    · simp only [Sum.elim_inl, Sum.elim_inr, hgens, map_mul, map_pow, FreeAlgebra.lift_ι_apply]
      rw [sigma_K, braidHom_K, sigma_K, ← map_neg, neg_neg]
      have h := hKK j (-1)
      rwa [neg_neg] at h
  exact DFunLike.congr_fun key x

/-- The root vectors of `T'_{i,-1}` of a word `i :: u` after the first are the images under
`σ ∘ T_i ∘ σ` of the root vectors of `u`. -/
theorem rootVectorInv_cons_succ (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (u : List I) (r : Fin u.length) :
    rootVectorInv q hq C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) (i :: u) r.succ =
      sigma k q (RootDatum.rootLattice C) (braid k q hC hq i
        (sigma k q (RootDatum.rootLattice C)
          (rootVectorInv q hq C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) u r))) := by
  rw [rootVectorInv, rootVectorInv, ← lift_braidSubstInv hC hq i]
  rfl

/-- **Recursion of the ordered products of Lusztig's root vectors.**  The product, in increasing
order, of the divided powers with exponents `c` of the root vectors of `T'_{i,-1}` of a word
`i :: u` is `E_i^(c_0)` times the image under `σ ∘ T_i ∘ σ` of the product of `u` with the
remaining exponents. -/
theorem prod_dividedPower_rootVectorInv_cons (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) (u : List I) (c : Fin (u.length + 1) → ℕ) :
    (List.ofFn fun r : Fin (i :: u).length =>
        dividedPowerB (q ^ C.d ((i :: u).get r))
          (rootVectorInv q hq C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) (i :: u) r) (c r)).prod =
      dividedPowerB (q ^ C.d i) (E k q (RootDatum.rootLattice C) i) (c 0) *
        sigma k q (RootDatum.rootLattice C) (braid k q hC hq i
          (sigma k q (RootDatum.rootLattice C)
            (List.ofFn fun r : Fin u.length =>
              dividedPowerB (q ^ C.d (u.get r))
                (rootVectorInv q hq C (E k q (RootDatum.rootLattice C))
                  (F k q (RootDatum.rootLattice C))
                  (fun j => K k q (RootDatum.rootLattice C) (single j 1))
                  (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) u r)
                (c r.succ)).prod)) := by
  have h : ∀ x, sigma k q (RootDatum.rootLattice C) (braid k q hC hq i
      (sigma k q (RootDatum.rootLattice C) x)) = braidHomConj k q hC hq i x := fun x => rfl
  rw [show (List.ofFn fun r : Fin (i :: u).length =>
        dividedPowerB (q ^ C.d ((i :: u).get r))
          (rootVectorInv q hq C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) (i :: u) r) (c r)) =
      dividedPowerB (q ^ C.d i)
          (rootVectorInv q hq C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) (i :: u)
            ⟨0, Nat.succ_pos _⟩) (c 0) ::
        List.ofFn fun r : Fin u.length => dividedPowerB (q ^ C.d (u.get r))
          (rootVectorInv q hq C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) (i :: u) r.succ)
          (c r.succ) from List.ofFn_succ,
    List.prod_cons, rootVectorInv_cons_zero, h, map_list_prod, List.map_ofFn]
  congr 3
  funext r
  rw [Function.comp_apply, map_dividedPower, rootVectorInv_cons_succ hC hq, h]

omit [Fintype I] in
/-- **The ordered products of Lusztig's root vectors are the images under `σ` of the monomials
of the operators `T_i`.**  The product, in increasing order, of the divided powers of the root
vectors of `T'_{i,-1}` of a word is the image under the anti-involution `σ` of the monomial
`pbwDividedE`, the product in decreasing order of the divided powers of the root vectors of
`T_i`. -/
theorem prod_dividedPower_rootVectorInv_eq_sigma (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (u : List I)
    (c : Fin u.length → ℕ) :
    (List.ofFn fun r : Fin u.length =>
        dividedPowerB (q ^ C.d (u.get r))
          (rootVectorInv q hq C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) u r) (c r)).prod =
      sigma k q (RootDatum.rootLattice C)
        (pbwDividedE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) u c) := by
  have hE : ∀ j, sigmaHom k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) j) =
      MulOpposite.op (E k q (RootDatum.rootLattice C) j) := fun j => by rw [sigmaHom, lift_E]
  have hF : ∀ j, sigmaHom k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) j) =
      MulOpposite.op (F k q (RootDatum.rootLattice C) j) := fun j => by rw [sigmaHom, lift_F]
  have hK : ∀ (j : I) (n : ℤ), sigmaHom k q (RootDatum.rootLattice C)
      (K k q (RootDatum.rootLattice C) (single j n)) =
      MulOpposite.op (K k q (RootDatum.rootLattice C) (single j (-n))) := fun j n => by
    rw [sigmaHom, lift_K, single_neg]
  rw [prod_dividedPower_rootVectorInv_eq_unop_pbwDividedE q hq C _ _ _ _ (fun _ _ => K_comm _ _)
    (fun _ _ => K_comm _ _) (fun _ _ => K_comm _ _), sigma_apply, map_pbwDividedE]
  simp only [hE, hF, hK, neg_neg]

/-- If `i :: u` is a reduced word, the monomials `pbwDividedE` of `u`, the products in
decreasing order of the divided powers of the root vectors of the operators `T_i`, lie in the
kernel of the skew derivation `derL i` of the positive part. -/
theorem pbwDividedE_mem_kerL (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {i : I}
    {u : List I} (hu : C.IsReducedWord (i :: u)) (c : Fin u.length → ℕ) :
    pbwDividedE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) u c ∈
      kerL q (RootDatum.rootLattice C) i := by
  have hlift := fun (i : I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) =>
    lift_braidSubst (C := C) hq i (braid k q hC hq i : _ →ₐ[k] _) (braid_E hC hq i)
      (braid_F hC hq i) (braid_K hC hq i) x
  rw [pbwDividedE_eq_smul]
  refine Submodule.smul_mem _ _ ?_
  have h := congrFun (prod_reverse_rootVectorE_eq_monoDec q C _ _ _ _
    (fun i => (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k]
      Uq k q (RootDatum.rootLattice C))) hlift u) c
  rw [h]
  exact (monoInc_mem_kerL_and_monoDec_mem_kerL hq
    (fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx) (fun i => braid k q hC hq i)
    (isBraidOp_braid hC hq) hu c).2

end Uq

end QuantumGroup
