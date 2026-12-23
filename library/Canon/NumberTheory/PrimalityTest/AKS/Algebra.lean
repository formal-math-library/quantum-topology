import Canon.NumberTheory.PrimalityTest.AKS
import Canon.FieldTheory.Finite.MinimalPolynomial

open Polynomial

namespace Nat

/-- The multiplicative set `Z(r)` of positive integers `k` with `gcd(r, k) = 1`, as a submonoid of
`ℕ` (it contains `1` and is closed under products). For `r = 0` it is `{1}`; for `r = 1` it is
every positive integer (`0` is excluded although `gcd(1, 0) = 1`).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §21.2, unnumbered
(p. 553).
Catalogue: nt-def-the-multiplicative-set-z-r. -/
def coprimeSubmonoid (r : ℕ) : Submonoid ℕ where
  carrier := {k | 0 < k ∧ Nat.Coprime r k}
  mul_mem' ha hb := ⟨Nat.mul_pos ha.1 hb.1, Nat.Coprime.mul_right ha.2 hb.2⟩
  one_mem' := ⟨Nat.one_pos, Nat.coprime_one_right r⟩

end Nat

namespace Polynomial

/-- The evaluation map `σ̂_k : ℤ_p[X] → E`, `g ↦ g(ξ^k)`, a `ℤ_p`-algebra homomorphism, where
`E = ℤ_p[X]/(X^r − 1)` and `ξ = [X]_{X^r − 1}`. Defined for every `k`; the source has `k ∈ Z(r)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §21.2, unnumbered
(p. 553).
Catalogue: nt-def-the-evaluation-map-k. -/
noncomputable def aksEval (p r k : ℕ) :
    (ZMod p)[X] →ₐ[ZMod p] AdjoinRoot (X ^ r - 1 : (ZMod p)[X]) :=
  Polynomial.aeval (AdjoinRoot.root (X ^ r - 1 : (ZMod p)[X]) ^ k)

/-- The automorphism `σ_k` of `E = ℤ_p[X]/(X^r − 1)` for `k ∈ Z(r)`: the `ℤ_p`-algebra map
`g(ξ) ↦ g(ξ^k)` induced by `σ̂_k` (well defined as `(ξ^k)^r = 1`). It is invertible with inverse
`σ_{k'}`, `k' = k ^ (φ(r) − 1)` an inverse of `k` modulo `r`; in coordinates it permutes the
coefficients of `α = Σ a_i ξ^i` by `i ↦ k i mod r`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §21.2, unnumbered
(paragraph following Lemma 21.6, p. 554).
Catalogue: nt-con-the-automorphism-k-of-e. -/
noncomputable def aksAut (p r : ℕ) {k : ℕ} (hk : k ∈ Nat.coprimeSubmonoid r) :
    AdjoinRoot (X ^ r - 1 : (ZMod p)[X]) ≃ₐ[ZMod p] AdjoinRoot (X ^ r - 1 : (ZMod p)[X]) :=
  have hroot : AdjoinRoot.root (X ^ r - 1 : (ZMod p)[X]) ^ r = 1 := by
    have h := AdjoinRoot.mk_self (f := (X ^ r - 1 : (ZMod p)[X]))
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h
  have hev : ∀ j : ℕ, (X ^ r - 1 : (ZMod p)[X]).eval₂
      (Algebra.ofId (ZMod p) (AdjoinRoot (X ^ r - 1 : (ZMod p)[X])))
      (AdjoinRoot.root (X ^ r - 1 : (ZMod p)[X]) ^ j) = 0 := fun j => by
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, ← pow_mul, mul_comm, pow_mul, hroot, one_pow,
      sub_self]
  have hmod : k * k ^ (Nat.totient r - 1) ≡ 1 [MOD r] := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [(Nat.coprime_zero_left k).1 hk.2]
      simp only [one_pow, mul_one]
      rfl
    · rw [← pow_succ', Nat.sub_add_cancel (Nat.totient_pos.2 hr)]
      exact Nat.ModEq.pow_totient hk.2.symm
  have hinv : ∀ a b : ℕ, a * b = k * k ^ (Nat.totient r - 1) →
      (AdjoinRoot.root (X ^ r - 1 : (ZMod p)[X]) ^ a) ^ b = AdjoinRoot.root _ := fun a b hab => by
    rw [← pow_mul, hab, pow_eq_pow_mod _ hroot, show _ % r = 1 % r from hmod,
      ← pow_eq_pow_mod _ hroot, pow_one]
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (AdjoinRoot.root _ ^ k) (hev k))
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (AdjoinRoot.root _ ^ k ^ (Nat.totient r - 1))
      (hev _))
    (AdjoinRoot.algHom_ext <| by
      rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, map_pow, AdjoinRoot.liftAlgHom_root,
        hinv _ _ rfl, AlgHom.id_apply])
    (AdjoinRoot.algHom_ext <| by
      rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, map_pow, AdjoinRoot.liftAlgHom_root,
        hinv _ _ (mul_comm _ _), AlgHom.id_apply])

/-- The `ℤ_p`-algebra homomorphism `τ : E → F`, `g(ξ) ↦ g(ζ)`, for `ζ ∈ F` of multiplicative order
`r` (`IsPrimitiveRoot ζ r`), induced by the evaluation `τ̂ : g ↦ g(ζ)` since `ζ^r = 1`. The source
takes `F` an extension field of `ℤ_p` of degree `s`; here `F` is any commutative `ℤ_p`-algebra.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §21.2, unnumbered
(p. 555).
Catalogue: nt-con-the-extension-field-f-the-element-and-the-homomorphism. -/
noncomputable def aksTau (p r : ℕ) {F : Type*} [CommRing F] [Algebra (ZMod p) F] {ζ : F}
    (hζ : IsPrimitiveRoot ζ r) : AdjoinRoot (X ^ r - 1 : (ZMod p)[X]) →ₐ[ZMod p] F :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) ζ <| by
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, hζ.pow_eq_one, sub_self]

/-- The set `C(α) = {k ∈ Z(r) : σ_k(α) = α^k}` of `k` for which `σ_k` acts on `α ∈ E` as the
`k`-th power map. It contains `1`, and `p` when `p` is a prime in `Z(r)` (`σ_p` is the `p`-power
map on `E`).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §21.2, unnumbered
(p. 555).
Catalogue: nt-def-the-set-c. -/
def aksC (p r : ℕ) (α : AdjoinRoot (X ^ r - 1 : (ZMod p)[X])) : Set ℕ :=
  {k | ∃ hk : k ∈ Nat.coprimeSubmonoid r, aksAut p r hk α = α ^ k}

/-- The set `D(k) = {α ∈ E : σ_k(α) = α^k}` of elements on which `σ_k` acts as the `k`-th power
map, for `k ∈ Z(r)`. It contains `1_E`, and is all of `E` for `k = p` a prime.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §21.2, unnumbered
(p. 555).
Catalogue: nt-def-the-set-d-k. -/
def aksD (p r : ℕ) {k : ℕ} (hk : k ∈ Nat.coprimeSubmonoid r) :
    Set (AdjoinRoot (X ^ r - 1 : (ZMod p)[X])) :=
  {α | aksAut p r hk α = α ^ k}

/-- The set `S = τ(D(n)) ⊆ F`, the image under `τ : E → F` (for `ζ ∈ F` of order `r`) of the set
`D(n)` of elements on which `σ_n` acts as the `n`-th power map, for `n ∈ Z(r)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §21.2, unnumbered
(start of the proof of Theorem 21.5, p. 556).
Catalogue: nt-def-the-set-s-d-n. -/
def aksS (p r : ℕ) {n : ℕ} (hn : n ∈ Nat.coprimeSubmonoid r) {F : Type*} [CommRing F]
    [Algebra (ZMod p) F] {ζ : F} (hζ : IsPrimitiveRoot ζ r) : Set F :=
  aksTau p r hζ '' aksD p r hn

end Polynomial

namespace ZMod

/-- The number `t` of distinct residues `[n^u p^v]_r` (`u, v ≥ 0`): the cardinality of the
submonoid of `ℤ_r` generated by `[n]_r` and `[p]_r`. When `n` and `p` are coprime to `r` (the
source's (A0)) it is the order of the subgroup of `ℤ_r^*` generated by `[p]_r` and `[n]_r`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §21.2, unnumbered
(p. 555).
Catalogue: nt-def-the-order-t-of-the-subgroup-generated-by-p-r-and-n-r. -/
noncomputable def aksGroupOrder (n p r : ℕ) : ℕ :=
  Nat.card (Submonoid.closure {(n : ZMod r), (p : ZMod r)})

end ZMod
