/-
The root vector of a simple root is the generator: negative root vectors and transcendental
parameters.
-/
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.SimpleRootVector.Lusztig
import Canon.Lemmas.QuantumGroup.UhIntegral.RootVector

/-!
# The root vectors of a simple root, for a transcendental parameter

Let `C` be a Cartan datum of finite type, `w` a reduced word and `r` a position of `w` whose
root `γ_r = s_{w_0} ⋯ s_{w_{r-1}} (α_{w_r})` is a simple root `α_j`.  Then the root vectors
`E_γ` and `F_γ` of that position are the generators `E_j` and `F_j`:

* `Uq.braidWord_F_eq_F_of_braidWord_E_eq_E`: over every field, at a parameter that is not a
  root of unity, `T_b (E_l) = E_m` implies `T_b (F_l) = F_m` (apply the automorphism `T_b` to
  the relation `[E_l, F_l] = (K_l - K_l⁻¹) / (q_l - q_l⁻¹)`);
* `Uq.posRootVector_eq_E_ratFunc`, `Uq.negRootVector_eq_F_ratFunc`: the statement over `ℚ(q)`;
* `Uq.posRootVector_eq_E_of_ringHom`, `Uq.negRootVector_eq_F_of_ringHom`: the statement over a
  field `K` at a parameter `q` that is the image of the generic parameter under a homomorphism
  of fields `ℚ(q) → K`, that is, at a parameter transcendental over `ℚ`.
-/

namespace QuantumGroup

namespace Uq

open Finsupp

open LusztigFree (vParameter)

open LusztigAlgebraB (inv_mk0_X_pow_ne_one)

section Field

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- If `b ++ [l]` is a reduced word, `b` sends the simple root `α_l` to the simple root `α_m`
and `T_b (E_l) = E_m`, then `T_b (F_l) = F_m`: the automorphism `T_b` carries the relation
`[E_l, F_l] = (K_l - K_l⁻¹) / (q_l - q_l⁻¹)` to the relation of the same form at `m`. -/
theorem braidWord_F_eq_F_of_braidWord_E_eq_E (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {b : List I} {l m : I} (h : C.IsReducedWord (b ++ [l]))
    (hm : C.wordProd b (single l 1) = single m 1)
    (hE : braidWord k q hC hq b (E k q (RootDatum.rootLattice C) l) =
      E k q (RootDatum.rootLattice C) m) :
    braidWord k q hC hq b (F k q (RootDatum.rootLattice C) l) =
      F k q (RootDatum.rootLattice C) m := by
  obtain ⟨c, -, hc⟩ := exists_braidWord_F_eq_smul (k := k) (q := q) hC hq h hm
  have h1 := congrArg (braidWord k q hC hq b)
    (E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) l)
  have h2 := E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) m
  have hroot : ∀ i : I, (RootDatum.rootLattice C).root i = single i 1 := fun _ => rfl
  rw [hroot] at h1 h2
  rw [map_sub, map_mul, map_mul, hE, hc, map_smul, map_sub, braidWord_K, braidWord_K,
    map_neg, hm, C.d_eq_of_wordProd_single_eq_single hm, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, h2] at h1
  have hd : ((q ^ C.d m : kˣ) : k) - (((q ^ C.d m)⁻¹ : kˣ) : k) ≠ 0 := by
    intro h0
    have h3 : q ^ C.d m = (q ^ C.d m)⁻¹ := Units.ext (sub_eq_zero.mp h0)
    have h4 : q ^ (C.d m + C.d m) = 1 := by
      rw [pow_add]
      nth_rewrite 2 [h3]
      exact mul_inv_cancel _
    exact hq _ (by have := C.d_pos m; omega) h4
  have hK : K k q (RootDatum.rootLattice C) (single m 1) -
      K k q (RootDatum.rootLattice C) (-single m 1) ≠ 0 := by
    intro h0
    have h3 := K_injective k q (RootDatum.rootLattice C) (sub_eq_zero.mp h0)
    have h4 := DFunLike.congr_fun h3 m
    rw [Finsupp.neg_apply, single_eq_same] at h4
    omega
  have h3 : (c - 1) • ((((q ^ C.d m : kˣ) : k) - (((q ^ C.d m)⁻¹ : kˣ) : k))⁻¹ •
      (K k q (RootDatum.rootLattice C) (single m 1) -
        K k q (RootDatum.rootLattice C) (-single m 1))) = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · rw [hc, sub_eq_zero.mp h4, one_smul]
  · exact absurd h4 (smul_ne_zero (inv_ne_zero hd) hK)

end Field

section Generic

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The root vector `E_γ` of a simple root, over `ℚ(q)`.**  In the quantum group over `ℚ(q)`
at the parameter `v = q⁻¹` of a Cartan datum of finite type, if the root of a position `r` of a
reduced word `w` is the simple root `α_j`, the root vector `E_γ` of that position is the
generator `E_j`. -/
theorem posRootVector_eq_E_ratFunc (hC : C.IsFiniteType) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) {j : I} (hj : C.wordRoot w r = single j 1) :
    posRootVector (RatFunc ℚ) vParameter C w r =
      E (RatFunc ℚ) vParameter (RootDatum.rootLattice C) j := by
  rw [posRootVector, rootVectorE_eq_braidWord hC inv_mk0_X_pow_ne_one]
  exact braidWord_E_eq_E_ratFunc hC (hw.take_append_get C r) hj

/-- **The root vector `F_γ` of a simple root, over `ℚ(q)`.**  In the quantum group over `ℚ(q)`
at the parameter `v = q⁻¹` of a Cartan datum of finite type, if the root of a position `r` of a
reduced word `w` is the simple root `α_j`, the root vector `F_γ` of that position is the
generator `F_j`. -/
theorem negRootVector_eq_F_ratFunc (hC : C.IsFiniteType) {w : List I} (hw : C.IsReducedWord w)
    (r : Fin w.length) {j : I} (hj : C.wordRoot w r = single j 1) :
    negRootVector (RatFunc ℚ) vParameter C w r =
      F (RatFunc ℚ) vParameter (RootDatum.rootLattice C) j := by
  rw [negRootVector, rootVectorF_eq_braidWord hC inv_mk0_X_pow_ne_one]
  exact braidWord_F_eq_F_of_braidWord_E_eq_E hC inv_mk0_X_pow_ne_one (hw.take_append_get C r) hj
    (braidWord_E_eq_E_ratFunc hC (hw.take_append_get C r) hj)

variable {K : Type*} [Field K] {q : Kˣ}

/-- **The root vector `E_γ` of a simple root, for a transcendental parameter.**  Let `K` be a
field and `q` a unit of `K` that is the image of the generic parameter under a homomorphism of
fields `ℚ(q) → K`.  In the quantum group over `K` at `q` of a Cartan datum of finite type, if
the root of a position `r` of a reduced word `w` is the simple root `α_j`, the root vector `E_γ`
of that position is the generator `E_j`. -/
theorem posRootVector_eq_E_of_ringHom (σ : RatFunc ℚ →+* K)
    (hσ : Units.map (σ : RatFunc ℚ →* K) vParameter = q) (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsReducedWord w) (r : Fin w.length) {j : I} (hj : C.wordRoot w r = single j 1) :
    posRootVector K q C w r = E K q (RootDatum.rootLattice C) j := by
  have h1 := congrArg (fieldChange σ vParameter q (RootDatum.rootLattice C) hσ)
    (posRootVector_eq_E_ratFunc hC hw r hj)
  rwa [posRootVector, fieldChange_rootVectorE hσ inv_mk0_X_pow_ne_one, fieldChange_E] at h1

/-- **The root vector `F_γ` of a simple root, for a transcendental parameter.**  Let `K` be a
field and `q` a unit of `K` that is the image of the generic parameter under a homomorphism of
fields `ℚ(q) → K`.  In the quantum group over `K` at `q` of a Cartan datum of finite type, if
the root of a position `r` of a reduced word `w` is the simple root `α_j`, the root vector `F_γ`
of that position is the generator `F_j`. -/
theorem negRootVector_eq_F_of_ringHom (σ : RatFunc ℚ →+* K)
    (hσ : Units.map (σ : RatFunc ℚ →* K) vParameter = q) (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsReducedWord w) (r : Fin w.length) {j : I} (hj : C.wordRoot w r = single j 1) :
    negRootVector K q C w r = F K q (RootDatum.rootLattice C) j := by
  have h1 := congrArg (fieldChange σ vParameter q (RootDatum.rootLattice C) hσ)
    (negRootVector_eq_F_ratFunc hC hw r hj)
  rwa [negRootVector, fieldChange_rootVectorF hσ inv_mk0_X_pow_ne_one, fieldChange_F] at h1

end Generic

end Uq

end QuantumGroup
