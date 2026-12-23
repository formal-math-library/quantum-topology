/-
Type A: the simple reflections of the root lattice are transpositions of coordinates.
-/
import Canon.Lemmas.RootSystem.ReducedWord
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Type `A_n`: the Weyl group acts by permutations

In type `A_n` the root lattice embeds in `ℤ^{n+1}` by `α_i ↦ e_i - e_{i+1}`.  For an additive
map `φ` with these values on the simple roots:

* `CartanDatum.typeA_rootLatticeReflection_eq_swap`: the reflection `s_i` becomes the exchange
  of the coordinates `i` and `i + 1`;
* `CartanDatum.typeA_wordProd_eq_perm`: the product of a word becomes the permutation of
  coordinates by the product of the transpositions `(i, i + 1)` of its letters.
-/

namespace QuantumGroup
namespace CartanDatum

open Finsupp

/-- In type `A_n`, under an additive map `φ` of the root lattice to `ℤ^{n+1}` that sends the
simple root `α_i` to `e_i - e_{i+1}`, the reflection `s_i` is the exchange of the coordinates
`i` and `i + 1`. -/
theorem typeA_rootLatticeReflection_eq_swap (n : ℕ) (φ : (Fin n →₀ ℤ) →+ (Fin (n + 1) → ℤ))
    (hφ : ∀ i, φ (single i 1) = Pi.single i.castSucc 1 - Pi.single i.succ 1) (i : Fin n)
    (μ : Fin n →₀ ℤ) :
    φ ((typeA n).rootLatticeReflection i μ) = φ μ ∘ Equiv.swap i.castSucc i.succ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg]
    funext k
    simp
  | single j c =>
    have key : φ ((typeA n).rootLatticeReflection i (single j 1)) =
        φ (single j 1) ∘ Equiv.swap i.castSucc i.succ := by
      rw [rootLatticeReflection_single, map_sub, hφ, one_mul, ← Finsupp.smul_single_one i,
        map_zsmul, hφ]
      funext k
      have hc : (typeA n).cartan i j =
          if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := rfl
      simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, Pi.single_apply, smul_eq_mul,
        Equiv.swap_apply_def, hc, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> (try simp only [Fin.val_succ, Fin.val_castSucc] at *) <;> omega
    rw [← Finsupp.smul_single_one j c, map_zsmul, map_zsmul, map_zsmul, key]
    rfl

/-- In type `A_n`, under an additive map `φ` of the root lattice to `ℤ^{n+1}` that sends the
simple root `α_i` to `e_i - e_{i+1}`, the product of a word `[i_1, …, i_r]` permutes the
coordinates by the product `π` of the transpositions `(i_k, i_k + 1)`: the coordinate `k` of the
image is the coordinate `π⁻¹ k`. -/
theorem typeA_wordProd_eq_perm (n : ℕ) (φ : (Fin n →₀ ℤ) →+ (Fin (n + 1) → ℤ))
    (hφ : ∀ i, φ (single i 1) = Pi.single i.castSucc 1 - Pi.single i.succ 1)
    (w : List (Fin n)) (μ : Fin n →₀ ℤ) :
    φ ((typeA n).wordProd w μ) =
      φ μ ∘ ⇑((w.map fun i : Fin n => Equiv.swap i.castSucc i.succ).prod)⁻¹ := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordProd_cons, AddMonoidHom.comp_apply, typeA_rootLatticeReflection_eq_swap n φ hφ, ih,
      List.map_cons, List.prod_cons, mul_inv_rev, Equiv.swap_inv, Function.comp_assoc]
    rfl

end CartanDatum
end QuantumGroup
