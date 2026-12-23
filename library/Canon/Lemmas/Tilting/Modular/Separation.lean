/-
Separation of the orbits on the whole weight lattice.
-/
import Canon.Lemmas.Tilting.Linkage.Separation
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.RootSystem.CartanDet
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Separation of the orbits of the Weyl group on the weight lattice

For a weight `a` the map `μ ↦ s ^ (2 D (μ, a))` is a character of the weight lattice, where
`D (μ, a)` is `CartanDatum.scaledWeightForm`, the invariant form multiplied by the index `D` of
the root lattice.  `Canon.Lemmas.Tilting.Linkage.Separation` shows that two weights `x`, `y`
for which the sums of these characters over the Weyl group orbits of `x + ρ` and `y + ρ` agree
are linked at the order of `(s ^ D) ^ 2`, provided that `x - y` lies in the root lattice.

Here the hypothesis on `x - y` is replaced by a hypothesis on the order of `s`: when `s` has
the order `2 n D` and every symmetrizer divides `n`, the two weights are linked at `n`
(`Tilting.isLinkedAt_of_finsum_weylGroup_eq_of_orderOf`).  In particular `x - y` lies in the
root lattice.  This is the case of the root of unity `s = exp(πi/(dκD))` of a simple Lie algebra
with lacing number `d` at the integer level `κ`, with `n = dκ`.
-/

universe u

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

omit [Field k] [Algebra ℚ k] in
/-- The scaled form of the `i`-th fundamental weight with a weight `a` is `d i` times the
`i`-th coordinate of the product of the adjugate of the Cartan matrix with `a`. -/
theorem scaledWeightForm_single_left (i : I) (a : I → ℤ) :
    C.scaledWeightForm (Pi.single i 1) a = (C.d i : ℤ) * C.cartan.adjugate.mulVec a i := by
  rw [C.scaledWeightForm_eq_sum, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  · intro j _ hj
    simp only [Pi.single_eq_of_ne hj, zero_mul, Finset.sum_const_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [DecidableEq I] [Field k] [Algebra ℚ k] in
/-- The weight of the element `c` of the root lattice is the product of the Cartan matrix with
`c`. -/
theorem toWeight_eq_mulVec (c : I → ℤ) : C.toWeight c = C.cartan.mulVec c := by
  funext j
  rw [C.toWeight_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Weights with the same sum of characters are linked: the whole weight lattice.**  Let `s`
have the order `2 n D`, where `D` is the index of the root lattice and every symmetrizer divides
`n`.  Two weights `x`, `y` for which the characters `μ ↦ s ^ (2 D (μ, x + ρ))` and
`μ ↦ s ^ (2 D (μ, y + ρ))` of the weight lattice have the same sum over the Weyl group are
linked at `n`. -/
theorem isLinkedAt_of_finsum_weylGroup_eq_of_orderOf (hC : C.IsFiniteType) {n : ℕ}
    (hn : ∀ i, C.d i ∣ n) (hs : orderOf s = 2 * n * C.index.natAbs) {x y : I → ℤ}
    (h : ∀ μ : I → ℤ,
      (∑ᶠ w : C.weylGroup, ((s ^ (2 * C.scaledWeightForm (w.1 μ) (x + C.rho)) : kˣ) : k)) =
        ∑ᶠ w : C.weylGroup, ((s ^ (2 * C.scaledWeightForm (w.1 μ) (y + C.rho)) : kˣ) : k)) :
    C.IsLinkedAt n x y := by
  -- the sums of the statement are sums of characters
  have key : ∀ a μ : I → ℤ,
      (∑ᶠ w : C.weylGroup, ((s ^ (2 * C.scaledWeightForm (w.1 μ) a) : kˣ) : k)) =
        ∑ᶠ w : C.weylGroup, weightCharacter C s (w.1 a) (Multiplicative.ofAdd μ) := by
    intro a μ
    refine Eq.trans (finsum_congr fun w => ?_) (finsum_comp_equiv (Equiv.inv C.weylGroup)
      (f := fun w : C.weylGroup => weightCharacter C s (w.1 a) (Multiplicative.ofAdd μ)))
    show _ = ((s ^ (2 * C.scaledWeightForm μ ((w⁻¹).1 a)) : kˣ) : k)
    rw [← C.scaledWeightForm_apply_apply_of_mem_weylGroup w.2 μ ((w⁻¹).1 a)]
    have hwa : w.1 ((w⁻¹).1 a) = a := by
      rw [Subgroup.coe_inv, ← LinearEquiv.mul_apply, mul_inv_cancel]
      rfl
    rw [hwa]
  obtain ⟨w, hw, hχ⟩ := exists_weightCharacter_eq C s hC (a := x + C.rho) (b := y + C.rho)
    fun μ => by rw [← key, ← key]; exact h μ
  -- the difference `γ` of `y + ρ` and `w (x + ρ)`, and its product `g` with the adjugate
  set γ : I → ℤ := y + C.rho - w (x + C.rho) with hγ
  set g : I → ℤ := C.cartan.adjugate.mulVec γ with hg
  have hD : 0 < C.index := hC.det_cartan_pos
  have hyγ : y + C.rho = w (x + C.rho) + γ := by rw [hγ]; abel
  -- the character of the `i`-th fundamental weight
  have hdiv : ∀ i, ((n : ℤ) * C.index) ∣ (C.d i : ℤ) * g i := by
    intro i
    have h1 := DFunLike.congr_fun hχ (Multiplicative.ofAdd (Pi.single i 1))
    have h2 : s ^ (2 * C.scaledWeightForm (Pi.single i 1) (w (x + C.rho))) =
        s ^ (2 * C.scaledWeightForm (Pi.single i 1) (y + C.rho)) := Units.ext h1
    rw [hyγ, CartanDatum.scaledWeightForm_add_right, mul_add, zpow_add, left_eq_mul,
      scaledWeightForm_single_left] at h2
    have h3 := orderOf_dvd_iff_zpow_eq_one.mpr h2
    rw [hs] at h3
    push_cast at h3
    rw [abs_of_pos hD, mul_assoc] at h3
    exact Int.dvd_of_mul_dvd_mul_left two_ne_zero h3
  -- the coefficients of `γ` on the simple roots
  have hex : ∀ i, ∃ c : ℤ, g i = C.index * c ∧ (n : ℤ) ∣ c * (C.d i : ℤ) := by
    intro i
    obtain ⟨ni, hni⟩ := hn i
    have hd0 : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
    have h4 : ((C.d i : ℤ) * ((ni : ℤ) * C.index)) ∣ (C.d i : ℤ) * g i := by
      have := hdiv i
      rw [hni] at this
      push_cast at this
      rwa [mul_assoc] at this
    obtain ⟨m, hm⟩ := Int.dvd_of_mul_dvd_mul_left hd0 h4
    refine ⟨ni * m, by rw [hm]; ring, ⟨m, ?_⟩⟩
    rw [hni]
    push_cast
    ring
  choose c hc hcn using hex
  refine ⟨w, hw, c, hcn, ?_⟩
  rw [hyγ]
  congr 1
  -- `γ` is the weight of `c`
  funext j
  have h5 : C.cartan.mulVec g = C.index • γ := by
    rw [hg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have h6 : C.index * C.toWeight c j = C.index * γ j := by
    have h7 := congrFun h5 j
    rw [Pi.smul_apply, smul_eq_mul] at h7
    rw [← h7, toWeight_eq_mulVec, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i]
    ring
  exact (mul_left_cancel₀ hD.ne' h6).symm

end Tilting
