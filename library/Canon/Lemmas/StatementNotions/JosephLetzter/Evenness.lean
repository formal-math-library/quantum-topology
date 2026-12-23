/-
The ad-locally finite elements of a quantum group have even parity.
-/
import Canon.Lemmas.QuantumGroup.LOperator
import Canon.Lemmas.StatementNotions.JosephLetzter.Localisation
import Canon.Lemmas.StatementNotions.JosephLetzter.RightRegular

/-!
# Ad-locally finite elements are even

Let `x` be ad-locally finite in the quantum group of the weight lattice. On `x` a power of `E_i`
acts by zero. If a component of `x` of odd parity were not zero, some power of `E_i` would carry it
to an element `y ≠ 0` that commutes with `E_i`, and `y K_ν` would lie in the image of Rosso's map
for a weight `ν` with `ν_i` odd. But the `n`-th power of `E_i` acts on `y K_ν` by a non-zero
multiple of `y E_i ^ n K_(ν - n α_i)`, which is not zero, so `y K_ν` is not ad-locally finite.

## Main results

* `StatementNotions.exists_adjoint_E_pow_eq_zero`: a power of `E_i` acts by zero.
* `StatementNotions.parityProj_eq_zero_of_mem_adLocallyFinitePart`: the odd components vanish.
-/

universe u

open Hopf Hopf.RibbonCompletion QuantumGroup HopfAlgebra
open QuantumGroup.LatticeDatum (weightLattice)

namespace StatementNotions

section Adjoint

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ}

/-- On an element of the ad-locally finite part a power of `E_i` acts by zero. -/
theorem exists_adjoint_E_pow_eq_zero [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) {x : Uq k q R}
    (hx : x ∈ adLocallyFinitePart k (Uq k q R)) :
    ∃ n : ℕ, Hopf.adjoint k (Uq.E k q R i ^ n) x = 0 := by
  obtain ⟨W, hW, hxW, hWs⟩ := hx
  simp only [adjointAction_eq_hopfAdjoint] at hWs
  let π : Uq k q R →ₐ[k] Module.End k W := AlgHom.ofLinearMap
    { toFun := fun h => (Hopf.adjoint k h).restrict (hWs h)
      map_add' := fun a b => LinearMap.ext fun w => Subtype.ext (by simp)
      map_smul' := fun c a => LinearMap.ext fun w => Subtype.ext (by simp) }
    (LinearMap.ext fun w => Subtype.ext (Hopf.adjoint_one_left (w : Uq k q R)))
    (fun a b => LinearMap.ext fun w => Subtype.ext (Hopf.adjoint_mul_left a b (w : Uq k q R)))
  obtain ⟨N, hN⟩ := Uq.exists_word_bound hC hq π
  have h := (hN (List.replicate N i) (by rw [List.length_replicate])).1
  rw [List.map_replicate, List.prod_replicate, ← map_pow] at h
  exact ⟨N, congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hxW⟩)⟩

/-- If `E_i` acts on `y` by zero, its powers act on `y z` through `z`. -/
theorem adjoint_E_pow_mul (i : I) {y : Uq k q R} (hy : Hopf.adjoint k (Uq.E k q R i) y = 0)
    (n : ℕ) (z : Uq k q R) :
    Hopf.adjoint k (Uq.E k q R i ^ n) (y * z) = y * Hopf.adjoint k (Uq.E k q R i ^ n) z := by
  rw [Uq.adjoint_E] at hy
  have h := sub_eq_zero.1 (Uq.eq_zero_of_mul_K_eq_zero hy)
  induction n with
  | zero => simp only [pow_zero, Hopf.adjoint_one_left]
  | succ n ih =>
    rw [pow_succ', Hopf.adjoint_mul_left, Hopf.adjoint_mul_left, ih, Uq.adjoint_E, Uq.adjoint_E,
      ← mul_assoc, h, mul_assoc, mul_assoc, ← mul_sub, mul_assoc]

/-- A power of `E_i` acts on `K_ν` by a multiple of `E_i ^ n K_(ν - n α_i)`, which is not zero if
no `q ^ ⟨ν - j α_i, α_i⟩` is one. -/
theorem exists_adjoint_E_pow_K (i : I) {nu : Λ}
    (h : ∀ n : ℕ, q ^ R.pairing i (nu - n • R.root i) ≠ 1) (n : ℕ) :
    ∃ c : k, c ≠ 0 ∧ Hopf.adjoint k (Uq.E k q R i ^ n) (Uq.K k q R nu) =
      c • (Uq.E k q R i ^ n * Uq.K k q R (nu - n • R.root i)) := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, by simp [Hopf.adjoint_one_left]⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    refine ⟨c * (1 - ((q ^ R.pairing i (nu - n • R.root i) : kˣ) : k)),
      mul_ne_zero hc (sub_ne_zero.2 fun h0 => h n (Units.ext h0.symm)), ?_⟩
    rw [pow_succ', Hopf.adjoint_mul_left, e, map_smul, Uq.adjoint_E_pow_mul_K, smul_smul,
      ← pow_succ', succ_nsmul, sub_sub]

/-- An element that commutes with `E_i` under the adjoint action and has a product `y K_ν` that is
ad-locally finite vanishes, if no `q ^ ⟨ν - j α_i, α_i⟩` is one. -/
theorem eq_zero_of_mul_K_mem_adLocallyFinitePart [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) {nu : Λ}
    (h : ∀ n : ℕ, q ^ R.pairing i (nu - n • R.root i) ≠ 1) {y : Uq k q R}
    (hy : Hopf.adjoint k (Uq.E k q R i) y = 0)
    (hf : y * Uq.K k q R nu ∈ adLocallyFinitePart k (Uq k q R)) : y = 0 := by
  obtain ⟨N, hN⟩ := exists_adjoint_E_pow_eq_zero hC hq i hf
  obtain ⟨a, ha, e⟩ := exists_adjoint_E_pow_K (k := k) i h N
  rw [adjoint_E_pow_mul i hy, e, mul_smul_comm, smul_eq_zero_iff_right ha, ← mul_assoc] at hN
  have hz := Uq.eq_zero_of_mul_K_eq_zero hN
  clear hN e
  induction N with
  | zero => simpa using hz
  | succ N ih =>
    rw [pow_succ, ← mul_assoc] at hz
    exact ih (eq_zero_of_mul_E_eq_zero hC hq i hz)

end Adjoint

variable {I : Type} {C : CartanDatum I} {k : Type u} [Field k] {t : kˣ}
  {χ : (I → ℤ) → (I → ℤ) → kˣ} {𝓡 : RibbonCompletion k (Uq k t (weightLattice C))} [𝓡.LOperators]
  (h𝓡 : HasExtremeValues χ 𝓡) [Fintype I] [DecidableEq I]
  (hχ : Uq.IsTorusForm t (weightLattice C) χ) (hC : C.IsFiniteType)
  (hq : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1)
include h𝓡 hχ hC hq

/-- **Ad-locally finite elements are even.** -/
theorem parityProj_eq_zero_of_mem_adLocallyFinitePart {x : Uq k t (weightLattice C)}
    (hx : x ∈ adLocallyFinitePart k (Uq k t (weightLattice C))) {w : I → ZMod 2} (hw : w ≠ 0) :
    parityProj C k t w x = 0 := by
  by_contra h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  obtain ⟨c, rfl⟩ : ∃ c, parity I c = w := ⟨fun i => (w i).cast, funext fun i => by simp [parity]⟩
  have hex : ∃ n : ℕ, Hopf.adjoint k (Uq.E k t _ i ^ n) (parityProj C k t (parity I c) x) = 0 := by
    obtain ⟨n, hn⟩ := exists_adjoint_E_pow_eq_zero hC hq i hx
    exact ⟨n, by rw [← parityProj_adjoint, hn, map_zero]⟩
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec hex
    rw [h, pow_zero, Hopf.adjoint_one_left] at this
    exact h0 this
  have hy := Nat.find_spec hex
  rw [hn, pow_succ', Hopf.adjoint_mul_left] at hy
  refine Nat.find_min hex (m := n) (by omega) ?_
  rw [← parityProj_adjoint] at hy ⊢
  obtain ⟨y, hyA⟩ := exists_parityProj_mul_dominantK_mem h𝓡 hχ hC hq
    (Hopf.adjoint k (Uq.E k t _ i ^ n) x * Uq.K k t _ (-c))
  rw [parityProj_mul_right (parityHom_K C k t (-c)), zero_sub, ← map_neg, neg_neg, dominantK,
    mul_assoc, Uq.K_mul_K] at hyA
  refine eq_zero_of_mul_K_mem_adLocallyFinitePart hC hq i (fun n h => ?_) hy
    (rossoImage_le_adLocallyFinitePart hyA)
  have h1 := Words.zpow_injective_of_not_root hq (h.trans (zpow_zero t).symm)
  rw [map_sub, map_nsmul, Uq.pairing_root_self, LatticeDatum.weightLattice_pairing] at h1
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  have h2 : c i = 2 * (y i - n) := mul_left_cancel₀ hd (by
    rw [nsmul_eq_mul] at h1
    simp only [Pi.add_apply, Pi.neg_apply] at h1
    linear_combination -h1)
  exact hi ((ZMod.intCast_zmod_eq_zero_iff_dvd (c i) 2).2 ⟨_, h2⟩)

end StatementNotions
