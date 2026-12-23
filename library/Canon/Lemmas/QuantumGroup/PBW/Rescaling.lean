/-
Endomorphisms of the quantum group that rescale the Chevalley generators are bijective.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.CartanIndependent

/-!
# Rescalings of the Chevalley generators of `U_q(𝔤)`

Let `q` be no root of unity.  An algebra endomorphism `Φ` of `QuantumGroup.Uq k q R` with
`Φ E_j = a_j E_j`, `Φ F_j = b_j F_j` and `Φ K_μ = K_μ` has `a_j b_j = 1` for all `j`
(`Uq.mul_eq_one_of_smul`: apply `Φ` to `E_j F_j - F_j E_j = (q_j - q_j⁻¹)⁻¹ (K_j - K_j⁻¹)`, and
`K_j ≠ K_j⁻¹`).  Conversely the relations are homogeneous, so for every such pair of families
the rescaling exists (`Uq.exists_algHom_smul`).  Hence `Φ` is bijective, its inverse being the
rescaling by `b`, `a` (`Uq.bijective_of_smul`).

This is how the composite of a braid operator with its conjugate under the anti-involution `σ`
is seen to be bijective.
-/

namespace QuantumGroup

section qSerre

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The quantum Serre element is homogeneous of degree `n` in its first argument and linear in
its second. -/
theorem qSerre_smul_smul (v : kˣ) (n : ℕ) (a b : k) (x y : A) :
    qSerre k v n (a • x) (b • y) = (a ^ n * b) • qSerre k v n x y := by
  unfold qSerre
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hpow : a ^ n = a ^ (n - l) * a ^ l := by rw [← pow_add, Nat.sub_add_cancel hl']
  simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [hpow]
  ring

end qSerre

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- `K_i` and its inverse `K_i⁻¹ = K_(-α_i)` are different elements of `U_q(𝔤)`. -/
theorem K_root_ne_K_neg_root (i : I) : K k q R (R.root i) ≠ K k q R (-R.root i) := by
  intro h
  have h1 : R.pairing i (R.root i) = R.pairing i (-R.root i) :=
    congrArg (R.pairing i) (K_injective k q R h)
  rw [map_neg, R.pairing_root, C.cartan_diag] at h1
  have := C.d_pos i
  omega

/-- For every pair of families of scalars with `a_j b_j = 1` there is an algebra endomorphism of
`U_q(𝔤)` with `E_j ↦ a_j E_j`, `F_j ↦ b_j F_j`, `K_μ ↦ K_μ`. -/
theorem exists_algHom_smul (a b : I → k) (hab : ∀ j, a j * b j = 1) :
    ∃ Ψ : Uq k q R →ₐ[k] Uq k q R, (∀ j, Ψ (E k q R j) = a j • E k q R j) ∧
      (∀ j, Ψ (F k q R j) = b j • F k q R j) ∧ ∀ μ, Ψ (K k q R μ) = K k q R μ := by
  refine ⟨lift (fun j => a j • E k q R j) (fun j => b j • F k q R j) (K k q R) K_zero K_mul_K
    (fun μ i => ?_) (fun μ i => ?_) (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
    (fun i j hij => ?_), fun j => lift_E .., fun j => lift_F .., fun μ => lift_K ..⟩
  · rw [mul_smul_comm, K_mul_E, smul_mul_assoc, smul_comm]
  · rw [mul_smul_comm, K_mul_F, smul_mul_assoc, smul_comm]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (b i), hab, one_smul, one_smul,
      E_mul_F_sub]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (b j), E_mul_F_comm hij]
  · rw [qSerre_smul_smul, qSerre_E hij, smul_zero]
  · rw [qSerre_smul_smul, qSerre_F hij, smul_zero]

/-- If `q` is no root of unity, an algebra endomorphism of `U_q(𝔤)` with `E_j ↦ a_j E_j`,
`F_j ↦ b_j F_j`, `K_μ ↦ K_μ` has `a_j b_j = 1`. -/
theorem mul_eq_one_of_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (Φ : Uq k q R →ₐ[k] Uq k q R)
    (a b : I → k) (hE : ∀ j, Φ (E k q R j) = a j • E k q R j)
    (hF : ∀ j, Φ (F k q R j) = b j • F k q R j) (hK : ∀ μ, Φ (K k q R μ) = K k q R μ) (j : I) :
    a j * b j = 1 := by
  have hc : (((q ^ C.d j : kˣ) : k) - ((q ^ C.d j)⁻¹ : kˣ))⁻¹ ≠ 0 := by
    refine inv_ne_zero (sub_ne_zero.mpr fun h => ?_)
    have h1 : q ^ C.d j = (q ^ C.d j)⁻¹ := Units.ext h
    have h2 : q ^ (C.d j + C.d j) = 1 := by rw [pow_add, mul_eq_one_iff_eq_inv]; exact h1
    exact hq _ (by have := C.d_pos j; omega) h2
  have key := congrArg Φ (E_mul_F_sub (k := k) (q := q) (R := R) j)
  rw [map_sub, map_mul, map_mul, map_smul, map_sub, hE, hF, hK, hK, smul_mul_smul_comm,
    smul_mul_smul_comm, mul_comm (b j), ← smul_sub, E_mul_F_sub, smul_smul] at key
  have hKK : K k q R (R.root j) - K k q R (-R.root j) ≠ 0 :=
    sub_ne_zero.mpr (K_root_ne_K_neg_root j)
  have h3 : (a j * b j * (((q ^ C.d j : kˣ) : k) - ((q ^ C.d j)⁻¹ : kˣ))⁻¹ -
      (((q ^ C.d j : kˣ) : k) - ((q ^ C.d j)⁻¹ : kˣ))⁻¹) •
      (K k q R (R.root j) - K k q R (-R.root j)) = 0 := by
    rw [sub_smul, key, sub_self]
  have h4 := (smul_eq_zero.mp h3).resolve_right hKK
  have h5 : (a j * b j - 1) * (((q ^ C.d j : kˣ) : k) - ((q ^ C.d j)⁻¹ : kˣ))⁻¹ = 0 := by
    rw [sub_mul, one_mul]; exact h4
  exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right hc)

/-- If `q` is no root of unity, an algebra endomorphism of `U_q(𝔤)` that rescales every `E_j`
and every `F_j` and fixes every `K_μ` is bijective. -/
theorem bijective_of_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (Φ : Uq k q R →ₐ[k] Uq k q R)
    (a b : I → k) (hE : ∀ j, Φ (E k q R j) = a j • E k q R j)
    (hF : ∀ j, Φ (F k q R j) = b j • F k q R j) (hK : ∀ μ, Φ (K k q R μ) = K k q R μ) :
    Function.Bijective Φ := by
  have hab := mul_eq_one_of_smul hq Φ a b hE hF hK
  obtain ⟨Ψ, hΨE, hΨF, hΨK⟩ := exists_algHom_smul (k := k) (q := q) (R := R) b a
    fun j => (mul_comm _ _).trans (hab j)
  have h1 : Φ.comp Ψ = AlgHom.id k (Uq k q R) := by
    refine hom_ext (fun j => ?_) (fun j => ?_) (fun μ => ?_)
    · rw [AlgHom.comp_apply, hΨE, map_smul, hE, smul_smul, mul_comm, hab, one_smul,
        AlgHom.id_apply]
    · rw [AlgHom.comp_apply, hΨF, map_smul, hF, smul_smul, hab, one_smul, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, hΨK, hK, AlgHom.id_apply]
  have h2 : Ψ.comp Φ = AlgHom.id k (Uq k q R) := by
    refine hom_ext (fun j => ?_) (fun j => ?_) (fun μ => ?_)
    · rw [AlgHom.comp_apply, hE, map_smul, hΨE, smul_smul, hab, one_smul, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, hF, map_smul, hΨF, smul_smul, mul_comm, hab, one_smul,
        AlgHom.id_apply]
    · rw [AlgHom.comp_apply, hK, hΨK, AlgHom.id_apply]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨Ψ, fun x => DFunLike.congr_fun h2 x, fun x => DFunLike.congr_fun h1 x⟩

end Uq

end QuantumGroup
