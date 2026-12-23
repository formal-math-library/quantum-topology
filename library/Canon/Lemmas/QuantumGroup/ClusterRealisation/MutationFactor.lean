import Canon.Cluster.QuantumXVariety
import Canon.Lemmas.Cluster.QuantumDouble
import Canon.Lemmas.Cluster.XMutationModel
import Canon.Lemmas.QuantumGroup.ClusterRealisation.MutationStep

/-!
# The quantum mutation formula in the completion

The factor `Cluster.IsQuantumXVariety.mutationFactor` is a finite dilogarithm ratio, up to a
monomial for a positive exponent. So the quantum mutation formula at a coordinate whose exponent
has positive degree is the conjugation of the tropical monomial by one quantum dilogarithm.

## Main result

* `isImage_mul_mutationFactor`: if `y`, `x` have the images `P e b P⁻¹`, `P e c P⁻¹` and
  `ω c b = -2 e`, then `y` times the factor of exponent `e` has the image
  `(P Ψ) e (b + max e 0 • c) (P Ψ)⁻¹`.
-/

open Skein FractionImage Cluster

namespace QuasiRFactorisation

variable {k : Type*} [Field k] {t : kˣ} {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ]
  {ω : Λ →+ Λ →+ ℤ} {φ : Λ →+ ℤ} {D : Type*} [DivisionRing D] [Algebra k D]
  {ι : QuantumTorus k t ω →ₐ[k] D}

/-- A power of `x` is moved into the exponent of a conjugated monomial, up to the commutation
scalar. -/
theorem isImage_mul_pow (hι : Function.Injective ι) {x y : D} {b c : Λ} (hcc : ω c c = 0)
    (P : (HahnSeries ℤ (QuantumTorus k t ω))ˣ)
    (hy : IsImage ι (torusToHahn t ω φ) y (P * hahnMono t ω φ b * ↑P⁻¹))
    (hx : IsImage ι (torusToHahn t ω φ) x (P * hahnMono t ω φ c * ↑P⁻¹)) (n : ℕ) :
    IsImage ι (torusToHahn t ω φ) (y * x ^ n)
      (((t ^ ((n : ℤ) * ω b c) : kˣ) : k) •
        (P * hahnMono t ω φ (b + n • c) * ↑P⁻¹)) := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    have h := ih.mul (isSetting_torusToHahn φ hι) hx
    rw [smul_mul_assoc, conj_mul_conj, hahnMono_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
      mul_assoc y, ← pow_succ, add_assoc, ← succ_nsmul, map_add, AddMonoidHom.add_apply,
      map_nsmul, AddMonoidHom.nsmul_apply, hcc, smul_zero, add_zero, ← Units.val_mul,
      ← zpow_add] at h
    convert h using 5
    push_cast
    ring

omit [UniqueSums Λ] in
/-- For an exponent `e ≤ 0` the factor of the mutation formula is the ratio `F_(-e)`. -/
theorem mutationFactor_eq_dilogRatio_of_nonpos (q : kˣ) (x : D) {e : ℤ} (he : e ≤ 0) :
    IsQuantumXVariety.mutationFactor (algebraMap k D (q : k)) x e = dilogRatio q x (-e) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, e = -(m : ℤ) := ⟨(-e).toNat, by omega⟩
  rw [IsQuantumDouble.mutationFactor_of_nonpos _ _ he, neg_neg, dilogRatio_natCast,
    dilogPoly_eq_prod_range, Int.natAbs_neg, Int.natAbs_natCast]
  simp only [Algebra.smul_def, map_pow]

omit [UniqueSums Λ] in
/-- For an exponent `m ≥ 0` the factor of the mutation formula is a multiple of
`x ^ m * F_(-m)`. -/
theorem mutationFactor_eq_dilogRatio_of_nonneg (q : kˣ) {x : D} (hx : x ≠ 0) (m : ℕ) :
    IsQuantumXVariety.mutationFactor (algebraMap k D (q : k)) x m =
      ((q⁻¹ : kˣ) : k) ^ (m ^ 2) • (x ^ m * dilogRatio q x (-(m : ℤ))) := by
  rw [IsQuantumDouble.mutationFactor_of_nonneg (Algebra.commute_algebraMap_left _ _)
    (Int.natCast_nonneg m), Int.natAbs_natCast]
  simp only [← map_pow, ← Algebra.smul_def]
  rw [XMutationModel.inv_prod_one_add_smul_inv q hx, dilogRatio_neg_natCast, dilogPoly_inv_eq,
    dilogPoly_eq_prod_range]
  congr 1
  refine ((Commute.list_prod_right _ _ fun z hz => ?_).inv_right₀).symm.eq
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
  exact (Commute.one_right _).add_right (((Commute.refl x).pow_left m).smul_right _)

/-- **The mutation formula in the completion.** If `y` and `x` have the images `P e b P⁻¹` and
`P e c P⁻¹` and `ω c b = -2 e`, with `0 < φ c`, then `y` times the factor of exponent `e` has the
image `(P Ψ) e (b + max e 0 • c) (P Ψ)⁻¹` for the quantum dilogarithm `Ψ` of `e c`. -/
theorem isImage_mul_mutationFactor (hι : Function.Injective ι) (hω : ∀ a b, ω b a = -ω a b)
    (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) {x y : D} {b c : Λ}
    (hc : 0 < φ c) {e : ℤ} (he : ω c b = -(2 * e))
    (P W : (HahnSeries ℤ (QuantumTorus k t ω))ˣ) (hW : ↑W = hahnDilog t ω φ c)
    (hy : IsImage ι (torusToHahn t ω φ) y (P * hahnMono t ω φ b * ↑P⁻¹))
    (hx : IsImage ι (torusToHahn t ω φ) x (P * hahnMono t ω φ c * ↑P⁻¹)) :
    IsImage ι (torusToHahn t ω φ)
      (y * IsQuantumXVariety.mutationFactor (algebraMap k D ((t ^ 2 : kˣ) : k)) x e)
      ((P * W).val * hahnMono t ω φ (b + max e 0 • c) * (P * W)⁻¹.val) := by
  rcases le_total e 0 with h0 | h0
  · rw [mutationFactor_eq_dilogRatio_of_nonpos _ _ h0, max_eq_right h0, zero_smul, add_zero]
    exact isImage_mul_dilogRatio hι hω hq hc (by rw [he]; ring) P W hW hy hx
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hcc : ω c c = 0 := by
    have := hω c c
    omega
  have hbc : ω b c = 2 * (m : ℤ) := by rw [hω c b, he, neg_neg]
  have hx0 : x ≠ 0 := by
    rintro rfl
    obtain ⟨a, d, ha, had, hd⟩ := hx
    rw [mul_zero] at had
    rw [(map_eq_zero_iff ι hι).1 had.symm, map_zero] at hd
    have hne : (hahnMono t ω φ c : HahnSeries ℤ (QuantumTorus k t ω)) ≠ 0 :=
      (isUnit_hahnMono c).ne_zero
    exact ha ((map_eq_zero_iff _ torusToHahn_injective).1 (by
      simpa [hne] using hd))
  rw [mutationFactor_eq_dilogRatio_of_nonneg _ hx0, max_eq_left h0, natCast_zsmul, mul_smul_comm,
    ← mul_assoc, ← smul_mul_assoc]
  refine isImage_mul_dilogRatio hι hω hq hc ?_ P W hW ?_ hx
  · rw [map_add, map_nsmul, hcc, smul_zero, add_zero, he]
    ring
  have h := (isImage_mul_pow hι hcc P hy hx m).smul ((((t ^ 2)⁻¹ : kˣ) : k) ^ (m ^ 2))
  convert h using 1
  rw [smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hbc, inv_pow, ← pow_mul,
    ← zpow_natCast, ← zpow_neg, ← zpow_add]
  rw [show -((2 * m ^ 2 : ℕ) : ℤ) + (m : ℤ) * (2 * (m : ℤ)) = 0 by push_cast; ring, zpow_zero,
    Units.val_one, one_smul]

end QuasiRFactorisation
