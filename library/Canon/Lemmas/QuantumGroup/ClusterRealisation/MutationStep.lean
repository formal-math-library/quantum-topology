import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnFactorisation
import Canon.Lemmas.QuantumTorus.OreDomain
import Canon.Lemmas.QuantumTorus.DilogRatio
import Canon.Lemmas.RingTheory.FractionImage

/-!
# One green mutation in the completion of a quantum torus

Elements of a division ring into which a quantum torus embeds are compared with the completion of
the quantum torus along a grading `φ` by `FractionImage.IsImage`. If `y` and `x` have the images
`P e b P⁻¹` and `P e c P⁻¹`, with `0 < φ c` and `ω c b = 2 s`, then `y F_s(x)` has the image
`(P Ψ) e b (P Ψ)⁻¹`, where `Ψ` is the quantum dilogarithm of `e c` and `F_s` is
`Skein.dilogRatio`: a mutation in a direction of positive degree is conjugation by one quantum
dilogarithm.

## Main results

* `torusToHahn_injective`: the quantum torus embeds in its completion.
* `isImage_mul_dilogRatio`: the mutation rule.
-/

open Skein FractionImage

namespace QuasiRFactorisation

variable {k : Type*} [Field k] {t : kˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
  {φ : Λ →+ ℤ}

/-- The coordinate of an element at `a` is read off the coefficient of degree `φ a` of its
image. -/
theorem repr_coeff_torusToHahn (x : QuantumTorus k t ω) (a : Λ) :
    (QuantumTorus.basis t ω).repr ((torusToHahn t ω φ x).coeff (φ a)) a =
      (QuantumTorus.basis t ω).repr x a := by
  classical
  have h0 : x ∈ Submodule.span k (Set.range (QuantumTorus.e t ω)) :=
    QuantumTorus.span_e (q := t) (ω := ω) ▸ Submodule.mem_top
  induction h0 using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    rw [torusToHahn_e, hahnMono, HahnSeries.coeff_single, QuantumTorus.repr_e]
    split_ifs with h
    · rw [QuantumTorus.repr_e]
    · rw [map_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne]
      rintro rfl
      exact h rfl
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy]

/-- The quantum torus embeds in its completion. -/
theorem torusToHahn_injective : Function.Injective (torusToHahn t ω φ) := by
  refine fun x y h => (QuantumTorus.basis t ω).repr.injective (Finsupp.ext fun a => ?_)
  rw [← repr_coeff_torusToHahn (φ := φ), h, repr_coeff_torusToHahn]

variable [UniqueSums Λ] {D : Type*} [DivisionRing D] [Algebra k D]
  {ι : QuantumTorus k t ω →ₐ[k] D}

variable (φ) in
/-- A quantum torus embedded in a division ring and in its completion is a setting for images of
fractions. -/
theorem isSetting_torusToHahn (hι : Function.Injective ι) : IsSetting ι (torusToHahn t ω φ) where
  injective_ι := hι
  injective_j := torusToHahn_injective
  noZeroDivisors := inferInstance
  common_multiple _ _ ha hb :=
    MonomialBasis.exists_left_common_multiple (QuantumTorus.basis t ω)
      (fun u v => ⟨_, QuantumTorus.basis_mul_basis u v⟩) ha hb

omit [UniqueSums Λ] in
/-- The conjugate of a product is the product of the conjugates. -/
theorem conj_mul_conj {H : Type*} [Monoid H] (P : Hˣ) (x y : H) :
    (P * x * ↑P⁻¹) * (P * y * ↑P⁻¹) = P * (x * y) * ↑P⁻¹ := by
  simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- If `x` has a conjugate of a monomial as its image, the products of its factors have the
conjugates of those of the monomial as their images. -/
theorem isImage_dilogPoly (hι : Function.Injective ι) (q : kˣ) {x : D} {c : Λ}
    (P : (HahnSeries ℤ (QuantumTorus k t ω))ˣ)
    (hx : IsImage ι (torusToHahn t ω φ) x (P * hahnMono t ω φ c * ↑P⁻¹)) (n : ℕ) :
    IsImage ι (torusToHahn t ω φ) (dilogPoly q x n)
      (P * dilogPoly q (hahnMono t ω φ c) n * ↑P⁻¹) := by
  have S := isSetting_torusToHahn φ hι
  induction n with
  | zero =>
    simpa [dilogPoly_zero] using
      isImage_apply (ι := ι) (j := torusToHahn t ω φ) (1 : QuantumTorus k t ω)
  | succ n ih =>
    rw [dilogPoly_succ, dilogPoly_succ, ← conj_mul_conj]
    refine ih.mul S ?_
    have h := (isImage_apply (ι := ι) (j := torusToHahn t ω φ) (1 : QuantumTorus k t ω)).add S
      (hx.smul ((q ^ (2 * (n : ℤ) + 1) : kˣ) : k))
    simpa [dilogFactor, mul_add, add_mul, smul_mul_assoc] using h

omit [UniqueSums Λ] in
/-- The products of the factors at the inverse parameter are those of the rescaled argument. -/
theorem dilogPoly_inv_eq {K E : Type*} [CommRing K] [Ring E] [Algebra K E] (q : Kˣ) (x : E)
    (n : ℕ) :
    dilogPoly q (((q ^ (2 * (-(n : ℤ))) : Kˣ) : K) • x) n = dilogPoly q⁻¹ x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc : ∀ m : ℕ, Commute (dilogPoly q⁻¹ x m) x := by
      intro m
      induction m with
      | zero => exact Commute.one_left x
      | succ m ihm =>
        exact ihm.mul_left ((Commute.one_left x).add_left ((Commute.refl x).smul_left _))
    have hf : dilogFactor q⁻¹ x n = dilogFactor q x (-((n : ℤ) + 1)) := by
      unfold dilogFactor
      rw [inv_zpow', show -(2 * (n : ℤ) + 1) = 2 * -((n : ℤ) + 1) + 1 by ring]
    set y : E := ((q ^ (2 * (-((n + 1 : ℕ) : ℤ))) : Kˣ) : K) • x with hy
    have h1 : dilogPoly q y 1 = dilogFactor q⁻¹ x n := by
      rw [hf, dilogPoly_succ, dilogPoly_zero, one_mul, hy, dilogFactor_smul, Nat.cast_zero,
        add_zero, Nat.cast_add, Nat.cast_one]
    have h2 : ((q ^ (2 * ((1 : ℕ) : ℤ)) : Kˣ) : K) • y =
        ((q ^ (2 * (-(n : ℤ))) : Kˣ) : K) • x := by
      rw [hy, smul_smul, ← Units.val_mul, ← zpow_add]
      congr 4
      push_cast
      ring
    rw [show dilogPoly q y (n + 1) = dilogPoly q y (1 + n) by rw [add_comm], dilogPoly_add, h1, h2,
      ih, dilogPoly_succ]
    exact ((Commute.one_left _).add_left ((hc n).symm.smul_left _) :
      Commute (dilogFactor q⁻¹ x (n : ℤ)) (dilogPoly q⁻¹ x n)).eq

/-- If `x` has a conjugate of a monomial of positive degree as its image, the ratio `F_s(x)` has
the conjugate of a series `F` by which moving that monomial past its quantum dilogarithm
multiplies. -/
theorem exists_isImage_dilogRatio (hι : Function.Injective ι) (hω : ∀ a b, ω b a = -ω a b)
    (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) {x : D} {b c : Λ}
    (hc : 0 < φ c) {s : ℤ} (hs : ω c b = 2 * s)
    (P : (HahnSeries ℤ (QuantumTorus k t ω))ˣ)
    (hx : IsImage ι (torusToHahn t ω φ) x (P * hahnMono t ω φ c * ↑P⁻¹)) :
    ∃ F, IsImage ι (torusToHahn t ω φ) (dilogRatio (t ^ 2) x s) (P * F * ↑P⁻¹) ∧
      hahnDilog t ω φ c * hahnMono t ω φ b = hahnMono t ω φ b * F * hahnDilog t ω φ c := by
  have S := isSetting_torusToHahn φ hι
  rcases le_or_gt 0 s with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    refine ⟨_, ?_, hahnDilog_mul_hahnMono_nonneg hω hq hc hs⟩
    rw [dilogRatio_natCast, ← Units.val_pow_eq_pow_val, ← dilogPoly_eq_prod_range]
    exact isImage_dilogPoly hι _ P hx m
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = -(m : ℤ) := ⟨(-s).toNat, by omega⟩
    obtain ⟨hu, he⟩ :=
      hahnDilog_mul_hahnMono_nonpos hω hq hc (a := b) (m := m) (by rw [hs]; ring)
    refine ⟨_, ?_, he⟩
    rw [← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val,
      ← dilogPoly_eq_prod_range] at hu ⊢
    rw [dilogRatio_neg_natCast, dilogPoly_inv_eq]
    set F := dilogPoly (t ^ 2)⁻¹ (hahnMono t ω φ c) m with hFdef
    have hF := isImage_dilogPoly hι (t ^ 2)⁻¹ P hx m
    rw [← hFdef] at hF
    have hone : (P * F * ↑P⁻¹) * (P * Ring.inverse F * ↑P⁻¹) = 1 := by
      rw [conj_mul_conj, Ring.mul_inverse_cancel _ hu, mul_one, Units.mul_inv]
    refine hF.inv S (fun h0 => ?_) hone
    have hz : IsImage ι (torusToHahn t ω φ) (0 : D) 0 := by
      simpa using isImage_apply (ι := ι) (j := torusToHahn t ω φ) (0 : QuantumTorus k t ω)
    rw [h0] at hF
    rw [hF.unique S hz, zero_mul] at hone
    exact zero_ne_one hone

/-- **One green mutation is conjugation by a quantum dilogarithm.** If `y` and `x` have the images
`P e b P⁻¹` and `P e c P⁻¹`, with `0 < φ c` and `ω c b = 2 s`, then `y F_s(x)` has the image
`(P Ψ(e c)) e b (P Ψ(e c))⁻¹`. -/
theorem isImage_mul_dilogRatio (hι : Function.Injective ι) (hω : ∀ a b, ω b a = -ω a b)
    (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) {x y : D} {b c : Λ}
    (hc : 0 < φ c) {s : ℤ} (hs : ω c b = 2 * s)
    (P W : (HahnSeries ℤ (QuantumTorus k t ω))ˣ) (hW : ↑W = hahnDilog t ω φ c)
    (hy : IsImage ι (torusToHahn t ω φ) y (P * hahnMono t ω φ b * ↑P⁻¹))
    (hx : IsImage ι (torusToHahn t ω φ) x (P * hahnMono t ω φ c * ↑P⁻¹)) :
    IsImage ι (torusToHahn t ω φ) (y * dilogRatio (t ^ 2) x s)
      ((P * W).val * hahnMono t ω φ b * (P * W)⁻¹.val) := by
  obtain ⟨F, hF, hcomm⟩ := exists_isImage_dilogRatio hι hω hq hc hs P hx
  have h := hy.mul (isSetting_torusToHahn φ hι) hF
  rw [conj_mul_conj] at h
  convert h using 1
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, hW]
  simp only [mul_assoc]
  rw [← mul_assoc (hahnDilog t ω φ c), hcomm, ← hW]
  simp only [mul_assoc, Units.mul_inv_cancel_left]

end QuasiRFactorisation
