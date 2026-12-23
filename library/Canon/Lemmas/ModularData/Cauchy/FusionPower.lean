import Canon.Lemmas.ModularData.Genus
import Canon.Lemmas.ModularData.Integrality
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# The `p`-th power of the regular element of a fusion rule, modulo `p`

We keep the data of `Canon.Lemmas.ModularData.SMatrix` over `ℂ`: structure constants `N`, a
duality, a unit label, an invertible matrix `S` satisfying formula (8.49) of
Etingof–Gelaki–Nikshych–Ostrik and the function `d`.  The fusion matrices commute, and the
element `R = ∑ k, d k • k` of the fusion rule satisfies `R * R = (∑ x, d x ^ 2) • R`.  Expanding
`R ^ p` for a prime `p` by the binomial theorem in characteristic `p` and comparing the
coefficients of the unit label gives the congruence

`(∑ x, d x ^ 2) ^ (p - 1) ≡ ∑ k, d k ^ p * M k  (mod p)`

in the ring of algebraic integers, where `M k` is the multiplicity of the unit label in the
`p`-th power of the label `k` (`ModularData.isIntegral_sum_dim_sq_pow_sub_div_prime`).  This is
the first step of the proof of the Cauchy theorem for modular categories.
-/

namespace ModularData

open Finset Matrix

/-- The binomial theorem in characteristic `p` for a finite family of pairwise commuting
elements of a semiring: the `p`-th power of the sum is the sum of the `p`-th powers up to a
multiple of `p`. -/
theorem exists_sum_pow_prime_eq {A ι : Type*} [Semiring A] {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (x : ι → A) (hx : ∀ i j, Commute (x i) (x j)) :
    ∃ r : A, (∑ i ∈ s, x i) ^ p = ∑ i ∈ s, x i ^ p + (p : A) * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [hp.ne_zero]⟩
  | insert a s ha ih =>
    obtain ⟨r, hr⟩ := ih
    have hc : Commute (x a) (∑ i ∈ s, x i) := Commute.sum_right _ _ _ fun i _ => hx a i
    obtain ⟨r', hr'⟩ := hc.exists_add_pow_prime_eq hp
    refine ⟨r + x a * (∑ i ∈ s, x i) * r', ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hr', hr]
    simp only [mul_add, mul_assoc, add_assoc]

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I ℂ} {d : I → ℂ}

/-- The fusion matrices of a fusion rule with an invertible `S`-matrix commute. -/
theorem commute_fusionMatrix (hdet : IsUnit S.det)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hd : ∀ x, d x ≠ 0) (x y : I) :
    Commute (Matrix.of fun w z => (N x z w : ℂ)) (Matrix.of fun w z => (N y z w : ℂ)) := by
  have hinj : Function.Injective fun M : Matrix I I ℂ => S * M :=
    ((Matrix.isUnit_iff_isUnit_det S).mpr hdet).mul_right_injective
  refine hinj ?_
  show S * (_ * _) = S * (_ * _)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, S_mul_fusionMatrix hS hd x,
    S_mul_fusionMatrix hS hd y, Matrix.mul_assoc, Matrix.mul_assoc, S_mul_fusionMatrix hS hd x,
    S_mul_fusionMatrix hS hd y, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  exact mul_comm _ _

/-- The multiplicity of a label in the `g`-th power of the label `k` is an entry of the `g`-th
power of the fusion matrix of `k`. -/
theorem classPowLeft_single_eq_pow_apply (N : I → I → I → ℕ) (one k : I) (g : ℕ) (w : I) :
    classPowLeft N one (Pi.single k 1) g w = ((Matrix.of fun w z => N k z w) ^ g) w one := by
  induction g generalizing w with
  | zero => rw [classPowLeft, pow_zero, Matrix.one_apply, Pi.single_apply]
  | succ g ih =>
    rw [classPowLeft, pow_succ', Matrix.mul_apply]
    unfold classMul
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Pi.single_eq_same, one_mul, ih, Matrix.of_apply, mul_comm]
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · intro h
      exact absurd (Finset.mem_univ k) h

omit [DecidableEq I] in
/-- The regular element `∑ k, d k • k` of a fusion rule acts by the matrix `d w * d z`. -/
theorem sum_dim_smul_fusionMatrix
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) :
    ∑ k, d k • (Matrix.of fun w z => (N k z w : ℂ)) = Matrix.of fun w z => d w * d z := by
  ext w z
  rw [Matrix.sum_apply, Matrix.of_apply, ← hddual z, dim_mul_dim_eq_sum hS hsymm hone hd1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hfrob k z w, mul_comm]

/-- The powers of the matrix `d w * d z`. -/
theorem of_dim_mul_dim_pow_succ (d : I → ℂ) (n : ℕ) :
    (Matrix.of fun w z => d w * d z) ^ (n + 1) =
      (∑ x, d x ^ 2) ^ n • Matrix.of fun w z => d w * d z := by
  induction n with
  | zero => rw [pow_one, pow_zero, one_smul]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.smul_mul, pow_succ, mul_smul]
    congr 1
    ext w z
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    simp only [Matrix.of_apply]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- **The `p`-th power of the regular element modulo `p`.** For the structure constants `N` of
a fusion rule with an invertible `S`-matrix and a prime `p`, the power
`(∑ x, d x ^ 2) ^ (p - 1)` is congruent modulo `p`, in the ring of algebraic integers, to
`∑ k, d k ^ p * M k`, where `M k` is the multiplicity of the unit label in the `p`-th power of
the label `k`. -/
theorem isIntegral_sum_dim_sq_pow_sub_div_prime (hdet : IsUnit S.det)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    {p : ℕ} (hp : p.Prime) :
    IsIntegral ℤ (((∑ x, d x ^ 2) ^ (p - 1) -
      ∑ k, d k ^ p * (classPowLeft N one (Pi.single k 1) p one : ℂ)) / (p : ℂ)) := by
  -- the fusion matrices and the regular element over the ring of algebraic integers
  let O := integralClosure ℤ ℂ
  let φ : Matrix I I O →+* Matrix I I ℂ := (algebraMap O ℂ).mapMatrix
  have hφ : Function.Injective φ :=
    Matrix.map_injective (FaithfulSMul.algebraMap_injective O ℂ)
  let F : I → Matrix I I O := fun k => (Nat.castRingHom O).mapMatrix (Matrix.of fun w z => N k z w)
  have hF : ∀ k, φ (F k) = Matrix.of fun w z => (N k z w : ℂ) := by
    intro k
    ext w z
    simp [φ, F]
  let dO : I → O := fun k => ⟨d k, isIntegral_dim hS hsymm hone hd1 k⟩
  have hcomm : ∀ i j, Commute (dO i • F i) (dO j • F j) := by
    intro i j
    have h1 : Commute (F i) (F j) := by
      refine hφ ?_
      show φ (F i * F j) = φ (F j * F i)
      rw [map_mul, map_mul, hF, hF]
      exact commute_fusionMatrix hdet hS hd i j
    exact (h1.smul_right (dO j)).smul_left (dO i)
  obtain ⟨Q, hQ⟩ := exists_sum_pow_prime_eq hp Finset.univ (fun k => dO k • F k) hcomm
  -- the image of the identity in complex matrices, at the entry of the unit label
  have hφsmul : ∀ k, φ (dO k • F k) = d k • Matrix.of fun w z => (N k z w : ℂ) := by
    intro k
    rw [← hF k]
    ext w z
    simp [φ, dO, Matrix.smul_apply]
  have h1 := congrArg (fun M => φ M one one) hQ
  simp only [map_pow, map_sum, map_add, map_mul, map_natCast, hφsmul] at h1
  rw [sum_dim_smul_fusionMatrix hfrob hS hsymm hone hddual hd1] at h1
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
  rw [of_dim_mul_dim_pow_succ] at h1
  simp only [Matrix.smul_apply, Matrix.of_apply, hd1, mul_one, smul_eq_mul, Matrix.add_apply,
    Matrix.sum_apply] at h1
  have h2 : ∀ k, ((d k • Matrix.of fun w z => (N k z w : ℂ)) ^ (q + 1)) one one =
      d k ^ (q + 1) * (classPowLeft N one (Pi.single k 1) (q + 1) one : ℂ) := by
    intro k
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, classPowLeft_single_eq_pow_apply]
    congr 1
    have h3 : (Matrix.of fun w z => (N k z w : ℂ)) =
        (Nat.castRingHom ℂ).mapMatrix (Matrix.of fun w z => N k z w) := by
      ext w z
      simp
    rw [h3, ← map_pow]
    simp
  simp only [h2] at h1
  rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul] at h1
  have h5 : ((∑ x, d x ^ 2) ^ (q + 1 - 1) -
      ∑ k, d k ^ (q + 1) * (classPowLeft N one (Pi.single k 1) (q + 1) one : ℂ)) /
        ((q + 1 : ℕ) : ℂ) = ((Q one one : O) : ℂ) := by
    have hq : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [Nat.add_sub_cancel, h1, add_sub_cancel_left, mul_div_cancel_left₀ _ hq]
    rfl
  rw [h5]
  exact (Q one one).2

end ModularData
