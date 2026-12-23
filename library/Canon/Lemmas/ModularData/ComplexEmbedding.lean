import Canon.Lemmas.ModularData.ProjectiveRep
import Canon.Lemmas.ModularData.Unitary
import Mathlib.Analysis.Real.Sqrt

/-!
# The projective representation of the modular group over the complex numbers

Theorem 8.16.1 of Etingof–Gelaki–Nikshych–Ostrik ends with a projective representation of
`SL(2, ℤ)` on a complex vector space: the numbers of the modular data are embedded in `ℂ`, the
`S`-matrix is divided by the positive square root of the global dimension and the generators
`s = !![0, -1; 1, 0]` and `t = !![1, 1; 0, 1]` go to the classes of the normalised `S`-matrix
and of the diagonal matrix of the inverse twists.

This file proves that statement for modular data in the hypothesis shapes of
`Canon.Lemmas.ModularData.Twist`:

* `exists_projLift_complex`: for complex modular data the global dimension is the square of a
  positive real number `r`, and exactly one homomorphism from `SL(2, ℤ)` to the projective
  general linear group sends `s` to the class of `r⁻¹ • S` and `t` to the class of the diagonal
  matrix of the inverse twists;
* `exists_projLift_of_ringHom`: the same for modular data over any field `k`, once the
  `S`-matrix and the `T`-matrix are the images of matrices `S₀`, `T₀` over a field `K` that maps
  to `k` and to `ℂ`: the homomorphism sends `s` to the class of `r⁻¹ • ι S₀` and `t` to the class
  of `ι T₀`.
-/

namespace ModularData

open Finset Matrix
open scoped MatrixGroups

section Complex

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I ℂ} {d θ : I → ℂ}

/-- **The projective representation of complex modular data** (the final assertion of
Theorem 8.16.1).  For complex modular data the global dimension `∑ x, d x ^ 2` is the square of
a positive real number `r`, the matrices `r⁻¹ • S` and `diagonal θ⁻¹` are invertible, and
exactly one homomorphism from `SL(2, ℤ)` to the projective general linear group sends
`S = !![0, -1; 1, 0]` to the class of the first and `T = !![1, 1; 0, 1]` to the class of the
second. -/
theorem exists_projLift_complex (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : ℂ) * (θ z * d z))
    (hθdual : ∀ x, θ (dual x) = θ x) (hθ1 : θ one = 1) (hθ0 : ∀ x, θ x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (r : ℂ) ^ 2 = ∑ x, d x ^ 2 ∧ ∃ A B : GL I ℂ,
      (A : Matrix I I ℂ) = (r : ℂ)⁻¹ • S ∧
      (B : Matrix I I ℂ) = Matrix.diagonal (fun v => (θ v)⁻¹) ∧
      ∃! ρ : SL(2, ℤ) →* ProjGenLinGroup I ℂ,
        ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B := by
  have hSdual := S_dual_dual hdual hfrob hcomm hS hsymm hone hd hddual hd1
  obtain ⟨r₀, hr₀, hsum⟩ := exists_pos_eq_sum_dim_sq hdual hfrob hcomm hS hsymm hone hddual hd1
  have hr : 0 < Real.sqrt r₀ := Real.sqrt_pos.mpr hr₀
  have hr2 : ((Real.sqrt r₀ : ℝ) : ℂ) ^ 2 = ∑ x, d x ^ 2 := by
    rw [hsum, ← Complex.ofReal_pow, Real.sq_sqrt hr₀.le]
  refine ⟨Real.sqrt r₀, hr, hr2, ?_⟩
  have hc0 : ((Real.sqrt r₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hτ := gaussSum_mul_gaussSum hdet hdual hfrob hcomm hS hsymm hone hd hddual hd1 hθ hθ1 hθ0
  have hdim := sum_dim_sq_ne_zero hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
  have hτ0 : ∑ x, (θ x)⁻¹ * d x ^ 2 ≠ 0 := fun h => hdim (by rw [← hτ, h, mul_zero])
  have hB : IsUnit (Matrix.diagonal (fun v => (θ v)⁻¹) : Matrix I I ℂ) :=
    IsUnit.of_mul_eq_one _ (diagonal_inv_mul_diagonal hθ0)
  refine ModularGroup.exists_projLift_of_matrix _ _
    (((Real.sqrt r₀ : ℝ) : ℂ)⁻¹ * ∑ x, (θ x)⁻¹ * d x ^ 2) 1
    (mul_ne_zero (inv_ne_zero hc0) hτ0) one_ne_zero hB ?_ ?_
  · rw [Matrix.smul_mul, smul_pow, smul_pow,
      S_mul_T_pow_three hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1 hθ hθdual
        hθ1 hθ0, smul_smul, smul_smul, sq S]
    congr 1
    ring
  · rw [smul_pow, S_pow_four hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1,
      smul_smul, ← hr2]
    congr 1
    field_simp

end Complex

section RingHom

variable {I k K : Type*} [Fintype I] [DecidableEq I] [Field k] [Field K]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S T : Matrix I I k} {d θ : I → k}

/-- **The projective representation of modular data after an embedding into `ℂ`**
(Theorem 8.16.1, final assertion).  Let `(S, d, θ)` be modular data over a field `k`, let `T` be
the diagonal matrix of the inverse twists, and let `S₀`, `T₀` be matrices over a field `K` that
a ring homomorphism `j : K →+* k` sends to `S` and `T`.  For every ring homomorphism
`ι : K →+* ℂ` there are an element `D₀` of `K` that `j` sends to the global dimension
`∑ x, d x ^ 2` and a positive real number `r` with `r ^ 2 = ι D₀`; the complex matrices
`r⁻¹ • ι S₀` and `ι T₀` are invertible, and exactly one homomorphism from `SL(2, ℤ)` to the
projective general linear group sends `S = !![0, -1; 1, 0]` to the class of the first and
`T = !![1, 1; 0, 1]` to the class of the second. -/
theorem exists_projLift_of_ringHom (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : k) * (θ z * d z))
    (hθdual : ∀ x, θ (dual x) = θ x) (hθ1 : θ one = 1) (hθ0 : ∀ x, θ x ≠ 0)
    (hT : T = Matrix.diagonal fun v => (θ v)⁻¹)
    (j : K →+* k) (ι : K →+* ℂ) (S₀ T₀ : Matrix I I K)
    (hS₀ : S₀.map j = S) (hT₀ : T₀.map j = T) :
    ∃ (D₀ : K) (r : ℝ), j D₀ = ∑ x, d x ^ 2 ∧ 0 < r ∧ (r : ℂ) ^ 2 = ι D₀ ∧
      ∃ A B : GL I ℂ, (A : Matrix I I ℂ) = (r : ℂ)⁻¹ • S₀.map ι ∧
        (B : Matrix I I ℂ) = T₀.map ι ∧
        ∃! ρ : SL(2, ℤ) →* ProjGenLinGroup I ℂ,
          ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B := by
  have key : ∀ {a b : K}, j a = j b → ι a = ι b := fun h => congrArg ι (j.injective h)
  have hjS : ∀ x y, j (S₀ x y) = S x y := fun x y => by rw [← hS₀, Matrix.map_apply]
  have hjT : ∀ x y, j (T₀ x y) = T x y := fun x y => by rw [← hT₀, Matrix.map_apply]
  have hjd : ∀ x, j (S₀ x one) = d x := fun x => (hjS x one).trans (hone x)
  have hjθ : ∀ x, j ((T₀ x x)⁻¹) = θ x := fun x => by
    rw [map_inv₀, hjT, hT, Matrix.diagonal_apply_eq, inv_inv]
  have hdet' : IsUnit (S₀.map ι).det := by
    have h1 : S = j.mapMatrix S₀ := hS₀.symm
    have h2 : S₀.map ι = ι.mapMatrix S₀ := rfl
    rw [h2, ← RingHom.map_det, isUnit_iff_ne_zero, map_ne_zero]
    rw [h1, ← RingHom.map_det, isUnit_iff_ne_zero, map_ne_zero] at hdet
    exact hdet
  have hS' : ∀ x y z, (S₀.map ι) x y * (S₀.map ι) x z
      = ι (S₀ x one) * ∑ w, (N y z w : ℂ) * (S₀.map ι) x w := by
    intro x y z
    simp only [Matrix.map_apply]
    simp only [← map_natCast ι, ← map_mul, ← map_sum]
    apply key
    simp only [map_mul, map_sum, map_natCast, hjS, hone]
    exact hS x y z
  have hθ' : ∀ x y, ι ((T₀ x x)⁻¹) * ι ((T₀ y y)⁻¹) * (S₀.map ι) x y
      = ∑ z, (N x y z : ℂ) * (ι ((T₀ z z)⁻¹) * ι (S₀ z one)) := by
    intro x y
    simp only [Matrix.map_apply]
    simp only [← map_natCast ι, ← map_mul, ← map_sum]
    apply key
    simp only [map_mul, map_sum, map_natCast, hjS, hjθ, hone]
    exact hθ x y
  obtain ⟨r, hr, hr2, A, B, hA, hB, hρ⟩ := exists_projLift_complex hdet' hdual hN1 hfrob hcomm hS'
    (fun x y => key (by rw [hjS, hjS, hsymm])) (fun x => rfl)
    (fun x => (map_ne_zero ι).mpr fun h => hd x (by rw [← hjd, h, map_zero]))
    (fun x => key (by rw [hjd, hjd, hddual]))
    ((key (b := 1) (by rw [hjd, hd1, map_one])).trans (map_one ι)) hθ'
    (fun x => key (by rw [hjθ, hjθ, hθdual]))
    ((key (b := 1) (by rw [hjθ, hθ1, map_one])).trans (map_one ι))
    (fun x => (map_ne_zero ι).mpr fun h => hθ0 x (by rw [← hjθ, h, map_zero]))
  refine ⟨∑ x, S₀ x one ^ 2, r, ?_, hr, ?_, A, B, hA, ?_, hρ⟩
  · simp only [map_sum, map_pow, hjd]
  · rw [hr2]
    simp only [map_sum, map_pow]
  · rw [hB]
    ext x y
    rw [Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs with hxy
    · rw [hxy, map_inv₀, inv_inv]
    · rw [← map_zero ι]
      apply key
      rw [hjT, hT, Matrix.diagonal_apply_ne _ hxy, map_zero]

end RingHom

end ModularData
