import Canon.Lemmas.ModularData.FormalCodegree
import Canon.Lemmas.ModularData.PremodularData
import Canon.Lemmas.ModularData.ProjectiveRep

/-!
# The Galois permutation of the rows of a normalised S-matrix

For pre-modular data with an invertible `S`-matrix over a field `k`, let `D` be a square root of
the global dimension `∑ x, d x ^ 2`.  The rows of `S`, divided by the dimensions, are the
characters of the fusion rule, and a field automorphism `σ` permutes them; the sum of the
squares of the entries of a normalised row being `D ^ 2 / d x ^ 2`, the automorphism permutes
the rows of `S / D` up to signs:

* `ModularData.IsPremodularData.sum_S_mul_S_dual`: orthogonality of the rows of `S`;
* `ModularData.IsPremodularData.exists_perm_sign_map_div`: there are a permutation `π` of the
  labels and signs `ε` with `σ (S x y / D) = ε x * (S (π x) y / D)`;
* `ModularData.map_map_twist_div_eq_of_mul_eq`: if moreover the matrix
  `G = σ (s) * s⁻¹`, for `s = (S (dual a) b / D)`, satisfies `σ (σ t) * G = G * t` for the
  diagonal matrix `t` of the numbers `θ x / γ`, then `σ (σ (θ x / γ)) = θ (π x) / γ`.

This is the Galois action of de Boer and Goeree and of Coste and Gannon on the modular data,
and the shape in which the Galois symmetry of Dong, Lin and Ng is used.
-/

namespace ModularData

open Finset Matrix

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I k} {d θ : I → k}

namespace IsPremodularData

/-- Orthogonality of the rows of an invertible `S`-matrix: the sum over `v` of
`S x v * S y (dual v)` is the global dimension when `x = y`, and `0` otherwise. -/
theorem sum_S_mul_S_dual (h : IsPremodularData N dual one S d θ) (hdet : IsUnit S.det)
    (x y : I) : ∑ v, S x v * S y (dual v) = if x = y then ∑ z, d z ^ 2 else 0 := by
  have h1 := S_mul_S_apply hdet h.hdual h.hN1 h.hfrob h.hcomm h.hS h.hsymm h.hone h.hSdual h.hd
    h.hddual h.hd1 x (dual y)
  rw [Matrix.mul_apply, h.hdual y] at h1
  rw [← h1]
  refine sum_congr rfl fun v _ => ?_
  rw [h.hsymm v (dual y), ← h.hSdual y (dual v), h.hdual v]

/-- **The Galois action on a normalised `S`-matrix.**  For pre-modular data with an invertible
`S`-matrix and a square root `D` of the global dimension, every field automorphism `σ` permutes
the rows of `S / D` up to signs. -/
theorem exists_perm_sign_map_div (h : IsPremodularData N dual one S d θ) (hdet : IsUnit S.det)
    {D : k} (hD : D ^ 2 = ∑ x, d x ^ 2) (σ : k ≃+* k) :
    ∃ (π : Equiv.Perm I) (ε : I → k), (∀ x, ε x = 1 ∨ ε x = -1) ∧
      ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D) := by
  have hc : ∑ x, d x ^ 2 ≠ 0 := sum_dim_sq_ne_zero hdet h.hdual h.hN1 h.hfrob h.hcomm h.hS
    h.hsymm h.hone h.hSdual h.hd h.hddual h.hd1
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hD]; ring)
  -- the image of a character under `σ` is a character
  have hchar : ∀ x, ∃ j, ∀ z, σ (S x z / d x) = S j z / d j := by
    intro x
    refine exists_eq_S_div_of_mul_eq_sum hdet h.hdual h.hfrob h.hcomm h.hS h.hd
      (ψ := fun z => σ (S x z / d x)) (fun y z => ?_) ?_
    · rw [← map_mul, div_mul_div_eq_sum h.hS h.hd, map_sum]
      exact sum_congr rfl fun w _ => by rw [map_mul, map_natCast]
    · intro h0
      have h1 := congrFun h0 one
      simp only [Pi.zero_apply, EmbeddingLike.map_eq_zero_iff] at h1
      rw [h.hone, div_self (h.hd x)] at h1
      exact one_ne_zero h1
  choose π hπ using hchar
  have hnorm : ∀ x, ∑ v, S x v / d x * (S x (dual v) / d x) = D ^ 2 / d x ^ 2 := by
    intro x
    have h1 := h.sum_S_mul_S_dual hdet x x
    rw [if_pos rfl, ← hD] at h1
    rw [← h1, sum_div]
    exact sum_congr rfl fun v _ => by rw [div_mul_div_comm, sq]
  -- the map on labels is injective
  have hinj : Function.Injective π := by
    intro x y hxy
    by_contra hne
    have h1 := h.sum_S_mul_S_dual hdet x y
    rw [if_neg hne] at h1
    have h2 : ∀ z, S y z = d y / d x * S x z := by
      intro z
      have h3 : σ (S x z / d x) = σ (S y z / d y) := by rw [hπ x z, hπ y z, hxy]
      have h4 := σ.injective h3
      have hx := h.hd x
      have hy := h.hd y
      field_simp at h4 ⊢
      linear_combination -h4
    have h5 : ∑ v, S x v * S y (dual v) = d y / d x * ∑ z, d z ^ 2 := by
      rw [← (h.sum_S_mul_S_dual hdet x x).trans (if_pos rfl), mul_sum]
      exact sum_congr rfl fun v _ => by rw [h2 (dual v)]; ring
    rw [h1] at h5
    exact mul_ne_zero (div_ne_zero (h.hd y) (h.hd x)) hc h5.symm
  -- the signs
  have hsq : ∀ x, (σ (d x / D) * (D / d (π x))) ^ 2 = 1 := by
    intro x
    have h1 := congrArg σ (hnorm x)
    rw [map_sum] at h1
    have h2 : ∑ v, σ (S x v / d x * (S x (dual v) / d x)) = D ^ 2 / d (π x) ^ 2 := by
      rw [← hnorm (π x)]
      exact sum_congr rfl fun v _ => by rw [map_mul, hπ, hπ]
    rw [h2] at h1
    have ha : σ (D ^ 2 / d x ^ 2) = (σ (d x / D))⁻¹ ^ 2 := by
      rw [← map_inv₀, ← map_pow]
      congr 1
      have hx := h.hd x
      field_simp
    have ha0 : σ (d x / D) ≠ 0 := (map_ne_zero σ).mpr (div_ne_zero (h.hd x) hD0)
    rw [mul_pow, div_pow, h1, ha]
    field_simp
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp hinj),
    fun x => σ (d x / D) * (D / d (π x)), fun x => sq_eq_one_iff.mp (hsq x), fun x y => ?_⟩
  rw [Equiv.ofBijective_apply]
  have h1 : S x y / D = S x y / d x * (d x / D) := by
    have hx := h.hd x
    field_simp
  have hx := h.hd (π x)
  rw [h1, map_mul, hπ]
  field_simp

end IsPremodularData

/-- **From the matrix form of the Galois symmetry to the twists.**  Let `A` be the invertible
matrix with entries `S (dual a) b / D`, let `σ` be a field automorphism that permutes the rows
of `S / D` along `π` up to the non-zero factors `ε`, and suppose that the matrix
`G = σ (A) * A⁻¹` satisfies `σ (σ t) * G = G * t` for the diagonal matrix `t` of the numbers
`θ x / γ`, where `θ` is invariant under the duality.  Then `σ (σ (θ x / γ)) = θ (π x) / γ`. -/
theorem map_map_twist_div_eq_of_mul_eq (hdual : Function.Involutive dual)
    (hθdual : ∀ x, θ (dual x) = θ x) {A : GL I k} {D γ : k}
    (hA : ∀ a b, (A : Matrix I I k) a b = S (dual a) b / D) (σ : k ≃+* k) {π : I → I}
    {ε : I → k} (hε : ∀ x, ε x ≠ 0) (hS : ∀ x y, σ (S x y / D) = ε x * (S (π x) y / D))
    (hmat : ((Matrix.diagonal fun x => θ x / γ).map σ).map σ *
        ((A : Matrix I I k).map σ * ((A⁻¹ : GL I k) : Matrix I I k)) =
      (A : Matrix I I k).map σ * ((A⁻¹ : GL I k) : Matrix I I k) *
        Matrix.diagonal fun x => θ x / γ) (x : I) :
    σ (σ (θ x / γ)) = θ (π x) / γ := by
  obtain ⟨P, hPdef⟩ : ∃ P : Matrix I I k,
      P = Matrix.of fun a c => if c = dual (π (dual a)) then ε (dual a) else 0 := ⟨_, rfl⟩
  have hP : (A : Matrix I I k).map σ = P * (A : Matrix I I k) := by
    ext a b
    rw [Matrix.map_apply, hA, hS, Matrix.mul_apply, sum_eq_single (dual (π (dual a)))]
    · rw [hPdef, Matrix.of_apply, if_pos rfl, hA, hdual]
    · intro c _ hc
      rw [hPdef, Matrix.of_apply, if_neg hc, zero_mul]
    · intro h
      exact absurd (mem_univ _) h
  have hG : (A : Matrix I I k).map σ * ((A⁻¹ : GL I k) : Matrix I I k) = P := by
    rw [hP, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [hG] at hmat
  have h1 := congrFun (congrFun hmat (dual x)) (dual (π x))
  rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul,
    Matrix.mul_diagonal] at h1
  have hPx : P (dual x) (dual (π x)) = ε x := by
    rw [hPdef, Matrix.of_apply, hdual x, if_pos rfl]
  rw [hPx, hθdual, hθdual] at h1
  exact mul_right_cancel₀ (hε x) (by rw [h1, mul_comm])

end ModularData
