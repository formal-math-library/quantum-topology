/-
The matrix `(ζ + ζ⁻¹) + (2 - E₈)` at a primitive sixtieth root of unity has a kernel of
dimension one.
-/
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The kernel of `[2] + adjacency` for `E₈` at a primitive sixtieth root of unity

For a number `c` the matrix `(c + 2) - E₈` has `c` on the diagonal and `1` at the edges of the
Dynkin diagram of `E₈` (the chain `0 - 2 - 3 - 4 - 5 - 6 - 7` with the node `1` attached to
`3`, in the labels of `CartanMatrix.E₈`).  A vector of its kernel is determined, along the
three arms of the diagram, by its coordinates at the ends, and the equation at the branch node
is the polynomial `c⁸ - 7 c⁶ + 14 c⁴ - 8 c² + 1`, the determinant of the matrix.  At
`c = ζ + ζ⁻¹` this polynomial is `ζ⁻⁸ Φ₆₀(ζ)`.

## Main results

* `CartanMatrix.smul_one_sub_E₈_mulVec`: the matrix `(c + 2) - E₈` applied to a vector.
* `CartanMatrix.finrank_ker_E₈_of_orderOf_sq`: if `ζ ^ 2` has order `30`, the kernel of
  `(ζ + ζ⁻¹ + 2) - E₈` is a line.
-/

namespace CartanMatrix

open Matrix

/-- The matrix `(c + 2) - E₈`, with `c` on the diagonal and `1` at the edges of the Dynkin
diagram, applied to a vector. -/
theorem smul_one_sub_E₈_mulVec {R : Type*} [CommRing R] (c : R) (v : Fin 8 → R) :
    ((c + 2) • (1 : Matrix (Fin 8) (Fin 8) R) - E₈.map (Int.cast : ℤ → R)) *ᵥ v =
      ![c * v 0 + v 2, c * v 1 + v 3, v 0 + c * v 2 + v 3, v 1 + v 2 + c * v 3 + v 4,
        v 3 + c * v 4 + v 5, v 4 + c * v 5 + v 6, v 5 + c * v 6 + v 7, v 6 + c * v 7] := by
  ext i
  fin_cases i <;>
    simp [E₈, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Matrix.one_apply]

/-- For a unit `ζ` of a field with `ζ ^ 2` of order `30`, the matrix `(ζ + ζ⁻¹) + (2 - E₈)` has
a kernel of dimension one: the polynomial `c⁸ - 7 c⁶ + 14 c⁴ - 8 c² + 1` vanishes at
`c = ζ + ζ⁻¹`, and `c² - 1` and `c⁴ - 3 c² + 1` do not. -/
theorem finrank_ker_E₈_of_orderOf_sq {k : Type*} [Field k] (ζ : kˣ)
    (h : orderOf (ζ ^ 2) = 30) :
    Module.finrank k (LinearMap.ker (Matrix.toLin'
      ((((ζ : k) + ((ζ⁻¹ : kˣ) : k) + 2) • (1 : Matrix (Fin 8) (Fin 8) k)) -
        CartanMatrix.E₈.map (Int.cast : ℤ → k)))) = 1 := by
  have hinv : ((ζ⁻¹ : kˣ) : k) = (ζ : k)⁻¹ := Units.val_inv_eq_inv_val ζ
  rw [hinv]
  generalize hz : (ζ : k) = z at *
  have hz0 : z ≠ 0 := hz ▸ ζ.ne_zero
  -- the powers of `z` which are `1`
  have hpow : ∀ n : ℕ, z ^ (2 * n) = 1 ↔ 30 ∣ n := fun n => by
    rw [← h, orderOf_dvd_iff_pow_eq_one, ← Units.val_eq_one, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, ← pow_mul, hz]
  have h60 : z ^ 60 = 1 := (hpow 30).2 (dvd_refl 30)
  have h30 : z ^ 30 ≠ 1 := fun h' => absurd ((hpow 15).1 h') (by decide)
  have h20 : z ^ 20 ≠ 1 := fun h' => absurd ((hpow 10).1 h') (by decide)
  have h12 : z ^ 12 ≠ 1 := fun h' => absurd ((hpow 6).1 h') (by decide)
  have h10 : z ^ 10 ≠ 1 := fun h' => absurd ((hpow 5).1 h') (by decide)
  have h6 : z ^ 6 ≠ 1 := fun h' => absurd ((hpow 3).1 h') (by decide)
  -- the sixtieth cyclotomic polynomial vanishes at `z`
  have e1 : z ^ 30 + 1 = 0 := by
    have h1 : (z ^ 30 - 1) * (z ^ 30 + 1) = 0 := by linear_combination h60
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h30)
  have e2 : z ^ 20 - z ^ 10 + 1 = 0 := by
    have hne : z ^ 10 + 1 ≠ 0 := fun h' => h20 (by linear_combination (z ^ 10 - 1) * h')
    have h1 : (z ^ 10 + 1) * (z ^ 20 - z ^ 10 + 1) = 0 := by linear_combination e1
    exact (mul_eq_zero.1 h1).resolve_left hne
  have e3 : z ^ 16 + z ^ 14 - z ^ 10 - z ^ 8 - z ^ 6 + z ^ 2 + 1 = 0 := by
    have hne : z ^ 4 - z ^ 2 + 1 ≠ 0 := fun h' =>
      h12 (by linear_combination (z ^ 6 - 1) * (z ^ 2 + 1) * h')
    have h1 : (z ^ 4 - z ^ 2 + 1) * (z ^ 16 + z ^ 14 - z ^ 10 - z ^ 8 - z ^ 6 + z ^ 2 + 1) = 0 := by
      linear_combination e2
    exact (mul_eq_zero.1 h1).resolve_left hne
  -- the three facts about `c = z + z⁻¹`
  set c : k := z + z⁻¹ with hc
  have hP : c ^ 8 - 7 * c ^ 6 + 14 * c ^ 4 - 8 * c ^ 2 + 1 = 0 := by
    have h1 : z ^ 8 * (c ^ 8 - 7 * c ^ 6 + 14 * c ^ 4 - 8 * c ^ 2 + 1) =
        z ^ 16 + z ^ 14 - z ^ 10 - z ^ 8 - z ^ 6 + z ^ 2 + 1 := by
      rw [hc]
      field_simp
      ring
    rw [e3] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 8 hz0)
  have hA : c ^ 2 - 1 ≠ 0 := by
    intro h'
    have h1 : z ^ 2 * (c ^ 2 - 1) = z ^ 4 + z ^ 2 + 1 := by
      rw [hc]
      field_simp
      ring
    rw [h', mul_zero] at h1
    exact h6 (by linear_combination (1 - z ^ 2) * h1)
  have hB : c ^ 4 - 3 * c ^ 2 + 1 ≠ 0 := by
    intro h'
    have h1 : z ^ 4 * (c ^ 4 - 3 * c ^ 2 + 1) = z ^ 8 + z ^ 6 + z ^ 4 + z ^ 2 + 1 := by
      rw [hc]
      field_simp
      ring
    rw [h', mul_zero] at h1
    exact h10 (by linear_combination (1 - z ^ 2) * h1)
  set M : Matrix (Fin 8) (Fin 8) k :=
    (c + 2) • (1 : Matrix (Fin 8) (Fin 8) k) - E₈.map (Int.cast : ℤ → k) with hM
  -- a vector of the kernel: the solution of the equations along the three arms
  set t : k := c ^ 4 - 3 * c ^ 2 + 1 with ht
  set s : k := c * (c ^ 2 - 1) with hs
  set v₀ : Fin 8 → k := ![c * t, -(c ^ 2 - 1) * t, -c ^ 2 * t, c * (c ^ 2 - 1) * t,
    (-c ^ 3 + 2 * c) * s, (c ^ 2 - 1) * s, -c * s, s] with hv₀
  have hmem : v₀ ∈ LinearMap.ker (Matrix.toLin' M) := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, hM, smul_one_sub_E₈_mulVec]
    ext i
    fin_cases i
    · show c * (c * t) + -c ^ 2 * t = 0
      ring
    · show c * (-(c ^ 2 - 1) * t) + c * (c ^ 2 - 1) * t = 0
      ring
    · show c * t + c * (-c ^ 2 * t) + c * (c ^ 2 - 1) * t = 0
      ring
    · show -(c ^ 2 - 1) * t + -c ^ 2 * t + c * (c * (c ^ 2 - 1) * t) + (-c ^ 3 + 2 * c) * s = 0
      rw [ht, hs]
      linear_combination hP
    · show c * (c ^ 2 - 1) * t + c * ((-c ^ 3 + 2 * c) * s) + (c ^ 2 - 1) * s = 0
      rw [ht, hs]
      ring
    · show (-c ^ 3 + 2 * c) * s + c * ((c ^ 2 - 1) * s) + -c * s = 0
      ring
    · show (c ^ 2 - 1) * s + c * (-c * s) + s = 0
      ring
    · show -c * s + c * s = 0
      ring
  have hne : v₀ ≠ 0 := by
    intro h'
    have h1 : -(c ^ 2 - 1) * t = 0 := congrFun h' 1
    exact mul_ne_zero (neg_ne_zero.2 hA) hB h1
  -- a vector of the kernel is determined by its coordinate at the node `1`
  have hinj : Function.Injective
      ((LinearMap.proj (R := k) (φ := fun _ : Fin 8 => k) 1).comp
        (LinearMap.ker (Matrix.toLin' M)).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ hv1
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, hM, smul_one_sub_E₈_mulVec] at hv
    have hv1 : v 1 = 0 := hv1
    have g0 : c * v 0 + v 2 = 0 := congrFun hv 0
    have g1 : c * v 1 + v 3 = 0 := congrFun hv 1
    have g2 : v 0 + c * v 2 + v 3 = 0 := congrFun hv 2
    have g4 : v 3 + c * v 4 + v 5 = 0 := congrFun hv 4
    have g5 : v 4 + c * v 5 + v 6 = 0 := congrFun hv 5
    have g6 : v 5 + c * v 6 + v 7 = 0 := congrFun hv 6
    have g7 : v 6 + c * v 7 = 0 := congrFun hv 7
    have hv3 : v 3 = 0 := by linear_combination g1 - c * hv1
    have hv0 : v 0 = 0 := by
      have h1 : (c ^ 2 - 1) * v 0 = 0 := by linear_combination c * g0 - g2 + hv3
      exact (mul_eq_zero.1 h1).resolve_left hA
    have hv2 : v 2 = 0 := by linear_combination g0 - c * hv0
    have hv7 : v 7 = 0 := by
      have h1 : (c ^ 4 - 3 * c ^ 2 + 1) * v 7 = 0 := by
        linear_combination -(g4 - c * g5 + (c ^ 2 - 1) * g6 - (c ^ 3 - 2 * c) * g7 - hv3)
      exact (mul_eq_zero.1 h1).resolve_left hB
    have hv6 : v 6 = 0 := by linear_combination g7 - c * hv7
    have hv5 : v 5 = 0 := by linear_combination g6 - c * hv6 - hv7
    have hv4 : v 4 = 0 := by linear_combination g5 - c * hv5 - hv6
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    exacts [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
  have hle : Module.finrank k (LinearMap.ker (Matrix.toLin' M)) ≤ 1 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_self] at h1
  have hpos : 0 < Module.finrank k (LinearMap.ker (Matrix.toLin' M)) :=
    Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨v₀, hmem⟩, fun h' => hne (congrArg Subtype.val h')⟩
  omega

end CartanMatrix
