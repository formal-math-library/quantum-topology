import Canon.Lemmas.ModularGroup.Level
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Reduction of the modular group and traces of congruence representations

Reduction modulo a nonzero integer maps `SL(2, ℤ)` onto `SL(2, ℤ/n)`, so a representation whose
kernel contains a principal congruence subgroup has equal traces at elements whose reductions of
that level are conjugate.

## Main results

* `ModularGroup.map_intCast_surjective`
* `ModularGroup.trace_eq_of_isConj_map`
-/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace ModularGroup

/-- Reduction modulo a nonzero integer maps the modular group onto `SL(2, ℤ/n)`. -/
theorem map_intCast_surjective {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod n))) := by
  intro h
  have : NeZero n := ⟨hn⟩
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (h 0 0)
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (h 0 1)
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℤ, (c : ZMod n) = h 1 0 ∧ c ≠ 0 := by
    refine ⟨((h 1 0).val : ℤ) + n, ?_, by omega⟩
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  obtain ⟨e, he⟩ := ZMod.intCast_surjective (h 1 1)
  have hdet : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  obtain ⟨q, hq⟩ : (n : ℤ) ∣ a * e - b * c - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha, hb, hc, he, hdet, sub_self]
  -- a representative of the lower right entry coprime to the lower left one
  obtain ⟨g, e', n', -, hco, rfl, hn'⟩ :=
    Int.exists_gcd_one' (m := e) (n := (n : ℤ)) (Int.gcd_pos_of_ne_zero_right _ (by omega))
  obtain ⟨y, hy⟩ := exists_isCoprime_add_mul e' n' hc0 (Int.isCoprime_iff_gcd_eq_one.2 hco)
  have hgc : IsCoprime (g : ℤ) c :=
    ⟨e' * a - n' * q, -b, by rw [hn'] at hq; linear_combination hq⟩
  obtain ⟨r, s, hrs⟩ : IsCoprime (e' * g + n * y) c := by
    rw [show e' * g + (n : ℤ) * y = (e' + n' * y) * g by rw [hn']; ring]
    exact hy.mul_left hgc
  set q' := q + a * y with hq'
  have hdet' : (a - n * q' * r) * (e' * g + n * y) - (b + n * q' * s) * c = 1 := by
    linear_combination hq - ((n : ℤ) * q') * hrs
  refine ⟨⟨!![a - n * q' * r, b + n * q' * s; c, e' * g + n * y],
    by rw [Matrix.det_fin_two_of]; exact hdet'⟩, ?_⟩
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  push_cast at he
  fin_cases i <;> fin_cases j
  exacts [show ((a - n * q' * r : ℤ) : ZMod n) = h 0 0 by simp [ha],
    show ((b + n * q' * s : ℤ) : ZMod n) = h 0 1 by simp [hb],
    show (c : ZMod n) = h 1 0 from hc,
    show ((e' * g + n * y : ℤ) : ZMod n) = h 1 1 by simp [he]]

/-- A homomorphism to invertible matrices that is trivial on `Γ(n)` has equal traces at elements
whose reductions modulo `n` are conjugate. -/
theorem trace_eq_of_isConj_map {ι k : Type*} [Fintype ι] [DecidableEq ι] [CommRing k]
    (ρ : SL(2, ℤ) →* GL ι k) {n : ℕ} (hn : n ≠ 0) (hker : Gamma n ≤ ρ.ker) {A B : SL(2, ℤ)}
    (h : IsConj (SpecialLinearGroup.map (Int.castRingHom (ZMod n)) A)
      (SpecialLinearGroup.map (Int.castRingHom (ZMod n)) B)) :
    (ρ A : Matrix ι ι k).trace = (ρ B : Matrix ι ι k).trace := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  obtain ⟨P, rfl⟩ := map_intCast_surjective hn c
  rw [← map_inv, ← map_mul, ← map_mul] at hc
  have hmem : B * (P * A * P⁻¹)⁻¹ ∈ Gamma n := by
    rw [Gamma_mem', map_mul, map_inv, hc, mul_inv_cancel]
  have e : ρ B = ρ P * ρ A * (ρ P)⁻¹ := by
    have := hker hmem
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
    rw [this, map_mul, map_mul, map_inv]
  rw [e, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]

end ModularGroup
