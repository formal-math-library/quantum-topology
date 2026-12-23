import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.RootSums
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnotAsymptotics
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FigureEightValue
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.StateSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Sum

/-!
# The value of the coloured Jones polynomials of `6₁` at a root of unity

At `q = exp (2π i / N)` the reduced coloured Jones value in colour `N` of every diagram of `6₁` is
the double sum `Canon.SixOne.kashaevSum` or its complex conjugate, so it has the same modulus.

## Main results

* `Canon.SixOne.norm_reducedColoredJonesValue`
-/

noncomputable section

open LaurentPolynomial Finset

namespace Canon.SixOne

open QuantumDilog (root isPrimitiveRoot_root)
open Trefoil (qSub)
open FigureEight (twoUnit)
open TorusKnotAsymptotics (valueAt valueAt_T valueAt_invert rootArg rootArg_eq T_sub_T_ne_zero)

/-- The coloured Jones function of the closed braid without the quantum integer. -/
def reducedSum (n : ℕ) : ℤ[T;T⁻¹] :=
  ∑ m ∈ range n, (∏ j ∈ range m, qSub ((n : ℤ) - (j + 1)) * qSub ((n : ℤ) + (j + 1))) * weight m

theorem coloredJones_word {n : ℕ} (hn : 0 < n) :
    word.closureDiagram.coloredJones n = bracketQInt n * reducedSum n := by
  have h1 : qSub 1 ≠ 0 := by
    rw [qSub]
    exact T_sub_T_ne_zero two_pos
  refine mul_left_cancel₀ h1 ?_
  rw [qSub_one_mul_coloredJones n hn, ← mul_assoc, FigureEight.bracketQInt_mul, reducedSum,
    mul_sum]
  exact sum_congr rfl fun m _ => by rw [← mul_assoc, FigureEight.qSub_mul_prod]

/-- The balanced Gaussian binomial coefficient by q-Pochhammer symbols in `q = v²`. -/
theorem qBinom_mul_qPochhammer (v : ℂˣ) : ∀ a b : ℕ,
    qBinom v (a + b) a * qPochhammer ((v : ℂ) ^ 2) a * qPochhammer ((v : ℂ) ^ 2) b *
      (v : ℂ) ^ (a * b) = qPochhammer ((v : ℂ) ^ 2) (a + b)
  | 0, b => by simp [qPochhammer]
  | a + 1, 0 => by simp [qPochhammer]
  | a + 1, b + 1 => by
    have h₁ := qBinom_mul_qPochhammer v (a + 1) b
    have h₂ := qBinom_mul_qPochhammer v a (b + 1)
    rw [Kashaev.qPochhammer_succ] at h₁ h₂
    rw [show a + (b + 1) = a + 1 + b by ring] at h₂
    rw [show a + 1 + (b + 1) = a + 1 + b + 1 by ring, qBinom_succ_succ, Kashaev.qPochhammer_succ,
      Kashaev.qPochhammer_succ _ b, Kashaev.qPochhammer_succ _ (a + 1 + b),
      show ((a : ℤ) - ((a + 1 + b : ℕ) : ℤ)) = -((b + 1 : ℕ) : ℤ) by push_cast; ring,
      show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    have hv : ((v : ℂ) ^ (b + 1))⁻¹ * (v : ℂ) ^ (b + 1) = 1 :=
      inv_mul_cancel₀ (pow_ne_zero _ (Units.ne_zero v))
    linear_combination (((v : ℂ) ^ (a + 1)) ^ 2 * (1 - ((v : ℂ) ^ 2) ^ (b + 1))) * h₁ +
      ((1 - ((v : ℂ) ^ 2) ^ (a + 1)) * ((v : ℂ) ^ (b + 1))⁻¹ * (v : ℂ) ^ (b + 1)) * h₂ +
      (qPochhammer ((v : ℂ) ^ 2) (a + 1 + b) * (1 - ((v : ℂ) ^ 2) ^ (a + 1))) * hv

/-- The unit `exp (π i / N)`, the value of `A²`. -/
def halfRoot (N : ℕ) : ℂˣ := MelvinMorton.expC (rootArg N) ^ (2 : ℤ)

theorem valueAt_rootArg_T (N : ℕ) (k : ℤ) :
    valueAt (rootArg N) (T (2 * k)) = (halfRoot N : ℂ) ^ k := by
  rw [valueAt, eval₂_T, halfRoot, zpow_mul, Units.val_zpow_eq_zpow_val]

theorem halfRoot_sq (N : ℕ) : (halfRoot N : ℂ) ^ 2 = root N := by
  rw [halfRoot, MelvinMorton.expC_zpow, MelvinMorton.val_expC, ← Complex.exp_nat_mul, root,
    rootArg_eq]
  congr 1
  push_cast
  ring

theorem halfRoot_pow {N : ℕ} (hN : N ≠ 0) : (halfRoot N : ℂ) ^ N = -1 := by
  rw [halfRoot, MelvinMorton.expC_zpow, MelvinMorton.val_expC, ← Complex.exp_nat_mul,
    ← Complex.exp_pi_mul_I, rootArg_eq]
  congr 1
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  push_cast
  field_simp
  ring

/-- One pair of factors around colour `N`. -/
theorem valueAt_qSub_mul {N : ℕ} (hN : N ≠ 0) (i : ℕ) :
    valueAt (rootArg N) (qSub ((N : ℤ) - i) * qSub ((N : ℤ) + i)) =
      (1 - root N ^ i) * (1 - ((root N)⁻¹) ^ i) := by
  have h : ∀ k : ℤ, valueAt (rootArg N) (qSub k) =
      (halfRoot N : ℂ) ^ k - ((halfRoot N : ℂ) ^ k)⁻¹ := fun k => by
    rw [qSub, valueAt, map_sub, ← valueAt, ← valueAt, show -2 * k = 2 * -k by ring,
      valueAt_rootArg_T, valueAt_rootArg_T, zpow_neg]
  have hv : (halfRoot N : ℂ) ≠ 0 := Units.ne_zero _
  rw [valueAt, map_mul, ← valueAt, ← valueAt, h, h, zpow_sub₀ hv, zpow_add₀ hv, zpow_natCast,
    zpow_natCast, halfRoot_pow hN, ← halfRoot_sq, inv_pow, ← pow_mul, mul_comm 2 i, pow_mul]
  have hi : (halfRoot N : ℂ) ^ i ≠ 0 := pow_ne_zero _ hv
  field_simp
  ring

theorem valueAt_reducedSum (N : ℕ) (hN : N ≠ 0) :
    valueAt (rootArg N) (reducedSum N) = kashaevSum N := by
  have hq := isPrimitiveRoot_root hN
  have hv : (halfRoot N : ℂ) ≠ 0 := Units.ne_zero _
  rw [valueAt, reducedSum, map_sum, kashaevSum]
  refine sum_congr rfl fun m hm => ?_
  rw [map_mul, map_prod, ← valueAt, weight, valueAt, map_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))
  rw [mem_range] at hm
  have hu : Units.map ((eval₂ (Int.castRingHom ℂ) (MelvinMorton.expC (rootArg N)) :
      ℤ[T;T⁻¹] →+* ℂ) : ℤ[T;T⁻¹] →* ℂ) twoUnit = halfRoot N := by
    ext
    rw [Units.coe_map, IsUnit.unit_spec, halfRoot]
    exact eval₂_T _ _ _
  have hprod : ∀ i ∈ range (j + e), eval₂ (Int.castRingHom ℂ) (MelvinMorton.expC (rootArg N))
      (qSub ((N : ℤ) - (i + 1)) * qSub ((N : ℤ) + (i + 1))) =
      (1 - root N ^ (i + 1)) * (1 - ((root N)⁻¹) ^ (i + 1)) := fun i _ => by
    have h := valueAt_qSub_mul hN (i + 1)
    push_cast at h
    exact h
  rw [prod_congr rfl hprod, prod_mul_distrib, map_mul, map_qBinom, hu, summand,
    Nat.add_sub_cancel_left, ← valueAt,
    show -2 * (j : ℤ) * (((j + e : ℕ) : ℤ) + j + 2) =
      2 * -((j * (j + e + j + 2) : ℕ) : ℤ) by push_cast; ring, valueAt_rootArg_T, zpow_neg,
    zpow_natCast, ← halfRoot_sq]
  have h := qBinom_mul_qPochhammer (halfRoot N) j e
  rw [halfRoot_sq] at h ⊢
  have hj' : qPochhammer (root N) j ≠ 0 := Kashaev.qPochhammer_ne_zero hq (by omega)
  have he' : qPochhammer (root N) e ≠ 0 := Kashaev.qPochhammer_ne_zero hq (by omega)
  rw [show qPochhammer (root N) (j + e) / (qPochhammer (root N) j * qPochhammer (root N) e) =
      qBinom (halfRoot N) (j + e) j * (halfRoot N : ℂ) ^ (j * e) by rw [← h]; field_simp,
    ← halfRoot_sq, qPochhammer, qPochhammer, ← pow_mul]
  have hexp : ((halfRoot N : ℂ) ^ (j * (j + e + j + 2)))⁻¹ =
      (halfRoot N : ℂ) ^ (j * e) * ((halfRoot N : ℂ) ^ (2 * (j * (j + e + 1))))⁻¹ := by
    rw [show 2 * (j * (j + e + 1)) = j * (j + e + j + 2) + j * e by ring,
      pow_add _ (j * (j + e + j + 2))]
    field_simp
  rw [hexp]
  ring

/-- The reduced coloured Jones value of every diagram of `6₁` has the modulus of the double
sum. -/
theorem norm_reducedColoredJonesValue {K : Knot} (hK : K.IsSixOne) {D : LinkDiagram}
    (hD : D.Represents K.1) {N : ℕ} (hN : 0 < N) :
    ‖D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N)‖ = ‖kashaevSum N‖ := by
  have hk : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 K.2
  have h0 : intLaurentToRatFunc (bracketQInt (N : ℤ)) ≠ 0 := by
    refine (map_ne_zero_iff _ QHolonomicity.intLaurentToRatFunc_injective).2 fun h => ?_
    have h' := FigureEight.bracketQInt_mul N
    rw [h, mul_zero, eq_comm, qSub] at h'
    exact T_sub_T_ne_zero (show (0 : ℤ) < 2 * N by omega) (by rwa [neg_mul] at h')
  have hval : ∀ P : ℤ[T;T⁻¹], D.coloredJones N = bracketQInt N * P →
      ‖D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N)‖ = ‖valueAt (rootArg N) P‖ :=
    fun P hP => by
      rw [LinkDiagram.reducedColoredJonesValue, LinkDiagram.reducedColoredJones,
        show D.numComponents = 1 from hk, hP, map_mul, mul_div_cancel_left₀ _ h0, ← rootArg_eq,
        valueAt, ← MelvinMorton.val_expC, ← MelvinMorton.eval_intLaurentToRatFunc]
      simp
  rcases coloredJones_eq_of_represents hK hD with h | h
  · rw [hval _ ((h N).trans (coloredJones_word hN)), valueAt_reducedSum N hN.ne']
  · have hB : invert (bracketQInt (N : ℤ)) = bracketQInt N := invert_bracketQInt _
    rw [hval (invert (reducedSum N)) (by rw [h N, coloredJones_word hN, map_mul, hB]),
      show rootArg N = ((Real.pi / (2 * N) : ℝ) : ℂ) * Complex.I from rfl, valueAt_invert,
      RCLike.norm_conj, ← show rootArg N = ((Real.pi / (2 * N) : ℝ) : ℂ) * Complex.I from rfl,
      valueAt_reducedSum N hN.ne']

end Canon.SixOne

end
