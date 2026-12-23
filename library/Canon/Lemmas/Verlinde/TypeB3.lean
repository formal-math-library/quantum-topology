/-
Weyl's product for the Cartan datum of type `B₃` at level `1`.
-/
import Canon.Lemmas.RootSystem.TypeB.SinProduct

/-!
# The product over the positive roots of `so₇` at level `1`

The Lie algebra `so₇` has dual Coxeter number `5`, nine positive roots and a highest root of
square length `4` for the form in which the short roots have square length `2`. At the weight `ρ`
and level `1` the nine angles `π (β, ρ) / 6` are multiples of `π / 12`, and the product of the
numbers `(2 sin (π (β, ρ) / 6)) ^ 2` is `216`.
-/

namespace Verlinde

namespace TypeB3

open QuantumGroup QuantumGroup.CartanDatum QuantumGroup.CartanDatum.FiniteTypes Finset

/-- `sin (5 π / 12) sin (π / 12) = 1 / 4`. -/
theorem sin_five_mul_sin : Real.sin (Real.pi * 5 / 12) * Real.sin (Real.pi / 12) = 1 / 4 := by
  have e : Real.pi * 5 / 12 = Real.pi / 2 - Real.pi / 12 := by ring
  have h : Real.sin (2 * (Real.pi / 12)) = 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    congr 1
    ring
  rw [Real.sin_two_mul] at h
  rw [e, Real.sin_pi_div_two_sub]
  linarith

/-- The square of Weyl's product of sines of type `B₃` at `ρ` and the angle `π / 12`. -/
theorem sinWeylProduct_rho_sq :
    (typeB 3).sinWeylProduct 12 (typeB 3).rho ^ 2 = 27 / 32768 := by
  have hw : ∀ a : Fin 3, weightCoord (typeB 3).rho a = 5 - 2 * (a.val : ℤ) := by
    intro a
    rw [weightCoord_rho]
    fin_cases a <;> norm_num
  have e2 : Real.sin (Real.pi * 2 / 12) = 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    congr 1
    ring
  have e3 : Real.sin (Real.pi * 3 / 12) ^ 2 = 1 / 2 := by
    have e : Real.pi * 3 / 12 = Real.pi / 4 := by ring
    rw [e, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have e4 : Real.sin (Real.pi * 4 / 12) ^ 2 = 3 / 4 := by
    have e : Real.pi * 4 / 12 = Real.pi / 3 := by ring
    rw [e, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have e6 : Real.sin (Real.pi * 6 / 12) = 1 := by
    rw [← Real.sin_pi_div_two]
    congr 1
    ring
  have e8 : Real.sin (Real.pi * 8 / 12) = Real.sin (Real.pi * 4 / 12) := by
    rw [← Real.sin_pi_sub]
    congr 1
    ring
  have i0 : Ioi (0 : Fin 3) = {1, 2} := by decide
  have i1 : Ioi (1 : Fin 3) = {2} := by decide
  have i2 : Ioi (2 : Fin 3) = ∅ := by decide
  rw [sinWeylProduct_typeB]
  simp only [hw]
  rw [Fin.prod_univ_three, Fin.prod_univ_three, i0, i1, i2, prod_pair (by decide),
    prod_singleton, prod_empty]
  norm_num
  rw [e2, e6, e8]
  calc _ = (Real.sin (Real.pi * 4 / 12) ^ 2) ^ 3 * Real.sin (Real.pi * 3 / 12) ^ 2 *
        (Real.sin (Real.pi * 5 / 12) * Real.sin (Real.pi / 12)) ^ 2 / 16 := by ring
    _ = _ := by
      rw [e3, e4, sin_five_mul_sin]
      norm_num

/-- The product over the positive roots of `so₇` of the squares of `2 sin (π (β, ρ) / 6)` is
`216`. -/
theorem finprod_sin_sq :
    ∏ᶠ β ∈ (typeB 3).positiveRoots,
      (2 * Real.sin (Real.pi * ((typeB 3).form β (typeB 3).rho : ℝ) / 12)) ^ 2 = 216 := by
  have hF : (typeB 3).IsFiniteType := (isSimple_typeB (n := 1)).1
  have hcard : hF.finite_positiveRoots.toFinset.card = 9 := by
    have h : hF.finite_positiveRoots.toFinset =
        (posRootIndex 3).image fun p => epsRoot (posRootVec (n := 3) p) := by
      ext β
      rw [Set.Finite.mem_toFinset, positiveRoots_typeB]
      simp
    rw [h, card_image_of_injOn injOn_posRootVec]
    decide
  rw [finprod_mem_eq_finite_toFinset_prod _ hF.finite_positiveRoots, prod_pow, prod_mul_distrib,
    prod_const, hcard, mul_pow]
  have h := sinWeylProduct_rho_sq
  rw [sinWeylProduct_eq_prod _ hF] at h
  push_cast at h
  rw [h]
  norm_num

/-- The highest root of `so₇` has square length `4`. -/
theorem rootNorm_highestRoot : (typeB 3).rootNorm (typeB 3).highestRoot = 4 := by
  rw [highestRoot_typeB (n := 1), rootNorm_typeB, epsCoord_epsRoot]
  decide

/-- The Cartan matrix of type `B₃` has determinant `2`. -/
theorem det_cartan : (typeB 3).cartan.det = 2 := by
  rw [Matrix.det_fin_three]
  decide

end TypeB3

end Verlinde
