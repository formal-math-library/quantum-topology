/-
The stable amplitudes of one framed leg are triple Hodge integrals.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.FlagNumber
import Canon.Lemmas.TopologicalVertex.FramedLeg
import Canon.Lemmas.TopologicalVertex.OneLeg.HodgeNumbers
import Canon.Lemmas.TopologicalVertex.OneLeg.Modes

/-!
# The stable formula of one framed leg

By Eynard's theorem at the ramification point the stable invariants of the framed curve are the
loop solution against the moved functionals, so at the exponents of `ζ` they are, up to a sign,
the disc factors times the localisation vertex with the weights `(-1, F, 1 - F)` and all flags on
the first axis.  This is the formula of Mariño and Vafa for connected amplitudes with `2g + n ≥ 3`,
the classes above the genus vanishing.

## Main results

* `TopologicalVertex.OneLeg.testInvariant_coordTests_eq_flagNumber`: the invariants.
* `TopologicalVertex.OneLeg.coeff_connectedCorrelator_framedLeg_stable`: the amplitudes.
-/

noncomputable section

open Homfly.TorusKnot TopologicalRecursion TopologicalRecursion.Local GromovWitten

namespace TopologicalVertex.OneLeg

variable (h : ∀ g i d, g < i → hodgeNumber g d (MvPolynomial.X i : MvPolynomial ℕ ℚ) = 0)
  {F : ℂ} (hF : F ≠ 0) (hF1 : F ≠ 1) {σ : ℂ → ℂ → ℂ}
  (hσ : IsDeckInvolution (framedDx F) (framedBranchPoint F) (σ (framedBranchPoint F)))
include h hF hF1 hσ

/-- **The stable invariants of the framed curve are localisation vertices.** -/
theorem testInvariant_coordTests_eq_flagNumber {g n : ℕ} (hgn : 2 ≤ 2 * g + n)
    (m : Fin (n + 1) → ℕ+) :
    testInvariant (framedDx F) framedDy {framedBranchPoint F} σ g (n + 1) (coordTests F 0 m) =
      (-1) ^ (g + 1) * (∏ j, discCoeff F (m j : ℕ)) *
        flagNumber g ![-1, F, 1 - F] fun j => -1 / ((m j : ℕ) : ℂ) := by
  obtain ⟨ρ, τ, hfr, hτ1⟩ := exists_frame hF hF1 hσ
  have hD := curveScale_ne_zero hF hF1
  have hb : (1 - F) ≠ 0 := sub_ne_zero.2 hF1.symm
  have hS := isLoopSolution_legNumber F
  set D := curveScale F with hDdef
  have hE : ∀ j, AnalyticAt ℂ (coordTests F 0 m j) (framedBranchPoint F) := fun j =>
    analyticAt_coordTest (analyticAt_zetaCoord F 0) _ (framedBranchPoint_ne_zero hF1)
  rw [hfr.testInvariant_eq_candidate (lam := F / ((1 - F) * D)) (isUnitarySeries_frameSeries F)
      (frameSeries_zero F) (taylorCoeff_pull_framedDy hfr hτ1 hF hF1)
      (hasModes_frame hfr hτ1 hF hF1) hS hgn _ hE,
    candidate, show 2 * g + (n + 1) - 2 = 2 * g + n - 1 by omega,
    hS.sum_piFinset_eq g (fun j d => movedTest (frameSeries F) τ d (coordTests F 0 m j))
      (box := fun _ => Finset.range (3 * g + (n + 1) + 1))
      (fun _ => Finset.range_mono (Nat.le_succ _))]
  -- the vertex at the scaled weights
  have hscale : flagNumber g ![-1, F, 1 - F] (fun j => -1 / ((m j : ℕ) : ℂ)) =
      D ^ (n + 1) * flagNumber g (legWeights F)
        fun j => D⁻¹ * (-1 / ((m j : ℕ) : ℂ)) := by
    have hw : legWeights F = fun i => D⁻¹ * (![-1, F, 1 - F] : Fin 3 → ℂ) i := by
      funext i
      fin_cases i <;> simp [legWeights, div_eq_inv_mul, hDdef]
    rw [hw, flagNumber_smul g _ _ (inv_ne_zero hD), inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hD), one_mul]
  rw [hscale, flagNumber, if_neg (fun hh => by omega), if_neg (fun hh => by omega),
    Finset.mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_bij'
    (fun K hK j => ⟨K j, Finset.mem_range.1 (Fintype.mem_piFinset.1 hK j)⟩)
    (fun k _ j => (k j : ℕ)) (fun _ _ => Finset.mem_univ _)
    (fun k _ => Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (k j).isLt)
    (fun _ _ => rfl) (fun _ _ => rfl) fun K hK => ?_
  rw [show Finset.univ.val.map K = labels K Finset.univ from rfl,
    hodgeNumber_legWeights h hF hF1]
  simp only [show ∀ j, coordTests F 0 m j = coordTest (zetaCoord F 0) (m j : ℕ) from fun _ => rfl,
    movedTest_coordTest hfr hτ1 hF hF1 _ _ (m _).pos, Finset.prod_mul_distrib]
  have hu : ∏ i, legWeights F i = -(F / ((1 - F) * D)) ^ 2 := by
    simp only [legWeights, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hDdef, curveScale]
    field_simp
  have hz : ∏ j, (D⁻¹ * (-1 / ((m j : ℕ) : ℂ)))⁻¹ ^ (K j + 1) =
      (∏ j, (-D) ^ K j) * (∏ j, ((m j : ℕ) : ℂ) ^ (K j + 1)) * (-D) ^ (n + 1) := by
    rw [← Fin.prod_const (n + 1) (-D), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hm0 : ((m j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (m j).pos.ne'
    rw [show (D⁻¹ * (-1 / ((m j : ℕ) : ℂ)))⁻¹ = -D * ((m j : ℕ) : ℂ) by field_simp, mul_pow,
      pow_succ (-D)]
    ring
  rw [hz, hu, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, zpow_natCast,
    Fin.prod_const (n + 1) ((1 - F) ^ 2)]
  have hc : (F / ((1 - F) * D)) ^ (2 * g + n - 1) * ((1 - F) ^ 2) ^ (n + 1) =
      (-1) ^ (g + 1) * (D ^ (n + 1) * ((-(F / ((1 - F) * D)) ^ 2) ^ n *
        (-(F / ((1 - F) * D)) ^ 2) ^ g * (-D) ^ (n + 1))) := by
    set lam := F / ((1 - F) * D) with hlam
    have e : (1 - F) ^ 2 = lam * D ^ 2 := by
      rw [hlam, hDdef, curveScale]
      field_simp
    rw [e, neg_pow (lam ^ 2) n, neg_pow (lam ^ 2) g, neg_pow D, pow_succ (-1 : ℂ) g,
      pow_succ (-1 : ℂ) n, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add,
      show 2 * g + n - 1 + (n + 1) = 2 * n + 2 * g by omega]
    have hs : ∀ k : ℕ, ((-1 : ℂ) ^ k) ^ 2 = 1 := fun k => by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination
      -(lam ^ (2 * n + 2 * g) * D ^ (2 * (n + 1)) * ((-1 : ℂ) ^ n) ^ 2) * hs g -
        lam ^ (2 * n + 2 * g) * D ^ (2 * (n + 1)) * hs n
  linear_combination ((∏ j, (-D) ^ K j) * (∏ j, ((m j : ℕ) : ℂ) ^ (K j + 1)) *
    (∏ j, discCoeff F (m j : ℕ)) * legNumber F g (labels K Finset.univ)) * hc

/-- **The stable amplitudes of the framed leg are localisation vertices.** -/
theorem coeff_connectedCorrelator_framedLeg_stable {g n : ℕ} (hgn : 2 ≤ 2 * g + n)
    (m : Fin (n + 1) → ℕ+) :
    (connectedCorrelator (framedLeg F) m).coeff (2 * (g : ℤ) - 2 + (n + 1 : ℕ)) =
      (-1) ^ (g + n) * (∏ j, discCoeff F (m j : ℕ)) *
        flagNumber g ![-1, F, 1 - F] fun j => -1 / ((m j : ℕ) : ℂ) := by
  rw [connectedCorrelator_framedLeg_eq_testInvariant hF hF1 hσ hgn,
    testInvariant_coordTests_eq_flagNumber h hF hF1 hσ hgn, ← mul_assoc, ← mul_assoc,
    ← pow_add, show n + 1 + (g + 1) = g + n + 2 * 1 by ring, pow_add (-1 : ℂ) (g + n),
    pow_mul, neg_one_sq, one_pow, mul_one]

end TopologicalVertex.OneLeg
