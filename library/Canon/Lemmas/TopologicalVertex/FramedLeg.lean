/-
The framed vertex with one leg as evaluated framed products.
-/
import Canon.Lemmas.Homfly.TorusKnot.FramedValue
import Canon.Lemmas.TopologicalVertex.ConifoldGluing
import Canon.Lemmas.TopologicalVertex.CouplingExpansion
import Canon.Lemmas.TopologicalVertex.FramedCurve

/-!
# The framed vertex with one leg

With `q = exp g` the function `V ↦ (-1)^|V| q^((f - 1) κ_V / 2) C(V, ∅, ∅)` is
`q^(f κ_V / 2) s_V` at `p_k = - 1 / ς(k)`, as transposition changes the sign of the power sums at
`q^ρ`.  Hence its connected correlators are the cumulants of the framed products there, and their
coefficients are the expansion coefficients at `λ = 0`.

## Main definitions

* `TopologicalVertex.framedLeg`: the framed vertex with one leg.

## Main results

* `TopologicalVertex.orderedCorrelator_framedLeg`: the correlators as cumulants.
* `TopologicalVertex.exists_genus_of_coeff_orderedCorrelator_framedLeg_ne_zero`: the powers of
  the coupling.
* `TopologicalVertex.coeff_orderedCorrelator_framedLeg`: the coefficients.
* `TopologicalVertex.connectedCorrelator_framedLeg_eq_testInvariant`: the amplitudes are the
  invariants of the framed curve.
-/

noncomputable section

open SymmetricFunction Homfly.TorusKnot

namespace TopologicalVertex

/-- The framed vertex with one leg, as a series in the coupling: the framing of the leg is
`f - 1`. -/
def framedLeg (f : ℂ) (V : YoungDiagram) : LaurentSeries ℂ :=
  (-1) ^ V.card * qPow ((f - 1) * (V.kappa : ℂ) / 2) * couplingExpansion (vertex V ⊥ ⊥)

/-- The framed vertex with one leg is `q^(f κ / 2)` times the Schur function at `-1/ς(k)`. -/
theorem framedLeg_eq (f : ℂ) (V : YoungDiagram) :
    framedLeg f V = qPow (f * (V.kappa : ℂ) / 2) * evalScaled 1 0 (specializePowerSum
      (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries ℂ))) (schur ℚ V)) := by
  have hX : ∀ m : ℤ, m ≠ 0 → Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m ≠ 1 :=
    fun m hm h => halfUnit_zpow_ne_one hm <| Units.ext <| by
      have h1 := congrArg (fun u : (RatFunc ℚ)ˣ => (couplingExpansion (u : RatFunc ℚ) : LaurentSeries ℂ)) h
      simpa [Units.val_zpow_eq_zpow_val, couplingExpansion_X, halfUnit] using h1
  have hs : (-1) ^ V.card * shiftedEval ⊥ (schur ℚ V.transpose) =
      specializePowerSum (fun k => -shiftedPowerSum ⊥ k) (schur ℚ V) := by
    have hp : ∀ k : ℕ, 0 < k →
        (bracket (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) k)⁻¹ =
          shiftedPowerSum ⊥ k := fun k hk => by
      have hc : (⊥ : YoungDiagram).colLen 0 = 0 := colLen_bot 0
      rw [shiftedPowerSum, hc, Finset.sum_range_zero, add_zero, bracket, zpow_neg, zpow_natCast,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0]
      have hx : (RatFunc.X : RatFunc ℚ) ^ k ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
      rw [pow_mul', sq]
      field_simp
    have h := neg_one_pow_mul_specializePowerSum_schur_transpose hX V
    have hcongr : ∀ {p p' : ℕ → RatFunc ℚ}, (∀ k, 0 < k → p k = p' k) → ∀ R,
        specializePowerSum p (schur ℚ R) = specializePowerSum p' (schur ℚ R) := fun hpp R =>
      DFunLike.congr_fun (congrArg MvPolynomial.aeval (funext fun m =>
        completeOfPowerSum_congr hpp (m + 1))) (schur ℚ R)
    rw [hcongr (p' := shiftedPowerSum ⊥) hp V.transpose,
      hcongr (p := fun k : ℕ => -(bracket (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          k)⁻¹)
        (p' := fun k => -shiftedPowerSum ⊥ k) (fun k hk => by rw [hp k hk]) V] at h
    exact h
  have hv : evalScaled 1 0 (specializePowerSum
      (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries ℂ))) (schur ℚ V)) =
      couplingExpansion ((-1) ^ V.card * shiftedEval ⊥ (schur ℚ V.transpose)) := by
    rw [hs, ringHom_specializePowerSum couplingExpansion]
    refine (ringHom_specializePowerSum (K := MvPolynomial ℕ (LaurentSeries ℂ))
      (L := LaurentSeries ℂ) (evalScaled 1 0) _ _).trans ?_
    refine DFunLike.congr_fun (congrArg MvPolynomial.aeval (funext fun m =>
      completeOfPowerSum_congr (fun k hk => ?_) (m + 1))) (schur ℚ V)
    rw [map_neg, couplingExpansion_shiftedPowerSum_bot hk, evalScaled, MvPolynomial.eval_X,
      Nat.sub_add_cancel hk, zero_pow hk.ne']
    simp [div_eq_mul_inv]
  rw [hv, framedLeg, vertex_empty_middle, transpose_empty, schur_empty, map_one, mul_one,
    kappa_empty, add_zero, map_mul, map_mul, couplingExpansion_X_zpow, map_pow, map_neg, map_one,
    halfPow, expPow_eq_qPow]
  have hq : qPow (f * (V.kappa : ℂ) / 2) =
      qPow ((f - 1) * (V.kappa : ℂ) / 2) * qPow ((2⁻¹ : ℚ) • (V.kappa : ℂ)) := by
    rw [← expPow_eq_qPow, ← expPow_eq_qPow, ← expPow_eq_qPow, ← expPow_add, Rat.smul_def]
    congr 1
    push_cast
    ring
  rw [hq]
  ring

/-- The values at products of power sums. -/
theorem constr_framedLeg_prod_powerSum {f : ℂ} (hf : f ≠ 0) (L : List ℕ+) :
    (schurBasis ℚ).constr ℚ (framedLeg f) (L.map fun w : ℕ+ => powerSum ℚ (w : ℕ)).prod =
      evalScaled 1 0 (framedProduct f (L.map fun w : ℕ+ => ((w : ℕ) : ℤ))) := by
  set G := (L.map fun w : ℕ+ => powerSum ℚ (w : ℕ)).prod with hG
  rw [← framing_prod_powerSum hf L, ← hG]
  conv_rhs => rw [← (schurBasis ℚ).linearCombination_repr G]
  rw [Module.Basis.constr_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  have hC : ∀ c : ℚ, algebraMap ℚ (MvPolynomial ℕ (LaurentSeries ℂ)) c =
      MvPolynomial.C (algebraMap ℚ (LaurentSeries ℂ) c) :=
    RingHom.congr_fun (RingHom.ext_rat _ (MvPolynomial.C.comp (algebraMap ℚ (LaurentSeries ℂ))))
  rw [schurBasis_apply, map_smul, Algebra.smul_def _ (specializePowerSum _ _), hC,
    ← MvPolynomial.smul_eq_C_mul, map_smul, framing_schur, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul, map_mul, map_mul, framedLeg_eq, ratSMul_eq_C_mul]
  simp only [evalScaled, MvPolynomial.eval_C, eq_ratCast, map_ratCast]
  rw [expPow_eq_qPow, mul_comm f]

/-- **The correlators of the framed vertex with one leg are cumulants of framed products.** -/
theorem orderedCorrelator_framedLeg {f : ℂ} (hf : f ≠ 0) {h : ℕ} (w₀ : ℕ+) (w : Fin h → ℕ+) :
    orderedCorrelator (framedLeg f) (Fin.cons w₀ w) =
      HahnSeries.C (∏ i, (((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i : ℕ) : ℂ)⁻¹) *
        evalScaled 1 0 (cumulant (framedProduct f) ((w₀ : ℕ) : ℤ)
          (List.ofFn fun i => ((w i : ℕ) : ℤ))) := by
  rw [orderedCorrelator_eq_cumulant_of_derivAt (framedLeg f) (fun x : ℕ+ => ((x : ℕ) : ℂ)⁻¹)
    (fun x : ℕ+ => ((x : ℕ) : ℤ)) (fun L => evalScaled 1 0 (framedProduct f L))
    (by simp [framedProduct]) fun S => ?_]
  · congr 1
    exact (map_connectedPart (evalScaled 1 0) (fun S => framedProduct f (_ :: S))
      (framedProduct f) rfl _).symm
  · rw [derivAt_generatingFunction, constr_framedLeg_prod_powerSum hf]
    congr 1
    induction S with
    | nil => simp
    | cons x S ih =>
      simp only [List.map_cons, List.prod_cons, ← ih, ← map_mul, Nat.cast_mul, mul_inv]

/-- **A correlator of `h` parts has only the powers `2 g - 2 + h` of the coupling.** -/
theorem exists_genus_of_coeff_orderedCorrelator_framedLeg_ne_zero {f : ℂ} (hf : f ≠ 0) {h : ℕ}
    (w₀ : ℕ+) (w : Fin h → ℕ+) {n : ℤ}
    (hn : (orderedCorrelator (framedLeg f) (Fin.cons w₀ w)).coeff n ≠ 0) :
    ∃ g : ℕ, n = 2 * (g : ℤ) - 2 + (h + 1 : ℕ) := by
  rw [orderedCorrelator_framedLeg hf, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul] at hn
  obtain ⟨g, hg⟩ := hasPowersFrom_evalScaled 1 0 (hasWeight_cumulant f _ _) n
    (right_ne_zero_of_mul hn)
  exact ⟨g, by simp at hg; omega⟩

/-- **The coefficients of the framed vertex with one leg** are the expansion coefficients at
`λ = 0`, divided by the parts. -/
theorem coeff_orderedCorrelator_framedLeg {f : ℂ} (hf : f ≠ 0) (g : ℕ) {h : ℕ} (w₀ : ℕ+)
    (w : Fin h → ℕ+) :
    (orderedCorrelator (framedLeg f) (Fin.cons w₀ w)).coeff (2 * (g : ℤ) - 2 + (h + 1 : ℕ)) =
      (∏ i, (((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i : ℕ) : ℂ)⁻¹) *
        expansionCoeff f 1 0 g (w₀ : ℕ) (List.ofFn w) := by
  have hm : (0 : ℤ) < (w₀ : ℕ) := by exact_mod_cast w₀.pos
  have hneg : negWeight ((w₀ : ℕ) : ℤ) (List.ofFn w) = 0 := by
    rcases List.ofFn w with _ | ⟨k, _ | ⟨k', A⟩⟩
    · rfl
    · exact if_neg (by omega)
    · rfl
  have hpos : ((posPart ((w₀ : ℕ) : ℤ) : ℕ+) : ℤ) = (w₀ : ℕ) := by
    rw [Homfly.TorusKnot.posPart, PNat.toPNat'_coe (by omega)]
    omega
  have hfull : fullCumulant f ((w₀ : ℕ) : ℤ) (List.ofFn w) =
      cumulant (framedProduct f) ((w₀ : ℕ) : ℤ) (List.ofFn fun i => ((w i : ℕ) : ℤ)) := by
    have h1 := cumulant_map (fun k : ℕ+ => (k : ℤ)) (framedProduct f) rfl
      (posPart ((w₀ : ℕ) : ℤ)) (List.ofFn w)
    rw [List.map_ofFn, hpos] at h1
    rw [fullCumulant, if_pos hm, hneg, map_zero, add_zero]
    exact h1.symm
  rw [orderedCorrelator_framedLeg hf, expansionCoeff, genusCoeff, hfull, Units.val_one, one_zpow,
    one_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, List.length_ofFn]
  congr 2
  push_cast
  ring

open TopologicalRecursion in
/-- **The framed vertex with one leg solves the recursion of the framed curve**: its connected
amplitudes are up to sign the invariants at the exponents of `ζ`. -/
theorem connectedCorrelator_framedLeg_eq_testInvariant {f : ℂ} (hf0 : f ≠ 0) (hf1 : f ≠ 1)
    {σ : ℂ → ℂ → ℂ}
    (hσ : IsDeckInvolution (framedDx f) (framedBranchPoint f) (σ (framedBranchPoint f)))
    {g n : ℕ} (h : 2 ≤ 2 * g + n) (w : Fin (n + 1) → ℕ+) :
    (connectedCorrelator (framedLeg f) w).coeff (2 * (g : ℤ) - 2 + (n + 1 : ℕ)) =
      (-1) ^ (n + 1) * testInvariant (framedDx f) framedDy {framedBranchPoint f} σ g (n + 1)
        (coordTests f 0 w) := by
  obtain ⟨w₀, w, rfl⟩ : ∃ (w₀ : ℕ+) (v : Fin n → ℕ+), w = Fin.cons w₀ v :=
    ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  rw [coeff_connectedCorrelator_eq_mul, coeff_orderedCorrelator_framedLeg hf0,
    testInvariant_framedCurve hf0 hf1 hσ h, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (Nat.cast_ne_zero.2 (PNat.ne_zero _)), one_mul,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end TopologicalVertex
