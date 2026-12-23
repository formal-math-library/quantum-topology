import Canon.Other.Proofs.Lemmas.FiniteType.WKnot.ExpIndependent
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Diagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.AlexanderFactor
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Expansion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.LinearTerm

/-!
# The Melvin–Morton–Rozansky theorems from one cut state sum

If every knot has a diagram whose reduced coloured Jones series are the specialisations of its cut
state sum in all colours at once, then every diagram of a knot has a Melvin–Morton expansion with
highest order part inverse to the Alexander polynomial.
-/

noncomputable section

open scoped LaurentPolynomial PowerSeries

namespace Canon.MelvinMorton

open KnotPolynomial

variable {D : LinkDiagram}

/-- The edges of a knot diagram form one cycle. -/
theorem exists_iterate_nextVisit_eq (hk : D.IsKnotDiagram) (v₀ v : Fin D.numCrossings × Bool) :
    ∃ k, (⇑D.nextVisit)^[k] v₀ = v := by
  obtain ⟨h₁, -⟩ := LinkDiagram.numCycles_visitPerm_eq_one hk v₀
  obtain ⟨k, hk⟩ :=
    (SkeinState.sameCycle_of_numCycles_eq_one h₁ (visitFlip D v₀) (visitFlip D v)).exists_nat_pow_eq
  refine ⟨k, (visitFlip D).injective ?_⟩
  have hsemi : Function.Semiconj (visitFlip D) D.nextVisit D.visitPerm :=
    fun w => (visitPerm_visitFlip D w).symm
  rw [(hsemi.iterate_right k).eq, ← hk, Equiv.Perm.coe_pow]

/-- At `exp (x / 4)` the leading matrix is the transfer matrix at `exp (x / 2)`. -/
theorem leadingMatrix_eq_transferMatrix :
    leadingMatrix D (expUnit (1 / 4)) = transferMatrix D (expUnit (1 / 2)) := by
  have h : ∀ c, leadingUnit (expUnit (1 / 4)) (D.isPositive c) =
      expUnit (1 / 2) ^ (-D.sign c) := fun c => by
    rw [leadingUnit, expUnit_zpow, expUnit_zpow]
    cases hc : D.isPositive c <;> simp [LinkDiagram.sign, hc] <;> norm_num
  simp only [leadingMatrix, transferMatrix, h]

/-- The unit in front of the leading series is a power of `exp (x / 2)`. -/
theorem exists_cutFactor_eq_zpow (s : Fin D.numCrossings × Bool → ℤ)
    (v₀ : Fin D.numCrossings × Bool) :
    ∃ m : ℤ, cutFactor D s v₀ (expUnit (1 / 4)) = expUnit (1 / 2) ^ m := by
  have h2 : ∀ e : ℤ, expUnit (1 / 4) ^ (2 * e) = expUnit (1 / 2) ^ e := fun e => by
    rw [expUnit_zpow, expUnit_zpow]
    congr 1
    push_cast
    ring
  obtain ⟨m, hm⟩ : cutFactor D s v₀ (expUnit (1 / 4)) ∈ Subgroup.zpowers (expUnit (1 / 2)) := by
    refine Subgroup.mul_mem _ (Subgroup.prod_mem _ fun c _ => ?_)
      ⟨-∑ v ∈ Finset.univ.erase v₀, s v, (h2 _).symm.trans (by rw [mul_neg])⟩
    cases D.isPositive c
    · exact ⟨1, (h2 1).symm⟩
    · exact ⟨-1, (h2 (-1)).symm⟩
  exact ⟨m, hm.symm⟩

variable {C : NonemptyLinkType → Polynomial ℤ} (hC : IsConwayInvariant C) (K : Knot)
  (hK : K.1.numComponents ≠ 0)

include hC in
/-- A diagram whose reduced series are the specialisations of its cut state sum has an expansion
with highest order part inverse to the Conway series. -/
theorem exists_expansion_of_spec (hD : D.Represents K.1) (s : Fin D.numCrossings × Bool → ℤ)
    (v₀ : Fin D.numCrossings × Bool)
    (h : ∀ N : ℕ, 1 ≤ N → D.reducedColoredJonesSeries N = spec N (cutSeries D s v₀)) :
    ∃ b, IsMelvinMortonExpansion D.reducedColoredJonesSeries b ∧
      highestOrderPart b * Polynomial.aeval halfExpDiff (C (.of K.1 hK)) = 1 := by
  have hcyc := exists_iterate_nextVisit_eq (hD.isKnotDiagram_iff.2 K.2) v₀
  have hb := isMelvinMortonExpansion_of_spec h
  refine ⟨_, hb, ?_⟩
  set M := transferMatrix D (expUnit (1 / 2)) with hM
  have hr : ∀ c, PowerSeries.constantCoeff
      (1 - ((expUnit (1 / 2) ^ (-D.sign c) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ 2) = 0 := fun c => by
    have hu : PowerSeries.constantCoeff
        ((expUnit (1 / 2) ^ (-D.sign c) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := by
      rw [expUnit_zpow, constantCoeff_expUnit]
    rw [map_sub, map_one, map_pow, hu, one_pow, sub_self]
  obtain ⟨rank, -, hrank⟩ := exists_rank_crossingMatrix (σ := D.nextVisit)
    (p := fun c => ((expUnit (1 / 2) ^ (-D.sign c) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧))
    (q := fun c => ((expUnit (1 / 2) ^ (-D.sign c) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) (v₀ := v₀) hcyc hr
  have hdet : PowerSeries.constantCoeff (1 - M.updateCol v₀ 0).det ≠ 0 := by
    rw [hM, transferMatrix, constantCoeff_det_one_sub hrank]
    exact one_ne_zero
  obtain ⟨m, hm⟩ := exists_cutFactor_eq_zpow s v₀
  refine mul_aeval_eq_one_of_mul_det_eq hC K hK hD v₀ (m := m) ?_
    (coeff_one_highestOrderPart hD hb)
  rw [highestOrderPart_expansionCoeff, top_cutSeries D s v₀ hcyc
      (F := (1 - M.updateCol v₀ 0).det⁻¹) (by
        rw [leadingMatrix_eq_transferMatrix]; exact PowerSeries.mul_inv_cancel _ hdet),
    mul_assoc, PowerSeries.inv_mul_cancel _ hdet, mul_one, hm]

/-- All diagrams of isotopic knots have the same reduced series. -/
theorem reducedColoredJonesSeries_eq {D' : LinkDiagram} {K' : Knot} (hD : D.Represents K.1)
    (hD' : D'.Represents K'.1) (hiso : K.1.IsIsotopic K'.1) :
    D.reducedColoredJonesSeries = D'.reducedColoredJonesSeries := by
  funext N
  rw [LinkDiagram.reducedColoredJonesSeries, LinkDiagram.reducedColoredJonesSeries,
    LinkDiagram.coloredJonesSeries, LinkDiagram.coloredJonesSeries,
    LinkDiagram.coloredJones_eq_of_isIsotopic hD hD' hiso (hD.isKnotDiagram_iff.2 K.2)]

/-- The series of `[N]` at `A = exp (h / 4)` is that of `[N]` at `exp (h / 2)`. -/
theorem expSubst_bracketQInt (N : ℕ) :
    expSubst (1 / 4) (bracketQInt N) = qNat (expUnit (1 / 2)) N := by
  rw [bracketQInt, qInt_natCast, map_qNat]
  congr 1
  refine Units.ext ?_
  show expSubst (1 / 4) ((LaurentPolynomial.isUnit_T (R := ℤ) 2).unit : ℤ[T;T⁻¹]) = _
  rw [IsUnit.unit_spec, expSubst, LaurentPolynomial.eval₂_T, expUnit_zpow]
  norm_num

/-- The series of `[N]` has constant term `N`. -/
theorem constantCoeff_expSubst_bracketQInt (N : ℕ) :
    PowerSeries.constantCoeff (expSubst (1 / 4) (bracketQInt N)) = N := by
  rw [expSubst_bracketQInt, map_qNat,
    show Units.map (PowerSeries.constantCoeff (R := ℚ) : ℚ⟦X⟧ →* ℚ) (expUnit (1 / 2)) = 1 from
      Units.ext (constantCoeff_expUnit _)]
  simp [qNat]

/-- The quantum integer of a positive colour is not zero. -/
theorem bracketQInt_natCast_ne_zero {N : ℕ} (hN : 1 ≤ N) : bracketQInt (N : ℤ) ≠ 0 := fun hz => by
  have := constantCoeff_expSubst_bracketQInt N
  rw [hz, map_zero, map_zero] at this
  exact Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN) this.symm

/-- The series which becomes `[N] / N` at `x = N h`. -/
def qIntRatio : DoubleSeries :=
  PowerSeries.C halfExpDiffDivX * PowerSeries.map PowerSeries.C halfExpDiffDivX⁻¹

/-- At `h = 0` the ratio is `(exp (x / 2) - exp (-x / 2)) / x`. -/
theorem top_qIntRatio : top qIntRatio = halfExpDiffDivX := by
  rw [qIntRatio, map_mul, top, PowerSeries.constantCoeff_C,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    constantCoeff_halfExpDiffDivX, inv_one, map_one, mul_one]

/-- At `x = N h` the ratio is the series of `[N]` divided by `N`. -/
theorem spec_qIntRatio {N : ℕ} (hN : 1 ≤ N) :
    spec N qIntRatio = (N : ℚ)⁻¹ • expSubst (1 / 4) (bracketQInt N) := by
  rw [qIntRatio, map_mul, spec_C, spec_map_C]
  have hinv := PowerSeries.mul_inv_cancel halfExpDiffDivX
    (by rw [constantCoeff_halfExpDiffDivX]; exact one_ne_zero)
  have hq := sub_inv_mul_qNat (expUnit (1 / 2)) N
  rw [← expSubst_bracketQInt, ← zpow_neg_one, expUnit_zpow, expUnit_zpow, expUnit_zpow] at hq
  have h : expSubst (1 / 4) (bracketQInt N) * halfExpDiff =
      PowerSeries.rescale (N : ℚ) halfExpDiff := by
    rw [halfExpDiff, map_sub, PowerSeries.rescale_rescale, PowerSeries.rescale_rescale, mul_comm]
    simpa [expUnit, neg_mul, mul_comm] using hq
  rw [← X_mul_halfExpDiffDivX, map_mul, PowerSeries.rescale_X] at h
  have h' : expSubst (1 / 4) (bracketQInt N) * halfExpDiffDivX =
      PowerSeries.C (N : ℚ) * PowerSeries.rescale (N : ℚ) halfExpDiffDivX :=
    mul_left_cancel₀ PowerSeries.X_ne_zero (by linear_combination h)
  have hN' : (PowerSeries.C (N : ℚ)⁻¹ : ℚ⟦X⟧) * PowerSeries.C (N : ℚ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), map_one]
  rw [PowerSeries.smul_eq_C_mul]
  linear_combination (-(PowerSeries.C (N : ℚ)⁻¹ : ℚ⟦X⟧) * halfExpDiffDivX⁻¹) * h' -
    PowerSeries.rescale (N : ℚ) halfExpDiffDivX * halfExpDiffDivX⁻¹ * hN' +
    PowerSeries.C (N : ℚ)⁻¹ * expSubst (1 / 4) (bracketQInt N) * hinv

/-- The substitution `t = exp x` is injective. -/
theorem expSubst_one_injective : Function.Injective (expSubst 1) := by
  have h : ∀ p, expSubst 1 p = FiniteType.WKnot.expSubst p := fun p => by
    rw [← FiniteType.WKnot.expSubstHom_apply]
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n a =>
      rw [map_mul, map_mul, FiniteType.WKnot.expSubstHom_T, expSubst, LaurentPolynomial.eval₂_T,
        expUnit_zpow, one_mul]
      congr 1
      simp
  exact fun p q hpq => FiniteType.WKnot.expSubst_injective (by rwa [← h, ← h])

variable (hall : ∀ K : Knot, ∃ (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ)
  (v₀ : Fin D.numCrossings × Bool), D.Represents K.1 ∧
    ∀ N : ℕ, 1 ≤ N → D.reducedColoredJonesSeries N = spec N (cutSeries D s v₀))
include hall

include hC in
/-- Every diagram of a knot has an expansion inverse to the Conway series. -/
theorem exists_expansion (hD : D.Represents K.1) :
    ∃ b, IsMelvinMortonExpansion D.reducedColoredJonesSeries b ∧
      highestOrderPart b * Polynomial.aeval halfExpDiff (C (.of K.1 hK)) = 1 := by
  obtain ⟨E, s, v₀, hE, h⟩ := hall K
  rw [reducedColoredJonesSeries_eq K hD hE (Link.isIsotopic_refl _)]
  exact exists_expansion_of_spec hC K hK hE s v₀ h

omit hK K in
/-- The Melvin–Morton–Rozansky theorem, both clauses. -/
theorem melvinMortonRozansky_of :
    (∀ (K : Knot) (D : LinkDiagram) (Δ : ℤ[T;T⁻¹]),
      D.Represents K.1 → IsNormalizedAlexanderPolynomial K Δ →
      ∃ b, IsMelvinMortonExpansion D.reducedColoredJonesSeries b ∧
        highestOrderPart b = (expSubst 1 Δ)⁻¹) ∧
    ∀ (K K' : Knot) (D D' : LinkDiagram) (Δ Δ' : ℤ[T;T⁻¹]),
      D.Represents K.1 → D'.Represents K'.1 →
      IsNormalizedAlexanderPolynomial K Δ → IsNormalizedAlexanderPolynomial K' Δ' →
      (∀ N : ℕ, 1 ≤ N → D.reducedColoredJones N = D'.reducedColoredJones N) → Δ = Δ' := by
  obtain ⟨C, hC, -⟩ := existsUnique_isConwayInvariant
  have hne : ∀ K : Knot, K.1.numComponents ≠ 0 := fun K => by rw [K.2]; exact one_ne_zero
  have hpart : ∀ (K : Knot) (D : LinkDiagram) (Δ : ℤ[T;T⁻¹]),
      D.Represents K.1 → IsNormalizedAlexanderPolynomial K Δ →
      ∃ b, IsMelvinMortonExpansion D.reducedColoredJonesSeries b ∧
        highestOrderPart b = (expSubst 1 Δ)⁻¹ ∧
          PowerSeries.constantCoeff (expSubst 1 Δ) ≠ 0 := by
    intro K D Δ hD hΔ
    obtain ⟨b, hb, h⟩ := exists_expansion hC K (hne K) hall hD
    have e := eq_inv_expSubst_of_mul_aeval_eq_one hC K (hne K) hD hΔ h
    refine ⟨b, hb, e, fun hz => ?_⟩
    have h0 := congrArg PowerSeries.constantCoeff h
    rw [map_mul, e, PowerSeries.constantCoeff_inv, hz, inv_zero, zero_mul, map_one] at h0
    exact zero_ne_one h0
  refine ⟨fun K D Δ hD hΔ => ?_, fun K K' D D' Δ Δ' hD hD' hΔ hΔ' heq => ?_⟩
  · obtain ⟨b, hb, e, -⟩ := hpart K D Δ hD hΔ
    exact ⟨b, hb, e⟩
  obtain ⟨b, hb, e, h0⟩ := hpart K D Δ hD hΔ
  obtain ⟨b', hb', e', h0'⟩ := hpart K' D' Δ' hD' hΔ'
  have hseries : ∀ N, 1 ≤ N →
      D.reducedColoredJonesSeries N = D'.reducedColoredJonesSeries N := fun N hN => by
    have hq : intLaurentToRatFunc (bracketQInt N) ≠ 0 := by
      rw [map_ne_zero_iff _ QHolonomicity.intLaurentToRatFunc_injective]
      exact bracketQInt_natCast_ne_zero hN
    have h := heq N hN
    rw [LinkDiagram.reducedColoredJones, LinkDiagram.reducedColoredJones,
      div_left_inj' hq] at h
    simp [LinkDiagram.reducedColoredJonesSeries, LinkDiagram.coloredJonesSeries,
      QHolonomicity.intLaurentToRatFunc_injective h]
  rw [expansion_unique hb hb' hseries, e'] at e
  refine expSubst_one_injective (mul_left_cancel₀ (a := (expSubst 1 Δ)⁻¹) ?_ ?_)
  · intro hz
    exact zero_ne_one (α := ℚ⟦X⟧) (by rw [← PowerSeries.inv_mul_cancel _ h0, hz, zero_mul])
  · rw [PowerSeries.inv_mul_cancel _ h0, ← e, PowerSeries.inv_mul_cancel _ h0']

omit hK K in
/-- The Melvin–Morton conjecture in Vassiliev invariant form. -/
theorem melvinMorton_of :
    ∀ C : NonemptyLinkType → Polynomial ℤ, IsConwayInvariant C →
      ∀ (K : Knot) (D : LinkDiagram), D.Represents K.1 →
        ∀ hK : K.1.numComponents ≠ 0,
          ∃ b, IsMelvinMortonExpansion (fun k => (k : ℚ)⁻¹ • D.coloredJonesSeries k) b ∧
            highestOrderPart b * alexanderConwaySeries (C (.of K.1 hK)) = 1 := by
  intro C hC K D hD hK
  obtain ⟨E, s, v₀, hE, h⟩ := hall K
  obtain ⟨b, hb, hC1⟩ := exists_expansion_of_spec hC K hK hE s v₀ h
  have hser := congrFun (reducedColoredJonesSeries_eq K hD hE (Link.isIsotopic_refl _))
  have hspec : ∀ k : ℕ, 1 ≤ k →
      (k : ℚ)⁻¹ • D.coloredJonesSeries k = spec k (qIntRatio * cutSeries E s v₀) := fun k hk => by
    rw [map_mul, spec_qIntRatio hk, ← h k hk, ← hser k, LinkDiagram.reducedColoredJonesSeries,
      smul_mul_assoc, ← mul_assoc, mul_comm (expSubst _ _) (D.coloredJonesSeries k), mul_assoc,
      PowerSeries.mul_inv_cancel _ (by
        rw [constantCoeff_expSubst_bracketQInt]; exact Nat.cast_ne_zero.2 (by omega)), mul_one]
  refine ⟨_, isMelvinMortonExpansion_of_spec hspec, ?_⟩
  rw [highestOrderPart_expansionCoeff, map_mul, top_qIntRatio]
  refine mul_alexanderConwaySeries_eq_one K hK ?_
  rwa [← highestOrderPart_expansionCoeff (cutSeries E s v₀),
    expansion_unique (isMelvinMortonExpansion_of_spec h) hb fun _ _ => rfl]

end Canon.MelvinMorton

end
