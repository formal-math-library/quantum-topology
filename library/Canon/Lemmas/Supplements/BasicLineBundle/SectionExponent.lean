/-
Sections of line bundles on the stack of bundles and their exponents.
-/
import Canon.Lemmas.FurtherProofs.BundlePicard.Picard

/-!
# Line bundles with a negative exponent have no sections

The frames of a line bundle on the stack of bundles over the bundles glued by words change by a
cocycle, which has an exponent at each root. A section is a function of words in these frames. Along
a family of bundles over a projective line the function is a polynomial at both ends, and so it
vanishes if the exponent is negative.

## Main results

* `Supplements.exists_wordFunction`: the function of a section.
* `Supplements.sections_eq_bot_of_hasExponent`: **line bundles with negative exponent have no
  sections.**
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct StatementNotions
open AlgebraicGeometry.Scheme.Modules (IsGenerator)
open ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra.CellDatum
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open LaurentSeries
open scoped Polynomial

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace Supplements

/-- If the values of a polynomial at `t`, multiplied by a positive power of `t`, are those of
another polynomial at the inverse of `t`, then the polynomial is zero. -/
theorem eq_zero_of_pow_mul_eval_eq {P Q : ℂ[X]} {m : ℕ} (hm : m ≠ 0)
    (h : ∀ t : ℂ, t ≠ 0 → t ^ m * P.eval t = Q.eval t⁻¹) : P = 0 := by
  by_contra hP
  have h1 : Polynomial.X ^ (m + Q.natDegree) * P = Q.reverse := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton
      (0 : ℂ)).infinite_compl.mono fun t ht => ?_)
    have ht : t ≠ 0 := ht
    have := invertibleOfNonzero (inv_ne_zero ht)
    have h2 := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹ Q
    rw [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, Polynomial.eval₂_id, ← h t ht, inv_pow,
      ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ ht)] at h2
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, h2]
    ring
  have h2 := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hP, Polynomial.natDegree_X_pow]
    at h2
  have h3 := Q.reverse_natDegree_le
  omega

/-- The point where the second chart has its expansions has a function with a simple pole and one
with a simple zero there. -/
theorem exists_isDualPair {C : TwoChartCurve ℂ} (E : C.Disc) :
    ∃ p z : C.A, IsDualPair (fun _ : Unit => E.exp) () p z := by
  obtain ⟨E', p, hp, hE'⟩ := E.exists_pole
  obtain ⟨z, hz⟩ := E'.exists_sub_mem (HahnSeries.single 1 1) 2
  refine ⟨p, z, .of_iff hE' {
    pole_mem := (congrArg (· ∈ degreeGE (-1)) hp).mpr (single_mem_degreeGE _ _)
    zero_mem := by
      have h1 := add_mem (degreeGE_anti one_le_two hz) (single_mem_degreeGE 1 1)
      rwa [sub_add_cancel] at h1
    coeff_mul := by
      have h1 := hz 1 one_lt_two
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_eq_zero] at h1
      have h2 := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := E'.exp z) (a := 1) (b := -1)
      rw [one_mul, h1] at h2
      exact (congrArg (fun f => (f * E'.exp z).coeff 0) hp).trans h2
    mem_of_ne := fun _ h => absurd rfl h }⟩

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y}

/-- Two words whose products agree after the letters are multiplied by a parameter have the unit
`1`. -/
theorem unit_paramWord_eq_one {C : TwoChartCurve ℂ} (τ : D.WordCocycle C) {v v' : List (ι × C.A)}
    (h : D.word (paramWord (Polynomial.X : ℂ[X]) v) = D.word (paramWord Polynomial.X v')) :
    τ.unit (paramWord (1 : ℂ) v) (paramWord 1 v') 1 1 = 1 := by
  have h1 (v : List (ι × C.A)) (c : ℂ) :
      mapWord C.A (Polynomial.aeval c) (paramWord Polynomial.X v) = paramWord c v := by
    rw [mapWord_paramWord, Polynomial.aeval_X]
  have h2 := τ.unit_eq_one_of_word_eq h (by
    rw [h1]
    exact fun p => eq_zero_of_mem_paramWord_zero) (by
    rw [h1]
    exact fun p => eq_zero_of_mem_paramWord_zero) 1
  rwa [h1, h1] at h2

/-- A **function of words** for the cocycle `τ`: its values change by the units of `τ`, like those
of a section of a line bundle in its frames. -/
def IsWordFunction {C : TwoChartCurve ℂ} (τ : D.WordCocycle C)
    (F : ∀ (R : Type) [CommRing R] [Algebra ℂ R], List (ι × R ⊗[ℂ] C.A) → R) : Prop :=
  ∀ {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] (f : R →ₐ[ℂ] R')
    {w : List (ι × R ⊗[ℂ] C.A)} {w' : List (ι × R' ⊗[ℂ] C.A)} {u₀ : Points ℂ H (R' ⊗[ℂ] C.A₀)}
    {u₁ : Points ℂ H (R' ⊗[ℂ] C.A₁)}, C.Carries u₀ u₁ (D.word (mapWord _ f w)) (D.word w') →
      f (F R w) * τ.unit (mapWord _ f w) w' u₀ u₁ = F R' w'

namespace IsWordFunction

variable {C : TwoChartCurve ℂ} {τ : D.WordCocycle C}
  {F : ∀ (R : Type) [CommRing R] [Algebra ℂ R], List (ι × R ⊗[ℂ] C.A) → R}
  (hF : IsWordFunction τ F) {E : C.Disc} {i : ι} {n : ℤ} (hτ : τ.HasExponent E i n)

include hF hτ

/-- A function of words along a family of bundles over a projective line: it is a polynomial at both
ends, and they differ by the power given by the exponent. -/
theorem exists_eval_eq (v : List (ι × C.A)) : ∃ w w' : List (ι × ℂ[X] ⊗[ℂ] C.A),
    (F _ w).eval 0 = F _ (paramWord (1 : ℂ) v) ∧
      ∀ t ≠ 0, (F _ w).eval (1 - t) = (F _ w').eval (t⁻¹ - 1) * t ^ n := by
  obtain ⟨p, z, hpz⟩ := exists_isDualPair E
  have hX (v : List (ι × C.A)) (c : ℂ) :
      mapWord C.A (Polynomial.aeval c) (paramWord Polynomial.X v) = paramWord c v := by
    rw [mapWord_paramWord, Polynomial.aeval_X]
  -- the function at words with the same products
  have h0 {w w' : List (ι × C.A)}
      (h : D.word (paramWord (Polynomial.X : ℂ[X]) w) = D.word (paramWord Polynomial.X w')) :
      F _ (paramWord (1 : ℂ) w) = F _ (paramWord 1 w') := by
    have h1 := congrArg (paramMap H C.A (Polynomial.aeval (1 : ℂ))) h
    rw [paramMap, map_word, map_word] at h1
    change D.word (mapWord _ _ _) = D.word (mapWord _ _ _) at h1
    rw [hX, hX] at h1
    have h2 := hF (AlgHom.id ℂ ℂ) (w := paramWord 1 w) (w' := paramWord 1 w') (u₀ := 1) (u₁ := 1)
      (TwoChartCurve.carries_one (by rw [mapWord_paramWord, map_one, h1]))
    rw [mapWord_paramWord, map_one, unit_paramWord_eq_one τ h, Units.val_one, mul_one] at h2
    exact h2
  -- the function along the family of the last letter
  let W (v : List (ι × C.A)) : List (ι × ℂ[X] ⊗[ℂ] C.A) :=
    paramWord 1 v ++ paramWord Polynomial.X [(i, p)]
  have hW (v : List (ι × C.A)) (c : ℂ) :
      (F _ (W v)).eval c = F _ (paramWord (1 : ℂ) (v ++ [(i, c • p)])) := by
    have h1 : mapWord C.A (Polynomial.aeval c) (W v) = paramWord (1 : ℂ) (v ++ [(i, c • p)]) := by
      rw [mapWord_append, mapWord_paramWord, map_one, hX, paramWord_append]
      simp [paramWord, TensorProduct.smul_tmul']
    have h2 := hF (Polynomial.aeval c) (w := W v) (w' := paramWord (1 : ℂ) (v ++ [(i, c • p)]))
      (u₀ := 1) (u₁ := 1) (TwoChartCurve.carries_one (congrArg D.word h1))
    rw [h1, unit_paramWord_eq_one τ rfl, Units.val_one, mul_one] at h2
    rw [← h2, Polynomial.coe_aeval_eq_eval]
  refine ⟨W v, W (v ++ [(D.opp i, z)]), ?_, fun t ht => ?_⟩
  · rw [hW, zero_smul]
    refine h0 ?_
    rw [paramWord_append, word_append, D.word_eq_one (w := paramWord _ [(i, 0)]) (by
      simp [paramWord]), mul_one]
  · have h1 : 1 + (t - 1) * 1 ≠ 0 := by rwa [mul_one, add_sub_cancel]
    obtain ⟨δ, hδ⟩ := WordCocycle.exists_carries_nil E (D := D)
      (w := paramWord (1 : ℂ) (D.poleWord i p z (t - 1) 1)) fun s => by
        rw [WordCocycle.expand_word_paramWord]
        exact isRegularWord_poleWord hpz i h1 s
    have h2 := hδ
    rw [paramWord_poleWord] at h2
    have h3 := hF (AlgHom.id ℂ ℂ)
      (w := paramWord 1 (v ++ [(i, (1 - t) • p)] ++ D.poleWord i p z (t - 1) 1))
      (w' := paramWord 1 (v ++ [(i, (1 - t) • p)])) (u₀ := 1) (u₁ := δ) (by
        rw [TwoChartCurve.Carries, map_one, one_mul] at hδ
        rw [mapWord_paramWord, map_one, TwoChartCurve.Carries, paramWord_append, word_append,
          mul_assoc, hδ, map_one, one_mul]
        exact mul_one _)
    rw [mapWord_paramWord, map_one, τ.unit_append _ _ hδ, paramWord_poleWord, hτ hpz _ _ h1 _ h2,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, mul_one, add_sub_cancel] at h3
    rw [hW, hW, ← h3]
    refine congrArg (· * t ^ n) (h0 ?_)
    have h4 : -((t - 1) / (1 + (t - 1))) = t⁻¹ - 1 := by
      rw [add_sub_cancel, sub_div, div_self ht, one_div, neg_sub]
    have h5 : D.word (paramWord (Polynomial.X : ℂ[X])
        ([(i, (1 - t) • p)] ++ D.poleWord i p z (t - 1) 1)) =
          D.word (paramWord Polynomial.X ([(D.opp i, z)] ++ [(i, (t⁻¹ - 1) • p)])) := by
      simp only [word, paramWord, poleWord, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, Prod.map_fst, Prod.map_snd, mul_one, one_smul]
      rw [h4, ← mul_assoc, ← D.x_add, ← TensorProduct.tmul_add, ← add_smul, sub_add_sub_cancel,
        sub_self, zero_smul, TensorProduct.tmul_zero, D.x_zero, one_mul]
    rw [List.append_assoc, List.append_assoc, paramWord_append, word_append, h5, ← word_append,
      ← paramWord_append]

/-- Functions of words for a cocycle with negative exponent are zero. -/
theorem eq_zero (hn : n < 0) (v : List (ι × C.A)) : F _ (paramWord (1 : ℂ) v) = 0 := by
  obtain ⟨w, w', h0, h⟩ := hF.exists_eval_eq hτ v
  have h1 : (F _ w).comp (1 - Polynomial.X) = 0 := by
    refine eq_zero_of_pow_mul_eval_eq (m := n.natAbs) (by omega)
      (Q := (F _ w').comp (Polynomial.X - 1)) fun t ht => ?_
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    rw [h t ht, mul_left_comm, ← zpow_natCast, ← zpow_add₀ ht,
      show (n.natAbs : ℤ) + n = 0 by omega, zpow_zero, mul_one]
  have h2 := congrArg (Polynomial.eval 1) h1
  rwa [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self,
    h0, Polynomial.eval_zero] at h2

/-- A cocycle that has an invertible function of words has the exponent zero. -/
theorem exponent_eq_zero (h : ∀ w : List (ι × ℂ[X] ⊗[ℂ] C.A), IsUnit (F _ w)) : n = 0 := by
  obtain ⟨w, w', -, h0⟩ := hF.exists_eval_eq hτ []
  obtain ⟨a, ha, ha'⟩ := Polynomial.isUnit_iff.1 (h w)
  obtain ⟨b, hb, hb'⟩ := Polynomial.isUnit_iff.1 (h w')
  have h1 := h0 1 one_ne_zero
  have h2 := h0 2 two_ne_zero
  rw [← ha', ← hb', Polynomial.eval_C, Polynomial.eval_C] at h1 h2
  rw [one_zpow, mul_one] at h1
  rw [h1] at h2
  have h3 : (2 : ℂ) ^ n = 1 := (mul_eq_left₀ hb.ne_zero).1 h2.symm
  have h4 : (2 : ℝ) ^ n = 1 := Complex.ofReal_injective (by push_cast; exact h3)
  exact (zpow_eq_one_iff_right₀ zero_le_two (by norm_num)).1 h4

end IsWordFunction

variable [Algebra.FinitePresentation ℂ H]
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {M : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))}
  {τ : D.WordCocycle C.toTwoChartCurve}
  {e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
    Γ(M.obj (gluedBundle C (D.word w)), ⊤)}

/-- **The function of a section** in the frames of a line bundle over the bundles glued by words. -/
theorem exists_wordFunction (h : τ.IsFrame M e) {σ : ∀ y, Γ(M.obj y, ⊤)} (hσ : σ ∈ M.sections) :
    ∃ F : ∀ (R : Type) [CommRing R] [Algebra ℂ R], List (ι × R ⊗[ℂ] C.toTwoChartCurve.A) → R,
      (∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
        paramSmul (F R w) (e w) = σ (gluedBundle C (D.word w))) ∧
      IsWordFunction τ F := by
  have h1 {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)) :
      ∃ r : R, paramSmul r (e w) = σ (gluedBundle C (D.word w)) := by
    obtain ⟨s, hs⟩ := (h.isGenerator w ⊤ le_rfl).2 (σ (gluedBundle C (D.word w)))
    dsimp only at hs
    rw [Scheme.Modules.res_self] at hs
    obtain ⟨r, rfl⟩ :=
      (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv.surjective s
    exact ⟨r, hs⟩
  refine ⟨fun R _ _ w => (h1 w).choose, fun w => (h1 w).choose_spec,
    fun {R R'} _ _ _ _ f {w w' u₀ u₁} hf => paramSmul_injective (h.isGenerator w') ?_⟩
  have hf' : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H _ f (D.word w)) (D.word w') := by
    rwa [paramMap, map_word]
  have h2 := StackModule.mem_sections_iff.1 hσ (gluedMap C f hf')
  rw [← (h1 w).choose_spec, ← (h1 w').choose_spec, restrictSection_paramSmul] at h2
  refine Eq.trans ?_ h2
  dsimp only
  rw [mul_paramSmul]
  exact congrArg _ (h.restrict_eq f hf').symm

/-- **Line bundles with a negative exponent have no sections.** -/
theorem sections_eq_bot_of_hasExponent [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ X]
    [LieAlgebra.IsKilling ℂ (PointDerivation ℂ H)]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (hM : M.IsLineBundle) (h : τ.IsFrame M e)
    {E : C.toTwoChartCurve.Disc} {i : ι} {n : ℤ} (hτ : τ.HasExponent E i n) (hn : n < 0) :
    M.sections = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun σ hσ => ?_
  obtain ⟨F, hF, hF'⟩ := exists_wordFunction h hσ
  obtain ⟨I, U, hx, -⟩ := exists_isSmoothCover_words (C := C) hD E
  have := isStackInGroupoids_spec (k := ℂ) (H := H) (X := Z)
  refine StackModule.eq_zero_of_points hx hM hσ fun z hz => ?_
  obtain ⟨w, m, hm⟩ := exists_gluedBundle_hom hD E z hz
  have h1 : restrictSection M m (σ z) = 0 := by
    rw [StackModule.mem_sections_iff.1 hσ m, ← hF w, ← paramWord_map_lid w,
      hF'.eq_zero hτ hn]
    exact (congrArg (· • _) (map_zero _)).trans (zero_smul _ _)
  have h2 := congrArg (restrictSection M (inv m)) h1
  rw [← restrictSection_comp _ hM, IsIso.inv_hom_id, restrictSection_id hM] at h2
  exact h2.trans (map_zero (M.pullSection (inv m) (U := ⊤) (V := ⊤) le_rfl))

end Supplements
