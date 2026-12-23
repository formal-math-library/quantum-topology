import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CommutatorInsertion
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking

/-!
# The abelian image of the series of a braid

The abelian image of a crossing is the exponential of half its signed chord, so the abelian image
of the series of a braid is the exponential of half its signed crossings, pair by pair.

## Main definitions

* `Canon.FiniteType.StrandBlocks.linkingForm`: half the crossings of each pair, as a linear form.

## Main results

* `Canon.FiniteType.StrandBlocks.coeff_abelianSeries_placeValue`.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion BraidGroup BraidWord

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} {n : ℕ}

/-- Half the signed crossings of each pair of strands, as a linear form in the pairs. -/
def linkingForm (R : Type*) [CommRing R] [Algebra ℚ R] (β : BraidGroup n) :
    MvPolynomial (Sym2 (Fin n)) R :=
  ∑ z, algebraMap ℚ R (crossingCount β id z / 2) • MvPolynomial.X z

omit [Algebra ℚ R] in
/-- A sum of variables over the crossings, pair by pair. -/
theorem crossingLabelSum_X : ∀ (w : BraidWord n) (f : Fin n → Fin n),
    crossingLabelSum (fun a b => (MvPolynomial.X s(a, b) : MvPolynomial (Sym2 (Fin n)) R)) w f =
      ∑ z, ((crossingLabelSum (pairIndicator z) w f : ℤ) : R) • MvPolynomial.X z
  | [], f => by simp [crossingLabelSum]
  | l :: w, f => by
    simp only [crossingLabelSum, crossingLabelSum_X w, pairIndicator, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Int.cast_add, add_smul, Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    rw [Finset.sum_eq_single s(f (BraidGroup.left l.1), f (BraidGroup.right l.1))]
    · cases l.2 <;> simp
    · intro z _ hz
      rw [if_neg hz.symm, Int.cast_zero, zero_smul]
    · simp

/-- The linear form from any word of the braid. -/
theorem linkingForm_ofWord (w : BraidWord n) : linkingForm R (ofWord w) =
    algebraMap ℚ R (1 / 2) •
      crossingLabelSum (fun a b => (MvPolynomial.X s(a, b) : MvPolynomial (Sym2 (Fin n)) R)) w
        id := by
  rw [crossingLabelSum_X, Finset.smul_sum, linkingForm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [crossingCount_ofWord, smul_smul, ← map_intCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_eq_div]

/-- A strand does not cross itself. -/
theorem crossingCount_diag {κ : Type*} (β : BraidGroup n) {f : Fin n → κ}
    (hf : Function.Injective f) (a : κ) : crossingCount β f s(a, a) = 0 := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  rw [crossingCount_ofWord, crossingLabelSum_eq_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [pairIndicator, if_neg (c := s(_, _) = s(a, a)), smul_zero]
  intro e
  have h : f (topOf w c (BraidGroup.left (w.get c).1)) =
      f (topOf w c (BraidGroup.right (w.get c).1)) := by
    rcases Sym2.eq_iff.1 e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
  exact absurd ((toPerm (ofWord (w.take c))).injective (hf h))
      (by simp [Fin.ext_iff, BraidGroup.left,
    BraidGroup.right])

omit [Algebra ℚ R] in
/-- Renaming strands renames the abelian image. -/
theorem coeff_abelianSeries_relabel (σ : Equiv.Perm (Fin n))
    (x : gradedCompletion (degree R n)) (d : ℕ) :
    PowerSeries.coeff d (abelianSeries (relabel σ x)) =
      MvPolynomial.rename (Sym2.map σ) (PowerSeries.coeff d (abelianSeries x)) := by
  rw [coeff_abelianSeries, coeff_abelianSeries, relabel, component_strandMapSeries',
    abelianHom_strandMap_perm]

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The abelian image of a letter. -/
theorem abelianSeries_braidSeries_letter (i : Fin (n - 1)) (b : Bool) :
    abelianSeries (braidSeries hΦ (ofWord [(i, b)])) =
      PowerSeries.rescale (algebraMap ℚ R (1 / 2) • (if b then (1 : ℤ) else -1) •
        MvPolynomial.X s(BraidGroup.left i, BraidGroup.right i)) (PowerSeries.exp _) := by
  refine PowerSeries.ext fun d => ?_
  have h : ∀ c : ℤ, PowerSeries.coeff d (abelianSeries (crossing Φ i c)) =
      algebraMap ℚ R ((c / 2) ^ d / d.factorial) •
        MvPolynomial.X s(BraidGroup.left i, BraidGroup.right i) ^ d := fun c => by
    rw [crossing, map_mul abelianSeries, map_mul abelianSeries, abelianSeries_assoc hΦ,
      abelianSeries_assoc hΦ, one_mul, mul_one, coeff_abelianSeries,
      abelianHom_component_halfBraid (by simp [Fin.ext_iff, BraidGroup.left, BraidGroup.right])]
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    IsScalarTower.algebraMap_apply ℚ R (MvPolynomial (Sym2 (Fin n)) R),
    mul_comm (_ ^ d), ← Algebra.smul_def, smul_pow, ← Int.cast_smul_eq_zsmul R, smul_pow, smul_smul,
    smul_smul, ← map_intCast (algebraMap ℚ R), ← map_pow, ← map_pow, ← map_mul, ← map_mul]
  cases b <;> simp only [ofWord_cons, ofWord_nil, mul_one, if_true, if_false, Bool.false_eq_true,
      cond_true, cond_false]
  · rw [braidSeries_inv_σ, h]
    congr 2
    push_cast
    rw [neg_div, neg_pow]
    ring
  · rw [braidSeries_σ, h]
    congr 2
    push_cast
    ring

/-- The abelian image of the series of a word. -/
theorem abelianSeries_braidSeries_ofWord : ∀ w : BraidWord n,
    abelianSeries (braidSeries hΦ (ofWord w)) = PowerSeries.rescale (algebraMap ℚ R (1 / 2) •
      crossingLabelSum (fun a b => MvPolynomial.X s(a, b)) w id) (PowerSeries.exp _)
  | [] => by
    rw [ofWord_nil, braidSeries_one, map_one, crossingLabelSum, smul_zero,
      PowerSeries.rescale_zero]
    simp
  | (i, b) :: w => by
    set σ := Equiv.swap (BraidGroup.left i) (BraidGroup.right i)
    have hs : MvPolynomial.rename (Sym2.map σ)
        (crossingLabelSum (fun a b => (MvPolynomial.X s(a, b) : MvPolynomial (Sym2 (Fin n)) R))
          w id) = crossingLabelSum (fun a b => MvPolynomial.X s(a, b)) w
              (labelBelow (i, b) id) := by
      rw [crossingLabelSum_eq_sum, crossingLabelSum_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      cases (w.get c).2 <;> simp [labelBelow, σ]
    rw [show ((i, b) :: w : BraidWord n) = [(i, b)] ++ w from rfl, ofWord_append, braidSeries_mul,
      map_mul, abelianSeries_braidSeries_letter hΦ, toPerm_ofWord_singleton,
      List.singleton_append, crossingLabelSum, ← hs, smul_add,
      ← PowerSeries.exp_mul_exp_eq_exp_add]
    refine congrArg _ (PowerSeries.ext fun d => ?_)
    rw [coeff_abelianSeries_relabel, abelianSeries_braidSeries_ofWord w, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      IsScalarTower.algebraMap_apply ℚ R (MvPolynomial (Sym2 (Fin n)) R), map_mul, map_pow,
      map_smul, AlgHom.commutes]

/-- The parts of the abelian image of the value of a word: the powers of the linear form of its
crossings over factorials. -/
theorem coeff_abelianSeries_placeValue (w : BraidWord n) (d : ℕ) :
    PowerSeries.coeff d (abelianSeries (placeValue Φ w)) =
      algebraMap ℚ R (1 / d.factorial) • linkingForm R (ofWord w) ^ d := by
  rw [abelianSeries_placeValue hΦ, abelianSeries_braidSeries_ofWord hΦ, linkingForm_ofWord,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    IsScalarTower.algebraMap_apply ℚ R (MvPolynomial (Sym2 (Fin n)) R), mul_comm,
    ← Algebra.smul_def]

end Canon.FiniteType.StrandBlocks

end
