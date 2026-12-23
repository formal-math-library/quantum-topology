import Canon.Lemmas.QuantumAffine.Borel.RestrictCategoryO
import Canon.Lemmas.QuantumAffine.CategoryO.CharacterRing
import Canon.Lemmas.QuantumAffine.LWeightSpace
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumAffine.ModuleMonomial
import Canon.Lemmas.QuantumAffine.QCharacter
import Canon.Lemmas.QuantumAffine.QCharacterGlue

/-!
# The character of a restriction

A type one module restricted to the Borel algebra has as ℓ-weight spaces the ℓ-weight spaces of
the monomials of its q-character.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.lWeightPart_restrict_eq`.
* `QuantumGroup.QuantumAffine.CategoryO.hasCharacter_restrict`.
-/

open Module
open scoped ModuleCat

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- The ℓ-weight of a monomial. -/
noncomputable def monomialLWeight (m : I × ℂˣ →₀ ℤ) : I → (PowerSeries ℂ)ˣ :=
  fun i => (_root_.QuantumAffine.monomialSeries (qPow C q) i m).toMul

omit [Fintype I] [DecidableEq I] in
/-- Distinct monomials have distinct ℓ-weights. -/
theorem monomialLWeight_injective (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    Function.Injective (monomialLWeight C q) := fun _ _ h =>
  _root_.QuantumAffine.monomialSeries_injective hq fun i => Additive.toMul.injective (congrFun h i)

/-- The torus generators are semisimple on a module spanned by its weight spaces. -/
theorem maxGenEigenspace_k_eq {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (borel C q) M]
    [IsScalarTower ℂ (borel C q) M] (hM : (⨆ ω, Borel.weightSpace C q M ω) = ⊤) (i : I) (c : ℂ) :
    (Algebra.lsmul ℂ ℂ M (Borel.k C q 1 i)).maxGenEigenspace c =
      End.eigenspace (Algebra.lsmul ℂ ℂ M (Borel.k C q 1 i)) c := by
  refine (eq_of_le_of_iSup_eq (fun c => End.eigenspace_le_maxGenEigenspace)
    (End.independent_maxGenEigenspace _) (le_top.trans (hM.ge.trans (iSup_le fun ω => ?_))) c).symm
  refine le_iSup_of_le (ω i : ℂ) fun v hv => End.mem_eigenspace_iff.2 ?_
  exact mem_weightSpace.1 hv i

variable (hB : BorelModes C q)

/-- The ℓ-weight space of a monomial maps into that of its ℓ-weight. -/
theorem map_lWeightSpace_le (V : TypeOneModule C q) (m : I × ℂˣ →₀ ℤ) :
    (lWeightSpace C q V m).map (restrictEquiv V).toLinearMap ≤
      lWeightPart hB (Borel.restrict C q V) (series (monomialLWeight C q m)) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, lWeightSpace_eq_iInf_maxGenEigenspace] at hv
  have key : ∀ i n, (restrictEquiv V) v ∈
      (Algebra.lsmul ℂ ℂ (Borel.restrict C q V) (phiPos hB i n)).maxGenEigenspace
        (PowerSeries.coeff n (series (monomialLWeight C q m) i)) := fun i n => by
    simp only [Submodule.mem_iInf] at hv
    have h := hv 1 i n
    rw [lWeightEigenvalue, if_pos rfl] at h
    refine map_mem_maxGenEigenspace (g := (restrictEquiv V).toLinearMap) (fun w => ?_) h
    change restrictEquiv V _ = phiPos hB i n • restrictEquiv V w
    rw [smul_restrictEquiv]
    refine congrArg _ ?_
    rw [show ((1 : ℤˣ) : ℤ) * (n : ℤ) = n from one_mul _]
    exact (LinearMap.congr_fun (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _) w).symm
  refine (mem_lWeightPart hB).2 ⟨fun i => ?_, key⟩
  have h := key i 0
  rw [phiPos_zero, maxGenEigenspace_k_eq (isCategoryO_restrict V).1 i,
    End.mem_eigenspace_iff] at h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h

variable (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
include hC hq

/-- A type one module is the sum of the ℓ-weight spaces of monomials. -/
theorem iSup_lWeightSpace_eq_top (V : TypeOneModule C q) :
    ⨆ m, lWeightSpace C q V m = ⊤ := by
  set A := loopAction C q V V.typeOne.1 (qPow_sub_inv_ne_zero hq)
  refine eq_top_iff.2 (A.iSup_lSpace.ge.trans (iSup_le fun p => ?_))
  by_cases hp : A.lSpace p = ⊥
  · exact hp.le.trans bot_le
  obtain ⟨m, rfl⟩ := exists_monomial hC hC.shortStrings V.typeOne hq hp
  exact (lWeightSpace_eq_lSpace V.typeOne.1 (qPow_sub_inv_ne_zero hq) m).ge.trans
    (le_iSup (fun m => lWeightSpace C q V m) m)

/-- **The ℓ-weight spaces of a restriction.** -/
theorem lWeightPart_restrict_eq (V : TypeOneModule C q) (Ψ : I → PowerSeries ℂ) :
    lWeightPart hB (Borel.restrict C q V) Ψ =
      ⨆ (m) (_ : series (monomialLWeight C q m) = Ψ),
        (lWeightSpace C q V m).map (restrictEquiv V).toLinearMap := by
  refine (eq_of_le_of_iSup_eq (a := fun Ψ => ⨆ (m) (_ : series (monomialLWeight C q m) = Ψ),
      (lWeightSpace C q V m).map (restrictEquiv V).toLinearMap)
    (b := lWeightPart hB (Borel.restrict C q V)) (fun Ψ => iSup₂_le fun m hm => ?_)
    (iSupIndep_lWeightPart hB) ?_ Ψ).symm
  · exact hm ▸ map_lWeightSpace_le hB V m
  · refine le_top.trans ?_
    rw [← LinearEquiv.range (restrictEquiv V), ← Submodule.map_top,
      ← iSup_lWeightSpace_eq_top hC hq V, Submodule.map_iSup]
    exact iSup_le fun m => le_iSup_of_le (series (monomialLWeight C q m))
      (le_iSup₂_of_le m rfl le_rfl)

/-- **The character of a restriction is the q-character.** -/
theorem hasCharacter_restrict (V : TypeOneModule C q) :
    HasCharacter hB (Borel.restrict C q V)
      (∑ m ∈ (qCharacter C q V).coeff.support, ((qCharacter C q V).coeff m).toNat •
        MonoidAlgebra.single (monomialLWeight C q m) 1) := by
  classical
  intro Φ
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h =>
    hq ((isOfFinOrder_pow.1 h).resolve_right (C.d_pos i).ne')
  have hterm : ∀ m, termValue C q (monomialLWeight C q m) 1 Φ =
      if monomialLWeight C q m = Φ then 1 else 0 := fun m => by
    have h0 : rootSeries C q (0 : I →₀ ℕ) = 1 := by
      refine mul_left_cancel (a := rootSeries C q (0 : I →₀ ℕ)) ?_
      rw [← rootSeries_add, add_zero, mul_one]
    by_cases h : ∃ β, monomialLWeight C q m * rootSeries C q β = Φ
    · obtain ⟨β, rfl⟩ := h
      rw [termValue_apply hC hqi, MvPowerSeries.coeff_one]
      refine if_congr ⟨fun hβ => by rw [hβ, h0, mul_one], fun hβ => ?_⟩ rfl rfl
      exact rootSeries_injective hC hqi (mul_left_cancel (hβ.symm.trans
        (by rw [h0, mul_one])))
    · rw [termValue_eq_zero _ (not_exists.1 h), if_neg fun he => h ⟨0, by rw [h0, mul_one, he]⟩]
  rw [lWeightDim, lWeightPart_restrict_eq hB hC hq V, charValue_sum]
  simp only [charValue_nsmul, charValue_single, hterm, mul_ite, mul_one, mul_zero]
  have hcoeff : ∀ m, (qCharacter C q V).coeff m = finrank ℂ (lWeightSpace C q V m) := fun m => by
    rw [coeff_qCharacter V.typeOne hq, lWeightSpace_eq_lSpace V.typeOne.1 (qPow_sub_inv_ne_zero hq)]
  by_cases h : ∃ m, monomialLWeight C q m = Φ
  · obtain ⟨m, rfl⟩ := h
    have hsup : (⨆ (m') (_ : series (monomialLWeight C q m') = series (monomialLWeight C q m)),
        (lWeightSpace C q V m').map (restrictEquiv V).toLinearMap) =
          (lWeightSpace C q V m).map (restrictEquiv V).toLinearMap :=
      le_antisymm (iSup₂_le fun m' h' => by
        rw [monomialLWeight_injective hqi (funext fun i => Units.ext (congrFun h' i))])
        (le_iSup₂_of_le m rfl le_rfl)
    rw [hsup, LinearEquiv.finrank_map_eq]
    simp only [(monomialLWeight_injective hqi).eq_iff, Finset.sum_ite_eq', Finsupp.mem_support_iff,
      hcoeff, Int.toNat_natCast]
    split_ifs with h0
    · rfl
    · simpa using h0
  · have hbot : ∀ m, series (monomialLWeight C q m) ≠ series Φ := fun m h' =>
      h ⟨m, funext fun i => Units.ext (congrFun h' i)⟩
    rw [not_exists] at h
    rw [show (⨆ (m) (_ : series (monomialLWeight C q m) = series Φ),
      (lWeightSpace C q V m).map (restrictEquiv V).toLinearMap) = ⊥ from
        iSup₂_eq_bot.2 fun m hm => absurd hm (hbot m), finrank_bot]
    simp only [h, if_false, Finset.sum_const_zero]

end QuantumGroup.QuantumAffine.CategoryO
