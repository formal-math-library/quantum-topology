/-
The simple weight modules of the two categories of weight modules of the unrolled quantum group.
-/
import Canon.Lemmas.SharedLemmasB.UnrolledWeightModules
import Canon.QuantumGroup.UnrolledSimple

/-!
# Highest weight modules of the unrolled quantum group

Weight modules of the unrolled quantum group of `sl(2)` at `q = exp (π i / r)` are written in two
ways: as representations on which `E ^ r` and `F ^ r` vanish, and as modules over the quotient by
`E ^ r = F ^ r = 0`. Restriction along the quotient map is an equivalence of the two categories. It
takes the highest weight module of the second form to that of the first, and so the named simple
modules to each other.

## Main results

* `SharedLemmasB.UnrolledWeightModules.restriction_ofHighestWeight`: all highest weight modules.
* `SharedLemmasB.UnrolledWeightModules.restriction_typical`: the modules `V_α` of dimension `r`.
* `SharedLemmasB.UnrolledWeightModules.restriction_standardSimple`: the modules `S_i`.
* `SharedLemmasB.UnrolledWeightModules.restriction_oneDim`: the one-dimensional modules.
* `SharedLemmasB.UnrolledWeightModules.restriction_sigmaPow`: the modules `σ ^ k`.
-/

noncomputable section

namespace SharedLemmasB.UnrolledWeightModules

open CategoryTheory QuantumGroup QuantumGroup.UnrolledSl2 QuantumSl2

variable {r : ℕ} [r.AtLeastTwo]

/-- A generator acts on a highest weight module over the restricted quantum group by its explicit
operator. -/
theorem highestWeightRep_gen {μ : ℂ} {n : ℕ} (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) (g : GeneratorH) :
    QuantumSl2.highestWeightRep r μ n hn h (Restricted.gen g) = highestWeightAction r μ n g := by
  simp only [QuantumSl2.highestWeightRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- The highest weight module over the restricted quantum group, as a module over the unrolled one,
is given by the matrices of the highest weight representation. -/
theorem highestWeightRep_comp_quotientMap {μ : ℂ} {n : ℕ} (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) (h' : hwCoeff r μ n = 0) :
    (QuantumSl2.highestWeightRep r μ n hn h).comp (quotientMap r) =
      (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
        (hwMatrixRep r n μ h') := by
  refine UnrolledSl2.hom_ext ?_ ?_ ?_ ?_ ?_
  · rw [AlgHom.comp_apply, quotientMap_E, highestWeightRep_gen]
    refine Eq.trans ?_ (highestWeightRep_E h').symm
    refine LinearMap.ext fun v => funext fun i => ?_
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hwE, Matrix.of_apply, ite_mul,
      zero_mul, Fin.sum_ite_val_eq]
    refine dite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [hwCoeff, eCoeff, show μ - ((i + 1 : ℕ) : ℂ) + 1 = μ + 1 - ((i + 1 : ℕ) : ℂ) by ring]
    rfl
  · rw [AlgHom.comp_apply, quotientMap_F, highestWeightRep_gen]
    refine Eq.trans ?_ (highestWeightRep_F h').symm
    refine LinearMap.ext fun v => funext fun ⟨i, hi⟩ => ?_
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hwF, Matrix.of_apply, ite_mul,
      zero_mul, one_mul]
    rcases i with _ | m
    · simp [highestWeightAction]
    · have hk (j : Fin n) : m + 1 = (j : ℕ) + 1 ↔ (j : ℕ) = m := by omega
      simp only [hk, Fin.sum_ite_val_eq]
      rw [dif_pos (Nat.lt_of_succ_lt hi)]
      rfl
  · rw [AlgHom.comp_apply, quotientMap_K, highestWeightRep_gen]
    refine Eq.trans ?_ (highestWeightRep_K h').symm
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [Matrix.toLin'_apply, hwK, Matrix.mulVec_diagonal]
    rfl
  · rw [AlgHom.comp_apply, quotientMap_Kinv, highestWeightRep_gen]
    refine Eq.trans ?_ (highestWeightRep_Kinv h').symm
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [Matrix.toLin'_apply, hwKinv, Matrix.mulVec_diagonal]
    rfl
  · rw [AlgHom.comp_apply, quotientMap_H, highestWeightRep_gen]
    refine Eq.trans ?_ (highestWeightRep_H h').symm
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [Matrix.toLin'_apply, hwH, Matrix.mulVec_diagonal]
    rfl

/-- **Highest weight modules**: restriction along the quotient map takes the highest weight module
over the restricted quantum group to that over the unrolled one. -/
theorem restriction_ofHighestWeight {μ : ℂ} {n : ℕ} (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) (h' : hwCoeff r μ n = 0) :
    (restriction r).obj (WeightModule.ofHighestWeight r μ n hn h) =
      ⟨UnrolledSl2.highestWeightRep r n μ h', isWeightModule_highestWeightRep h' hn⟩ := by
  refine ObjectProperty.FullSubcategory.ext ?_
  exact congrArg (fun ρ => (⟨Fin n → ℂ, ρ⟩ : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))))
    (highestWeightRep_comp_quotientMap hn h h')

/-- **The modules of dimension `r`**: restriction takes `V_α` to `V_α`. -/
theorem restriction_typical {α : ℂ} (hα : α ∈ typicalColours r) :
    (restriction r).obj (WeightModule.typical r α hα) = typicalModule r α :=
  restriction_ofHighestWeight _ _ _

/-- **The standard simple modules**: restriction takes `S_i` to `S_i`. -/
theorem restriction_standardSimple (i : Fin r) :
    (restriction r).obj (WeightModule.standardSimple r i) = standardModule r i :=
  restriction_ofHighestWeight _ _ _

/-- **The one-dimensional modules**: restriction takes the module on which `H` acts by `k r` to the
module on which `H` acts by `k r`. -/
theorem restriction_oneDim (k : ℤ) :
    (restriction r).obj (WeightModule.oneDim r k) = oneDimModule r k :=
  restriction_ofHighestWeight _ _ _

/-- **The modules `σ ^ k`**: restriction takes `σ ^ k` to `σ ^ k`. -/
theorem restriction_sigmaPow (k : ℤ) :
    (restriction r).obj (WeightModule.sigmaPow r k) = sigmaModule r k := by
  have h : (2 * k * rPrime r : ℂ) = ((if Even r then k else 2 * k : ℤ) : ℂ) * r := by
    unfold rPrime
    split_ifs with h1 h2 h2
    · exact absurd h2 (Nat.not_even_iff.mpr h1)
    · push_cast; ring
    · have e : ((r / 2 : ℕ) : ℂ) * 2 = r := by exact_mod_cast Nat.div_two_mul_two_of_even h2
      rw [← e]; ring
    · exact absurd (Nat.even_iff.mpr (by omega)) h2
  have key {μ : ℂ} (hμ : μ = ((if Even r then k else 2 * k : ℤ) : ℂ) * r)
      (h1 : ∃ k : ℤ, ((1 : ℕ) : ℂ) = k * r ∨ μ - (1 : ℕ) + 1 = k * r) :
      (restriction r).obj (WeightModule.ofHighestWeight r μ 1 NeZero.one_le h1) =
        sigmaModule r k := by
    subst hμ
    exact restriction_ofHighestWeight _ _ _
  exact key h _

end SharedLemmasB.UnrolledWeightModules
