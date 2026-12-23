/-
Irreducible flat SU(2)-connections with the holonomies of the quaternion units.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Adjoint
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Pairing
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.QuantumRep.SUnCentraliser

/-!
# The quaternion units as holonomies

On a surface of positive genus with one puncture there are irreducible flat `SU(2)`-connections with
holonomy `-1` around the puncture: on the first handle their holonomies are the quaternion units `i`
and `j`, on every other handle any matrix and `1`.

## Main results

* `Supplements.TangentMap.exists_quaternionRep`: the connection.
* `Supplements.TangentMap.exists_turningCurve`: a curve of such connections.
-/

open FlatConnection Matrix QuantumRep.SUn FurtherTheory.Faithful
open scoped ContDiff commutatorElement

noncomputable section

namespace Supplements.TangentMap

/-- The diagonal matrix with the entries `z` and `z⁻¹` for `z = exp(i t)`. -/
def rotor (t : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.exp (t * Complex.I), 0; 0, Complex.exp (-(t * Complex.I))], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [det_fin_two, ← Complex.exp_add]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj,
      ← Complex.exp_add]⟩

/-- The quaternion unit `i`. -/
def unitI : specialUnitaryGroup (Fin 2) ℂ := ⟨!![Complex.I, 0; 0, -Complex.I], by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, by simp [det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The quaternion unit `j`. -/
def unitJ : specialUnitaryGroup (Fin 2) ℂ := ⟨!![0, 1; -1, 0], by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, by simp [det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The commutator of the units `i` and `j` is `-1`. -/
theorem commutator_unitI_unitJ : ⁅unitI, unitJ⁆ = (specialUnitaryCentre 2 1).1 := by
  have h : Complex.exp ((2 * Real.pi * (1 : ZMod 2).val / (2 : ℕ) : ℝ) * Complex.I) = -1 := by
    rw [ZMod.val_one, ← Complex.exp_pi_mul_I]
    congr 2
    push_cast
    ring
  refine Subtype.ext (Eq.trans ?_
    ((congrArg (· • (1 : Matrix (Fin 2) (Fin 2) ℂ)) h).trans (neg_one_smul ℂ 1)).symm)
  change unitI.1 * unitJ.1 * star unitI.1 * star unitJ.1 = -1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitI, unitJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.vecMul,
      dotProduct]

/-- Only scalars commute with the units `i` and `j`. -/
theorem eq_smul_one_of_commute {A : Matrix (Fin 2) (Fin 2) ℂ} (ha : A * unitI.1 = unitI.1 * A)
    (hb : A * unitJ.1 = unitJ.1 * A) : A = A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have a₁ := congrFun₂ ha 0 1
  have a₂ := congrFun₂ ha 1 0
  have b₁ := congrFun₂ hb 0 1
  simp only [unitI, unitJ, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul,
    mul_neg, neg_mul] at a₁ a₂ b₁
  have h₂ : A 0 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : A 0 1 * Complex.I = 0)).resolve_right Complex.I_ne_zero
    linear_combination (-1 / 2 : ℂ) * a₁
  have h₃ : A 1 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : A 1 0 * Complex.I = 0)).resolve_right Complex.I_ne_zero
    linear_combination (1 / 2 : ℂ) * a₂
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₂, h₃, b₁]

/-- **The quaternion units are the holonomies of an irreducible connection**, whose holonomies on
the other handles are any matrix and `1`. -/
theorem exists_quaternionRep (g : ℕ) (A : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ ρ : IrreducibleRep (g + 1) 2 1, ρ.holonomy (FreeGroup.of (0, 0)) = unitI.1 ∧
      ρ.holonomy (FreeGroup.of (0, 1)) = unitJ.1 ∧ ∀ i ≠ 0,
        ρ.holonomy (FreeGroup.of (i, 0)) = A.1 ∧ ρ.holonomy (FreeGroup.of (i, 1)) = 1 := by
  let t : Tuple (g + 1) 2 := fun x =>
    if x.1 = 0 then if x.2 = 0 then unitI else unitJ else if x.2 = 0 then A else 1
  have ht : IsIrreducible t := by
    refine ⟨two_pos, eq_bot_or_eq_top_of_centraliser two_pos t fun k hk => ?_⟩
    refine Subgroup.mem_center_iff.2 fun x => Subtype.ext ?_
    simp only [Submonoid.coe_mul]
    rw [eq_smul_one_of_commute (congrArg Subtype.val (hk (0, 0)))
      (congrArg Subtype.val (hk (0, 1))), Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  have hr : FreeGroup.lift t (FreeGroup.mk (surfaceWord (g + 1))) = (specialUnitaryCentre 2 1).1 := by
    rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod]
    simp only [List.ofFn_succ, List.map_cons, List.prod_cons, map_commutatorElement,
      FreeGroup.lift_apply_of, List.map_ofFn]
    rw [show t (0, 0) = unitI from rfl, show t (0, 1) = unitJ from rfl, commutator_unitI_unitJ,
      List.prod_eq_one, mul_one]
    intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    simp [t, map_commutatorElement]
  obtain ⟨ρ, hρ⟩ := exists_tuple_eq ht hr
  have h (x) : ρ.holonomy (FreeGroup.of x) = (t x).1 := by
    rw [← values_tuple, hρ]
    rfl
  refine ⟨ρ, h _, h _, fun i hi => ⟨(h _).trans ?_, (h _).trans ?_⟩⟩ <;> simp [t, hi]

/-- Conjugation by the unit `i` moves the connection with the units `i` and `j` on the first handle:
the velocity is zero at the first generator and `2i` at the second. -/
theorem exists_conjugationCocycle {g : ℕ} {ρ : IrreducibleRep g 2 1} {i : Fin g}
    (ha : ρ.holonomy (FreeGroup.of (i, 0)) = unitI.1)
    (hb : ρ.holonomy (FreeGroup.of (i, 1)) = unitJ.1) :
    ∃ c : ρ.tangentCocycles, c.1 (FreeGroup.of (i, 0)) = 0 ∧
      c.1 (FreeGroup.of (i, 1)) = !![2 * Complex.I, 0; 0, -(2 * Complex.I)] := by
  have hI : star unitI.1 = -unitI.1 ∧ unitI.1.trace = 0 := by
    refine ⟨?_, by simp [unitI, Matrix.trace_fin_two]⟩
    ext k l
    fin_cases k <;> fin_cases l <;> simp [unitI]
  refine ⟨coboundary ρ ⟨unitI.1, hI⟩, ?_, ?_⟩
  · change unitI.1 - ρ.holonomy _ * unitI.1 * star (ρ.holonomy _) = 0
    rw [ha, mul_assoc, su_mul_star, mul_one, sub_self]
  · change unitI.1 - ρ.holonomy _ * unitI.1 * star (ρ.holonomy _) = _
    rw [hb]
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [unitI, unitJ, Matrix.vecMul, dotProduct, Matrix.star_apply, two_mul, sub_eq_add_neg]

/-- **A curve of connections**: the handles apart from the first are turned. -/
theorem exists_turningCurve (g : ℕ) : ∃ γ : ℝ → IrreducibleRep (g + 1) 2 1, IsSmoothRepCurve γ ∧
    ∀ t, (γ t).holonomy (FreeGroup.of (0, 0)) = unitI.1 ∧
      (γ t).holonomy (FreeGroup.of (0, 1)) = unitJ.1 ∧ ∀ i ≠ 0,
        (γ t).holonomy (FreeGroup.of (i, 0)) = (rotor t).1 ∧
          (γ t).holonomy (FreeGroup.of (i, 1)) = 1 := by
  choose γ h₀ h₁ h using fun t => exists_quaternionRep g (rotor t)
  refine ⟨γ, fun x i j => ?_, fun t => ⟨h₀ t, h₁ t, h t⟩⟩
  obtain ⟨k, l⟩ := x
  by_cases hk : k = 0
  · subst hk
    fin_cases l
    · simpa only [Fin.zero_eta, h₀] using contDiff_const
    · simpa only [Fin.mk_one, h₁] using contDiff_const
  · fin_cases l
    · simp only [Fin.zero_eta, (h _ k hk).1, rotor]
      have h : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) * Complex.I :=
        Complex.ofRealCLM.contDiff.mul contDiff_const
      fin_cases i <;> fin_cases j
      · exact h.cexp
      · exact contDiff_const
      · exact contDiff_const
      · exact h.neg.cexp
    · simpa only [Fin.mk_one, (h _ k hk).2] using contDiff_const

end Supplements.TangentMap

end
