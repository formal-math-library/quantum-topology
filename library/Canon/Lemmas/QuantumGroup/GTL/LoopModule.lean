/-
The module over the quantum loop algebra attached to a Yangian module is unique.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ModuleTensor

/-!
# Uniqueness of the loop module

A non-congruent module has non-congruent poles of each `ξ_i(u)`, and any two actions attached to it
by the formulas of Gautam–Toledano Laredo are conjugate.  So the poles of the loop currents depend
only on the Yangian module.

## Main statements

* `QuantumGroup.GTL.isNonCongruent_xiPoles`
* `QuantumGroup.GTL.exists_algEquiv_lsmul`, `QuantumGroup.GTL.poles_lsmul`,
  `QuantumGroup.GTL.poles_invOfUnit_lsmul`
-/

noncomputable section

open scoped ModuleCat Matrix.Norms.Operator

namespace QuantumGroup.GTL

open Yangian

universe u v w

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {V : Type v} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V]

/-- As `ξ_i(u) = 1 + [x^+_i(u), x^-_{i,0}]`, its poles are poles of `x^+_i(u)`. -/
theorem xiPoles_subset_xPoles_true (hħ : ħ ≠ 0) (i : I) :
    xiPoles C ħ V i ⊆ xPoles C ħ V true i := by
  rw [xPoles, xiPoles, RationalSeries.poles_const_smul hħ, RationalSeries.poles_const_smul hħ]
  intro z hz g hg
  let ρ : Yangian C ħ →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
  refine hz g (isGeneratingPoly_iff (c := xiSeq ρ i) |>.2 fun f => ?_)
  rw [← evalSeq_commutator_right, isGeneratingPoly_iff (c := xSeq ρ true i) |>.1 hg,
    mul_zero, zero_mul, sub_zero]

/-- The poles of each `ξ_i(u)` on a non-congruent module are non-congruent. -/
theorem isNonCongruent_xiPoles (hħ : ħ ≠ 0) (h : IsNonCongruentModule C ħ V) (i : I) :
    Complex.IsNonCongruent (xiPoles C ħ V i) := fun _ ha _ hb =>
  h.2 true i _ (xiPoles_subset_xPoles_true hħ i ha) _ (xiPoles_subset_xPoles_true hħ i hb)

variable [Fintype I] {q : ℂˣ} {c : Bool → I → ℂ}
  {GV : Type w} [AddCommGroup GV] [Module ℂ GV] [Module (QuantumAffine C q) GV]
  [IsScalarTower ℂ (QuantumAffine C q) GV]
  {GV' : Type w} [AddCommGroup GV'] [Module ℂ GV'] [Module (QuantumAffine C q) GV']
  [IsScalarTower ℂ (QuantumAffine C q) GV'] {gV : V ≃ₗ[ℂ] GV} {gV' : V ≃ₗ[ℂ] GV'}

/-- **Two actions given by the formulas are conjugate.** -/
theorem exists_algEquiv_lsmul (h : IsGTLAction (q := q) C ħ c gV)
    (h' : IsGTLAction (q := q) C ħ c gV') :
    ∃ Φ : Module.End ℂ GV ≃ₐ[ℂ] Module.End ℂ GV', ∀ a : QuantumAffine C q,
      Φ (Algebra.lsmul ℂ ℂ GV a) = Algebra.lsmul ℂ ℂ GV' a := by
  have := h.nonCongruent.1
  have hħ : ħ ≠ 0 := by simpa using h.irrational 0
  obtain ⟨P, K, hb, hP⟩ := exists_isPoleBound_xiPoles (C := C) hħ V
  have hP' : ∀ i, Complex.IsNonCongruent (P i : Set ℂ) := fun i =>
    isNonCongruent_mono (isNonCongruent_xiPoles hħ h.nonCongruent i) (hP i)
  refine ⟨(gV.symm.trans gV').conjAlgEquiv ℂ, fun a => ?_⟩
  rw [lsmul_eq_moduleAct h.irrational hb hP' h, lsmul_eq_moduleAct h.irrational hb hP' h']
  ext v
  simp [moduleAct_apply, LinearEquiv.conjAlgEquiv_apply]

/-- A series of operators of the loop algebra has the same poles on the two modules. -/
theorem poles_lsmul (h : IsGTLAction (q := q) C ħ c gV) (h' : IsGTLAction (q := q) C ħ c gV')
    (a : ℕ → QuantumAffine C q) :
    RationalSeries.poles (fun n => Algebra.lsmul ℂ ℂ GV' (a n)) =
      RationalSeries.poles (fun n => Algebra.lsmul ℂ ℂ GV (a n)) := by
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_lsmul h h'
  simp only [← hΦ]
  exact poles_map (L := Φ.toLinearMap) Φ.injective fun n => Algebra.lsmul ℂ ℂ GV (a n)

omit [Fintype I] in
/-- An algebra isomorphism carries inverse series to inverse series. -/
theorem map_invOfUnit {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (φ : PowerSeries A) (u : Aˣ)
    (h : PowerSeries.constantCoeff φ = u) :
    PowerSeries.map f (φ.invOfUnit u) = (PowerSeries.map f φ).invOfUnit (Units.map f u) := by
  refine left_inv_eq_right_inv (a := PowerSeries.map f φ) ?_ (PowerSeries.mul_invOfUnit _ _ ?_)
  · rw [← map_mul, PowerSeries.invOfUnit_mul _ u h, map_one]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h]
    rfl

/-- The inverse of such a series has the same poles on the two modules. -/
theorem poles_invOfUnit_lsmul (h : IsGTLAction (q := q) C ħ c gV)
    (h' : IsGTLAction (q := q) C ħ c gV') (a : ℕ → QuantumAffine C q) (u : (QuantumAffine C q)ˣ)
    (hu : a 0 = u) :
    RationalSeries.poles (fun n => PowerSeries.coeff (n + 1) (PowerSeries.invOfUnit
        (PowerSeries.mk fun n => Algebra.lsmul ℂ ℂ GV' (a n))
        (Units.map (Algebra.lsmul ℂ ℂ GV' : QuantumAffine C q →ₐ[ℂ] Module.End ℂ GV') u))) =
      RationalSeries.poles (fun n => PowerSeries.coeff (n + 1) (PowerSeries.invOfUnit
        (PowerSeries.mk fun n => Algebra.lsmul ℂ ℂ GV (a n))
        (Units.map (Algebra.lsmul ℂ ℂ GV : QuantumAffine C q →ₐ[ℂ] Module.End ℂ GV) u))) := by
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_lsmul h h'
  set φ := PowerSeries.mk fun n => Algebra.lsmul ℂ ℂ GV (a n)
  have hφ : PowerSeries.map (Φ : Module.End ℂ GV →+* Module.End ℂ GV') φ =
      PowerSeries.mk fun n => Algebra.lsmul ℂ ℂ GV' (a n) := by
    ext n : 1
    simp [φ, hΦ]
  have hu' := map_invOfUnit (Φ : Module.End ℂ GV →+* Module.End ℂ GV') φ
    (Units.map (Algebra.lsmul ℂ ℂ GV : QuantumAffine C q →ₐ[ℂ] Module.End ℂ GV) u) (by simp [φ, hu])
  rw [hφ] at hu'
  have hΦu : ∀ n, PowerSeries.coeff n (PowerSeries.invOfUnit
      (PowerSeries.mk fun n => Algebra.lsmul ℂ ℂ GV' (a n))
      (Units.map (Algebra.lsmul ℂ ℂ GV' : QuantumAffine C q →ₐ[ℂ] Module.End ℂ GV') u)) =
      Φ (PowerSeries.coeff n (φ.invOfUnit
        (Units.map (Algebra.lsmul ℂ ℂ GV : QuantumAffine C q →ₐ[ℂ] Module.End ℂ GV) u))) :=
    fun n => by
      refine Eq.trans ?_ (PowerSeries.coeff_map (Φ : Module.End ℂ GV →+* Module.End ℂ GV') n _)
      rw [hu']
      congr 2
      exact Units.ext (hΦ u).symm
  simp only [hΦu]
  exact poles_map (L := Φ.toLinearMap) Φ.injective fun n => PowerSeries.coeff (n + 1) _

end QuantumGroup.GTL

end
