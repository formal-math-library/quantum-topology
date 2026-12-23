/-
Slice measures of forms in which a block of coordinates is eliminated.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.SliceMeasure
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Elimination of a block of coordinates

If the rows `P` of a linear map have a pivot block of determinant `±1` in the coordinates `P`, and
the other rows are the forms `f'` of the coordinates `O`, one of them changed by a combination of
the pivot rows, the slice measure is that of `f'` times Lebesgue measure of the coordinates left
free.

## Main results

* `QuantumTeichmuller.exists_eliminationMap`
-/

noncomputable section

open MeasureTheory Measure Matrix

namespace QuantumTeichmuller

/-- A linear automorphism of determinant `±1` preserves Lebesgue measure. -/
theorem measurePreserving_of_abs_det_eq_one {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) →ₗ[ℝ] ι → ℝ) (h : |LinearMap.det A| = 1) :
    MeasurePreserving A volume volume := by
  classical
  refine ⟨A.continuous_of_finiteDimensional.measurable, ?_⟩
  have h0 : LinearMap.det A ≠ 0 := fun e => by simp [e] at h
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi h0, abs_inv, h]
  simp

variable {ι κ O J P κ' : Type*} [Fintype ι] [Fintype κ] [Fintype O] [Fintype J] [Fintype P]
  [Fintype κ']

/-- Coordinates on `ι → ℝ` from a splitting of `ι` into three blocks. -/
def blockEquiv (e : (O ⊕ J) ⊕ P ≃ ι) :
    (((O → ℝ) × (J → ℝ)) × (P → ℝ)) ≃ₗ[ℝ] (ι → ℝ) :=
  (((LinearEquiv.sumArrowLequivProdArrow O J ℝ ℝ).symm.prodCongr (LinearEquiv.refl ℝ (P → ℝ))).trans
    (LinearEquiv.sumArrowLequivProdArrow (O ⊕ J) P ℝ ℝ).symm).trans (LinearEquiv.funCongrLeft ℝ ℝ e.symm)

omit [Fintype ι] [Fintype O] [Fintype J] [Fintype P] in
/-- The values of the coordinates. -/
theorem blockEquiv_apply (e : (O ⊕ J) ⊕ P ≃ ι) (o : O → ℝ) (t : J → ℝ) (z : P → ℝ)
    (i : (O ⊕ J) ⊕ P) :
    blockEquiv e ((o, t), z) (e i) = Sum.elim (Sum.elim o t) z i := by
  rcases i with (i | i) | i <;>
    simp [blockEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

theorem measurePreserving_blockEquiv (e : (O ⊕ J) ⊕ P ≃ ι) :
    MeasurePreserving (blockEquiv e) ((volume.prod volume).prod volume) volume := by
  have h1 : MeasurePreserving
      (Prod.map (MeasurableEquiv.sumPiEquivProdPi fun _ : O ⊕ J => ℝ).symm id)
      (((volume : Measure (O → ℝ)).prod (volume : Measure (J → ℝ))).prod
        (volume : Measure (P → ℝ))) (volume.prod volume) :=
    (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : O ⊕ J => ℝ).prod
      (MeasurePreserving.id (volume : Measure (P → ℝ)))
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : (O ⊕ J) ⊕ P => ℝ).symm
      ((volume : Measure (O ⊕ J → ℝ)).prod (volume : Measure (P → ℝ))) volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm fun _ : (O ⊕ J) ⊕ P => ℝ
  have h3 := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e
  convert h3.comp (h2.comp h1) using 1
  funext p i
  obtain ⟨⟨o, t⟩, z⟩ := p
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [blockEquiv_apply, Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rcases i with (i | i) | i <;> rfl

/-- **Elimination of a block.**  The slice measure of `f` is parametrised by the zeros of `f'`
and the free coordinates. -/
theorem exists_eliminationMap [DecidableEq P] (e : (O ⊕ J) ⊕ P ≃ ι) (e' : κ' ⊕ P ≃ κ)
    {f : (ι → ℝ) →ₗ[ℝ] κ → ℝ} {f' : (O → ℝ) →ₗ[ℝ] κ' → ℝ} (hf' : Function.Surjective f')
    {μ' : Measure (O → ℝ)} (hμ' : IsSliceMeasure f' μ') {M : Matrix P P ℝ} (hM : |M.det| = 1)
    (hpiv : ∀ (z : P → ℝ) (i : P), f (blockEquiv e ((0, 0), z)) (e' (.inr i)) = (M *ᵥ z) i)
    (k₀ : κ') (c : ℝ) (hc : |c| = 1) (d : P → ℝ)
    (hrow : ∀ (x : ι → ℝ) (k : κ'), k ≠ k₀ →
      f x (e' (.inl k)) = f' (fun o => x (e (.inl (.inl o)))) k)
    (hspecial : ∀ x : ι → ℝ, f x (e' (.inl k₀)) =
      c * f' (fun o => x (e (.inl (.inl o)))) k₀ + ∑ i, d i * f x (e' (.inr i))) :
    ∃ j : ((O → ℝ) × (J → ℝ)) →ₗ[ℝ] ι → ℝ,
      (∀ o t k, j (o, t) (e (.inl (.inl k))) = o k) ∧
      (∀ o t k, j (o, t) (e (.inl (.inr k))) = t k) ∧
      (∀ o t, f' o = 0 → f (j (o, t)) = 0) ∧
      IsSliceMeasure f ((μ'.prod volume).map j) := by
  classical
  have hM0 : M.det ≠ 0 := fun h => by simp [h] at hM
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM0)
  have hinv' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM0)
  let Mi : (P → ℝ) ≃ₗ[ℝ] (P → ℝ) := Matrix.toLin'OfInv hinv hinv'
  let E : (((O → ℝ) × (J → ℝ)) × (P → ℝ)) ≃ₗ[ℝ] (ι → ℝ) :=
    ((LinearEquiv.refl ℝ _).prodCongr Mi).trans (blockEquiv e)
  have hMi : MeasurePreserving Mi volume volume := by
    refine measurePreserving_of_abs_det_eq_one (Matrix.toLin' M⁻¹) ?_
    rw [LinearMap.det_toLin', Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, hM, inv_one]
  have hE : MeasurePreserving E ((volume.prod volume).prod volume) volume :=
    (measurePreserving_blockEquiv e).comp ((MeasurePreserving.id _).prod hMi)
  -- the change of the values
  set v : κ' ⊕ P → ℝ := Sum.elim (fun k => if k = k₀ then c else 0) d with hv
  set A : Matrix (κ' ⊕ P) (κ' ⊕ P) ℝ := (1 : Matrix (κ' ⊕ P) (κ' ⊕ P) ℝ).updateRow (.inl k₀) v
  have hA : A.det = c := by
    have h := Matrix.det_updateRow_sum (1 : Matrix (κ' ⊕ P) (κ' ⊕ P) ℝ) (.inl k₀) v
    have e1 : ∑ k, v k • (1 : Matrix (κ' ⊕ P) (κ' ⊕ P) ℝ) k = v := by
      funext l
      simp [Finset.sum_apply, Matrix.one_apply]
    rw [e1, det_one, smul_eq_mul, mul_one] at h
    simpa [A, hv] using h
  have hA0 : IsUnit A.det := isUnit_iff_ne_zero.2 (by rw [hA]; intro h; simp [h] at hc)
  let Ae : (κ' ⊕ P → ℝ) ≃ₗ[ℝ] (κ' ⊕ P → ℝ) :=
    Matrix.toLin'OfInv (Matrix.nonsing_inv_mul A hA0) (Matrix.mul_nonsing_inv A hA0)
  let T : ((κ' → ℝ) × (P → ℝ)) ≃ₗ[ℝ] (κ → ℝ) :=
    ((LinearEquiv.sumArrowLequivProdArrow κ' P ℝ ℝ).symm.trans Ae).trans
      (LinearEquiv.funCongrLeft ℝ ℝ e'.symm)
  have hT : MeasurePreserving T (volume.prod volume) volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : κ' ⊕ P => ℝ).symm
        ((volume : Measure (κ' → ℝ)).prod (volume : Measure (P → ℝ))) volume :=
      volume_measurePreserving_sumPiEquivProdPi_symm fun _ : κ' ⊕ P => ℝ
    have h2 : MeasurePreserving Ae volume volume :=
      measurePreserving_of_abs_det_eq_one (Matrix.toLin' A) (by rw [LinearMap.det_toLin', hA, hc])
    have h3 := volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) e'
    convert h3.comp (h2.comp h1) using 1
    funext p k
    obtain ⟨k, rfl⟩ := e'.surjective k
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    simp only [T, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, Equiv.symm_apply_apply]
    congr 2
  -- the pivot rows
  let g : ((O → ℝ) × (J → ℝ)) →ₗ[ℝ] P → ℝ :=
    LinearMap.funLeft ℝ ℝ (fun i => e' (.inr i)) ∘ₗ f ∘ₗ (blockEquiv e).toLinearMap ∘ₗ
      LinearMap.inl ℝ _ _
  have hpiv' : ∀ o t z i, f (E ((o, t), z)) (e' (.inr i)) = z i + g (o, t) i := by
    intro o t z i
    have e1 : E ((o, t), z) = blockEquiv e ((o, t), 0) + blockEquiv e ((0, 0), Mi z) := by
      rw [← map_add]
      simp [E]
    rw [e1, map_add, Pi.add_apply, hpiv, show Mi z = M⁻¹ *ᵥ z from Matrix.toLin'_apply _ _,
      mulVec_mulVec, hinv, one_mulVec, add_comm]
    rfl
  have hcoord : ∀ o t z (i : O ⊕ J), E ((o, t), z) (e (.inl i)) = Sum.elim o t i := by
    intro o t z i
    simp only [E, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
      blockEquiv_apply]
    rfl
  have hfE : ∀ o t z, f (E ((o, t), z)) = T (f' o, z + g (o, t)) := by
    intro o t z
    funext k
    obtain ⟨k, rfl⟩ := e'.surjective k
    have hTk : T (f' o, z + g (o, t)) (e' k) =
        (A *ᵥ Sum.elim (f' o) (z + g (o, t))) k := by
      simp only [T, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
        LinearMap.funLeft_apply, Equiv.symm_apply_apply]
      exact congrFun (Matrix.toLin'_apply A _) k
    have ho : (fun o' => E ((o, t), z) (e (.inl (.inl o')))) = o :=
      funext fun o' => hcoord o t z (.inl o')
    have hAk : ∀ (w : κ' ⊕ P → ℝ) (k : κ' ⊕ P), (A *ᵥ w) k =
        if k = .inl k₀ then ∑ l, v l * w l else w k := by
      intro w k
      split_ifs with h
      · subst h
        simp [A, mulVec, dotProduct, updateRow_self]
      · simp [A, mulVec, dotProduct, updateRow_ne h, Matrix.one_apply]
    rw [hTk, hAk]
    rcases k with k | i
    · rcases eq_or_ne k k₀ with rfl | hk
      · rw [if_pos rfl, hspecial, ho]
        simp only [hv, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hpiv']
      · rw [if_neg (by simpa using hk), hrow _ _ hk, ho]
        rfl
    · rw [if_neg (by simp), hpiv']
      rfl
  refine ⟨E.toLinearMap ∘ₗ LinearMap.prod LinearMap.id (-g), fun o t k => ?_, fun o t k => ?_,
    fun o t h => ?_, ?_⟩
  · exact hcoord o t _ (.inl k)
  · exact hcoord o t _ (.inr k)
  · change f (E ((o, t), -g (o, t))) = 0
    rw [hfE, neg_add_cancel, h]
    exact map_zero T
  · exact IsSliceMeasure.elimination hf' hμ' E hE T hT g hfE

end QuantumTeichmuller

end
