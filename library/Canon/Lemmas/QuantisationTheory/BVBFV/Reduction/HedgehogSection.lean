/-
Every hedgehog fibration of residual fields with a gauge fixing splits the action after a shift.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.CriticalSection
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HedgehogReduction

/-!
# Hedgehog fibrations with a gauge fixing

A space of residual fields is smaller than another one if there is a hedgehog fibration along which
the action splits.  That the action splits is no restriction: in any hedgehog fibration with a
Lagrangian subspace `L` of the fibre over which the free state can be integrated, the zero section
moves along `L` to one for which it does, and no integral over `L` changes.

## Main results

* `QuantisationTheory.BVBFV.exists_isResidualReduction_of_isHedgehog`
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}

/-- The action sees one component and one kind of field at a time, and all components alike. -/
theorem actionValue_componentVector_left (k : Bool) (i j : ι) (a : W.Res → ℝ)
    (v : Bool × ι × W.Res → ℝ) :
    actionValue W (componentVector k i a) v =
      actionValue W (componentVector k j a) (componentVector (!k) j fun r => v (!k, i, r)) := by
  rw [actionValue_componentVector]
  simp only [actionValue, mul_assoc, ← Finset.mul_sum]
  rw [sum_componentVector_mul]
  refine Finset.sum_congr rfl fun r _ => congrArg (a r * ·) ?_
  cases k <;> simp [Fintype.sum_prod_type, ResidualSpace.actionCoefficient]

/-- The same on the other side. -/
theorem actionValue_componentVector_right (k : Bool) (i : ι) (b : W.Res → ℝ)
    (v : Bool × ι × W.Res → ℝ) :
    actionValue W v (componentVector (!k) i b) =
      actionValue W (componentVector k i fun r => v (k, i, r)) (componentVector (!k) i b) := by
  rw [actionValue_componentVector]
  simp only [actionValue, mul_assoc, ← Finset.mul_sum, sum_componentVector_mul]
  cases k <;> simp [Fintype.sum_prod_type, ResidualSpace.actionCoefficient]

variable {M M₀ : Bool → W'.Res → W.Res → ℝ}

/-- The image of a vector of coordinates is the combination of the rows. -/
theorem vecMul_reductionMatrix_eq_sum (x : Bool × ι × W'.Res → ℝ) :
    x ᵥ* reductionMatrix W W' ι M = ∑ z, x z • componentMatrix ι M z := by
  funext y
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- The orthogonal section of a hedgehog fibration is a symplectic embedding. -/
theorem isSymplecticEmbedding_of_fibration (hdeg : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0)
    (hs : ∀ g (x : residualPart W' ι g), fibration hdeg g (zeroSection hdeg g x) = x) :
    IsSymplecticEmbedding n W.deg W'.deg (componentMatrix ι M) := by
  refine isSymplecticEmbedding_of_rows (fun x y h => ?_) fun x x' => ?_
  · rw [componentMatrix_eq]
    exact componentVector_eq_zero x.1 x.2.1 (fun r hr => hdeg x.1 x.2.2 r hr) y h
  · have h := residualForm_zeroSection hdeg ⟨_, single_mem_residualPart W' ι x 1⟩
      (zeroSection hdeg _ ⟨_, single_mem_residualPart W' ι x' 1⟩)
    rw [hs] at h
    have h' : coordinatePairing n W.deg (Pi.single x 1 ᵥ* reductionMatrix W W' ι M)
        (Pi.single x' 1 ᵥ* reductionMatrix W W' ι M) =
      coordinatePairing n W'.deg (Pi.single x 1) (Pi.single x' 1) := h
    rw [Matrix.single_one_vecMul, Matrix.single_one_vecMul, ← pairingMatrix_apply_pairing n W'.deg]
      at h'
    refine h'.trans ?_
    simp [Pi.single_apply]

/-- The fibration with one section is the identity on every other that pairs with it alike. -/
theorem fibration_zeroSection (hdeg₀ : ∀ k t r, W.deg r ≠ W'.deg t → M₀ k t r = 0)
    (hdeg : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0)
    (h : ∀ x z, coordinatePairing n W.deg (componentMatrix ι M₀ x) (componentMatrix ι M z) =
      pairingMatrix n W'.deg x z) (g : ℤ) (x : residualPart W' ι g) :
    fibration hdeg₀ g (zeroSection hdeg g x) = x := by
  refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_coordinatePairing_eq_zero (n := n) W'.deg
    fun y => ?_))
  rw [coordinatePairing_symm, ← pairingForm_apply, map_sub, sub_eq_zero]
  refine (coordinatePairing_vecMul_left hdeg₀ y (zeroSection hdeg g x).1).symm.trans ?_
  show coordinatePairing n W.deg (y ᵥ* _) (x.1 ᵥ* reductionMatrix W W' ι M) = _
  rw [vecMul_reductionMatrix_eq_sum, vecMul_reductionMatrix_eq_sum]
  exact coordinatePairing_sum_smul h y x.1

/-- **That the action splits is no restriction.**  Let `π` be any hedgehog fibration of the residual
fields of `W` over those of `W'`, with section `M₀` orthogonal to the fibres, along which closed
`A`-fields keep their classes.  Let `L` be a Lagrangian subspace of the fibre, made of one subspace
of the `A`-fields and one of the `B`-fields, over which the free state integrates to the free state.
Then `M₀` moves along `L` to a matrix `M` that exhibits `W'` inside `W`, and the integral of no
state over `L` changes. -/
theorem exists_isResidualReduction_of_isHedgehog [Nonempty ι]
    {π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g}
    (hπ : IsHedgehog (residualForm W ι) (residualForm W' ι) π)
    (hs : ∀ g x, ∃ v, v.1 = x.1 ᵥ* reductionMatrix W W' ι M₀ ∧ π g v = x ∧
      ∀ h u, π h u = 0 → residualForm W ι g h v u = 0)
    (hC : ∀ (q : ℕ) (i : ι) (v : residualPart W ι (1 - q)) (α α' : P.closedA q),
      α.1 = formA W q (fun r => v.1 (true, i, r)) →
        α'.1 = formA W' q (fun t => (π _ v).1 (true, i, t)) → P.classA q α = P.classA q α')
    {K : Bool → Submodule ℝ (W.Res → ℝ)} {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    (hK : ∀ v, v ∈ L ↔ ∀ b i, (fun r => v (b, i, r)) ∈ K b) {κ : LaurentSeries ℂ}
    (hL : IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M₀) L
      (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing))
      (exp (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing)) κ) :
    ∃ M, IsResidualReduction W W' M ∧
      (∀ x, componentMatrix ι M x - componentMatrix ι M₀ x ∈ L) ∧
      ∀ (V : Interaction n P.M ι) Ψ κ',
        IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M₀) L (W.state V) Ψ κ' ↔
          IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (W.state V) Ψ κ' := by
  obtain ⟨hdeg₀, hfib, hs₀⟩ := exists_fibration_eq_of_section hπ hs
  obtain ⟨i₀⟩ := id ‹Nonempty ι›
  have hM₀ := isSymplecticEmbedding_of_fibration hdeg₀ hs₀
  obtain ⟨M₁, hM₁, hcrit, hcross, hval⟩ := exists_criticalSection hM₀ hL
  have hmem : ∀ (k : Bool) (i : ι) {a : W.Res → ℝ}, a ∈ K k → componentVector k i a ∈ L :=
    fun k i a ha => (hK _).2 fun b j => by
      simp only [componentVector_apply]
      by_cases h : b = k ∧ j = i
      · simpa [h] using ha
      · simp only [if_neg h]
        exact zero_mem _
  obtain ⟨M, rfl⟩ : ∃ M, componentMatrix ι M = M₁ := by
    refine ⟨fun k t r => M₁ (k, i₀, t) (k, i₀, r), funext fun ⟨k, i, t⟩ => (hcrit _ _).2 ?_⟩
    obtain ⟨h₁, h₂⟩ := (hcrit (k, i₀, t) _).1 rfl
    rw [componentMatrix_eq, componentMatrix_eq, ← map_sub]
    refine ⟨hmem k i ?_, fun l hl => ?_⟩
    · have h := (hK _).1 h₁ k i₀
      rw [componentMatrix_eq] at h
      simpa [componentVector_apply, Pi.sub_def] using h
    · rw [actionValue_componentVector_left k i i₀]
      exact (actionValue_componentVector_right k i₀ _ _).symm.trans
        (h₂ _ (hmem _ _ ((hK l).1 hl _ _)))
  have hsub : ∀ x, componentMatrix ι M x - componentMatrix ι M₀ x ∈ L := fun x =>
    ((hcrit x _).1 rfl).1
  have hdeg : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0 := fun k t r hr => by
    have h := hM₁.1 (k, i₀, t) (k, i₀, r) (by cases k <;> simp [coordinateDegree] <;> omega)
    simpa [componentMatrix] using h
  have hS : ∀ x y, actionValue W (componentMatrix ι M x) (componentMatrix ι M y) =
      W'.actionCoefficient x y := fun x y => actionCoeff_injective ((hval x y).symm.trans (by
    have h := mul_exp_pair (A := W'.residualAction (ι := ι))
      (fun a => residualAction_eq_zero W' [a] (by simp)) one
      ⟨Sum.inl x, (1 : ℝ)⟩ ⟨Sum.inl y, (1 : ℝ)⟩
    rw [mul_one', residualAction_pair] at h
    simpa [one] using h))
  have hM₀M : ∀ x z, coordinatePairing n W.deg (componentMatrix ι M₀ x) (componentMatrix ι M z) =
      pairingMatrix n W'.deg x z := fun x z => by
    obtain ⟨m, de, e, f, σ, q, g, rfl, -, horth, -⟩ := hL
    have h := (Submodule.span_le (p := LinearMap.ker (pairingForm W.deg n
      (componentMatrix ι M₀ x)))).2 (by
        rintro _ ⟨r, rfl⟩
        exact (coordinatePairing_symm W.deg _ _).trans (horth r x).1) (hsub z)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h.trans (coordinatePairing_rows hM₀ x z)
  refine ⟨M, isResidualReduction_of_fibration hdeg
    (fibration_zeroSection hdeg hdeg (coordinatePairing_rows hM₁)) (fun g h x w => ?_)
    (fun q a α α' ha h h' => ?_), hsub, fun V Ψ κ' => ⟨?_, ?_⟩⟩
  · have hw : ∀ z, actionForm W (componentMatrix ι M z) w.1 =
        ∑ u, (fibration hdeg h w).1 u * W'.actionCoefficient z u := fun z => by
      have h₁ := hcross z (w.1 - (fibration hdeg h w).1 ᵥ* reductionMatrix W W' ι M) fun y => by
        rw [← pairingForm_apply, map_sub, sub_eq_zero]
        have e := coordinatePairing_vecMul_left hdeg (Pi.single y 1) w.1
        rw [Matrix.single_one_vecMul] at e
        refine Eq.trans e ?_
        rw [vecMul_reductionMatrix_eq_sum]
        have e' := coordinatePairing_sum_smul (coordinatePairing_rows hM₁) (Pi.single y 1)
          (fibration hdeg h w).1
        rw [← vecMul_reductionMatrix_eq_sum, Matrix.single_one_vecMul] at e'
        exact e'.symm
      rw [← actionForm_apply, map_sub, sub_eq_zero, (bilin_vecMul _ _ _).1] at h₁
      exact h₁.trans (Finset.sum_congr rfl fun u _ => congrArg _ (hS z u))
    rw [← actionForm_apply, (bilin_vecMul _ _ _).2]
    simp only [hw, actionValue, Finset.mul_sum, mul_assoc]
  · refine hC q i₀ (zeroSection hdeg _ ⟨componentVector true i₀ a,
      fun y hy => componentVector_eq_zero true i₀ ha y hy⟩) α α' (h.trans (congrArg _
        (funext fun r => ?_))) (h'.trans (congrArg _ (funext fun t => ?_)))
    · refine Eq.trans ?_ (congrFun (componentVector_vecMul true i₀ a) (true, i₀, r)).symm
      rw [componentVector_apply, if_pos ⟨rfl, rfl⟩]
    · rw [hfib, fibration_zeroSection hdeg₀ hdeg hM₀M]
      exact ((componentVector_apply true i₀ a (true, i₀, t)).trans (if_pos ⟨rfl, rfl⟩)).symm
  · exact isFibreIntegral_of_sub_mem hM₀ hM₁.1 hsub
      (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V))
      (exists_vanishesBeyond_feynmanState V) (coeff_zero_feynmanState_residual V)
  · exact isFibreIntegral_of_sub_mem hM₁ hM₀.1
      (fun x => (neg_sub (componentMatrix ι M x) (componentMatrix ι M₀ x)) ▸ neg_mem (hsub x))
      (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V))
      (exists_vanishesBeyond_feynmanState V) (coeff_zero_feynmanState_residual V)

end QuantisationTheory.BVBFV
