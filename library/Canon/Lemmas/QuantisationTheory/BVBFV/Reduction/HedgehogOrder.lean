/-
The order on the spaces of residual fields is given by hedgehog fibrations and BV pushforwards.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HedgehogSection
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exponential
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.MendedClasses

/-!
# The order on the spaces of residual fields

The source orders the choices of residual fields by hedgehog fibrations that act on states by BV
pushforwards.  Two spaces are in this order exactly if a matrix exhibits one of them as a smaller
space of residual fields inside the other.

## Main results

* `QuantisationTheory.BVBFV.exists_isResidualReduction_iff_isHedgehog`
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The constant functional one pulls back to itself. -/
theorem comap_one_eq {G G' : GradedSpace.{0}} (L : GradedMap G' G 0) :
    comap L (one : List G.Point → StateRing) = one := by
  funext l
  rw [comap]
  cases l with
  | nil => simp [GradedMap.choices, one]
  | cons x l =>
    rw [show (one : List G'.Point → StateRing) (x :: l) = 0 by simp [one]]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    cases k with
    | nil => simp [GradedMap.choices] at hk
    | cons y k => simp [one]

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M M₀ : Bool → W'.Res → W.Res → ℝ}

/-- The lines of a splitting span a space of `A`-fields times one of `B`-fields, the same for
every component. -/
theorem mem_span_line_iff (S : Splitting W W' M) (v : Bool × ι × W.Res → ℝ) :
    v ∈ Submodule.span ℝ (Set.range (S.line (ι := ι))) ↔ ∀ b i, (fun r => v (b, i, r)) ∈
      Submodule.span ℝ (Set.range fun u => if b then S.basis (Sum.inr (Sum.inl u)) else
        S.dual (Sum.inr (Sum.inr u))) := by
  constructor
  · intro hv b i
    refine (Submodule.span_le (p := (Submodule.span ℝ (Set.range fun u =>
      if b then S.basis (Sum.inr (Sum.inl u)) else S.dual (Sum.inr (Sum.inr u)))).comap
        (LinearMap.funLeft ℝ ℝ fun r => (b, i, r)))).2 ?_ hv
    rintro _ ⟨⟨k, j, u⟩, rfl⟩
    show (fun r => S.line (k, j, u) (b, i, r)) ∈ Submodule.span ℝ (Set.range fun u =>
      if b then S.basis (Sum.inr (Sum.inl u)) else S.dual (Sum.inr (Sum.inr u)))
    by_cases h : b = k ∧ i = j
    · obtain ⟨rfl, rfl⟩ := h
      refine Submodule.subset_span ⟨u, ?_⟩
      cases b <;> funext r <;> simp [Splitting.line, componentVector_apply]
    · convert Submodule.zero_mem _ using 1
      cases k <;> funext r <;> simp [Splitting.line, componentVector_apply] <;> tauto
  · intro h
    have hsum : v = ∑ b, ∑ i, componentVector b i fun r => v (b, i, r) := by
      funext ⟨b, i, r⟩
      simp [Finset.sum_apply, componentVector_apply, ite_and]
    rw [hsum]
    refine Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun i _ => ?_
    refine (Submodule.span_le (p := (Submodule.span ℝ (Set.range (S.line (ι := ι)))).comap
      (componentVector b i))).2 ?_ (h b i)
    rintro _ ⟨u, rfl⟩
    exact Submodule.subset_span ⟨(b, i, u), by cases b <;> rfl⟩

/-- **Along a reduction the free state goes to the free state**, over a Lagrangian subspace made of
one subspace of the `A`-fields and one of the `B`-fields. -/
theorem exists_isFibreIntegral_exp_exp (hM : IsResidualReduction W W' M) :
    ∃ (K : Bool → Submodule ℝ (W.Res → ℝ)) (L : Submodule ℝ (Bool × ι × W.Res → ℝ))
      (κ : LaurentSeries ℂ), (∀ v, v ∈ L ↔ ∀ b i, (fun r => v (b, i, r)) ∈ K b) ∧
        IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L
          (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing))
          (exp (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing)) κ := by
  obtain ⟨S⟩ := exists_splitting hM
  obtain ⟨σ, hdeg, horth, hdual, hspan, hpar, heven, hq, hrad⟩ := S.exists_frame (ι := ι) hM
  obtain ⟨Ψ₀, h, hΨ⟩ := exists_isFibreIntegral_of_frame hM σ hdeg horth hdual hspan hpar heven
    (fun h0 => by
      have h := congrArg Matrix.det hq
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h
      exact zero_ne_one h)
    hrad (R := one) one_mem (fun y y' => by simp [one]) fun K l => ⟨0, fun res hres => by
      rw [one, if_neg (by rw [List.length_append, List.length_map]; omega), map_zero]⟩
  rw [show (fun r => S.line (S.lineEquiv (ι := ι) r)) = S.line ∘ S.lineEquiv from rfl,
    S.lineEquiv.surjective.range_comp, mul_one'] at h
  rw [comap_one_eq, mul_one'] at hΨ
  suffices he : exp W'.residualAction = Ψ₀ from ⟨_, _, _, mem_span_line_iff S, he ▸ h⟩
  funext l
  refine PowerSeries.ext fun K => ?_
  obtain ⟨N, h₁, h₂⟩ := ((eventually_coeff_truncatedExpectation hΨ l K).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [h₁, truncatedExpectation, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 h₂)
    fun j _ hj => ?_]
  · rw [show wickCoefficient 0 = 1 by simp [wickCoefficient, constantCoefficient_one_zero],
      one_mul]
    exact congrArg _ (comap_forgetLines_map_parameter _ _ _ l).symm
  · refine mul_eq_zero_of_right _ (PowerSeries.ext fun K' =>
      (coeff_iterate_seriesContraction_eq_zero _ _ _ _ K' j fun rs hrs => ?_).trans
        (map_zero _).symm)
    obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < rs.length)
    exact (congrArg _ (comap_forgetLines_eq_zero _ _ _ _ ⟨_, List.mem_cons_self, rfl⟩)).trans
      (map_zero _)

/-- Matrices whose dual is a fibration along which the action is adjoint to that of the smaller
space satisfy all laws of a reduction but those for classes. -/
theorem laws_of_fibration [Nonempty ι] (hdeg : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0)
    (hs : ∀ g x, fibration (ι := ι) hdeg g (zeroSection hdeg g x) = x)
    (hact : ∀ g h (x : residualPart W' ι g) (w : residualPart W ι h),
      actionValue W (x.1 ᵥ* reductionMatrix W W' ι M) w.1 =
        actionValue W' x.1 (fibration hdeg h w).1) :
    (∀ t t', ∑ r, M true t r * M false t' r = if t = t' then 1 else 0) ∧
    (∀ t s, ∑ r, M true t r * W.differential r s = ∑ u, W'.differential t u * M true u s) ∧
    ∀ u s, ∑ r, M false u r * W.differential s r = ∑ t, W'.differential t u * M false t s := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hcomp : ∀ {R : ResidualSpace P} k (a : R.Res → ℝ) {q : ℕ}, IsHomogeneous R q a →
      componentVector k i a ∈ residualPart R ι (if k then 1 - q else q - 2) :=
    fun k a _ ha y hy => componentVector_eq_zero k i ha y hy
  have hsingle : ∀ {R : ResidualSpace P} (r : R.Res), IsHomogeneous R (R.deg r) (Pi.single r 1) :=
    fun r s hs => Pi.single_eq_of_ne (fun e : s = r => hs (e ▸ rfl)) _
  have hrow : ∀ k t, (fun r => ∑ t', (Pi.single t (1 : ℝ) : W'.Res → ℝ) t' * M k t' r) = M k t :=
    fun k t => funext fun r => by simp [Pi.single_apply]
  have hcol : ∀ k s, (fun t => ∑ r, M k t r * (Pi.single s (1 : ℝ) : W.Res → ℝ) r) =
      fun t => M k t s := fun k s => funext fun t => by simp [Pi.single_apply]
  have hneg : ∀ p, actionSign n p ≠ 0 := fun p h => by simpa [h] using actionSign_mul_self n p
  refine ⟨fun t t' => ?_, fun t s => ?_, fun u s => ?_⟩
  · have h : (reductionMatrix W W' ι (fun k => M (!k)) *ᵥ (componentVector true i
        (Pi.single t 1) ᵥ* reductionMatrix W W' ι M)) (true, i, t') =
      componentVector true i (Pi.single t 1) (true, i, t') :=
      congrArg (fun v => v.1 (true, i, t')) (hs _ ⟨_, hcomp true _ (hsingle t)⟩)
    rw [componentVector_vecMul, hrow, mulVec_componentVector] at h
    simpa [componentVector_apply, Pi.single_apply, mul_comm, eq_comm] using h
  · have h : actionValue W (componentVector false i (Pi.single s 1))
        (componentVector true i (Pi.single t 1) ᵥ* reductionMatrix W W' ι M) =
      actionValue W' (reductionMatrix W W' ι (fun k => M (!k)) *ᵥ
        componentVector false i (Pi.single s 1)) (componentVector true i (Pi.single t 1)) := by
      have hx := hcomp true _ (hsingle t)
      have hw := hcomp false _ (hsingle s)
      exact (actionValue_symm W _ _ hw (zeroSection hdeg _ ⟨_, hx⟩).2).trans
        ((congrArg _ (hact _ _ ⟨_, hx⟩ ⟨_, hw⟩)).trans
          (actionValue_symm W' _ _ (fibration hdeg _ ⟨_, hw⟩).2 hx).symm)
    rw [componentVector_vecMul, hrow, mulVec_componentVector, hcol,
      actionValue_false_true W i i fun r hr => hdeg true t r hr,
      actionValue_false_true W' i i (hsingle t), if_pos rfl, if_pos rfl] at h
    have h' := mul_left_cancel₀ (hneg _) h
    simpa [differentialA_apply, Pi.single_apply, mul_comm] using h'
  · have h : actionValue W (componentVector false i (Pi.single u 1) ᵥ* reductionMatrix W W' ι M)
        (componentVector true i (Pi.single s 1)) =
      actionValue W' (componentVector false i (Pi.single u 1)) (reductionMatrix W W' ι
        (fun k => M (!k)) *ᵥ componentVector true i (Pi.single s 1)) :=
      hact _ _ ⟨_, hcomp false _ (hsingle u)⟩ ⟨_, hcomp true _ (hsingle s)⟩
    rw [componentVector_vecMul, hrow, mulVec_componentVector, hcol, Bool.not_true,
      actionValue_false_true W i i (hsingle s), actionValue_false_true W' i i
        fun t ht => hdeg false t s (Ne.symm ht), if_pos rfl, if_pos rfl] at h
    have h' := mul_left_cancel₀ (hneg _) h
    simpa [differentialA_apply, Pi.single_apply, mul_comm] using h'

/-- A hedgehog fibration over which the free state integrates to the free state gives a reduction:
its section moves along the Lagrangian subspace until the action splits, and an automorphism of the
smaller space mends the classes. -/
theorem exists_isResidualReduction_of_isFibreIntegral [Nonempty ι]
    {π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g}
    (hπ : IsHedgehog (residualForm W ι) (residualForm W' ι) π)
    (hs : ∀ g x, ∃ v, v.1 = x.1 ᵥ* reductionMatrix W W' ι M₀ ∧ π g v = x ∧
      ∀ h u, π h u = 0 → residualForm W ι g h v u = 0)
    {K : Bool → Submodule ℝ (W.Res → ℝ)} {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    (hK : ∀ v, v ∈ L ↔ ∀ b i, (fun r => v (b, i, r)) ∈ K b) {κ : LaurentSeries ℂ}
    (hL : IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M₀) L
      (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing))
      (exp (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing)) κ) :
    ∃ M, IsResidualReduction W W' M := by
  obtain ⟨hdeg₀, -, hs₀⟩ := exists_fibration_eq_of_section hπ hs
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
  obtain ⟨hpair, hA, hB⟩ := laws_of_fibration hdeg
    (fibration_zeroSection hdeg hdeg (coordinatePairing_rows hM₁)) fun g h x w => by
      have hw : ∀ z, actionForm W (componentMatrix ι M z) w.1 =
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
  obtain ⟨T, S, -, h⟩ := exists_isResidualReduction_mul hdeg hpair hA hB
  exact ⟨_, h⟩

/-- **The order on the spaces of residual fields is given by hedgehog fibrations that act on states
by BV pushforwards.**  A matrix exhibits `W'` as a smaller space of residual fields inside `W` if
and only if `W` fibres over `W'` as a hedgehog, with a BV pushforward that takes the free state to
the free state.  Neither classes nor a splitting of the action are asked for.

The section of the fibration orthogonal to the fibres and the Lagrangian subspace `L` are to respect
the two kinds of fields and to be the same for every component. -/
theorem exists_isResidualReduction_iff_isHedgehog [Nonempty ι] :
    (∃ M, IsResidualReduction W W' M) ↔
      ∃ (π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g) (M : Bool → W'.Res → W.Res → ℝ)
        (K : Bool → Submodule ℝ (W.Res → ℝ)) (L : Submodule ℝ (Bool × ι × W.Res → ℝ))
        (κ : LaurentSeries ℂ),
        IsHedgehog (residualForm W ι) (residualForm W' ι) π ∧
        (∀ g x, ∃ v, v.1 = x.1 ᵥ* reductionMatrix W W' ι M ∧ π g v = x ∧
          ∀ h u, π h u = 0 → residualForm W ι g h v u = 0) ∧
        (∀ v, v ∈ L ↔ ∀ b i, (fun r => v (b, i, r)) ∈ K b) ∧
        IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L
          (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing))
          (exp (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing)) κ := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨π, hπ, hs, -⟩ := (isResidualReduction_iff_isHedgehog (ι := ι)).1 hM
    obtain ⟨K, L, κ, hK, hL⟩ := exists_isFibreIntegral_exp_exp (ι := ι) hM
    exact ⟨π, M, K, L, κ, hπ, hs, hK, hL⟩
  · rintro ⟨π, M, K, L, κ, hπ, hs, hK, hL⟩
    exact exists_isResidualReduction_of_isFibreIntegral hπ hs hK hL

end QuantisationTheory.BVBFV
