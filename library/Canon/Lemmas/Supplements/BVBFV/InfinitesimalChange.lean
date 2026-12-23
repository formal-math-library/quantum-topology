/-
Finite and infinitesimal changes of data.
-/
import Canon.Lemmas.Supplements.BVBFV.FunctionalOperators

/-!
# Finite and infinitesimal changes of data

The states of two gauge fixings are related by an operator `u` on functionals of boundary fields and
an exact term.  This finite rule is the integrated form of the infinitesimal one: two states are so
related if and only if they are joined by a family of states with `dψ/dt = (ħ² Δ + Ω) χ - τ ψ`, over
a family of boundary operators with `dΩ/dt = Ω τ - τ Ω`.

## Main results

* `Supplements.BVBFV.exists_isChangeOfData_iff`: **the two rules are equivalent.**
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}
  {M : Module.End StateRing (boundaryModule P ι)}

/-- Series in an operator keep degrees if the operator does. -/
theorem hasDegree_realSeries (hM : ∀ F m, HasDegree m F.1 → HasDegree m (M F).1) (f : PowerSeries ℝ)
    (F : boundaryModule P ι) (m : ℤ) (hm : HasDegree m F.1) :
    HasDegree m (realSeries hasOrderSums_boundaryFunctionals M f F).1 := fun l hl =>
  operatorSeries_apply_eq_zero hasOrderSums_boundaryFunctionals M _ F fun i => by
    have h : HasDegree m ((M ^ i) F).1 := by
      induction i with
      | zero => exact hm
      | succ i ih => exact pow_succ' M i ▸ hM _ m ih
    exact h l hl

variable [Fintype ι]

/-- **Families of states** for a one-parameter group of operators. -/
theorem exists_states (hM : ∀ F m, HasDegree m F.1 → HasDegree m (M F).1)
    {e : ℝ → PowerSeries ℝ} {g : PowerSeries ℝ} (h : IsSeriesGroup e g)
    (Ω : Module.End StateRing (boundaryModule P ι)) {U : PowerSeries ℝ → Module.End StateRing
      (boundaryModule P ι)} (hU : U = realSeries hasOrderSums_boundaryFunctionals M)
    {ρ : Type} [Fintype ρ] {deg : ρ → ℕ} : ∃ j : PowerSeries ℝ, IsUnit j ∧
      ∀ (Ψ χ : boundaryFunctionals n P.N ι ρ P.aPart deg StateRing) {m : ℤ}, HasDegree m χ.1 →
        ∃ ψ : ℝ → boundaryFunctionals n P.N ι ρ P.aPart deg StateRing, ψ 0 = Ψ ∧
          ψ 1 = residualEnd (U (e 1)) Ψ +
            masterEnd (U (e 1) * Ω * U (e (-1))) (residualEnd (U j) χ) ∧
          ∀ t l, HasStateDerivAt (fun s => (ψ s).1 l)
            ((masterEnd (U (e t) * Ω * U (e (-t))) χ).1 l + (residualEnd (U g) (ψ t)).1 l) t := by
  subst hU
  obtain ⟨j, hj, hsol⟩ := h.exists_solution hasOrderSums_boundaryFunctionals (residualEnd M)
    (H := boundaryFunctionals n P.N ι ρ P.aPart deg StateRing)
  refine ⟨j, hj, fun Ψ χ m hm => ?_⟩
  obtain ⟨ψ, h0, h1, hψ⟩ := hsol (masterEnd Ω) Ψ χ
  simp only [← residualEnd_realSeries] at h1 hψ
  have hdeg := hasDegree_realSeries hM
  have hinv : ∀ t, realSeries hasOrderSums_boundaryFunctionals M (e t) *
      realSeries hasOrderSums_boundaryFunctionals M (e (-t)) = 1 := fun t => by
    rw [← realSeries_mul, h.mul_neg, realSeries_one]
  refine ⟨ψ, h0, ?_, fun t l => ?_⟩
  · rw [h1, residualEnd_masterEnd _ (hdeg _) (hdeg _) (hinv 1) Ω
      (hasDegree_residualEnd χ (hdeg j) hm)]
  · have h2 := hψ t l
    rwa [residualEnd_masterEnd _ (hdeg _) (hdeg _) (hinv t) Ω hm] at h2

variable {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W W' : ResidualSpace P}

/-- **The finite and the infinitesimal rule are equivalent.**  Let the boundary operator of `W` keep
the functionals.  Then the states `Ψ` and `Ψ'` are related by a change of data if and only if there
are

* an operator `τ` on functionals of degree zero, without a term of order zero in the vertex
  variable;
* a family `Ω` of operators that joins the boundary operators, with `dΩ/dt = Ω τ - τ Ω`;
* a functional `χ` of degree `-1`;
* a family `ψ` of functionals that joins `Ψ` and `Ψ'`, with `dψ/dt = (ħ² Δ + Ω) χ - τ ψ`. -/
theorem exists_isChangeOfData_iff (hn : n ≠ 0)
    (hΩ : ∀ F ∈ boundaryModule P ι, W.boundaryOperator V F ∈ boundaryModule P ι)
    {Ψ Ψ' : List (compositeSpace n P.N ι W'.Res P.aPart W'.deg).Point → StateRing} :
    (∃ u, W.IsChangeOfData V W' u Ψ Ψ') ↔
      ∃ (τ : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
          List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing)
        (Ω : ℝ → (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
          List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing)
        (χ : List (compositeSpace n P.N ι W'.Res P.aPart W'.deg).Point → StateRing)
        (ψ : ℝ → List (compositeSpace n P.N ι W'.Res P.aPart W'.deg).Point → StateRing),
        ((∀ F ∈ boundaryModule P ι, τ F ∈ boundaryModule P ι) ∧
          (∀ F ∈ boundaryModule P ι, ∀ F' ∈ boundaryModule P ι, ∀ z : StateRing,
            τ (z • F + F') = z • τ F + τ F') ∧
          (∀ F ∈ boundaryModule P ι, ∀ m, HasDegree m F → HasDegree m (τ F)) ∧
          ∀ F ∈ boundaryModule P ι, ∀ l, (τ F l).constantCoeff = 0) ∧
        ((∀ t, (∀ F ∈ boundaryModule P ι, Ω t F ∈ boundaryModule P ι) ∧
            ∀ F ∈ boundaryModule P ι, ∀ F' ∈ boundaryModule P ι, ∀ z : StateRing,
              Ω t (z • F + F') = z • Ω t F + Ω t F') ∧
          (∀ F ∈ boundaryModule P ι, Ω 0 F = W.boundaryOperator V F) ∧
          (∀ F ∈ boundaryModule P ι, Ω 1 F = W'.boundaryOperator V F) ∧
          ∀ F ∈ boundaryModule P ι, ∀ t l,
            HasStateDerivAt (fun s => Ω s F l) (Ω t (τ F) l - τ (Ω t F) l) t) ∧
        (χ ∈ boundaryFunctionals n P.N ι W'.Res P.aPart W'.deg StateRing ∧ HasDegree (-1) χ) ∧
        (∀ t, ψ t ∈ boundaryFunctionals n P.N ι W'.Res P.aPart W'.deg StateRing) ∧
        ψ 0 = Ψ ∧ ψ 1 = Ψ' ∧ ∀ t l, HasStateDerivAt (fun s => ψ s l)
          (hbarPower 1 2 * coordinateLaplacian χ l + onBoundaryFields (Ω t) χ l -
            onBoundaryFields τ (ψ t) l) t := by
  obtain ⟨Ω₁, hΩ₁⟩ := exists_end hΩ fun F hF F' hF' z =>
    W.boundaryOperator_smul_add hn z hF.1 hF'.1
  have hH : HasOrderSums (boundaryModule P ι) := hasOrderSums_boundaryFunctionals
  constructor
  · rintro ⟨u, hbij, hlin, hdeg, hcoeff, hconj, hΨ, ξ, hξ, hξm, rfl⟩
    obtain ⟨u₁, hu⟩ := exists_end hbij.mapsTo hlin
    obtain ⟨M, hM⟩ := exists_eq_add_X_smul (fun F => mem_boundaryFunctionals_of_X_smul)
      fun F l => hu F ▸ hcoeff F F.2 l
    have hMdeg : ∀ (F : boundaryModule P ι) (m : ℤ), HasDegree m F.1 → HasDegree m (M F).1 :=
      fun F m hF l hl => by
        refine eq_of_X_mul_eq ?_
        have h1 : (u₁ F).1 l = F.1 l + PowerSeries.X * (M F).1 l :=
          congrFun (congrArg Subtype.val (hM F)) l
        rw [hu, (hdeg F F.2 m).2 hF l hl, hF l hl, zero_add] at h1
        rw [← h1, mul_zero]
    let e : ℝ → PowerSeries ℝ := fun t => PowerSeries.binomialSeries ℝ t
    have hE : IsSeriesGroup e (PowerSeries.log ℝ) := isSeriesGroup_binomialSeries
    set U := realSeries hH M with hU
    have hU1 : U (e 1) = u₁ := LinearMap.ext fun F => by
      have h : e 1 = 1 + PowerSeries.X := by
        have h := PowerSeries.binomialSeries_nat (R := ℝ) (A := ℝ) 1
        rwa [Nat.cast_one, pow_one] at h
      rw [h, hU, realSeries_add, realSeries_one, realSeries_X, hM]
      rfl
    have hUinv : U (e (-1)) * U (e 1) = 1 := by
      rw [hU, ← realSeries_mul, mul_comm, hE.mul_neg, realSeries_one]
    obtain ⟨j, hj, hsol⟩ := exists_states hMdeg hE Ω₁ hU (ρ := W'.Res) (deg := W'.deg)
    obtain ⟨j', hj'⟩ := hj.exists_right_inv
    obtain ⟨ψ, h0, h1, hψ⟩ := hsol ⟨Ψ, hΨ⟩ (residualEnd (U j') ⟨ξ, hξ⟩)
      (hasDegree_residualEnd _ (hasDegree_realSeries hMdeg j') hξm)
    have hjξ : residualEnd (U j) (residualEnd (U j') ⟨ξ, hξ⟩) = ⟨ξ, hξ⟩ := by
      rw [← residualEnd_mul, hU, ← realSeries_mul, hj', realSeries_one, residualEnd_one]
    have hΩ1 : ∀ F ∈ boundaryModule P ι,
        onFunctions (U (e 1) * Ω₁ * U (e (-1))) F = W'.boundaryOperator V F := fun F hF => by
      obtain ⟨F', hF', rfl⟩ := hbij.surjOn hF
      rw [← hconj F' hF', ← hu ⟨F', hF'⟩, onFunctions_coe, ← hU1, ← Module.End.mul_apply,
        mul_assoc, hUinv, mul_one, Module.End.mul_apply, hU1, hu, hΩ₁]
    refine ⟨onFunctions (-U (PowerSeries.log ℝ)),
      fun t => onFunctions (U (e t) * Ω₁ * U (e (-t))), (residualEnd (U j') ⟨ξ, hξ⟩).1,
      fun t => (ψ t).1, ⟨fun F => onFunctions_mem _,
        fun F hF F' hF' z => onFunctions_smul_add _ z hF hF', fun F hF m hm => ?_,
        fun F hF l => ?_⟩, ⟨fun t => ⟨fun F => onFunctions_mem _,
          fun F hF F' hF' z => onFunctions_smul_add _ z hF hF'⟩, fun F hF => ?_, hΩ1,
        fun F hF t l => ?_⟩, ⟨(residualEnd (U j') ⟨ξ, hξ⟩).2,
          hasDegree_residualEnd _ (hasDegree_realSeries hMdeg j') hξm⟩, fun t => (ψ t).2,
      congrArg Subtype.val h0, ?_, fun t l => ?_⟩
    · rw [onFunctions_of_mem _ hF]
      exact fun l hl => neg_eq_zero.2 (hasDegree_realSeries hMdeg _ _ m hm l hl)
    · rw [onFunctions_of_mem _ hF]
      exact PowerSeries.X_dvd_iff.1 ((X_dvd_realSeries hH M _ hE.constantCoeff l).neg_right)
    · show onFunctions (U (e 0) * Ω₁ * U (e (-0))) F = _
      rw [onFunctions_of_mem _ hF, neg_zero, hE.zero, hU, realSeries_one, one_mul, mul_one, hΩ₁]
    · simp only [onFunctions_of_mem _ hF, onFunctions_coe]
      refine (congrArg (HasStateDerivAt _ · t) ?_).mp (hE.hasStateDerivAt_conj hH M ⟨F, hF⟩ l t Ω₁)
      rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, Submodule.coe_neg, Submodule.coe_neg,
        Pi.neg_apply, Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub]
      rfl
    · show (ψ 1).1 = _
      have hu1 : ∀ F ∈ boundaryModule P ι, onFunctions (U (e 1)) F = u F := fun F hF => by
        rw [onFunctions_of_mem _ hF, hU1, hu]
      rw [h1, hjξ, ← onBoundaryFields_congr hu1 hΨ]
      exact congrArg (_ + ·) (masterOperator_eq_masterEnd hn W' hΩ1 ⟨ξ, hξ⟩).symm
    · have h := congrFun (congrArg Subtype.val (residualEnd_neg (U (PowerSeries.log ℝ)) (ψ t))) l
      refine (congrArg (HasStateDerivAt _ · t) (Eq.trans ?_ (congrArg (_ - ·) h.symm))).mp (hψ t l)
      rw [Submodule.coe_neg, Pi.neg_apply, sub_neg_eq_add]
      rfl
  · rintro ⟨τ, Ω, χ, ψ, ⟨hτ, hτlin, hτdeg, hτ0⟩, ⟨hΩt, hΩ0, hΩ1, hΩd⟩, ⟨hχ, hχm⟩, hψ, rfl, rfl, hψd⟩
    choose Ω' hΩ' using fun t => exists_end (hΩt t).1 (hΩt t).2
    obtain ⟨τ₁, hτ₁⟩ := exists_end hτ hτlin
    obtain ⟨M, hM⟩ := exists_eq_add_X_smul (u := 1 - τ₁)
      (fun F => mem_boundaryFunctionals_of_X_smul) fun F l => by
        rw [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, map_sub, hτ₁, hτ0 F F.2, sub_zero]
        rfl
    set e : ℝ → PowerSeries ℝ := fun t => PowerSeries.rescale t (PowerSeries.exp ℝ)
    have hE : IsSeriesGroup e PowerSeries.X := isSeriesGroup_exp
    set U := realSeries hH M with hU
    have hUX : U PowerSeries.X = -τ₁ := LinearMap.ext fun F => by
      have h := hM F
      rw [LinearMap.sub_apply, sub_eq_add_neg] at h
      rw [hU, realSeries_X, LinearMap.neg_apply]
      exact (add_left_cancel h).symm
    have hXH : ∀ F, (PowerSeries.X : StateRing) • F ∈ boundaryModule P ι → F ∈ boundaryModule P ι :=
      fun F => mem_boundaryFunctionals_of_X_smul
    have hXU : ∀ F l, PowerSeries.X ∣ (U PowerSeries.X F).1 l := fun F =>
      X_dvd_realSeries hH M F PowerSeries.constantCoeff_X
    have hΩeq : ∀ t, Ω' t = U (e t) * Ω₁ * U (e (-t)) := fun t => by
      refine sub_eq_zero.1 (end_eq_zero_of_hasStateDerivAt hXH hXU
        (B := fun t => Ω' t - U (e t) * Ω₁ * U (e (-t))) (sub_eq_zero.2 ?_) (fun F t l => ?_) t)
      · rw [neg_zero, hE.zero, hU, realSeries_one, one_mul, mul_one]
        exact LinearMap.ext fun F => Subtype.ext ((hΩ' 0 F).trans ((hΩ0 F F.2).trans (hΩ₁ F).symm))
      · have h := hΩd F F.2 t l
        simp only [← hτ₁, ← hΩ'] at h
        refine (congrArg (HasStateDerivAt _ · t) ?_).mp
          (h.sub (hE.hasStateDerivAt_conj hH M F l t Ω₁))
        simp only [← hU, hUX, LinearMap.neg_apply, LinearMap.sub_apply, Module.End.mul_apply,
          map_sub, map_neg, Submodule.coe_sub, Submodule.coe_neg, Pi.sub_apply, Pi.neg_apply]
        ring
    have hMdeg : ∀ (F : boundaryModule P ι) (m : ℤ), HasDegree m F.1 → HasDegree m (M F).1 :=
      fun F m hF l hl => by
        refine eq_of_X_mul_eq ?_
        have h : (U PowerSeries.X F).1 l = PowerSeries.X * (M F).1 l :=
          congrFun (congrArg Subtype.val (realSeries_X hH M F)) l
        rw [← h, hUX, mul_zero]
        exact neg_eq_zero.2 ((congrFun (hτ₁ F) l).trans (hτdeg F F.2 m hF l hl))
    obtain ⟨j, -, hsol⟩ := exists_states hMdeg hE Ω₁ hU (ρ := W'.Res) (deg := W'.deg)
    obtain ⟨ψ', h0, h1, hψ'⟩ := hsol ⟨ψ 0, hψ 0⟩ ⟨χ, hχ⟩ hχm
    have heq : ψ' 1 = ⟨ψ 1, hψ 1⟩ := by
      refine (sub_eq_zero.1 (eq_zero_of_hasStateDerivAt (fun F => mem_boundaryFunctionals_of_X_smul)
        (fun F => X_dvd_residualEnd F hXU) (V := fun t => ⟨ψ t, hψ t⟩ - ψ' t)
        (sub_eq_zero.2 h0.symm) (fun t l => ?_) 1)).symm
      have e1 : onBoundaryFields (Ω t) χ = (residualEnd (Ω' t) ⟨χ, hχ⟩).1 :=
        onBoundaryFields_eq_residualEnd ⟨χ, hχ⟩ (hΩ' t)
      have e2 : onBoundaryFields τ (ψ t) = (residualEnd τ₁ ⟨ψ t, hψ t⟩).1 :=
        onBoundaryFields_eq_residualEnd ⟨ψ t, hψ t⟩ hτ₁
      have e3 : (masterEnd (Ω' t) ⟨χ, hχ⟩).1 l = hbarPower 1 2 * coordinateLaplacian χ l +
          (residualEnd (Ω' t) ⟨χ, hχ⟩).1 l := rfl
      refine (congrArg (HasStateDerivAt _ · t) ?_).mp ((hψd t l).sub (hψ' t l))
      rw [e1, e2, ← hΩeq, e3, hUX, residualEnd_neg, residualEnd_neg, map_sub, Submodule.coe_neg,
        Submodule.coe_neg, Submodule.coe_sub, Pi.neg_apply, Pi.neg_apply, Pi.sub_apply]
      ring
    have hUinv : ∀ t, U (e (-t)) * U (e t) = 1 := fun t => by
      rw [hU, ← realSeries_mul, mul_comm, hE.mul_neg, realSeries_one]
    have hinv : ∀ t, ∀ F ∈ boundaryModule P ι,
        onFunctions (U (e (-t))) (onFunctions (U (e t)) F) = F := fun t F hF => by
      rw [onFunctions_of_mem _ hF, onFunctions_coe, ← Module.End.mul_apply, hUinv]
      rfl
    have hdeg : ∀ t, ∀ F ∈ boundaryModule P ι, ∀ m, HasDegree m F →
        HasDegree m (onFunctions (U (e t)) F) := fun t F hF m hm => by
      rw [onFunctions_of_mem _ hF]
      exact hasDegree_realSeries hMdeg _ _ m hm
    have hΩ1' : ∀ F ∈ boundaryModule P ι,
        onFunctions (U (e 1) * Ω₁ * U (e (-1))) F = W'.boundaryOperator V F := fun F hF => by
      rw [onFunctions_of_mem _ hF, ← hΩeq, hΩ', hΩ1 F hF]
    refine ⟨onFunctions (U (e 1)), Set.InvOn.bijOn (f' := onFunctions (U (e (-1))))
        ⟨hinv 1, fun F hF => by simpa using hinv (-1) F hF⟩ (fun F => onFunctions_mem _)
        fun F => onFunctions_mem _, fun F hF F' hF' z => onFunctions_smul_add _ z hF hF',
      fun F hF m => ⟨fun hm => hinv 1 F hF ▸ hdeg (-1) _ (onFunctions_mem _ hF) m hm,
        hdeg 1 F hF m⟩, fun F hF l => ?_, fun F hF => ?_, hψ 0, _,
      (residualEnd (U j) ⟨χ, hχ⟩).2, hasDegree_residualEnd _ (hasDegree_realSeries hMdeg j) hχm,
      (congrArg Subtype.val (heq.symm.trans h1)).trans (congrArg (_ + ·)
        (masterOperator_eq_masterEnd hn W' hΩ1' _).symm)⟩
    · rw [onFunctions_of_mem _ hF, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hU, realSeries,
        coeff_operatorSeries]
      simp [hE.constantCoeff_eq_one]
    · rw [← hΩ1' _ (onFunctions_mem _ hF), onFunctions_of_mem _ hF, onFunctions_coe,
        ← hΩ₁ ⟨F, hF⟩, onFunctions_coe, ← Module.End.mul_apply, ← Module.End.mul_apply, mul_assoc,
        mul_assoc, hUinv, mul_one]

end Supplements.BVBFV
