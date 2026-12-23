/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Operator
import Canon.Published3.QuantumGroup.SeriesAction

/-!
# The action of a series of tensors on two modules

`Canon.LusztigSpecialisation.seriesAction` is the value on `V ⊗ W` of a series with coefficients in
the tensor square of the form with divided powers: the sum of the endomorphisms by which the
coefficients act, or zero if infinitely many of these endomorphisms are not zero.  The official
operator `Published3.seriesAction` is there as soon as each tensor is killed by all but finitely
many coefficients.

So the two agree if only finitely many coefficients act by endomorphisms that are not zero, as on
the finite-dimensional modules for which the proofs use the value.  On all other modules the value
of the proofs is zero, and the official operator need not be.

## Main definitions and results

* `Published3.Links.SeriesAction.formSquare`: the map of tensor squares from the form to its
  specialisation.
* `Published3.Links.SeriesAction.coeffAction`: the endomorphism by which a coefficient acts.
* `Published3.Links.SeriesAction.seriesAction_eq`: the value of the proofs in terms of the official
  operator, on all modules.
* `Published3.Links.SeriesAction.seriesAction_apply`: the official operator in terms of the value of
  the proofs, on all modules on which it is defined.
* `Published3.Links.SeriesAction.seriesAction_eq_iff`: the two agree exactly if finitely many
  coefficients do not act as zero or the official operator is zero.
* `Published3.Links.SeriesAction.seriesAction_eq_of_finiteDimensional`: they agree on
  finite-dimensional modules.
* `Published3.Links.SeriesAction.seriesAction_weylSum`: they differ for the quasi-R-matrix of `sl₂`
  on the sum of all Weyl modules.
-/

noncomputable section

namespace Published3.Links.SeriesAction

open Canon TensorProduct
open Canon.LusztigSpecialisation (ofForm ofForm_smul pairAction pairAction_tmul seriesCoeff)

variable {I : Type*} (D : CartanDatum I) {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

/-- The map `u ⊗ v ↦ (1 ⊗ u) ⊗ (1 ⊗ v)` from the tensor square of the form with divided powers to
that of its specialisation at `ζ`. -/
def formSquare : lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D →+*
    LusztigSpecialisation D ζ ⊗[k] LusztigSpecialisation D ζ :=
  letI : Algebra (LaurentPolynomial ℚ)
      (LusztigSpecialisation D ζ ⊗[k] LusztigSpecialisation D ζ) :=
    RingHom.toAlgebra' ((algebraMap k _).comp (evalLaurent ζ)) fun c x => Algebra.commutes _ x
  let f : lusztigForm D →ₐ[LaurentPolynomial ℚ]
      LusztigSpecialisation D ζ ⊗[k] LusztigSpecialisation D ζ :=
    AlgHom.mk' ((Algebra.TensorProduct.includeLeft : LusztigSpecialisation D ζ →ₐ[k]
      LusztigSpecialisation D ζ ⊗[k] LusztigSpecialisation D ζ).toRingHom.comp (ofForm D ζ))
      fun c u => by
        rw [Algebra.smul_def (A := LusztigSpecialisation D ζ ⊗[k] LusztigSpecialisation D ζ),
          RingHom.algebraMap_toAlgebra']
        simp [ofForm_smul, Algebra.algebraMap_eq_smul_one, smul_tmul']
  let g : lusztigForm D →ₐ[LaurentPolynomial ℚ]
      LusztigSpecialisation D ζ ⊗[k] LusztigSpecialisation D ζ :=
    AlgHom.mk' ((Algebra.TensorProduct.includeRight : LusztigSpecialisation D ζ →ₐ[k]
      LusztigSpecialisation D ζ ⊗[k] LusztigSpecialisation D ζ).toRingHom.comp (ofForm D ζ))
      fun c u => by
        rw [Algebra.smul_def (A := LusztigSpecialisation D ζ ⊗[k] LusztigSpecialisation D ζ),
          RingHom.algebraMap_toAlgebra']
        simp [ofForm_smul, Algebra.algebraMap_eq_smul_one, smul_tmul']
  (Algebra.TensorProduct.lift f g fun _ _ => by
    simp [f, g, Commute, SemiconjBy]).toRingHom

/-- The value of the map of tensor squares on a tensor. -/
@[simp]
theorem formSquare_tmul (a b : lusztigForm D) :
    formSquare D ζ (a ⊗ₜ b) = ofForm D ζ a ⊗ₜ[k] ofForm D ζ b := by
  simp only [formSquare, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul]
  refine (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ?_
  rw [mul_one, one_mul]

variable (V : Type*) [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]
  (W : Type*) [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W]

/-- The tensor square of the form acts on `V ⊗ W` through the specialisation. -/
theorem endTensorEndAlgHom_formSquare
    (z : lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map
      (Algebra.lsmul k k V : LusztigSpecialisation D ζ →ₐ[k] Module.End k V)
      (Algebra.lsmul k k W : LusztigSpecialisation D ζ →ₐ[k] Module.End k W)
      (formSquare D ζ z)) = pairAction D ζ V W z := by
  refine TensorProduct.ext' fun v w => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rw [formSquare_tmul, pairAction_tmul]; rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

variable (φ : MvPowerSeries I (lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D))

/-- The endomorphism of `V ⊗ W` by which a coefficient of a series over the form acts, as in the
official definition. -/
abbrev coeffAction (n : I →₀ ℕ) : Module.End k (V ⊗[k] W) :=
  Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map (Algebra.lsmul k k V) (Algebra.lsmul k k W)
      (formSquare D ζ (MvPowerSeries.coeff n φ)))

variable {D ζ V W φ}

/-- The coefficients act as in the proofs. -/
theorem coeffAction_eq : coeffAction D ζ V W φ = seriesCoeff D ζ V W φ :=
  funext fun _ => endTensorEndAlgHom_formSquare D ζ V W _

/-- If finitely many coefficients do not act as zero, then all others kill every tensor. -/
theorem finite_setOf_coeffAction_ne_zero
    (h : (Function.support (coeffAction D ζ V W φ)).Finite) (t : V ⊗[k] W) :
    {n | coeffAction D ζ V W φ n t ≠ 0}.Finite :=
  h.subset fun _ hn h0 => hn (LinearMap.congr_fun h0 t)

open scoped Classical in
/-- On all modules the value of a series in the proofs is the operator by which the series acts in
the official sense if finitely many coefficients do not act as zero, and zero otherwise. -/
theorem seriesAction_eq : LusztigSpecialisation.seriesAction D ζ V W φ =
    if h : (Function.support (coeffAction D ζ V W φ)).Finite then
      seriesAction (Algebra.lsmul k k V) (Algebra.lsmul k k W) (finite_setOf_coeffAction_ne_zero h)
    else 0 := by
  rw [LusztigSpecialisation.seriesAction, ← coeffAction_eq]
  split_ifs with h
  · exact LinearMap.ext fun t =>
      map_finsum (LinearMap.applyₗ t : Module.End k (V ⊗[k] W) →ₗ[k] V ⊗[k] W) h
  · exact finsum_of_infinite_support h

/-- Where the official operator is defined, it sends a tensor to the value of the proofs for the
sum of finitely many terms of the series, all those that do not kill the tensor among them. -/
theorem seriesAction_apply (hΘ : ∀ t, {n | coeffAction D ζ V W φ n t ≠ 0}.Finite) (t : V ⊗[k] W)
    {S : Finset (I →₀ ℕ)} (hS : {n | coeffAction D ζ V W φ n t ≠ 0} ⊆ S) :
    seriesAction (Algebra.lsmul k k V) (Algebra.lsmul k k W) hΘ t =
      LusztigSpecialisation.seriesAction D ζ V W
        (∑ n ∈ S, MvPowerSeries.monomial n (MvPowerSeries.coeff n φ)) t := by
  rw [LusztigSpecialisation.seriesAction_sum_monomial, map_sum, LinearMap.sum_apply]
  exact (finsum_eq_sum_of_support_subset _ hS).trans (Finset.sum_congr rfl fun n _ =>
    LinearMap.congr_fun (endTensorEndAlgHom_formSquare D ζ V W _) t)

/-- Where the official operator is defined, the value of the proofs is equal to it if and only if
finitely many coefficients do not act as zero or the official operator is zero. -/
theorem seriesAction_eq_iff (hΘ : ∀ t, {n | coeffAction D ζ V W φ n t ≠ 0}.Finite) :
    LusztigSpecialisation.seriesAction D ζ V W φ =
        seriesAction (Algebra.lsmul k k V) (Algebra.lsmul k k W) hΘ ↔
      (Function.support (coeffAction D ζ V W φ)).Finite ∨
        seriesAction (Algebra.lsmul k k V) (Algebra.lsmul k k W) hΘ = 0 := by
  rw [seriesAction_eq]
  split_ifs with h
  · exact iff_of_true rfl (Or.inl h)
  · rw [or_iff_right h, eq_comm]

/-- On finite-dimensional modules the value of the proofs is the official operator whenever that is
defined. -/
theorem seriesAction_eq_of_finiteDimensional [FiniteDimensional k V] [FiniteDimensional k W]
    (hΘ : ∀ t, {n | coeffAction D ζ V W φ n t ≠ 0}.Finite) :
    LusztigSpecialisation.seriesAction D ζ V W φ =
      seriesAction (Algebra.lsmul k k V) (Algebra.lsmul k k W) hΘ := by
  let b := Module.finBasis k (V ⊗[k] W)
  refine (seriesAction_eq_iff hΘ).2 (Or.inl ((Set.finite_iUnion fun i => hΘ (b i)).subset
    fun n hn => ?_))
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
  exact hn (b.ext h)

section Example

open CartanDatum (typeA)
open DirectSum
open LusztigSpecialisation (WeylModule dividedE_smul_weylVector dividedF_smul_weylVector_ne_zero
  finite_seriesCoeff_formRSeries finite_weylModule isTypeOne_weylModule ofForm_smul_weylVector_eq
  rMatrixCoefficient seriesCoeff_formRSeries_apply weylVector weylVector_ne_zero)
open NaturalModule (formMonomialE_eq formMonomialF_eq isLongestWord_A1)

/-- The Cartan datum of `sl₂` is of finite type. -/
private theorem isFiniteType_A1 : (typeA 1).IsFiniteType := by
  refine ⟨inferInstance, fun x hx => ?_⟩
  have h : x 0 ≠ 0 := fun h => hx (Finsupp.ext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  rw [← x.sum_single, Finsupp.sum_fintype _ _ fun _ => by simp]
  simpa [CartanDatum.form, typeA, CartanMatrix.A, CartanDatum.dot, ← mul_assoc]
    using mul_self_pos.2 h

/-- For `sl₂` a coefficient of the quasi-R-matrix acts by a multiple of `E^(n) ⊗ F^(n)`. -/
private theorem coeffAction_tmul {V : Type*} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation (typeA 1) ζ) V]
    [IsScalarTower k (LusztigSpecialisation (typeA 1) ζ) V] {W : Type*} [AddCommGroup W]
    [Module k W] [Module (LusztigSpecialisation (typeA 1) ζ) W]
    [IsScalarTower k (LusztigSpecialisation (typeA 1) ζ) W] (n : Fin 1 →₀ ℕ) (v : V) (w : W) :
    coeffAction (typeA 1) ζ V W (lusztigForm.formRSeries (typeA 1) [0]) n (v ⊗ₜ w) =
      rMatrixCoefficient (typeA 1) ζ [0] (fun _ => n 0) •
        ((ofForm _ ζ (lusztigForm.dividedE (typeA 1) 0 (n 0)) • v) ⊗ₜ[k]
          (ofForm _ ζ (lusztigForm.dividedF (typeA 1) 0 (n 0)) • w)) := by
  have h (m : Fin [(0 : Fin 1)].length → ℕ) : ∑ r, m r • (typeA 1).wordRoot [0] r =
      n.mapRange Nat.cast Nat.cast_zero ↔ m = fun _ => n 0 := by
    rw [Finsupp.ext_iff, Fin.forall_fin_one, funext_iff]
    simp [CartanDatum.wordRoot, Fin.forall_fin_one]
  rw [coeffAction_eq, seriesCoeff_formRSeries_apply isFiniteType_A1 isLongestWord_A1,
    Finset.sum_congr (Finset.ext fun m => (Set.Finite.mem_toFinset _).trans
      ((h m).trans Finset.mem_singleton.symm)) fun _ _ => rfl,
    Finset.sum_singleton, formMonomialE_eq, formMonomialF_eq]

variable (ζ) in
/-- The direct sum of all Weyl modules of `sl₂`. -/
abbrev WeylSum : Type _ := ⨁ r : ℕ, WeylModule (typeA 1) ζ fun _ => r

/-- All but finitely many coefficients of the quasi-R-matrix kill a given tensor over the sum of the
Weyl modules. -/
theorem finite_setOf_weylSum (t : WeylSum ζ ⊗[k] WeylSum ζ) :
    {n | coeffAction (typeA 1) ζ _ _ (lusztigForm.formRSeries (typeA 1) [0]) n t ≠ 0}.Finite := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add]
    exact (hs.union ht).subset (Function.support_add _ _)
  | tmul v w =>
    induction v using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb =>
      simp only [add_tmul, map_add]
      exact (ha.union hb).subset (Function.support_add _ _)
    | of r x =>
      have := finite_weylModule (D := typeA 1) (n := fun _ => r) ζ 0
      have h := finite_seriesCoeff_formRSeries (W := WeylSum ζ) isFiniteType_A1 isLongestWord_A1
        (isTypeOne_weylModule (typeA 1) ζ fun _ => r)
      refine h.subset fun n hn h0 => hn ?_
      let f := lof (LusztigSpecialisation (typeA 1) ζ) ℕ
        (fun r => WeylModule (typeA 1) ζ fun _ => r) r
      have h1 := congrArg ((f.restrictScalars k).rTensor (WeylSum ζ))
        (LinearMap.congr_fun h0 (x ⊗ₜ w))
      rw [← coeffAction_eq, coeffAction_tmul, map_smul, LinearMap.rTensor_tmul,
        LinearMap.zero_apply, LinearMap.map_zero] at h1
      change coeffAction (typeA 1) ζ _ _ _ n (f x ⊗ₜ w) = 0
      rwa [coeffAction_tmul, ← map_smul f]

/-- For the quasi-R-matrix of `sl₂` on the sum of all Weyl modules the official operator is not the
value of the proofs, which is zero there, if `ζ` is not a root of unity. -/
theorem seriesAction_weylSum (hζ : ∀ n : ℤ, n ≠ 0 → ζ ^ n ≠ 1) :
    LusztigSpecialisation.seriesAction (typeA 1) ζ (WeylSum ζ) (WeylSum ζ)
        (lusztigForm.formRSeries (typeA 1) [0]) = 0 ∧
      seriesAction (Algebra.lsmul k k (WeylSum ζ)) (Algebra.lsmul k k (WeylSum ζ))
        (finite_setOf_weylSum (ζ := ζ)) ≠ 0 := by
  let f (r : ℕ) := lof (LusztigSpecialisation (typeA 1) ζ) ℕ
    (fun r => WeylModule (typeA 1) ζ fun _ => r) r
  let v (r : ℕ) := weylVector (typeA 1) ζ fun _ => r
  have hf {r x} (hx : x ≠ 0) : f r x ≠ 0 := (map_ne_zero_iff _ (of_injective _)).2 hx
  have hv (r : ℕ) : v r ≠ 0 := weylVector_ne_zero _ _ _
  have htmul {x y : WeylSum ζ} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[k] y ≠ 0 := fun h => by
    obtain ⟨g, hg⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x).1 hx)
    exact smul_ne_zero hg hy (by simpa using congrArg (TensorProduct.lid k _ ∘ g.rTensor _) h)
  constructor
  · rw [seriesAction_eq, dif_neg]
    refine Set.infinite_of_injective_forall_mem (Finsupp.single_injective (0 : Fin 1)) fun r h => ?_
    have h1 := LinearMap.congr_fun h
      (f r (ofForm _ ζ (lusztigForm.dividedF (typeA 1) 0 r) • v r) ⊗ₜ f r (v r))
    rw [coeffAction_tmul, Finsupp.single_eq_same, ← map_smul (f r), ← map_smul (f r), ← mul_smul,
      ← map_mul, ofForm_smul_weylVector_eq (c := 1)] at h1
    · refine smul_ne_zero ?_ (htmul (hf ?_) (hf ?_)) h1
      · refine Finset.prod_ne_zero_iff.2 fun _ _ => mul_ne_zero (mul_ne_zero
          (pow_ne_zero _ (Units.ne_zero _)) (pow_ne_zero _ (sub_ne_zero.2 fun h => ?_))) ?_
        · exact hζ (-2) (by norm_num) (Units.ext (by simpa [typeA, zpow_neg] using h.symm))
        · exact QuantumGroup.qFactorial_ne_zero (D := typeA 1) (i := 0)
            (fun n hn => by simpa [typeA] using hζ n hn) r
      · rw [map_one, one_smul]
        exact hv r
      · exact dividedF_smul_weylVector_ne_zero 0 le_rfl
    · refine (mul_smul _ _ _).trans
        ((QuantumGroup.dividedE_dividedF_smul_highestWeightVector _ _).trans ?_)
      rw [map_one, one_smul, qBinom_self, one_smul]
  · refine fun h => htmul (hf (hv 0)) (hf (hv 0)) (Eq.trans ?_
      (LinearMap.congr_fun h (f 0 (v 0) ⊗ₜ f 0 (v 0))))
    refine ((finsum_eq_single _ 0 fun n hn => ?_).trans ?_).symm
    · have hn0 : n 0 ≠ 0 := fun h => hn (Finsupp.ext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
      refine (coeffAction_tmul n _ _).trans ?_
      rw [← map_smul (f 0), dividedE_smul_weylVector _ hn0, LinearMap.map_zero, zero_tmul,
        smul_zero]
    · refine (coeffAction_tmul 0 _ _).trans ?_
      simp [rMatrixCoefficient, qFactorial_zero]

end Example

end Published3.Links.SeriesAction

end
