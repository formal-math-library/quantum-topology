/-
Frenkel and Reshetikhin's trace over a finite-dimensional module.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Modes.Half
import Canon.Lemmas.Checks.QuantumAffine.LWeightSpace
import Canon.Lemmas.Published5.QCharacterTrace.CartanValues
import Canon.Lemmas.Published5.QCharacterTrace.Exponent
import Canon.Lemmas.Published5.QCharacterTrace.ExpTrace

/-!
# The trace of the universal R-matrix over a finite-dimensional module

The trace of an exponential of the operators `h_{i,n}`, `n > 0`, with coefficients in a commutative
algebra `H`, is a sum over the ℓ-weight spaces.

## Main definitions

* `Published5.QCharacterTrace.monomialExponent`: the exponent of a monomial in the `Y_{i,a}`.
* `Published5.QCharacterTrace.traceExponent`: the exponent under the trace.

## Main results

* `Published5.QCharacterTrace.trace_eq_finsum`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Transfer _root_.QuantumAffine
open StatementNotions.MeromorphicTensor (hMode)

namespace Published5.QCharacterTrace

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} [Fintype I] [DecidableEq I]

section Exponent

variable {H : Type*} [CommRing H] [Algebra ℂ H]

variable (C q) in
/-- The exponent `-(q - q⁻¹) ∑_{(i,a)} u_{i,a} a ^ n ∑_j C̃_{ji}(q ^ n) h_{j,-n}` of the monomial
`∏ Y_{i,a}^{u_{i,a}}`. -/
noncomputable def monomialExponent (h : I → ℕ → H) : (I × ℂˣ →₀ ℤ) →+ ℕ → H :=
  Finsupp.liftAddHom fun x => zmultiplesHom _ fun n =>
    (-((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * (x.2 : ℂ) ^ n) •
      ∑ j, (quantumCartanMatrix C (q ^ n))⁻¹ j x.1 • h j n

/-- The exponent of a monomial in terms of the eigenvalues of the `h_{i,n}`. -/
theorem monomialExponent_eq (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) (h : I → ℕ → H)
    (mon : I × ℂˣ →₀ ℤ) {n : ℕ} (hn : n ≠ 0) :
    ∑ i, ∑ j, (-((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * ((n : ℂ) * (qInt q n)⁻¹ *
      (Matrix.diagonal (fun l => qInt (q ^ n) (C.d l)) * quantumCartanMatrix C (q ^ n))⁻¹ i j) *
        (qInt q (C.d i) * cartanValue C q i mon n)) • h j n =
      monomialExponent C q h mon n := by
  induction mon using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    rw [map_add, Pi.add_apply, ← hu, ← hu']
    simp only [map_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  | single x c =>
    rw [Finset.sum_eq_single x.1 (fun i _ hi => by simp [cartanValue, hi.symm]) (by simp)]
    simp only [cartanValue, monomialExponent, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, Pi.smul_apply, if_true, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← exponent_coeff hC hind hgcd hq hn x.1 j, ← smul_assoc]
    congr 1
    simp only [zsmul_eq_mul]
    ring

end Exponent

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]

omit [Fintype I] in
/-- An ℓ-weight space lies in the weight space of the weight of its monomial. -/
theorem lWeightSpace_le_weightSpace (hV : IsTypeOne C q V) (mon : I × ℂˣ →₀ ℤ) :
    lWeightSpace C q V mon ≤ weightSpace C q V (monomialWeight mon) := fun v hv i => by
  have h := phiMode_zero_apply_of_mem_maxGenEigenspace hV (i := i) (u := v)
    (c := lWeightEigenvalue C q mon 1 i 0) (by
      simpa [phiMode] using! lWeightSpace_le_maxGenEigenspace 1 i 0 hv)
  have h0 : lWeightEigenvalue C q mon 1 i 0 = ((qPow C q i ^ monomialWeight mon i : ℂˣ) : ℂ) := by
    rw [qPow, ← monomialEigen_zero_mode, Checks.QuantumAffine.monomialEigen_eq]
    rfl
  rw [← h0]
  simpa [phiMode, phi_zero] using! h

variable {H B : Type*} [CommRing H] [Algebra ℂ H] [Ring B] [Algebra ℂ B] [Algebra H B]
  [IsScalarTower ℂ H B]

variable (C q) in
/-- The exponent `-(q - q⁻¹) ∑_{i,j} (n / [n]_q) B̃_{ij}(q ^ n) h_{i,n} ⊗ h_{j,-n}` of the universal
R-matrix, where the `h_{i,n}` are those of Frenkel and Reshetikhin. -/
noncomputable def traceExponent (r : End ℂ V →ₐ[ℂ] B) (h : I → ℕ → H) (n : ℕ) : B :=
  ∑ k : I × I, ((-((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * ((n : ℂ) * (qInt q n)⁻¹ *
    (Matrix.diagonal (fun l => qInt (q ^ n) (C.d l)) * quantumCartanMatrix C (q ^ n))⁻¹ k.1 k.2)) •
      h k.2 n) • r (qInt q (C.d k.1) • Algebra.lsmul ℂ ℂ V (hMode C q 1 k.1 n))

/-- **The trace over a finite-dimensional module** is a sum over its ℓ-weight spaces. -/
theorem trace_eq_finsum [FiniteDimensional ℂ V] (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) (hV : IsTypeOne C q V)
    (r : End ℂ V →ₐ[ℂ] B) {τ : B →ₗ[H] H}
    (hτ : ∀ f, τ (r f) = algebraMap ℂ H (LinearMap.trace ℂ V f)) (h : I → ℕ → H) {Θ : B}
    {θ : (I → ℤ) → H} (hΘ : ∀ y (f : End ℂ V), LinearMap.range f ≤ weightSpace C q V y →
      Θ * r f = θ y • r f) (n : ℕ) :
    τ (expCoeff (traceExponent C q r h) n * Θ) = ∑ᶠ mon, (finrank ℂ (lWeightSpace C q V mon) : H) *
      (θ (monomialWeight mon) * expCoeff (monomialExponent C q h mon) n) := by
  classical
  have hint := Checks.QuantumAffine.isInternal_lWeightSpace hq hV hC
  have hfin : {mon | lWeightSpace C q V mon ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hint.submodule_iSupIndep
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (lWeightSpace C q V)) hint
  set p : ∀ mon, V →ₗ[ℂ] lWeightSpace C q V mon := fun mon =>
    DirectSum.component ℂ _ _ mon ∘ₗ e.symm.toLinearMap
  have hp : ∀ mon, p mon ∘ₗ (lWeightSpace C q V mon).subtype = LinearMap.id := fun mon =>
    LinearMap.ext fun v => hint.ofBijective_coeLinearMap_same v
  have hsum : (1 : End ℂ V) =
      ∑ mon ∈ hfin.toFinset, (lWeightSpace C q V mon).subtype ∘ₗ p mon := by
    ext v
    have hv : v ∈ ⨆ mon, lWeightSpace C q V mon := hint.submodule_iSup_eq_top ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mem mon x hx =>
      rw [LinearMap.sum_apply, Finset.sum_eq_single mon]
      · exact (congrArg Subtype.val (hint.ofBijective_coeLinearMap_of_mem hx)).symm
      · exact fun mon' _ h =>
          congrArg Subtype.val (hint.ofBijective_coeLinearMap_of_mem_ne h.symm hx)
      · intro h
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
        rw [h] at hx
        rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
  set S := (Algebra.adjoin ℂ (Set.range (fun p : ℤˣ × I => freeK p.1 p.2) ∪
    Set.range fun p : I × {r : ℤ // r ≠ 0} => freeH p.1 p.2)).map
      ((Algebra.lsmul ℂ ℂ V).comp (mk C q))
  have hS : ∀ f ∈ S, ∀ g ∈ S, Commute f g := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact commute_lsmul_of_mem_adjoin hV.1 ha hb
  have hmap : ∀ mon, ∀ f ∈ S, Set.MapsTo f (lWeightSpace C q V mon) (lWeightSpace C q V mon) := by
    intro mon f hf v hv
    rw [SetLike.mem_coe, lWeightSpace_eq_iInf_maxGenEigenspace] at hv ⊢
    simp only [Submodule.mem_iInf] at hv ⊢
    exact fun s i m => End.mapsTo_maxGenEigenspace_of_comm
      (hS _ ⟨_, freePhi_mem_adjoin s i _, rfl⟩ f hf) _ (hv s i m)
  have hpair : ∀ mon (m : ℕ) (k : I × I),
      (qInt q (C.d k.1) • Algebra.lsmul ℂ ℂ V (hMode C q 1 k.1 m),
        qInt q (C.d k.1) * cartanValue C q k.1 mon m) ∈
          blockPairs S hS (lWeightSpace C q V mon) := by
    intro mon m k
    refine Subalgebra.smul_mem (x := (Algebra.lsmul ℂ ℂ V (hMode C q 1 k.1 m), _)) _ ?_ _
    rcases eq_or_ne m 0 with rfl | hm
    · have h0 : cartanValue C q k.1 mon 0 = 0 := by
        induction mon using Finsupp.induction_linear with
        | zero => simp
        | add u u' hu hu' => rw [map_add, Pi.add_apply, hu, hu', add_zero]
        | single x c => simp [cartanValue]
      rw [h0, hMode, dif_pos rfl, map_zero]
      exact zero_mem _
    · refine mem_blockPairs.2 ⟨⟨freeH k.1 ⟨((1 : ℤˣ) : ℤ) * m, by simpa using hm⟩,
        Algebra.subset_adjoin (.inr ⟨(k.1, _), rfl⟩), ?_⟩, lWeightSpace_le_hMode hV.1 hq mon k.1 hm⟩
      simp only [hMode, dif_neg hm]
      rfl
  have hblock : ∀ mon, τ (expCoeff (traceExponent C q r h) n *
      r ((lWeightSpace C q V mon).subtype ∘ₗ p mon)) = (finrank ℂ (lWeightSpace C q V mon) : H) *
        expCoeff (monomialExponent C q h mon) n := fun mon => by
    refine (trace_expCoeff_mul r hτ (hmap mon) (hp mon) Finset.univ _ (hpair mon) n).trans ?_
    congr 1
    refine ComparisonTheorems.QuantumAffine.expCoeff_congr (fun m hm => ?_) n
    rw [← monomialExponent_eq hC hind hgcd hq h mon hm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← Algebra.smul_def, smul_smul, mul_comm (_ * _)]
  calc τ (expCoeff (traceExponent C q r h) n * Θ)
      = τ (expCoeff (traceExponent C q r h) n * (Θ * r 1)) := by rw [map_one, mul_one]
    _ = ∑ mon ∈ hfin.toFinset, (finrank ℂ (lWeightSpace C q V mon) : H) *
          (θ (monomialWeight mon) * expCoeff (monomialExponent C q h mon) n) := by
        rw [hsum, map_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun mon _ => ?_
        rw [hΘ (monomialWeight mon) _ ?_, mul_smul_comm, map_smul, hblock, smul_eq_mul]
        · ring
        · rintro _ ⟨v, rfl⟩
          exact lWeightSpace_le_weightSpace hV mon (p mon v).2
    _ = _ := by
        refine (finsum_eq_sum_of_support_subset _ fun mon hmon => ?_).symm
        refine hfin.mem_toFinset.2 fun h0 => hmon ?_
        dsimp only
        rw [h0, finrank_bot, Nat.cast_zero, zero_mul]

end Published5.QCharacterTrace
