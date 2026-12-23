/-
The small quantum group of a torus inside the divided power quantum group is not factorizable.
-/
import Canon.Lemmas.Hopf.FactorizableFinite
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.QuantumGroup.RestrictedMatrixRep
import Canon.Lemmas.StatementNotions.SmallHopf.TorusFactorizable

/-!
# The subalgebra of the small quantum group for a torus

The subalgebra `u_q` of the divided power quantum group that the `E_i`, the `F_i` and the `K_μ`
generate is infinite-dimensional already for the torus of rank one, where the `K_μ` are infinitely
many group-like elements.  So it has no factorizable R-matrix.

## Main results

* `Supplements.SmallHopf.not_finite_smallSubalgebra`
* `Supplements.SmallHopf.not_isFactorizable_smallSubalgebra`
* `Supplements.SmallHopf.not_finite_of_orderOf_eq_zero`: the quotient at a generic `q`.
-/

open TensorProduct QuantumGroup StatementNotions StatementNotions.SmallHopf

noncomputable section

namespace Supplements.SmallHopf

open ReductiveDatum (torus)

variable (q : ℂˣ)

/-- The torus of rank one acts by unipotent matrices. -/
private theorem exists_unipotentRep :
    ∃ ρ : RestrictedUq (torus ℤ).latticeDatum ℂ q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      ∀ μ : ℤ →+ ℤ, ρ (RestrictedUq.K _ _ _ μ) = !![1, (μ 1 : ℂ); 0, 1] := by
  let φ : Uq (RatFunc ℚ) (genericParameter ℚ) (torus ℤ).latticeDatum →ₐ[RatFunc ℚ]
      Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
    Uq.lift (fun i => i.elim0) (fun i => i.elim0) (fun μ => !![1, (μ 1 : RatFunc ℚ); 0, 1])
      (by simp [Matrix.one_fin_two]) (fun μ ν => by simp [add_comm]) (fun _ i => i.elim0)
      (fun _ i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      fun i => i.elim0
  let N (μ : ℤ →+ ℤ) : Matrix (Fin 2) (Fin 2) (laurentSubalgebra ℤ ℚ) := !![1, (μ 1 : ℤ); 0, 1]
  have hN (μ) : φ (Uq.K _ _ _ μ) =
      (N μ).map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
    rw [Uq.lift_K]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N]
  refine ⟨RestrictedUq.matrixRep _ φ (fun i => i.elim0) (fun i => i.elim0)
    (fun μ => ⟨N μ, (hN μ).symm⟩) ℂ q, fun μ => ?_⟩
  refine (RestrictedUq.matrixRep_one_tmul _ φ _ _ _ ℂ q ⟨_, _⟩ (N μ) (hN μ)).trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N]

/-- **The small quantum group inside the divided power quantum group is infinite-dimensional** for a
torus. -/
theorem not_finite_smallSubalgebra : ¬ Module.Finite ℂ ((torus ℤ).smallSubalgebra q) := fun h => by
  obtain ⟨ρ, hρ⟩ := exists_unipotentRep q
  let g (n : ℤ) : (torus ℤ).smallSubalgebra q :=
    ⟨_, RestrictedUq.K_mem_firstPowers (torus ℤ).latticeDatum ℂ q (n • AddMonoidHom.id ℤ)⟩
  have hg (n : ℤ) : IsGroupLikeElem ℂ (g n) := ⟨(counit_coe _ q _).symm.trans
    (RestrictedUq.counit_K ..), ((torus ℤ).smallSubalgebra q).tensorVal_injective (K := ℂ)
      ((((torus ℤ).smallSubalgebra q).tensorVal_comulOfFractionRing _ _).trans
        (RestrictedUq.comul_K ..))⟩
  have hinj : Function.Injective g := fun m n hmn => by
    have h1 := congrArg (fun x : (torus ℤ).smallSubalgebra q => ρ x 0 1) hmn
    simpa [g, hρ] using h1
  have h1 : {a : (torus ℤ).smallSubalgebra q | IsGroupLikeElem ℂ a}.Finite :=
    (linearIndepOn_isGroupLikeElem (R := ℂ) (A := (torus ℤ).smallSubalgebra q)).finite
  exact Set.infinite_range_of_injective hinj (h1.subset (Set.range_subset_iff.2 hg))

variable {q}

/-- The small quantum group inside the divided power quantum group has no factorizable R-matrix for
a torus. -/
theorem not_isFactorizable_smallSubalgebra
    (R : (torus ℤ).smallSubalgebra q ⊗[ℂ] (torus ℤ).smallSubalgebra q) :
    ¬ Hopf.IsFactorizable ℂ R :=
  fun h => not_finite_smallSubalgebra q (finite_of_isFactorizable h)

/-- At a `q` that is no root of unity the small quantum group of a torus has infinite dimension. -/
theorem not_finite_of_orderOf_eq_zero (hq : orderOf q = 0) :
    ¬ Module.Finite ℂ (SmallHopf (torus ℤ) q) := fun _ => by
  have h1 : Function.Injective fun n : ℤ => K (torus ℤ) q (n • AddMonoidHom.id ℤ) :=
    fun m n hmn => by
      have h2 := congrArg (weightHom (torus ℤ) q 1) hmn
      simp only [weightHom_K, Units.val_inj] at h2
      simpa using injective_zpow_iff_not_isOfFinOrder.2 (orderOf_eq_zero_iff.1 hq) h2
  have h2 : {a : SmallHopf (torus ℤ) q | IsGroupLikeElem ℂ a}.Finite :=
    linearIndepOn_isGroupLikeElem.finite
  exact Set.infinite_range_of_injective h1
    (h2.subset (Set.range_subset_iff.2 fun n => ⟨counit_K _, comul_K _⟩))

end Supplements.SmallHopf
