import Canon.Lemmas.KZAssociator.Eval
import Canon.Lemmas.KashiwaraVergne.AssociatorKZ
import Canon.Lemmas.StatementNotions.WFoam.AssociatorDufloThree
import Canon.Lemmas.StatementNotions.WFoam.CompatibleCriterion
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# A horizontal chord associator without a compatible expansion

Theorem 4.27 (1) of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, says
that every homomorphic expansion `Zᵘ` of knotted trivalent graphs with a horizontal chord
associator and the prescribed noose value has a compatible expansion of the orientable w-tangled
foams. For the expansions that commute with all the operations of Definition 4.20, the wenjugation
of every element included, this fails: their Duflo functions are even, while the solutions of the
associator equation for the Knizhnik–Zamolodchikov associator over `ℂ` have Duflo functions with a
term in `s ^ 3`, a multiple of `ζ(3)`.

## Main results

* `StatementNotions.WFoam.exists_coeff_three_ne_zero`: a horizontal chord associator all of whose
  solutions have non-even Duflo functions.
* `StatementNotions.WFoam.exists_associator_without_compatible_expansion`: for it no group-like,
  v-small expansion commuting with all the operations is compatible with `Zᵘ`.
-/

open GradedCompletion (component)
open FreeAlgebra (gradedPart)
open KV KV.Ass WFoamB

namespace StatementNotions.WFoam

/-- For a horizontal chord associator whose value at the infinitesimal braids is `Ψ^{1,2,3}`,
three times the coefficient of `s ^ 3` of the Duflo function of every solution of the associator
equation is the coefficient of `y y x` in `Ψ`. -/
theorem three_mul_coeff_three_of_isAssociatorSolution {K : Type*} [Field K] [CharZero K]
    {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ) {Ψ : Ass K (Fin 2)}
    (hΨ : IsDrinfeldAssociator Ψ)
    (hΦ : opEval Φ ![tupleDer (infBraid K 3 0 1), tupleDer (infBraid K 3 0 2),
        tupleDer (infBraid K 3 1 2)] = assocAut Ψ 0 1 2)
    {u : tder K 2} (hu : IsSolution u) (hua : IsAssociatorSolution Φ u) {a : PowerSeries K}
    (ha : IsDufloFunction u a) : 3 * PowerSeries.coeff 3 a = coeff [1, 1, 0] Ψ := by
  obtain ⟨ψ, hψ, hψT, h2, hsp, hj, hπ, hinv, hpent⟩ := exists_tder_assocAut hΨ
  obtain ⟨v, hv, h1, hpv⟩ := exists_pentagonSolution_eq hψ h2 hsp hπ hpent
  have hkv := tanExp_apply_add_eq_ch hv h1 (by
    rw [hpv]
    exact tanExp_apply_of_tupleDer_eq_zero ψ hsp)
  obtain ⟨b, hb⟩ := exists_isDufloFunction (u := ⟨v, hv⟩) hψ hpv hj hkv
  have hva : IsAssociatorSolution Φ ⟨v, hv⟩ := by
    refine (hA.isAssociatorSolution_iff_pentagonSolution ⟨v, hv⟩).2 ?_
    rw [hΦ, ← hψT]
    exact (left_inv_eq_right_inv (pentagonSolution_swap_mul v hpv) hinv).symm
  have hvs : IsSolution (⟨v, hv⟩ : tder K 2) := ⟨hkv, b, hb⟩
  obtain rfl := eq_of_isDufloFunction_of_isAssociatorSolution (v := ⟨v, hv⟩) hu hvs hua hva ha hb
  exact three_mul_coeff_three_of_isDufloFunction hΨ (u := ⟨v, hv⟩) h1 (hpv.trans hψT) hkv hb

/-- The coefficient of `x x y` in the Knizhnik–Zamolodchikov series is `-ζ(3)`. -/
theorem coeff_xxy_phi : coeff [0, 0, 1] (KZ.phi : Ass ℂ (Fin 2)) = -riemannZeta 3 := by
  rw [coeff_eq_repr_component, KZAssociator.phi_eq_kzPhi]
  simp only [List.length_cons, List.length_nil]
  rw [KZAssociator.component_three_kzPhi, KZAssociator.li3_one]
  have hb : ∀ i j l : Fin 2, (FreeAlgebra.ι ℂ i * (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ l) :
      FreeAlgebra ℂ (Fin 2)) =
        FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.ofList [i, j, l]) := fun i j l => by
    simp [FreeAlgebra.basisFreeMonoid_apply]
  classical
  have hv : ∀ i j l : Fin 2, (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
      (FreeAlgebra.ι ℂ i * (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ l))
        (FreeMonoid.ofList [0, 0, 1]) = if i = 0 ∧ j = 0 ∧ l = 1 then 1 else 0 := fun i j l => by
    rw [hb, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr (FreeMonoid.ofList.injective.eq_iff.trans (by simp)) rfl rfl
  simp only [KZAssociator.letter, mul_sub, sub_mul, mul_assoc, map_smul, map_add, map_sub,
    Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, hv]
  simp

/-- Some horizontal chord associator over `ℂ` has, in every solution of the associator equation,
a Duflo function with a term in `s ^ 3`, so none of them is even. -/
theorem exists_coeff_three_ne_zero :
    ∃ Φ : Ass ℂ (Fin 3), IsHorizontalChordAssociator Φ ∧
      ∀ (u : tder ℂ 2) (a : PowerSeries ℂ), IsSolution u → IsAssociatorSolution Φ u →
        IsDufloFunction u a → PowerSeries.coeff 3 a ≠ 0 := by
  obtain ⟨Ψ, hΨ, hne⟩ : ∃ Ψ : Ass ℂ (Fin 2), IsDrinfeldAssociator Ψ ∧
      coeff [1, 1, 0] Ψ ≠ 0 := by
    refine ⟨_, isDrinfeldAssociator_subst_phi, ?_⟩
    have e : (![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 1,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 0] : Fin 2 → Ass ℂ (Fin 2)) =
          fun k => (![![0, (2 * (Real.pi : ℂ) * Complex.I)⁻¹],
            ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹, 0]] : Fin 2 → Fin 2 → ℂ) k 0 • gen 0 +
          (![![0, (2 * (Real.pi : ℂ) * Complex.I)⁻¹],
            ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹, 0]] : Fin 2 → Fin 2 → ℂ) k 1 • gen 1 := by
      funext k
      fin_cases k <;> simp
    rw [e, Ass.coeff_triple_subst_linear]
    simp [Fin.sum_univ_two, coeff_xxy_phi, Real.pi_ne_zero, Complex.I_ne_zero,
      riemannZeta_ne_zero_of_one_lt_re (s := 3) (by norm_num)]
  refine ⟨subst ![gen 0, gen 2] Ψ, IsHorizontalChordAssociator.of_subst hΨ,
    fun u a hu hua ha h0 => hne ?_⟩
  rw [← three_mul_coeff_three_of_isAssociatorSolution (IsHorizontalChordAssociator.of_subst hΨ) hΨ
    ?_ hu hua ha, h0, mul_zero]
  have hb : ∀ y, coeff [] ((![gen 0, gen 2] : Fin 2 → Ass ℂ (Fin 3)) y) = 0 := fun y => by
    fin_cases y <;> simp [coeff_gen]
  rw [Ass.opEval_subst _ hb (fun y => by fin_cases y <;> exact raisesDegree_tupleDer _), assocAut]
  congr 1
  funext y
  fin_cases y <;> simp [opEval_gen]

/-- Some horizontal chord associator over `ℂ` is that of no `Zᵘ` as in Theorem 4.27 that has a
compatible group-like, v-small expansion commuting with all the operations. -/
theorem exists_associator_without_compatible_expansion :
    ∃ Φ : Ass ℂ (Fin 3), IsHorizontalChordAssociator Φ ∧
      ∀ Zu : ∀ α : sKTGSig.1, sKTG.Obj α → (Au ℂ).Obj α, IsHomomorphicExpansionU ℂ Zu →
        IsHorizontalSeries ℂ (Zu (Sigma.fst (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)
          (Sigma.snd (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)) Φ →
        IsNooseValue ℂ Zu →
        ¬ ∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace ℂ true α m,
          IsHomomorphicExpansionO ℂ Z ∧ (∀ α x, ArrowSpace.IsGroupLike ℂ true (Z α x)) ∧
            ArrowSpace.IsVSmall ℂ true Z ∧ IsCompatible ℂ Zu Z := by
  obtain ⟨Φ, hA, h⟩ := exists_coeff_three_ne_zero
  refine ⟨Φ, hA, fun Zu hZu hΦ hn hZ => ?_⟩
  obtain ⟨u, hu, -, hua, -⟩ := exists_normalised_isSolution hA
  obtain ⟨a, ha⟩ := hu.2
  have he := congrArg (PowerSeries.coeff 3)
    ((exists_isHomomorphicExpansionO_isCompatible_iff hZu hA hΦ hn).1 hZ u a hu hua ha)
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale] at he
  exact h u a hu hua ha (by linear_combination (-1 / 2 : ℂ) * he)

end StatementNotions.WFoam
