import Canon.Other.Proofs.Lemmas.QuantumGroup.AdjointTilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.E8.Branch
import Canon.Other.Proofs.Lemmas.QuantumGroup.E8.InvariantVector

/-!
# Negligibility for `E₈` at level thirty

At `ord ζ² = 30`, the Coxeter number of `E₈`, the fundamental alcove is `{0}` and no weight lies
inside its upper wall, so the translation argument does not reach the adjoint weight. The
indecomposable tilting module of that weight is negligible as the Weyl module has a line of
invariants; the weights of the long branch follow by tensor products, the three other fundamental
weights are on walls, and every other non-zero dominant weight exceeds a fundamental one.

## Main statements

* `Canon.LusztigSpecialisation.isNegligibleModule_e8_of_notMem_fundamentalAlcove`
-/

noncomputable section

open Finsupp Module

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {e : I ≃ Fin 8}

omit [Fintype I] in
/-- Zero lies in the fundamental alcove of `E₈` at level thirty. -/
lemma IsE8Labelling.zero_mem_fundamentalAlcove (he : D.IsE8Labelling e)
    (hD : D.IsNormalisedSimple) : (0 : I → ℤ) ∈ D.fundamentalAlcove 30 := by
  refine ⟨fun i => by simp [weylVector], fun φ θ hφ hθ => ?_⟩
  have hθ' : θ ∈ D.positiveRoots := by
    unfold IsAlcoveWallRoot at hθ
    split_ifs at hθ
    exacts [hθ.1, hθ.mem_positiveRoots]
  rw [zero_add, hD.2 φ hφ.1]
  have hle := weightPairing_mono (D := D) (x := D.weylVector) (fun i => by simp [weylVector])
    ((he.isHighestRoot hD).2 θ hθ')
  have h29 : D.weightPairing D.weylVector (e8BranchRoot e 0) = 29 := by
    rw [he.weightPairing_eq hD]
    simp [weylVector, Fin.sum_univ_eight, e8BranchCoefficient]
  omega

end CartanDatum

namespace LusztigSpecialisation

universe u

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k]
  [IsAlgClosed k] {ζ : kˣ} {e : I ≃ Fin 8}

/-- The indecomposable tilting module of the adjoint weight of `E₈` is negligible at level
thirty. -/
theorem isNegligibleModule_e8_adjoint [DecidableEq I] (hD : D.IsNormalisedSimple)
    (he : D.IsE8Labelling e)
    (hζ : orderOf (ζ ^ 2) = 30) {T : Type u} [AddCommGroup T] [Module k T]
    [Module (LusztigSpecialisation D ζ) T] [IsScalarTower k (LusztigSpecialisation D ζ) T]
    [FiniteDimensional k T] (hT : IsTypeOne D ζ T)
    (hTn : IsHighestWeightTilting D ζ T (Pi.single (e.symm 7) 1)) :
    IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD.1.1) T := by
  classical
  have hcast : (fun i => ((Pi.single (e.symm 7) 1 : I → ℕ) i : ℤ)) =
      CartanDatum.e8Weight e 7 := by
    funext i
    obtain ⟨m, rfl⟩ := e.symm.surjective i
    simp [Pi.single_apply]
  have hn := he.rootHom_branchRoot_zero.trans hcast.symm
  exact isNegligibleModule_adjointTilting hD.1.1 (he.d_eq_one hD) (he.isHighestRoot hD)
    (fun η => he.eq_zero_or_eq_of_dominant_le) hn
    (fun h => by simpa using congrFun h (e.symm 7))
    (he.weylProduct_weylVector_ne_zero hD hζ)
    (by rw [hcast]; exact he.weylProduct_e8Weight_seven hD hζ)
    (exists_invariantLine_adjoint_e8 hD he hζ hn) (T := FinDimModule.of k _ T) hT hTn

/-- Every indecomposable tilting module with highest weight outside the fundamental alcove of
`E₈` at level thirty is negligible. -/
theorem isNegligibleModule_e8_of_notMem_fundamentalAlcove (hD : D.IsNormalisedSimple)
    (he : ∃ e : I ≃ Fin 8, ∀ i j, D.a i j = CartanMatrix.E₈ (e i) (e j))
    (hζ : orderOf (ζ ^ 2) = 30) {n : I → ℕ}
    (hn : (fun i => (n i : ℤ)) ∉ D.fundamentalAlcove 30) {T : Type u} [AddCommGroup T]
    [Module k T] [Module (LusztigSpecialisation D ζ) T]
    [IsScalarTower k (LusztigSpecialisation D ζ) T] [FiniteDimensional k T]
    (hT : IsTypeOne D ζ T) (hTn : IsHighestWeightTilting D ζ T n) :
    IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD.1.1) T := by
  classical
  obtain ⟨e, he⟩ := he
  replace he : D.IsE8Labelling e := he
  obtain ⟨word, hword⟩ := hD.1.1.exists_isLongestWord
  obtain ⟨s, hs⟩ : ∃ s : kˣ, s ^ D.weightDenominator = ζ := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ζ : k) D.weightDenominator_pos
    exact ⟨Units.mk0 z fun h => ζ.ne_zero (by
      rw [← hz, h, zero_pow D.weightDenominator_pos.ne']), Units.ext (by simpa using hz)⟩
  have hmono : ∀ V : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ V →
      HasCommutingMonodromy D ζ s V word := fun V hV ν =>
    have := finiteDimensional_weylModule (k := k) (ζ := ζ) (n := ν) hD.1.1
    exists_isRMatrixAction_commute_monodromy hD.1.1 hword hs hV (isTypeOne_weylModule D ζ ν)
  have hn0 : n ∉ ({0} : Set (I → ℕ)) := fun h => hn (by
    rw [Set.mem_singleton_iff.1 h]
    exact he.zero_mem_fundamentalAlcove hD)
  refine isNegligibleModule_of_not_mem hD.1.1 hD.symmetriserGcd_eq_one
    (he.weylProduct_weylVector_ne_zero hD hζ) hs hmono {0} (fun m hm => ?_) hn0 hT hTn
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! hc
    exact hm (Set.mem_singleton_iff.2 (funext hc))
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  by_cases hm1 : m = Pi.single (e.symm j) 1
  · subst hm1
    have hcast : (fun i => ((Pi.single (e.symm j) 1 : I → ℕ) i : ℤ)) =
        CartanDatum.e8Weight e j := by
      funext i
      obtain ⟨l, rfl⟩ := e.symm.surjective i
      simp [Pi.single_apply]
    rcases le_or_gt 3 j with hj | hj
    · obtain ⟨r, rfl⟩ : ∃ r : Fin 5, (![7, 6, 5, 4, 3] : Fin 5 → Fin 8) r = j := by
        fin_cases j <;> first | exact absurd hj (by decide) | decide
      exact Or.inr (Or.inr (Or.inr fun T hT hTn => isNegligibleModule_branch hD he hζ
        (fun T hT hTn => isNegligibleModule_e8_adjoint hD he hζ hT hTn) r hT hTn))
    · refine Or.inl ?_
      rw [hcast]
      exact he.weylProduct_e8Weight_eq_zero hD hζ (by revert hj; fin_cases j <;> decide)
  · refine Or.inr (Or.inl ⟨Pi.single (e.symm j) 1, fun h => ?_,
      m - Pi.single (e.symm j) 1, fun h => hm1 ?_, ?_⟩)
    · simpa using congrFun (Set.mem_singleton_iff.1 h) (e.symm j)
    · funext i
      have hi' := congrFun h i
      simp only [Pi.sub_apply, Pi.zero_apply] at hi'
      rcases eq_or_ne i (e.symm j) with rfl | h'
      · simp only [Pi.single_eq_same] at hi' ⊢
        omega
      · simp only [Pi.single_eq_of_ne h'] at hi' ⊢
        omega
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      rcases eq_or_ne i (e.symm j) with rfl | h'
      · simp only [Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne h']

end LusztigSpecialisation

end Canon
