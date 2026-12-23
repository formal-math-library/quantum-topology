/-
The classification of trigonometric solutions by the series of their operators.
-/
import Canon.Lemmas.SharedLemmas.Switch.TrigonometricRMatrix.Extraction
import Canon.Lemmas.SharedLemmas.Switch.TrigonometricRMatrix.Reduction

/-!
# The classification of trigonometric solutions

## Main results

* `LieAlgebra.BelavinDrinfeld.trigonometric_classification_switched`: the classification by Belavin
  and Drinfeld.
-/

noncomputable section

open TensorProduct Module Set LieAlgebra LieAlgebra.BelavinDrinfeld

namespace SharedLemmas.Trigonometric

/-- The additive extension of a triple keeps the sums of coefficients: a relation among the labels
is a multiple of their positive marks, and both sets of labels miss a label. -/
theorem sum_eq_of_maps {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsSimple ℂ g] {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {b : (IsKilling.rootSystem H).Base} {θ : H.root} (hθ : ∀ β, b.height β ≤ b.height θ)
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) {c c' : T.source → ℕ}
    (h : T.Maps (∑ γ, c γ • extendedSimpleRoot b θ hθ γ)
      (∑ γ, c' γ • extendedSimpleRoot b θ hθ γ)) : ∑ γ, c γ = ∑ γ, c' γ := by
  classical
  have hlift : ∀ f : T.source → ℕ, ∃ u : Option b.support → ℤ, (∀ o, 0 ≤ u o) ∧
      (∀ o ∉ T.source, u o = 0) ∧ ∑ o, u o = ∑ γ, (f γ : ℤ) ∧
        ∑ γ, f γ • extendedSimpleRoot b θ hθ γ = labelSum b θ u := fun f ↦ by
    let u : Option b.support → ℤ := fun o ↦ if h : o ∈ T.source then f ⟨o, h⟩ else 0
    have h0 : ∀ o ∉ T.source, u o = 0 := fun o ho ↦ dif_neg ho
    have h1 : ∀ γ : T.source, u γ = f γ := fun γ ↦ dif_pos γ.2
    refine ⟨u, fun o ↦ ?_, h0, ?_, ?_⟩
    · dsimp only [u]
      split_ifs <;> positivity
    · simpa [h1] using T.sum_source h0 fun _ ↦ (1 : ℤ)
    · simp [labelSum_def (hθ := hθ), T.sum_source h0, h1]
  obtain ⟨u, hu, hu0, hsum, hls⟩ := hlift c
  obtain ⟨v, hv, hv0, hsum', hls'⟩ := hlift c'
  rw [hls, hls'] at h
  have h1 := eq_of_mapsPow hθ (T := T) (k := 1) (c := u) (by simpa using hu0) ⟨_, rfl, h⟩
  obtain ⟨a, ha, -, hw⟩ := exists_eq_mul_of_labelSum_eq_zero hθ (c := T.pushCoeff u + -v)
    (by rw [labelSum_add, labelSum_neg, h1]; exact add_neg_cancel _)
  set k := (T.pushCoeff u + -v) none
  obtain ⟨o₁, ho₁⟩ := T.exists_notMem_source
  obtain ⟨o₂, ho₂⟩ := T.exists_notMem_target
  have hu' : ∀ o, 0 ≤ T.pushCoeff u o := fun o ↦ by
    unfold BelavinDrinfeldTriple.pushCoeff
    split_ifs
    exacts [hu _, le_rfl]
  have hk : k = 0 := by
    refine le_antisymm (nonpos_of_mul_nonpos_left ((hw o₂).symm.trans_le ?_) (ha o₂))
      (nonneg_of_mul_nonneg_left ((hw o₁).symm.trans_ge ?_) (ha o₁))
    · simpa [T.pushCoeff_of_notMem u ho₂] using hv o₂
    · simpa [hv0 o₁ ho₁] using hu' o₁
  have h2 : ∑ o, T.pushCoeff u o = ∑ o, v o := Finset.sum_congr rfl fun o _ ↦
    sub_eq_zero.1 ((sub_eq_add_neg _ _).trans ((hw o).trans (by rw [hk, zero_mul])))
  rw [T.sum_pushCoeff_eq hu0, hsum, hsum'] at h2
  exact_mod_cast h2

end SharedLemmas.Trigonometric

namespace LieAlgebra.BelavinDrinfeld

open SharedLemmas.Trigonometric

/-- The classification by Belavin and Drinfeld of trigonometric solutions.

Route: the operator of the tensor of a triple is the series of a family of operators on a periodic
grading (`tensorOperator_trigonometricRMatrix`), and such a series solves the Yang–Baxter equation
exactly when the family satisfies the loop equations (`isSolution_of_isLoopCayley`,
`isLoopCayley_of_isSolution`).  Conversely the normal form of a solution with a cyclic group of
poles, moved by its monodromy, is such a series (`exists_isLoopCayley_of_isTrigonometric`).  The
Cartan subalgebra, the levels of the roots and the triple of the family are
`IsLoopCayley.exists_framed`, `IsLevelFrame.exists_standard` and `IsLevelFrame.exists_triple`, and
the family is then the one of the triple up to the degrees (`exists_regrading`).  Departure: the
solutions are compared through the operators degree by degree, not through subalgebras of the loop
algebra. -/
theorem trigonometric_classification_switched {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] (B : LinearMap.BilinForm ℂ g) (hB : B.Nondegenerate)
    (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant g) (H : LieSubalgebra ℂ g)
    [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base) (θ : H.root)
    (hθ : ∀ β : H.root, b.height β ≤ b.height θ) (E F : Option b.support → g)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1) :
    (∀ e : Dual ℂ H → g, IsNormalisedRootVectors B H e →
      (∑ j ∈ Finset.range ((b.height θ).toNat + 1),
          coxeterCasimir B b e ((b.height θ).toNat + 1) (j : ZMod ((b.height θ).toNat + 1)) =
        casimirTensor B) ∧
      coxeterCasimir B b e ((b.height θ).toNat + 1) 0 =
        TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) (cartanCasimir B H)) ∧
    (∀ T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ),
      (∃ o, o ∉ T.source) ∧
      LinearIndependent ℂ (fun γ : T.source => extendedSimpleRoot b θ hθ γ) ∧
      (∀ x, IsSourceRoot hθ T.source x →
        ∃ β : H.root, T.Maps x ((IsKilling.rootSystem H).root β)) ∧
      (∀ c c' : T.source → ℕ, IsSourceRoot hθ T.source (∑ γ, c γ • extendedSimpleRoot b θ hθ γ) →
        T.Maps (∑ γ, c γ • extendedSimpleRoot b θ hθ γ) (∑ γ, c' γ • extendedSimpleRoot b θ hθ γ) →
        ∑ γ, c γ = ∑ γ, c' γ) ∧
      ∃! ϑ, IsTripleIsomorphism T E F ϑ) ∧
    (∀ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (e e' : Dual ℂ H → g) ϑ (r₀ : H ⊗[ℂ] H), IsNormalisedRootVectors B H e →
      IsNormalisedRootVectors B H e' → IsTripleIsomorphism T E F ϑ →
      trigonometricRMatrix T e ϑ r₀ = trigonometricRMatrix T e' ϑ r₀) ∧
    (∀ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (e : Dual ℂ H → g) ϑ (r₀ : H ⊗[ℂ] H), IsNormalisedRootVectors B H e →
      IsTripleIsomorphism T E F ϑ → IsCompatibleCartanPart T r₀ →
      IsDifferenceYangBaxterSolution (trigonometricRMatrix T e ϑ r₀) univ ∧
        IsNondegenerateOn (trigonometricRMatrix T e ϑ r₀) univ ∧
        IsTrigonometric (trigonometricRMatrix T e ϑ r₀)) ∧
    ∀ r : ℂ → g ⊗[ℂ] g, IsDifferenceYangBaxterSolution r univ → IsNondegenerateOn r univ →
      IsTrigonometric r →
      (∀ (p : ℂ) (A : g ≃ₗ⁅ℂ⁆ g), poleSet r = AddSubgroup.zmultiples p →
        ((fun u => r (u + p)) =ᶠ[Filter.codiscrete ℂ]
          fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u)) →
        ∃ φ : ℂ → g ≃ₗ⁅ℂ⁆ g, (∀ x, φ 0 x = x) ∧
          (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (φ u x)) ∧ φ 1 = A) →
      ∃ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (e : Dual ℂ H → g) (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
          rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H),
        IsNormalisedRootVectors B H e ∧ IsTripleIsomorphism T E F ϑ ∧
          IsCompatibleCartanPart T r₀ ∧
          IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀) := by
  refine ⟨fun e he ↦ ?_, fun T ↦ ?_, fun T e e' ϑ r₀ he he' _ ↦
    trigonometricRMatrix_eq_of_isNormalisedRootVectors T he he' ϑ r₀,
    fun T e ϑ r₀ he hϑ hr₀ ↦ ?_, fun r hr hnd htrig hmon ↦ ?_⟩
  · obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
    exact ⟨sum_range_coxeterCasimir hc hBκ he _, coxeterCasimir_zero hθ⟩
  · have h := existsUnique_isTripleIsomorphism hθ hEF hB hB_symm hB_inv T
    exact ⟨T.exists_notMem_source, linearIndependent_extendedSimpleRoot hθ T.exists_notMem_source,
      fun _ hx ↦ h.choose_spec.1.exists_maps hEF hx, fun _ _ _ ↦ sum_eq_of_maps hθ T, h⟩
  · have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
    exact isSolution_of_isLoopCayley
      (isLoopCayley_tripleOperator hθ he hEF hϑ hB hB_symm hB_inv hr₀) hB hB_symm hB_inv
      (tensorOperator_trigonometricRMatrix hθ he hEF hϑ hB hB_symm hB_inv hr₀)
  · obtain ⟨N, V, G, A, r', hG, hA0, hAd, hAN, hfix, hr', h⟩ :=
      exists_isLoopCayley_of_isTrigonometric hr hnd htrig hmon
    obtain ⟨T, e, ϑ, r₀, he, hϑ, hr₀, h'⟩ :=
      exists_isHolomorphicallyEquivalent_trigonometricRMatrix hB hB_symm hB_inv hθ hEF hG A hA0 hAd
        hAN hfix hr'
    have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
    exact ⟨T, e, ϑ, r₀, he, hϑ, hr₀, h.trans h' (isSolution_of_isLoopCayley hG
      (IsKilling.killingForm_nondegenerate ℂ g) ⟨LieModule.traceForm_comm ℂ g g⟩
      (LieModule.traceForm_lieInvariant ℂ g g) hr').1.1⟩

end LieAlgebra.BelavinDrinfeld

end
