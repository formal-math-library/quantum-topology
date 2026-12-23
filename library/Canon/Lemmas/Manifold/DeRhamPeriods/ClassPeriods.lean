/-
Periods over cycles of class `C¹`.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Boundary
import Canon.Lemmas.Manifold.DeRhamPeriods.ClassStokes

/-!
# Periods over cycles of class `C¹`

A relative cycle of class `C¹` is a smooth one up to the boundary of a chain of class `C¹` and a
chain in `R`.  So by Stokes' formula the class with the periods of a closed form has on it the
integral of the form, as soon as the form integrates to zero over the chains in `R`.  For a part
`R` of the boundary the forms which vanish on the vectors tangent to `R` do so.

## Main results

* `Manifold.DeRhamPeriods.HasPeriods.formIntegral_eq`
* `Manifold.DeRhamPeriods.formIntegral_eq_zero_of_tangentialZero`
-/

open Set Finsupp SingularSubdivision AlgebraicTopology MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

/-- A relative class has the same value on relative cycles which differ by a boundary and a chain
in the subset. -/
theorem evalChain_eq_of_eq_add {X : Type u} [TopologicalSpace X] {R : Set X} {q : ℕ}
    {z a r : SChain X q} {w : SChain X (q + 1)} (hr : r ∈ chainsIn R q)
    (e : z = a + sbdry X q w + r)
    (hz : ((chainEquiv (TopCat.of X) q).symm z : singularChain X q) ∈ relativeCycles X R q)
    (ha : ((chainEquiv (TopCat.of X) q).symm a : singularChain X q) ∈ relativeCycles X R q)
    (ξ : relativeCohomology ℝ X ℝ R q) :
    relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of X) q).symm z) hz ξ =
      relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of X) q).symm a) ha ξ := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨hφc, hφd⟩ := mem_relativeCocycles_iff.1 hφ
  refine (relativeCohomology.evalChain_mk _ _ ⟨φ, hφ⟩).trans
    (Eq.trans ?_ (relativeCohomology.evalChain_mk _ _ ⟨φ, hφ⟩).symm)
  have hB : (chainEquiv (TopCat.of X) q).symm (sbdry X q w) = (singularChainBoundary X (q + 1)
      ((chainEquiv (TopCat.of X) (q + 1)).symm w) : singularChain X q) := by
    refine (chainEquiv (TopCat.of X) q).injective ?_
    rw [chainEquiv_singularChainBoundary, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  have h0 : Finsupp.linearCombination ℤ φ
      ((chainEquiv (TopCat.of X) q).symm (sbdry X q w)) = 0 := by
    have e₁ := linearCombination_singularCoboundaryTo (R := ℝ) (A := ℝ) (n := q + 1) (η := φ)
      ((chainEquiv (TopCat.of X) (q + 1)).symm w)
    rw [show singularCoboundaryTo ℝ X ℝ (q + 1) φ = singularCoboundary ℝ X ℝ q φ from rfl,
      hφd] at e₁
    rw [hB, ← e₁]
    simp
  have hr' : (chainEquiv (TopCat.of X) q).symm r ∈ singularChainsIn X R q :=
    mem_singularChainsIn_iff_chainsIn.2 (by rwa [LinearEquiv.apply_symm_apply])
  rw [e, map_add, map_add, map_add, map_add, h0,
    linearCombination_eq_zero_of_mem_relativeCochains hφc hr', add_zero, add_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {R : Set M} {q : ℕ}
  {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}

/-- **The periods over cycles of class `C¹`.**  The class with the periods of a closed form has on
a relative cycle of class `C¹` the integral of the form. -/
theorem HasPeriods.formIntegral_eq {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    {ξ : relativeCohomology ℝ M ℝ R q} (hξ : HasPeriods R η ξ) (hη : η ∈ cocyclesOn P univ q)
    (hR : ∀ r ∈ chainsIn R q, formIntegral I η r = 0)
    (hs : CanSmooth I R (fun j => smoothMapsOfClass I M 1 j) (univ : Set M)) {z : SChain M q}
    (hzc : z ∈ supported ℤ ℤ (smoothMapsOfClass I M 1 q))
    (hz : ((chainEquiv (TopCat.of M) q).symm z : singularChain M q) ∈ relativeCycles M R q) :
    relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of M) q).symm z) hz ξ =
      formIntegral I η z := by
  have hzR : IsRelCycle R q z := by
    have h := mem_relativeCycles_iff_isRelCycle.1 hz
    rwa [show chainEquiv (TopCat.of M) q ((chainEquiv (TopCat.of M) q).symm z) = z from
      (chainEquiv (TopCat.of M) q).apply_symm_apply z] at h
  obtain ⟨a, ha, w, hw, r, hr, -, e⟩ :=
    hs.exists_relCycle_eq_add (isAffineStable_smoothMapsOfClass I M 1) hzR hzc
  have hηs : IsSmoothForm I η :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hη.1 x trivial).1
  have hd : formIntegral I η (sbdry M q w) = 0 := by
    rw [← formIntegral_extDeriv hηs hw,
      show extDeriv I η = 0 from funext fun x => hη.2 x trivial]
    simp [formIntegral, linearCombination_apply]
  rw [evalChain_eq_of_eq_add hr e hz (symm_mem_relativeCycles ha), hξ a ha, e, map_add, map_add,
    hd, hR r hr, formIntegral_eq_schainIntegral η (mem_relCycles.1 ha).1.1, add_zero, add_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] in
/-- Forms which vanish on the vectors tangent to a part of the boundary integrate to zero over
all chains in it. -/
theorem formIntegral_eq_zero_of_tangentialZero {n : ℕ} [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    (hRb : R ⊆ (𝓡∂ n).boundary M) {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ∀ x, η x ∈ tangentialZero R q x) {c : SChain M q} (hc : c ∈ chainsIn R q) :
    formIntegral (𝓡∂ n) η c = 0 := by
  rw [formIntegral, linearCombination_apply]
  refine Finset.sum_eq_zero fun σ hσ => smul_eq_zero_of_right _
    (setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_)
  have hmem : ∀ y, readAffine σ y ∈ R := fun y => by
    unfold readAffine
    split_ifs
    · exact hc hσ ⟨_, rfl⟩
    · exact hc hσ ⟨_, rfl⟩
  exact hη _ (hmem x) _ fun j => mfderivWithin_affine_apply_zero hRb hmem hx _

end Manifold.DeRhamPeriods
