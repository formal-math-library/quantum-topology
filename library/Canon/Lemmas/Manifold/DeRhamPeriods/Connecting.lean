/-
Periods on a subspace and the connecting homomorphism.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Naturality
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.SingularHomology.HomotopyBoundary

/-!
# Periods on a subspace and the connecting homomorphism

A class in the cohomology of a subspace `S` of a manifold relative to a part `T` of it has the
periods of a form within `S` when its value on a relative cycle whose image is smooth is the
integral of the form over the image.  Restrictions of classes with periods have periods within.
By Stokes' formula the connecting homomorphism of the triple sends a class with the periods of `μ`
within `S` to one with the periods of `dμ`.

## Main definitions

* `Manifold.DeRhamPeriods.HasPeriodsWithin S T η c`

## Main results

* `Manifold.DeRhamPeriods.HasPeriods.restrict`
* `Manifold.DeRhamPeriods.HasPeriodsWithin.map`
* `Manifold.DeRhamPeriods.HasPeriodsWithin.connecting`
-/

open Set Finsupp SingularSubdivision AlgebraicTopology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

/-- The inclusion of a subset as a continuous map. -/
abbrev inclusion {X : Type u} [TopologicalSpace X] (S : Set X) : C(↥S, X) :=
  (ContinuousMap.id X).restrict S

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
  {q : ℕ}

/-- The class `c` on `S` relative to `T` has the periods of `η` within `S`: its value on a relative
cycle with smooth image is the integral of `η` over the image. -/
def HasPeriodsWithin (S : Set M) (T : Set ↥S)
    (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (c : relativeCohomology ℝ ↥S ℝ T q) :
    Prop :=
  ∀ (z : SChain ↥S q)
    (hz : ((chainEquiv (TopCat.of ↥S) q).symm z : singularChain ↥S q) ∈ relativeCycles ↥S T q),
    push (inclusion S) q z ∈ smoothChains I M q →
      relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of ↥S) q).symm z) hz c =
        schainIntegral I η (push (inclusion S) q z)

/-- A chain in the two descriptions is a relative cycle in both. -/
theorem symm_mem_relativeCycles_iff {X : Type u} [TopologicalSpace X] {T : Set X} {z : SChain X q} :
    ((chainEquiv (TopCat.of X) q).symm z : singularChain X q) ∈ relativeCycles X T q ↔
      IsRelCycle T q z := by
  rw [mem_relativeCycles_iff_isRelCycle]
  exact iff_of_eq (congrArg (IsRelCycle T q) ((chainEquiv (TopCat.of X) q).apply_symm_apply z))

/-- **The restriction of a class with periods has the periods within.** -/
theorem HasPeriods.restrict {R : Set M} {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    {ξ : relativeCohomology ℝ M ℝ R q} (hξ : HasPeriods R η ξ) (S : Set M) {T : Set ↥S}
    (hT : MapsTo (inclusion S) T R) :
    HasPeriodsWithin S T η (relativeCohomology.map ℝ ℝ q (inclusion S) hT ξ) := by
  intro z hz hsm
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  rw [relativeCohomology.map_mk]
  refine (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ _).trans ?_
  refine (linearCombination_singularCochainMap_eq (R := ℝ) q (inclusion S) φ.1 _).trans ?_
  rw [singularChainPush_symm]
  exact (relativeCohomology.evalChain_mk _ _ φ).symm.trans (hξ _ (mem_relCycles.2
    ⟨⟨hsm, fun _ _ => subset_univ _⟩, (symm_mem_relativeCycles_iff.1 hz).push hT⟩))

/-- **Periods within are natural in smooth maps.** -/
theorem HasPeriodsWithin.map {f : M → N} (hf : ContMDiff I J ∞ f) {S : Set M} {T : Set ↥S}
    {S' : Set N} {T' : Set ↥S'} {g : C(↥S, ↥S')} (hg : ∀ x, (g x : N) = f x)
    (hgT : MapsTo g T T') {η : (y : N) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ}
    {c : relativeCohomology ℝ ↥S' ℝ T' q} (hc : HasPeriodsWithin S' T' η c) :
    HasPeriodsWithin S T (pullback I J f η) (relativeCohomology.map ℝ ℝ q g hgT c) := by
  intro z hz hsm
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk]
  refine (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ _).trans ?_
  refine (linearCombination_singularCochainMap_eq (R := ℝ) q g φ.1 _).trans ?_
  have he : push (inclusion S') q (push g q z) =
      push ⟨f, hf.continuous⟩ q (push (inclusion S) q z) := by
    rw [push_push, push_push]
    exact congrArg (fun φ : C(↥S, N) => push φ q z) (ContinuousMap.ext hg)
  have hsm' : push (inclusion S') q (push g q z) ∈ smoothChains J N q := by
    classical
    rw [he]
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    exact (SmoothSimplex.map hf (⟨σ, hsm hσ⟩ : SmoothSimplex I M q)).2
  rw [singularChainPush_symm, ← schainIntegral_push hf η hsm, ← he]
  exact (relativeCohomology.evalChain_mk _ _ φ).symm.trans
    (hc _ (symm_mem_relativeCycles_iff.2 ((symm_mem_relativeCycles_iff.1 hz).push hgT)) hsm')

/-- **The connecting homomorphism is Stokes' formula**: the class with the periods of `μ` within
`S` goes to a class with the periods of `dμ`. -/
theorem HasPeriodsWithin.connecting [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M]
    {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}
    {S : Set M} {T : Set ↥S} {μ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hμ : μ ∈ smoothFormsOn P univ q) {c : relativeCohomology ℝ ↥S ℝ T q}
    (hc : HasPeriodsWithin S T μ c) :
    HasPeriods S (extDeriv I μ) (relativeCohomology.connecting ℝ ℝ S T q c) := by
  intro z hz
  obtain ⟨hzs, hzS⟩ := mem_relCycles.1 hz
  obtain ⟨d, hd⟩ := exists_push_val_eq (S := S) hzS
  have hd' : push (inclusion S) q d = sbdry M q z := hd
  have hdT : IsRelCycle T q d := by
    cases q with
    | zero => exact trivial
    | succ q =>
      have h0 : sbdry ↥S q d = 0 := push_injective (φ := inclusion S) Subtype.val_injective (by
        rw [push_sbdry, hd', sbdry_sbdry, map_zero])
      show sbdry ↥S q d ∈ chainsIn T q
      rw [h0]
      exact Submodule.zero_mem _
  have hds : push (inclusion S) q d ∈ smoothChains I M q := hd' ▸ sbdry_mem_smoothChains hzs.1
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.connecting_mk, schainIntegral_extDeriv isOpen_univ hμ hzs.1 hzs.2, ← hd',
    ← hc d (symm_mem_relativeCycles_iff.2 hdT) hds]
  refine (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ _).trans
    (Eq.trans ?_ (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ ψ).symm)
  set ι := inclusion S
  set φ := singularCochainExtend ℝ ℝ q ι ψ.1
  have hb : singularChainBoundary M (q + 1) ((chainEquiv (TopCat.of M) (q + 1)).symm z) =
      singularChainPush q ι ((chainEquiv (TopCat.of ↥S) q).symm d) := by
    rw [singularChainPush_symm, hd']
    refine (chainEquiv (TopCat.of M) q).injective ?_
    rw [chainEquiv_singularChainBoundary, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  show Finsupp.linearCombination ℤ (singularCoboundary ℝ M ℝ q φ)
    ((chainEquiv (TopCat.of M) (q + 1)).symm z) = _
  refine (linearCombination_singularCoboundaryTo (R := ℝ) (A := ℝ) (n := q + 1) (η := φ) _).trans ?_
  rw [hb, ← linearCombination_singularCochainMap_eq (R := ℝ) q ι φ,
    singularCochainMap_singularCochainExtend q ι Subtype.val_injective]

end Manifold.DeRhamPeriods
