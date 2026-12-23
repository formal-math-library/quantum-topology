/-
Naturality of periods.
-/
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Manifold.DeRhamPeriods.Comparison

/-!
# Naturality of periods

For a smooth map `f` of pairs `(M, R) → (N, R')`, the pull-back along `f` of the class with the
periods of a form has the periods of the pull-back of the form.

## Main results

* `Manifold.DeRhamPeriods.HasPeriods.map`
* `Manifold.DeRhamPeriods.IsPeriodDetermined.map_periodClass`: the de Rham isomorphism commutes
  with pull-backs.
-/

open Set Finsupp SingularSubdivision AlgebraicTopology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]
  {R : Set M} {R' : Set N} {q : ℕ}

/-- The image of chains carried by `R` is carried by a set receiving `R`. -/
theorem push_mem_chainsIn {φ : C(M, N)} (hφ : MapsTo φ R R') {c : SChain M q}
    (hc : c ∈ chainsIn R q) : push φ q c ∈ chainsIn R' q := by
  classical
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  rintro _ ⟨t, rfl⟩
  exact hφ (hc hσ ⟨t, rfl⟩)

/-- The image of a relative cycle is a relative cycle. -/
theorem IsRelCycle.push {φ : C(M, N)} (hφ : MapsTo φ R R') {z : SChain M q}
    (hz : IsRelCycle R q z) : IsRelCycle R' q (push φ q z) := by
  cases q with
  | zero => exact trivial
  | succ q =>
    show sbdry N q (SingularSubdivision.push φ (q + 1) z) ∈ chainsIn R' q
    rw [← push_sbdry]
    exact push_mem_chainsIn hφ hz

/-- The image of a smooth relative cycle under a smooth map of pairs. -/
theorem push_mem_relCycles {f : M → N} (hf : ContMDiff I J ∞ f) (hfR : MapsTo f R R')
    {z : SChain M q} (hz : z ∈ relCycles I R univ q) :
    push ⟨f, hf.continuous⟩ q z ∈ relCycles J R' univ q := by
  classical
  refine mem_relCycles.2 ⟨⟨fun τ hτ => ?_, fun _ _ => subset_univ _⟩,
    (mem_relCycles.1 hz).2.push (φ := ⟨f, hf.continuous⟩) hfR⟩
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  exact (SmoothSimplex.map hf (⟨σ, (relCycles_le_smoothIn hz).1 hσ⟩ : SmoothSimplex I M q)).2

/-- The integral over the image of a smooth chain is the integral of the pull-back. -/
theorem schainIntegral_push {f : M → N} (hf : ContMDiff I J ∞ f)
    (η : (y : N) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ) {z : SChain M q}
    (hz : z ∈ smoothChains I M q) :
    schainIntegral J η (push ⟨f, hf.continuous⟩ q z) = schainIntegral I (pullback I J f η) z := by
  obtain ⟨d, rfl⟩ := exists_toSChain_eq hz
  clear hz
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [show toSChain (I := I) q (single σ a) = single ⟨σ.1, σ.continuous⟩ a from
      Finsupp.mapDomain_single, push_single, schainIntegral_single (I := I) _ σ.2,
      schainIntegral_single (I := J) η (σ.map hf).2]
    exact congrArg (a • ·) (σ.integral_map hf η)

/-- The images of chains, in the two descriptions of singular chains. -/
theorem singularChainPush_symm (φ : C(M, N)) (z : SChain M q) :
    singularChainPush q φ ((chainEquiv (TopCat.of M) q).symm z) =
      (chainEquiv (TopCat.of N) q).symm (push φ q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [← smul_single_one σ a, map_zsmul, map_zsmul, map_zsmul, map_zsmul, chainEquiv_symm_single,
      push_single, chainEquiv_symm_single, singularChainPush, lmapDomain_apply, mapDomain_single]
    rfl

/-- **Periods are natural in smooth maps of pairs.** -/
theorem HasPeriods.map {f : M → N} (hf : ContMDiff I J ∞ f) (hfR : MapsTo f R R')
    {η : (y : N) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ} {ξ : relativeCohomology ℝ N ℝ R' q}
    (hξ : HasPeriods R' η ξ) :
    HasPeriods R (pullback I J f η)
      (relativeCohomology.map ℝ ℝ q ⟨f, hf.continuous⟩ hfR ξ) := by
  intro z hz
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  rw [relativeCohomology.map_mk]
  refine (relativeCohomology.evalChain_mk (R := ℝ) (A := ℝ) _ _ _).trans ?_
  refine (linearCombination_singularCochainMap_eq (R := ℝ) q ⟨f, hf.continuous⟩ φ.1 _).trans ?_
  rw [singularChainPush_symm, ← schainIntegral_push hf η (relCycles_le_smoothIn hz).1]
  exact (relativeCohomology.evalChain_mk _ _ φ).symm.trans (hξ _ (push_mem_relCycles hf hfR hz))

namespace IsPeriodDetermined

variable [IsManifold I ∞ M] [IsManifold J ∞ N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
  {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}
  {P' : (q : ℕ) → (x : N) → Submodule ℝ (TangentSpace J x [⋀^Fin q]→L[ℝ] ℝ)}

/-- **The de Rham isomorphism commutes with pull-backs.** -/
theorem map_periodClass (h : IsPeriodDetermined P R (univ : Set M))
    (hvan : IntegralVanishesOn P R) (h' : IsPeriodDetermined P' R' (univ : Set N))
    (hvan' : IntegralVanishesOn P' R') {f : M → N} (hf : ContMDiff I J ∞ f)
    (hfR : MapsTo f R R') (η : cocyclesOn P' univ q)
    (hη : pullback I J f η.1 ∈ cocyclesOn P univ q) :
    relativeCohomology.map ℝ ℝ q ⟨f, hf.continuous⟩ hfR (h'.periodClass hvan' q η) =
      h.periodClass hvan q ⟨_, hη⟩ :=
  (h.existsUnique_hasPeriods hvan hη).unique
    ((h'.hasPeriods_periodClass hvan' η).map hf hfR) (h.hasPeriods_periodClass hvan ⟨_, hη⟩)

end IsPeriodDetermined

end Manifold.DeRhamPeriods
