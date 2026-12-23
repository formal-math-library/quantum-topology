/-
The dimension of the de Rham cohomology of a manifold without boundary.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Comparison
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.ClosedManifold
import Canon.Lemmas.RelativeCohomology.ForgetEmpty
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.RealFinite
import Canon.Lemmas.SingularHomology.CharZeroRank
import Canon.Manifold.DeRham

/-!
# Betti numbers of manifolds without boundary

The de Rham cohomology of a σ-compact manifold without boundary, which need not be compact, is its
real singular cohomology.  So its dimension is a Betti number, and it is finite if the integral
homology is finitely generated.

## Main results

* `Manifold.DeRhamPeriods.nonempty_deRhamCohomology_equiv`: the isomorphism.
* `Manifold.DeRhamPeriods.finrank_deRhamCohomology`: the dimension.
* `Manifold.DeRhamPeriods.finiteDimensional_deRhamCohomology`: it is finite.
-/

open Set AlgebraicTopology CategoryTheory Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology
open FurtherNotions.WeightFiltration (isPeriodDetermined_of_retract isPeriodDetermined_manifold
  mem_cocyclesOn_unrestricted)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- A manifold without boundary over any model is determined by periods. -/
theorem isPeriodDetermined_boundaryless :
    IsPeriodDetermined (I := I) unrestricted (∅ : Set M) univ := by
  obtain ⟨M', _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_euclideanSpace I rfl ∞ M
  have : T2Space M' := Φ.toHomeomorph.t2Space
  have : SigmaCompactSpace M' := Φ.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  exact isPeriodDetermined_of_retract Φ.contMDiff Φ.symm.contMDiff Φ.symm_apply_apply
    (fun _ _ => rfl) isPeriodDetermined_manifold

/-- **The de Rham theorem** for manifolds without boundary. -/
theorem nonempty_deRhamCohomology_equiv (q : ℕ) :
    Nonempty (deRhamCohomology I M q ≃ₗ[ℝ] relativeCohomology ℝ M ℝ ∅ q) := by
  have h := isPeriodDetermined_boundaryless I M
  have hvan : IntegralVanishesOn (I := I) unrestricted (∅ : Set M) := fun k U _ η _ c hc => by
    have hc0 : c = 0 := Finsupp.support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem
      fun σ hσ => (hc.2 hσ ⟨stdSimplex.vertex 0, rfl⟩).2
    rw [hc0, map_zero]
  let u : LinearMap.ker (extDerivLinear I M q) →ₗ[ℝ] cocyclesOn (I := I) unrestricted univ q :=
    ((smoothForms I M q).subtype ∘ₗ (LinearMap.ker (extDerivLinear I M q)).subtype).codRestrict _
      fun η => mem_cocyclesOn_unrestricted.2 ⟨η.1.2, LinearMap.mem_ker.1 η.2⟩
  have hu : Function.Surjective u := fun η =>
    ⟨⟨⟨η, (mem_cocyclesOn_unrestricted.1 η.2).1⟩, (mem_cocyclesOn_unrestricted.1 η.2).2⟩, rfl⟩
  have hker : (exactForms I M q).comap ((smoothForms I M q).subtype ∘ₗ
      (LinearMap.ker (extDerivLinear I M q)).subtype) =
        LinearMap.ker (h.periodClass hvan q ∘ₗ u) := by
    rw [LinearMap.ker_comp, h.ker_periodClass hvan]
    ext η
    refine ⟨fun hη => mem_coboundariesOn_of_mem_exactForms hη univ, fun hη => ?_⟩
    cases q with
    | zero => exact (Submodule.mem_bot ℝ).2 (funext fun x => hη x (mem_univ x))
    | succ q =>
      obtain ⟨α, hα, hαd⟩ := hη
      exact ⟨⟨α, isSmoothForm_of_forall_contDiffWithinAt fun x => (hα x (mem_univ x)).1⟩,
        funext fun x => hαd x (mem_univ x)⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans ((h.periodClass hvan q ∘ₗ u
    ).quotKerEquivOfSurjective ((h.surjective_periodClass hvan).comp hu))⟩

/-- **The dimension of the de Rham cohomology** of a manifold without boundary is a Betti number. -/
theorem finrank_deRhamCohomology (q : ℕ) :
    finrank ℝ (deRhamCohomology I M q) = (bettiNumber q M).toNat := by
  obtain ⟨e⟩ := nonempty_deRhamCohomology_equiv I M q
  rw [e.finrank_eq, (LinearEquiv.ofBijective (relativeCohomology.forget ℝ M ℝ ∅ q)
    (relativeCohomology.forget_empty_bijective ℝ ℝ rfl q)).finrank_eq,
    (LinearEquiv.ofBijective (singularCohomologyB.kronecker ℝ M ℝ q)
      (singularCohomologyB.kronecker_bijective_of_field ℝ M ℝ q)).finrank_eq]
  exact Subspace.dual_finrank_eq.trans (finrank_homology_of_charZero ℝ M q)

/-- **The de Rham cohomology has finite dimension** if the integral homology is finitely
generated. -/
theorem finiteDimensional_deRhamCohomology (q : ℕ)
    (h : Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) (q + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) :
    FiniteDimensional ℝ (deRhamCohomology I M (q + 1)) := by
  obtain ⟨e⟩ := nonempty_deRhamCohomology_equiv I M (q + 1)
  have := finiteDimensional_relativeCohomology_empty q h
  exact e.symm.finiteDimensional

end Manifold.DeRhamPeriods
