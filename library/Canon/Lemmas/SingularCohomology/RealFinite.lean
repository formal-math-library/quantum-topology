/-
Finitely generated integral homology gives finite-dimensional real cohomology.
-/
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.SingularCohomology.Relative
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Real cohomology of spaces with finitely generated homology

A real cocycle that vanishes on every integral cycle is a coboundary, because `ℝ` is a divisible
group: the functional that it induces on the boundaries extends to all chains.  Hence evaluation
on cycles representing finitely many generators of the integral homology embeds the real
cohomology in a space `Fin m → ℝ`.

## Main results

* `AlgebraicTopology.exists_singularCoboundary_eq_of_forall_iCycles`: a cocycle with values in
  an injective module that vanishes on all cycles is a coboundary.
* `AlgebraicTopology.finiteDimensional_relativeCohomology_empty`: finitely generated integral
  homology gives finite-dimensional real cohomology in positive degree.
* `AlgebraicTopology.finiteDimensional_relativeCohomology_empty_of_compactSpace`: the case of a
  compact manifold.
-/

universe u v

open CategoryTheory Simplicial Opposite

/-- A linear map into an injective module factors through every linear map whose kernel it
vanishes on. -/
theorem Module.Baer.exists_comp_eq {R A M N : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] {_ : Module R M} [AddCommGroup N] {_ : Module R N} (hA : Module.Baer R A)
    (F : M →ₗ[R] N) (G : M →ₗ[R] A) (h : LinearMap.ker F ≤ LinearMap.ker G) :
    ∃ θ : N →ₗ[R] A, θ ∘ₗ F = G := by
  obtain ⟨θ, hθ⟩ := Module.Baer.extension_property hA (LinearMap.range F).subtype
    (Submodule.injective_subtype _)
    (((LinearMap.ker F).liftQ G h).comp F.quotKerEquivRange.symm.toLinearMap)
  refine ⟨θ, LinearMap.ext fun x => ?_⟩
  have h' := LinearMap.congr_fun hθ ⟨_, LinearMap.mem_range_self F x⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply] at h'
  exact h'

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- A cochain with values in an injective module that vanishes on all cycles is a
coboundary. -/
theorem exists_singularCoboundary_eq_of_forall_iCycles {R : Type} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A] (hA : Module.Baer R A) {m : ℕ}
    {φ : singularCochain X A (m + 1)}
    (h : ∀ z : (((singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles (m + 1),
      singularChainEval R (m + 1) φ
        (((((singularChainComplexFunctor (ModuleCat.{u} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles (m + 1)).hom z) = 0) :
    ∃ ψ : singularCochain X A m, singularCoboundary R X A m ψ = φ := by
  set d := ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj
    (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (m + 1) m).hom with hd
  have hker : LinearMap.ker d ≤ LinearMap.ker (singularChainEval R (m + 1) φ) := by
    intro c hc
    obtain ⟨z, rfl⟩ := exists_iCycles_eq_of_d_eq_zero R c hc
    exact h z
  obtain ⟨θ, hθ⟩ := hA.exists_comp_eq d (singularChainEval R (m + 1) φ) hker
  obtain ⟨ψ, hψ⟩ := (singularChainEval_bijective (X := X) (A := A) R m).2 θ
  refine ⟨ψ, (singularChainEval_bijective R (m + 1)).1 (LinearMap.ext fun c => ?_)⟩
  rw [← singularChainEval_d, hψ]
  exact LinearMap.congr_fun hθ c

/-- The integral evaluation of real cochains is homogeneous over `ℝ`. -/
theorem singularChainEval_int_smul {n : ℕ} (r : ℝ) (φ : singularCochain X ℝ n)
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n) :
    singularChainEval ℤ n (r • φ) c = r * singularChainEval ℤ n φ c := by
  have h : singularChainEval ℤ n (r • φ) =
      (AddMonoidHom.mulLeft r).toIntLinearMap ∘ₗ singularChainEval ℤ n φ :=
    singularChain_linearMap_ext ℤ fun σ => by
      simp [singularChainEval_singularSimplexChain]
  exact LinearMap.congr_fun h c

/-- **Real cohomology is finite-dimensional when integral homology is finitely generated.** -/
theorem finiteDimensional_relativeCohomology_empty (m : ℕ)
    (h : Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) :
    FiniteDimensional ℝ (relativeCohomology ℝ X ℝ (∅ : Set X) (m + 1)) := by
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := ℤ)
    (M := (((singularHomologyFunctor (ModuleCat.{u} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
  choose z hz using fun i => HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (m + 1) (g i)
  let Ψ : relativeCocycles ℝ X ℝ (∅ : Set X) (m + 1) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun φ i => singularChainEval ℤ (m + 1) φ.1
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles (m + 1)).hom (z i))
      map_add' := fun φ ψ => by
        funext i
        simp
      map_smul' := fun r φ => by
        funext i
        simp [singularChainEval_int_smul] }
  have hker : LinearMap.ker Ψ ≤
      (relativeCoboundaries ℝ X ℝ (∅ : Set X) (m + 1)).submoduleOf
        (relativeCocycles ℝ X ℝ (∅ : Set X) (m + 1)) := by
    intro φ hφ
    have hδ : ∀ (n : ℕ) (θ : singularCochain X ℝ n),
        singularCoboundary ℤ X ℝ n θ = singularCoboundary ℝ X ℝ n θ := fun n θ => by
      funext σ
      simp only [singularCoboundary_apply_eq_sum]
    have hcocycle : φ.1 ∈ singularCocyclesB ℤ X ℝ (m + 1) :=
      mem_singularCocycles_iff.2 ((hδ _ _).trans φ.2.2)
    have hval : singularCohomologyB.kronecker ℤ X ℝ (m + 1) (Submodule.Quotient.mk ⟨_, hcocycle⟩)
        = 0 := by
      refine LinearMap.ext_on_range hg fun i => ?_
      rw [← hz i, singularCohomologyB.kronecker_mk_homologyπ]
      exact congrFun (LinearMap.mem_ker.1 hφ) i
    obtain ⟨ψ, hψ⟩ := exists_singularCoboundary_eq_of_forall_iCycles (R := ℤ)
      (Module.Baer.of_divisible ℝ) (φ := φ.1) fun w => by
      have h := LinearMap.congr_fun hval
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ (m + 1)).hom w)
      rwa [singularCohomologyB.kronecker_mk_homologyπ] at h
    refine Submodule.mem_map.2 ⟨ψ, ?_, (hδ _ _).symm.trans hψ⟩
    exact LinearMap.mem_ker.2 (singularCochainMap_restrict_empty ℝ m ψ)
  have : FiniteDimensional ℝ
      (relativeCocycles ℝ X ℝ (∅ : Set X) (m + 1) ⧸ LinearMap.ker Ψ) :=
    Ψ.quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_surjective (Submodule.factor hker) (Submodule.factor_surjective hker)

/-- The real cohomology of a compact manifold in positive degree is finite-dimensional. -/
theorem finiteDimensional_relativeCohomology_empty_of_compactSpace {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [CompactSpace M] (m : ℕ) :
    FiniteDimensional ℝ (relativeCohomology ℝ M ℝ (∅ : Set M) (m + 1)) := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace I M
  exact finiteDimensional_relativeCohomology_empty m (hN.1 (m + 1))

end AlgebraicTopology
