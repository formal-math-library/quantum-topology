/-
The Kronecker pairing in degree two when the first homology vanishes.
-/
import Canon.AlgebraicTopology.SingularCohomology.HomComplex
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# Second cohomology when the first homology vanishes

For a path-connected space with vanishing first homology the two-cycles are a direct summand of
the two-chains over every commutative ring: choose paths from a base point to all points, so
that every edge completes to a cycle, and fillings of these cycles.  Hence the Kronecker pairing
`H²(X; A) → Hom (H₂(X), A)` is bijective, with no torsion correction.

## Main results

* `AlgebraicTopology.singularCohomologyB.kronecker_two_bijective`: the bijectivity.
* `AlgebraicTopology.finrank_singularCohomology_two_sphere_two`: `H²(S²; ℤ)` has rank one.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

section General

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]

/-- In a path-connected space with vanishing first homology there is a linear map from `1`-chains
to `2`-chains which, after the boundary, fixes every boundary. -/
theorem exists_filling_of_subsingleton_homology_one [PathConnectedSpace X]
    (hH : Subsingleton ((singularChainsOver R X).homology 1)) :
    ∃ k : (singularChainsOver R X).X 1 →ₗ[R] (singularChainsOver R X).X 2,
      ∀ c, ((singularChainsOver R X).d 2 1).hom (k (((singularChainsOver R X).d 2 1).hom c)) =
        ((singularChainsOver R X).d 2 1).hom c := by
  let x₀ : X := Classical.arbitrary X
  let pt : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ → X := fun τ => TopCat.toSSetObj₀Equiv τ
  let e := singularChainEval R 0 fun τ => singularSimplexChain R
    (SingularSimplex.ofPath (PathConnectedSpace.somePath x₀ (pt τ)))
  have hds : ∀ τ, ((singularChainsOver R X).d 1 0).hom (e (singularSimplexChain R τ)) =
      singularSimplexChain R τ - singularSimplexChain R (SingularSimplex.vertexAt x₀) := by
    intro τ
    simp only [e, singularChainEval_singularSimplexChain]
    rw [d_singularSimplexChain, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
      SingularSimplex.δ_one_ofPath, SingularSimplex.vertexAt_toSSetObj₀Equiv]
    simp [sub_eq_add_neg]
  have hfill : ∀ σ, ∃ b : (singularChainsOver R X).X 2,
          ((singularChainsOver R X).d 2 1).hom b =
      singularSimplexChain R σ - e (((singularChainsOver R X).d 1 0).hom
        (singularSimplexChain R σ)) := by
    intro σ
    have hcyc : ((singularChainsOver R X).d 1 0).hom
        (singularSimplexChain R σ - e (((singularChainsOver R X).d 1 0).hom
          (singularSimplexChain R σ))) = 0 := by
      rw [map_sub, d_singularSimplexChain, Fin.sum_univ_two]
      simp [hds]
    obtain ⟨z, hz⟩ := exists_iCycles_eq_of_d_eq_zero R _ hcyc
    obtain ⟨b, hb⟩ := HomologicalComplex.exists_toCycles_eq_of_homologyπ_eq_zero
      (singularChainsOver R X) 2 1 (by simp) z (Subsingleton.elim _ _)
    refine ⟨b, ?_⟩
    rw [← hz, ← hb, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      HomologicalComplex.toCycles_i]
  choose b hb using hfill
  refine ⟨singularChainEval R 1 b, fun c => ?_⟩
  have hk : ((singularChainsOver R X).d 2 1).hom.comp (singularChainEval R 1 b) =
      LinearMap.id - e.comp ((singularChainsOver R X).d 1 0).hom :=
    singularChain_linearMap_ext R fun σ => by
      simp [singularChainEval_singularSimplexChain, hb]
  have h := LinearMap.congr_fun hk (((singularChainsOver R X).d 2 1).hom c)
  have hdd : ((singularChainsOver R X).d 1 0).hom (((singularChainsOver R X).d 2 1).hom c) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
    rfl
  simpa [hdd] using h

variable (A : Type v) [AddCommGroup A] [Module R A]

/-- In a path-connected space with vanishing first homology the Kronecker pairing in degree two
is bijective, over every commutative ring and for all coefficients. -/
theorem singularCohomologyB.kronecker_two_bijective [PathConnectedSpace X]
    (hH : Subsingleton ((singularChainsOver R X).homology 1)) :
    Function.Bijective (singularCohomologyB.kronecker R X A 2) := by
  obtain ⟨k, hk⟩ := exists_filling_of_subsingleton_homology_one R X hH
  have hcyc : ∀ c, ∃ z, ((singularChainsOver R X).iCycles 2).hom z = c -
      k (((singularChainsOver R X).d 2 1).hom c) := fun c =>
    exists_iCycles_eq_of_d_eq_zero R _ (by rw [map_sub, hk, sub_self])
  have hinj : Function.Injective ((singularChainsOver R X).iCycles 2).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hdi : ∀ z, ((singularChainsOver R X).d 2 1).hom
      (((singularChainsOver R X).iCycles 2).hom z) = 0 :=
    fun z => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
    rw [singularCohomologyB.mk_eq_zero_iff, mem_singularCoboundaries_succ_iff]
    obtain ⟨ψ, hψ⟩ := (singularChainEval_bijective (X := X) (A := A) R 1).2
      ((singularChainEval R 2 (φ : singularCochain X A 2)).comp k)
    refine ⟨ψ, (singularChainEval_bijective R 2).1 (LinearMap.ext fun c => ?_)⟩
    obtain ⟨z, hz⟩ := hcyc c
    have h0 : singularChainEval R 2 (φ : singularCochain X A 2)
        (((singularChainsOver R X).iCycles 2).hom z) = 0 := by
      rw [← singularCohomologyB.kronecker_mk_homologyπ]
      exact LinearMap.congr_fun ha _
    rw [hz, map_sub, sub_eq_zero] at h0
    rw [← singularChainEval_d, hψ, LinearMap.comp_apply, ← h0]
  · intro f
    let q : (singularChainsOver R X).X 2 → (singularChainsOver R X).cycles 2 :=
      fun c => (hcyc c).choose
    have hq : ∀ c, ((singularChainsOver R X).iCycles 2).hom (q c) =
        c - k (((singularChainsOver R X).d 2 1).hom c) :=
      fun c => (hcyc c).choose_spec
    let r : (singularChainsOver R X).X 2 →ₗ[R] (singularChainsOver R X).cycles 2 :=
      { toFun := q
        map_add' := fun a b => hinj (by rw [map_add, hq, hq, hq, map_add, map_add]; abel)
        map_smul' := fun t a => hinj (by
          rw [RingHom.id_apply, map_smul, hq, hq, map_smul, map_smul, smul_sub]) }
    have hr : ∀ z, r (((singularChainsOver R X).iCycles 2).hom z) = z := fun z => hinj (by
      show ((singularChainsOver R X).iCycles 2).hom (q _) = _
      rw [hq, hdi, map_zero, sub_zero])
    obtain ⟨φ, hφL⟩ := (singularChainEval_bijective (X := X) (A := A) R 2).2
      ((f.comp ((singularChainsOver R X).homologyπ 2).hom).comp r)
    have hφ : φ ∈ singularCocyclesB R X A 2 := by
      rw [mem_singularCocycles_iff]
      apply (singularChainEval_bijective R 3).1
      rw [map_zero]
      refine LinearMap.ext fun c => ?_
      have h1 : ((singularChainsOver R X).d 3 2).hom c =
          ((singularChainsOver R X).iCycles 2).hom
            (((singularChainsOver R X).toCycles 3 2).hom c) := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
      have h3 : ((singularChainsOver R X).homologyπ 2).hom
          (((singularChainsOver R X).toCycles 3 2).hom c) = 0 := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
          HomologicalComplex.toCycles_comp_homologyπ]
        rfl
      rw [← singularChainEval_d, hφL, LinearMap.zero_apply, h1, LinearMap.comp_apply, hr]
      exact (congrArg f h3).trans (map_zero f)
    refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, LinearMap.ext fun h => ?_⟩
    obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
      (singularChainsOver R X) 2 h
    rw [singularCohomologyB.kronecker_mk_homologyπ]
    change singularChainEval R 2 φ _ = _
    rw [hφL, LinearMap.comp_apply, hr]
    rfl

end General

/-- The second integral cohomology of the sphere `S²` has rank one. -/
theorem finrank_singularCohomology_two_sphere_two :
    Module.finrank ℤ
      (singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2) = 1 := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have h1 := subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ (ULift.{0} ℤ))
    (k := 1) (d := 2) one_ne_zero (by norm_num)
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
  rw [(LinearEquiv.ofBijective _
    (singularCohomologyB.kronecker_two_bijective ℤ _ ℤ h1)).finrank_eq,
    ((e.trans ULift.moduleEquiv).congrLeft ℤ ℤ).finrank_eq,
    (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).finrank_eq, Module.finrank_self]

end AlgebraicTopology
