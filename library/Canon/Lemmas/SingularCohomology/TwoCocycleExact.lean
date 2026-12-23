/-
Two-cocycles are coboundaries when the second homology vanishes and the first is projective.
-/
import Canon.Lemmas.SingularCohomology.KroneckerTwo
import Mathlib.Algebra.Module.Projective

/-!
# Two-cocycles on a space with vanishing second homology

Let `X` be a path-connected space whose first homology is projective and whose second homology
vanishes.  Then every singular two-cocycle, with any coefficients, is a coboundary: the boundaries
are a direct summand of the one-chains, by paths from a base point and a section of the projection
of the one-cycles to homology.

## Main results

* `AlgebraicTopology.exists_filling_of_projective_homology_one`: the splitting.
* `AlgebraicTopology.exists_singularCoboundary_eq_of_homology_two`: the primitive of a cocycle.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]

/-- In a path-connected space with projective first homology there is a linear map from
`1`-chains to `2`-chains which, after the boundary, fixes every boundary. -/
theorem exists_filling_of_projective_homology_one [PathConnectedSpace X]
    [Module.Projective R ((singularChainsOver R X).homology 1)] :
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
  have hcyc : ∀ σ, ∃ z, ((singularChainsOver R X).iCycles 1).hom z =
      singularSimplexChain R σ - e (((singularChainsOver R X).d 1 0).hom
        (singularSimplexChain R σ)) := fun σ => by
    refine exists_iCycles_eq_of_d_eq_zero R _ ?_
    rw [map_sub, d_singularSimplexChain, Fin.sum_univ_two]
    simp [hds]
  choose r hr using hcyc
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    ((singularChainsOver R X).homologyπ 1).hom LinearMap.id
    (HomologicalComplex.homologyπ_surjective_of_moduleCat (singularChainsOver R X) 1)
  have hfill : ∀ σ, ∃ b : (singularChainsOver R X).X 2,
      ((singularChainsOver R X).toCycles 2 1).hom b =
        r σ - s (((singularChainsOver R X).homologyπ 1).hom (r σ)) := by
    intro σ
    refine HomologicalComplex.exists_toCycles_eq_of_homologyπ_eq_zero
      (singularChainsOver R X) 2 1 (by simp) _ ?_
    rw [map_sub, ← LinearMap.comp_apply _ s, hs, LinearMap.id_apply, sub_self]
  choose b hb using hfill
  refine ⟨singularChainEval R 1 b, fun c => ?_⟩
  have hz : ∃ r' : (singularChainsOver R X).X 1 →ₗ[R] (singularChainsOver R X).cycles 1,
      ∀ σ, r' (singularSimplexChain R σ) = r σ :=
    ⟨singularChainEval R 1 r, fun σ => singularChainEval_singularSimplexChain R r σ⟩
  obtain ⟨r', hr'⟩ := hz
  have hi : ((singularChainsOver R X).iCycles 1).hom.comp r' =
      LinearMap.id - e.comp ((singularChainsOver R X).d 1 0).hom :=
    singularChain_linearMap_ext R fun σ => by simp [hr', hr]
  have hk : ((singularChainsOver R X).toCycles 2 1).hom.comp (singularChainEval R 1 b) =
      r' - (s.comp ((singularChainsOver R X).homologyπ 1).hom).comp r' :=
    singularChain_linearMap_ext R fun σ => by
      simp [singularChainEval_singularSimplexChain, hb, hr']
  have hrd : r' (((singularChainsOver R X).d 2 1).hom c) =
      ((singularChainsOver R X).toCycles 2 1).hom c := by
    apply (ModuleCat.mono_iff_injective ((singularChainsOver R X).iCycles 1)).1 inferInstance
    have h := LinearMap.congr_fun hi (((singularChainsOver R X).d 2 1).hom c)
    have hdd : ((singularChainsOver R X).d 1 0).hom (((singularChainsOver R X).d 2 1).hom c) =
        0 := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
      rfl
    have h' : ((singularChainsOver R X).iCycles 1).hom
        (((singularChainsOver R X).toCycles 2 1).hom c) =
        ((singularChainsOver R X).d 2 1).hom c := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
    rw [h']
    simpa [hdd] using h
  have h := congrArg ((singularChainsOver R X).iCycles 1).hom
    (LinearMap.congr_fun hk (((singularChainsOver R X).d 2 1).hom c))
  have h0 : ((singularChainsOver R X).homologyπ 1).hom
      (((singularChainsOver R X).toCycles 2 1).hom c) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      HomologicalComplex.toCycles_comp_homologyπ]
    rfl
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, hrd, h0, map_zero, sub_zero] at h
  have hti : ∀ a, ((singularChainsOver R X).iCycles 1).hom
      (((singularChainsOver R X).toCycles 2 1).hom a) = ((singularChainsOver R X).d 2 1).hom a :=
    fun a => by rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
  rw [hti, hti] at h
  exact h

variable (A : Type v) [AddCommGroup A] [Module R A]

/-- In a path-connected space with vanishing second and projective first homology every
two-cocycle is a coboundary. -/
theorem exists_singularCoboundary_eq_of_homology_two [PathConnectedSpace X]
    [Module.Projective R ((singularChainsOver R X).homology 1)]
    (h2 : Subsingleton ((singularChainsOver R X).homology 2)) {φ : singularCochain X A 2}
    (hφ : singularCoboundary R X A 2 φ = 0) :
    ∃ ψ : singularCochain X A 1, singularCoboundary R X A 1 ψ = φ := by
  obtain ⟨k, hk⟩ := exists_filling_of_projective_homology_one R X
  obtain ⟨ψ, hψ⟩ := (singularChainEval_bijective (X := X) (A := A) R 1).2
    ((singularChainEval R 2 φ).comp k)
  refine ⟨ψ, (singularChainEval_bijective R 2).1 (LinearMap.ext fun c => ?_)⟩
  obtain ⟨z, hz⟩ := exists_iCycles_eq_of_d_eq_zero R
    (c - k (((singularChainsOver R X).d 2 1).hom c)) (by rw [map_sub, hk, sub_self])
  have h0 := singularChainEval_iCycles_eq_zero R ⟨φ, mem_singularCocycles_iff.2 hφ⟩ z
    (Subsingleton.elim _ _)
  rw [hz, map_sub, sub_eq_zero] at h0
  rw [← singularChainEval_d, hψ, LinearMap.comp_apply]
  exact h0.symm

end AlgebraicTopology
