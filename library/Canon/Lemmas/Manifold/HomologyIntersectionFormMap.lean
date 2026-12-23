/-
Intersection forms on middle homology under orientation-preserving diffeomorphisms.
-/
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Manifold.HomologyIntersectionForm

/-!
# Intersection forms under diffeomorphisms

A homeomorphism that carries boundary into boundary both ways and fundamental cycles to
fundamental cycles carries cap classes to cap classes, and so it carries the intersection form
to the intersection form.  Orientation-preserving diffeomorphisms are of this kind.

## Main results

* `Manifold.IsHomologyIntersectionForm.IsCapClass.map`: cap classes are natural.
* `Manifold.IsHomologyIntersectionForm.apply_map`: the form is natural.
* `Manifold.IsHomologyIntersectionForm.apply_map_diffeomorph`: the case of a diffeomorphism.
-/

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u

namespace IsHomologyIntersectionForm

variable {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M']

/-- **Cap classes are natural.** If `x` is the cap class of the pull-back of `α` with `μ`, its
image is the cap class of `α` with the image of `μ`. -/
theorem IsCapClass.map (f : C(M, M')) {p q : ℕ} {μ : singularChain M (p + q)}
    {α : singularCochain M' ℤ q} {x}
    (h : IsCapClass μ (singularCochainMap ℤ ℤ q f α) x) :
    IsCapClass (singularChainPush (p + q) f μ) α
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) p).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom x) := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨(HomologicalComplex.cyclesMap (singularChainMap ℤ f) p).hom c, ?_, fun φ => ?_⟩
  · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality (singularChainMap ℤ f) p)) c).symm
  · have e : ((singularChainComplexB ℤ M').iCycles p).hom
        ((HomologicalComplex.cyclesMap (singularChainMap ℤ f) p).hom c) =
        ((singularChainMap ℤ f).f p).hom (((singularChainComplexB ℤ M).iCycles p).hom c) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (HomologicalComplex.cyclesMap_i (singularChainMap ℤ f) p)) c
    rw [e, ← singularChainEval_singularCochainMap, hc, linearCombination_singularChainPush,
      ← singularCochainMap_cochainCup]
    rfl

end IsHomologyIntersectionForm

open IsHomologyIntersectionForm

section Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M'] {k : ℕ}
  {o : Orientation I M} {o' : Orientation I M'}
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))}
  {Q' : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M'))}

/-- **The intersection form is natural** under a homeomorphism that carries fundamental cycles
to fundamental cycles and whose inverse carries boundary into boundary. -/
theorem IsHomologyIntersectionForm.apply_map (hQ : IsHomologyIntersectionForm o Q)
    (hQ' : IsHomologyIntersectionForm o' Q') (f : C(M, M')) (f' : C(M', M))
    (hf : f'.comp f = ContinuousMap.id M) (hbd : ∀ x ∈ I.boundary M', f' x ∈ I.boundary M)
    (hpush : ∀ μ : singularChain M (k + k), IsFundamentalCycle o μ →
      IsFundamentalCycle o' (singularChainPush (k + k) f μ)) (x y) :
    Q' ((((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom x)
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom y) = Q x y := by
  obtain ⟨μ, hμ, hsurj⟩ := hQ.1
  have pull : ∀ φ : singularCochain M ℤ k,
      singularCochainMap ℤ ℤ k f (singularCochainMap ℤ ℤ k f' φ) = φ := fun φ => by
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp, hf, singularCochainMap_id,
      LinearMap.id_apply]
  have rel : ∀ φ ∈ relativeCocycles ℤ M ℤ (I.boundary M) k,
      singularCochainMap ℤ ℤ k f' φ ∈ relativeCocycles ℤ M' ℤ (I.boundary M') k := fun φ hφ => by
    refine ⟨?_, ?_⟩
    · let g : C(I.boundary M', I.boundary M) := ⟨fun z => ⟨f' z, hbd z z.2⟩, by fun_prop⟩
      show singularCochainMap ℤ ℤ k ((ContinuousMap.id M').restrict (I.boundary M'))
        (singularCochainMap ℤ ℤ k f' φ) = 0
      rw [← LinearMap.comp_apply, ← singularCochainMap_comp,
        show f'.comp ((ContinuousMap.id M').restrict (I.boundary M')) =
          ((ContinuousMap.id M).restrict (I.boundary M)).comp g from rfl,
        singularCochainMap_comp, LinearMap.comp_apply, show
          singularCochainMap ℤ ℤ k ((ContinuousMap.id M).restrict (I.boundary M)) φ = 0 from hφ.1,
        map_zero]
    · show singularCoboundary ℤ M' ℤ k _ = 0
      rw [← singularCochainMap_singularCoboundary, show singularCoboundary ℤ M ℤ k φ = 0 from hφ.2,
        map_zero]
  obtain ⟨α, hα⟩ := hsurj x
  obtain ⟨β, hβ⟩ := hsurj y
  rw [hQ.2 μ α β x y hμ hα hβ, hQ'.2 _ ⟨_, rel α.1 α.2⟩ ⟨_, rel β.1 β.2⟩ _ _ (hpush μ hμ)
    (((pull α.1).symm ▸ hα).map f) (((pull β.1).symm ▸ hβ).map f),
    linearCombination_singularChainPush]
  congr 2
  exact (singularCochainMap_cochainCup f (LinearMap.mul ℤ ℤ) k k _ _).trans
    (by rw [pull, pull])

end Homeomorph

section Diffeomorph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M'] {k : ℕ}
  {o : Orientation I M} {o' : Orientation I M'}
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))}
  {Q' : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M'))}

/-- **An orientation-preserving diffeomorphism keeps the intersection form.** -/
theorem IsHomologyIntersectionForm.apply_map_diffeomorph (hQ : IsHomologyIntersectionForm o Q)
    (hQ' : IsHomologyIntersectionForm o' Q') (ψ : M ≃ₘ^∞⟮I, I⟯ M') (hψ : o.Preserves o' ψ)
    (x y) :
    Q' ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨ψ, ψ.continuous⟩)).hom x)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨ψ, ψ.continuous⟩)).hom y) = Q x y :=
  hQ.apply_map hQ' ⟨ψ, ψ.continuous⟩ ⟨ψ.symm, ψ.symm.continuous⟩
    (ContinuousMap.ext fun z => ψ.left_inv z)
    (fun z hz => ((ψ.symm.isLocalDiffeomorph z).isBoundaryPoint_iff (by simp)).1 hz)
    (fun _ hμ => hμ.push_diffeomorph ψ hψ) x y

end Diffeomorph

end Manifold
