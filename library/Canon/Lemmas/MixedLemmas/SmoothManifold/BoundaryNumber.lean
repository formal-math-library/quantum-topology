/-
Intersection numbers of classes that are glued from two pieces.
-/
import Canon.Lemmas.SingularHomology.ConnectingValue
import Canon.Lemmas.MixedLemmas.SmoothManifold.DualCocycle

/-!
# Intersection numbers across a wall

A class `x` of an open piece `T` of an oriented 4-manifold `Y` that meets no class of `T` may still
meet the classes `y` of `Y`.  The intersection number depends on the part of the boundary of `y` in
`T` alone, that is, on the image of `y` under the connecting map of the Mayer–Vietoris sequence.

## Main results

* `MixedLemmas.IsDualCocycle.exists_push`: a dual cocycle of an open piece continues by zero.
* `MixedLemmas.IsDualCocycle.eq_of_δ_eq`: the intersection numbers across a wall.
-/

open AlgebraicTopology CategoryTheory FarTopology.Rho Set SingularHomology MixedLemmas.HalfSolvable
open Topology TopManifold
open scoped Manifold

noncomputable section

namespace MixedLemmas.IsDualCocycle

variable {T Y Y' : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 4) T]
  [IsManifold (𝓡∂ 4) 1 T] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) 1 Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanHalfSpace 4) Y']
  [IsManifold (𝓡∂ 4) 1 Y'] {μT : Orientation (2 + 2) T} {μ : Orientation (2 + 2) Y}
  {μ' : Orientation (2 + 2) Y'} {oT : Manifold.Orientation (𝓡∂ 4) T}
  {o : Manifold.Orientation (𝓡∂ 4) Y} {o' : Manifold.Orientation (𝓡∂ 4) Y'}
  (hμT : Published3.IsTopologicalOrientation oT μT) (hT : IsTopologicalManifold (2 + 2) T)
  {x : H₂ T} {K : Set T} {α : singularCochain T ℤ 2} (h : IsDualCocycle μT x K α)

include hμT hT h

/-- **A dual cocycle of an open piece continues by zero** to a dual cocycle. -/
theorem exists_push (hμ : Published3.IsTopologicalOrientation o μ)
    (hY : IsTopologicalManifold (2 + 2) Y) {f : C(T, Y)} (hf : IsOpenEmbedding f)
    (hfd : MDifferentiable (𝓡∂ 4) (𝓡∂ 4) f) (ho : oT.Preserves o f) :
    ∃ β, IsDualCocycle μ (push₂ f x) (f '' K) β ∧ singularCochainMap ℤ ℤ 2 f β = α := by
  have := hY.2.1
  obtain ⟨β, hβ, hβK, hβα⟩ := FarTopology.CG.exists_pushedCochain hf h.isCompact h.mem.2
    (mem_relativeCochains_iff_isVanishingOn.1 h.mem.1)
  have e : singularCochainMap ℤ ℤ 2 f β = α := funext hβα
  refine ⟨β, h.push hμ hμT hY hT hf.injective (hf.comp (isOpenEmbedding_interiorInclusion hT))
    (fun p _ => hfd p) (fun p _ => ho p) ⟨mem_relativeCochains_iff_isVanishingOn.2 hβK, hβ⟩ ?_, e⟩
  rw [singularCochainMap_comp, LinearMap.comp_apply, e]

/-- **Intersection numbers across a wall.**  Let `x` be a class of `T` that has intersection number
zero with all classes of `T`, and let the manifold `Y` consist of the open piece `T` and of an open
set `B` off the support of a dual cocycle of `x`.  The intersection number of `x` with a class `y`
of `Y` depends on the image of `y` under the connecting map to `T ∩ B` alone, also when `Y` and `B`
are replaced by another manifold and another set with the same intersection. -/
theorem eq_of_δ_eq (hx : ∀ z, IsIntersectionNumber μT x z 0)
    (hμ : Published3.IsTopologicalOrientation o μ) (hμ' : Published3.IsTopologicalOrientation o' μ')
    (hY : IsTopologicalManifold (2 + 2) Y) (hY' : IsTopologicalManifold (2 + 2) Y') {f : C(T, Y)}
    {f' : C(T, Y')} (hf : IsOpenEmbedding f) (hf' : IsOpenEmbedding f')
    (hfd : MDifferentiable (𝓡∂ 4) (𝓡∂ 4) f) (hfd' : MDifferentiable (𝓡∂ 4) (𝓡∂ 4) f')
    (ho : oT.Preserves o f) (ho' : oT.Preserves o' f') {P B B' : TopCat.{0}}
    {a : P ⟶ TopCat.of T} {b : P ⟶ B} {j : B ⟶ TopCat.of Y} {b' : P ⟶ B'} {j' : B' ⟶ TopCat.of Y'}
    (hs : IsMayerVietorisSquare a b (TopCat.ofHom f) j)
    (hs' : IsMayerVietorisSquare a b' (TopCat.ofHom f') j') (hj : ∀ q, j.hom q ∉ f '' K)
    (hj' : ∀ q, j'.hom q ∉ f' '' K) {y : H₂ Y} {y' : H₂ Y'}
    (hδ : (hs.δ (ModuleCat.of ℤ (ULift.{0} ℤ)) 1).hom y =
      (hs'.δ (ModuleCat.of ℤ (ULift.{0} ℤ)) 1).hom y') {m m' : ℤ}
    (hm : IsIntersectionNumber μ (push₂ f x) y m)
    (hm' : IsIntersectionNumber μ' (push₂ f' x) y' m') : m = m' := by
  obtain ⟨β, hβ, e⟩ := h.exists_push hμT hT hμ hY hf hfd ho
  obtain ⟨β', hβ', e'⟩ := h.exists_push hμT hT hμ' hY' hf' hfd' ho'
  have hvan {Z : Type} [TopologicalSpace Z] {S : Set Z} {γ : singularCochain Z ℤ 2}
      (hγ : γ ∈ relativeCocycles ℤ Z ℤ Sᶜ 2) {B : TopCat.{0}} (j : C(B, Z)) (hj : ∀ q, j q ∉ S) :
      singularCochainMap ℤ ℤ 2 j γ = 0 := funext fun σ =>
    mem_relativeCochains_iff_forall.1 hγ.1 _ fun t => by
      rw [toMap_singularSimplexMap]
      exact hj _
  rw [← IsIntersectionNumber.eq hY two_pos (hβ.isIntersectionNumber hY y) hm,
    ← IsIntersectionNumber.eq hY' two_pos (hβ'.isIntersectionNumber hY' y') hm']
  refine hs.eval_eq_of_δ_eq hs' (φ := ⟨β, hβ.mem.2⟩) (φ' := ⟨β', hβ'.mem.2⟩)
    (hvan hβ.mem j.hom hj) (hvan hβ'.mem j'.hom hj') (e.trans e'.symm) (LinearMap.ext fun z => ?_)
    hδ
  refine Eq.trans ?_ (IsIntersectionNumber.eq hT two_pos (h.isIntersectionNumber hT z) (hx z))
  exact congrArg (fun γ => singularCocycleEval ℤ 2 γ z) (Subtype.ext e)

end MixedLemmas.IsDualCocycle
