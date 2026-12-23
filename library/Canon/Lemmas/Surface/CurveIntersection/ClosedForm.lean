/-
The intersection form on the first homology of a closed surface.
-/
import Canon.Lemmas.Links2.AttachingCircles.ClassRank
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.SingularCohomology.IntegralExtension

/-!
# The intersection form of a closed surface

The intersection form on the first homology of a closed oriented surface is alternating and
unimodular.  Its value on two classes is the value on the second of a cocycle dual to the first.

## Main results

* `Surface.CurveIntersection.apply_eq_eval`: the value of the form.
* `Surface.CurveIntersection.apply_self`: it is alternating.
* `Surface.CurveIntersection.bijective_of_isOfType`: it is unimodular.
-/

open AlgebraicTopology Manifold Function Module
open scoped Manifold

noncomputable section

namespace Surface.CurveIntersection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- A cocycle of a manifold without boundary is a relative cocycle. -/
theorem mem_relativeCocycles_boundary [BoundarylessManifold I M] {n : ℕ} {α : singularCochain M ℤ n}
    (hα : α ∈ singularCocyclesB ℤ M ℤ n) : α ∈ relativeCocycles ℤ M ℤ (I.boundary M) n := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun s hs => ?_, hα⟩
  have h := hs (stdSimplex.vertex 0)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h.elim

variable [IsManifold I 1 M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation I M}
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))}

/-- The value of the intersection form of a closed surface is the value of a dual cocycle. -/
theorem apply_eq_eval (hQ : IsHomologyIntersectionForm o (k := 1) Q) {μ : singularChain M 2}
    (hμ : IsFundamentalCycle o μ) (φ : singularCocyclesB ℤ M ℤ 1) {x}
    (hx : IsHomologyIntersectionForm.IsCapClass (p := 1) (q := 1) μ φ.1 x) (y) :
    Q x y = singularCocycleEval ℤ 1 φ y :=
  hQ.apply_eq_singularCocycleEval (μ := μ) (fun μ μ' hμ hμ' => by
      obtain ⟨w, hw⟩ := hμ'.exists_boundary_eq_sub hμ
      exact ⟨0, zero_mem _, w, by rw [hw, sub_zero]⟩) hμ
    (α := ⟨φ.1, mem_relativeCocycles_boundary φ.2⟩) hx y

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The intersection form of a surface is alternating. -/
theorem apply_self (hQ : IsHomologyIntersectionForm o (k := 1) Q) (x) : Q x x = 0 := by
  have h := hQ.apply_comm x x
  norm_num at h
  omega

/-- **The intersection form of a closed surface is unimodular.** -/
theorem bijective_of_isOfType {g : ℕ} (hM : Surface.IsOfType M g 0 0)
    (hQ : IsHomologyIntersectionForm o (k := 1) Q) : Bijective Q := by
  obtain ⟨μ, hμ, -⟩ := hQ.1
  have hsurj : Surjective Q := fun ψ => by
    obtain ⟨φ, rfl⟩ := exists_singularCocycleEval_eq ψ
    obtain ⟨x, hx⟩ := IsHomologyIntersectionForm.exists_isCapClass (p := 1)
      (mem_relativeCocycles_boundary φ.2) hμ.2.1
    exact ⟨x, LinearMap.ext fun y => apply_eq_eval hQ hμ φ hx y⟩
  refine ⟨?_, hsurj⟩
  obtain ⟨e⟩ := Published2.Links.AttachingCircles.nonempty_addEquiv_homology hM
  let b := Basis.ofEquivFun e.toIntLinearEquiv
  have := Module.Finite.of_basis b
  have h := OrzechProperty.injective_of_surjective_endomorphism
    (b.toDualEquiv.symm.toLinearMap ∘ₗ Q) (b.toDualEquiv.symm.surjective.comp hsurj)
  exact Injective.of_comp h

end Surface.CurveIntersection

end
