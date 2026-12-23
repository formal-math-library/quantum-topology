/-
The first Chern class of the spin-c structure of a vector field.
-/
import Canon.Lemmas.FurtherNotions.DirectionClass.Degree
import Canon.Lemmas.SeibergWitten.PlaneField.Transverse

/-!
# The first Chern class of a vector field

A vector field `u` without zeros on an oriented three-manifold `M` stands for a `Spin^c` structure
`s`, and `c₁(s)` is the first Chern class of the planes orthogonal to `u`, oriented by `u` and `M`
and so a complex line bundle (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Section 2.6).

## Main definitions

* `SeibergWitten.IsFirstChernClass o u c`: the class `c` is `c₁(s)`.

## Main results

* `SeibergWitten.isFirstChernClass_iff`: on a closed manifold with a positive frame it is
  `n^* μ - (-n)^* μ`, for the direction `n` of `u`.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Manifold Set
open scoped ContDiff
open Bundle hiding projection

noncomputable section

namespace SeibergWitten

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The class `c` in `H²(M; ℤ)` is the first Chern class of the `Spin^c` structure of the vector
field `u` on the oriented three-manifold `M`, that is of the planes complementary to `u`: of a
complex line bundle `V` with injections `J x` of its fibres into the tangent spaces of `M` such that
`u x`, `J x v`, `J x (i v)` is a positive basis for every vector `v ≠ 0` of `V` over `x`. -/
def IsFirstChernClass [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (u : (x : M) → TangentSpace I x) (c : singularCohomologyB ℤ M ℤ 2) : Prop :=
  ∃ (V : M → Type) (_ : ∀ x, AddCommGroup (V x)) (_ : ∀ x, Module ℂ (V x))
    (_ : ∀ x, TopologicalSpace (V x)) (_ : TopologicalSpace (TotalSpace ℂ V)) (_ : FiberBundle ℂ V)
    (_ : VectorBundle ℂ ℂ V) (J : (x : M) → V x →ₗ[ℝ] TangentSpace I x),
    Continuous (fun v : TotalSpace ℂ V => (⟨v.1, J v.1 v.2⟩ : TangentBundle I M)) ∧
    (∀ x (v : V x), v ≠ 0 → ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace I x),
      ⇑b = ![u x, J x v, J x (Complex.I • v)] ∧
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    IsChernClass ℂ V 1 c

/-- **The first Chern class by the direction of the field.**  On a closed manifold with a positive
frame, a smooth field without zeros has exactly one first Chern class: the difference of the
pull-backs of the generator of the sphere by the directions of the field and of its opposite. -/
theorem isFirstChernClass_iff [IsManifold I ∞ M] [CompactSpace M] [Nonempty M]
    {o : Manifold.Orientation I M} {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace I x} {n : C(M, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hn : ∀ x, ∃ r : ℝ, 0 < r ∧ u x = r • ∑ i, (n x).1 i • e i x)
    {μ : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hμ : FurtherNotions.DirectionClass.IsSphereGenerator μ) {c : singularCohomologyB ℤ M ℤ 2} :
    IsFirstChernClass o u c ↔ c = singularCohomologyB.map ℤ ℤ 2 n μ -
      singularCohomologyB.map ℤ ℤ 2 (PlaneField.antipode.comp n) μ := by
  have h (m z) (hm : Submodule.Quotient.mk m = μ)
      (hz : IsFundamentalCycle (sphereOrientation 2) z) :
      Finsupp.linearCombination ℤ m.1 z = 1 := by
    subst hm
    exact hμ.linearCombination_eq_one hz
  constructor
  · rintro ⟨V, _, _, _, _, _, _, J, hJ, hV, hc⟩
    exact hc.unique (PlaneField.isChernClass_one_tangent (Module.finrank_self ℂ) he ho hn hJ hV h)
  · rintro rfl
    obtain ⟨J, hJ, hV⟩ := PlaneField.exists_transverse he ho hn
    exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, J, hJ, hV,
      PlaneField.isChernClass_one_tangent (Module.finrank_self ℂ) he ho hn hJ hV h⟩

end SeibergWitten
