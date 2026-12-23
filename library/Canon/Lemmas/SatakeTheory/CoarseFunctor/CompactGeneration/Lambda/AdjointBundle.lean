/-
Degrees and traces under isomorphisms of vector bundles on a curve, and the degree of the adjoint
bundle.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Adjoint
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Degree
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowDegree
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.AdjointFibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.SectionTrace

/-!
# The degree of the adjoint bundle

Isomorphic bundles on a curve have the same degree, and endomorphisms that correspond have the same
trace on the cohomology.  So the bundle of the endomorphisms that kill the invariant forms has
degree zero, as the adjoint bundle.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.eulerTrace_congr`
* `SatakeTheory.CoarseFunctor.Lambda.bundleDegree_lattice`
* `SatakeTheory.CoarseFunctor.Lambda.bundleDegree_restrict_stabiliser`
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct HopfAlgebra
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.Lambda

section Isomorphism

variable {k K V V' : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] [AddCommGroup V'] [Module k V'] [Module K V']
  [IsScalarTower k K V'] {L : Place k K → Submodule k V} {L' : Place k K → Submodule k V'}
  (Φ : V ≃ₗ[K] V') (hΦ : ∀ x v, Φ v ∈ L' x ↔ v ∈ L x)

include hΦ

/-- Isomorphic bundles have the same degree. -/
theorem bundleDegree_congr [IsAlgClosed k] [IsCurveField k K] (hL : IsLatticeFamily L) :
    bundleDegree L' = bundleDegree L := by
  rw [bundleDegree, bundleDegree, chi_congr hL.isFiniteFamily (Φ.restrictScalars k) hΦ,
    Φ.finrank_eq]

/-- **Endomorphisms that correspond under an isomorphism of bundles** have the same trace on the
cohomology. -/
theorem eulerTrace_congr {X : endomorphisms L} {X' : endomorphisms L'}
    (h : ∀ v, Φ (X.1 v) = X'.1 (Φ v)) : eulerTrace L X = eulerTrace L' X' := by
  have h1 : ∀ x, Φ.toLinearMap ∈ homLattice L L' x := fun x v hv ↦ (hΦ x v).2 hv
  have h2 : ∀ x, Φ.symm.toLinearMap ∈ homLattice L' L x := fun x v hv ↦
    (hΦ x _).1 (by simpa using hv)
  refine congrArg₂ (· - ·)
    (trace_eq_of_equiv (f := onH0 L X) (g := onH0 L' X') (.ofLinearMap (mapH0 _ h1) (mapH0 _ h2)
      (LinearMap.ext fun v ↦ Subtype.ext (Φ.apply_symm_apply _))
      (LinearMap.ext fun v ↦ Subtype.ext (Φ.symm_apply_apply _))) fun v ↦ Subtype.ext (h _))
    (trace_eq_of_equiv (f := onH1 L X) (g := onH1 L' X') (.ofLinearMap (mapH1 _ h1) (mapH1 _ h2)
      (Submodule.linearMap_qext _ (LinearMap.ext fun a ↦ congrArg (Submodule.mkQ _)
        (Subtype.ext (funext fun x ↦ Φ.apply_symm_apply _))))
      (Submodule.linearMap_qext _ (LinearMap.ext fun a ↦ congrArg (Submodule.mkQ _)
        (Subtype.ext (funext fun x ↦ Φ.symm_apply_apply _))))) fun v ↦ ?_)
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ v
  exact congrArg (Submodule.mkQ _) (Subtype.ext (funext fun x ↦ h _))

end Isomorphism

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {C : TwoChartCurve k} {T : TwoChartTorsor H C k} {ψ : k ⊗[k] C.A →ₐ[k] F} {n : ℕ}
  {c : Fin n → Fin n → H} [IsAlgClosed k] [IsDedekindDomain (k ⊗[k] C.A₀)]
  [IsDedekindDomain (k ⊗[k] C.A₁)] (hψ : TwoChartCurve.IsFunctionField ψ)
  (hc : FDComod.IsComatrix (k := k) c)

include hψ hc

/-- **An associated bundle of determinant one has degree zero.** -/
theorem bundleDegree_lattice (hdet : (Matrix.of c).det = 1) :
    bundleDegree (T.lattice ψ c) = 0 := by
  rw [bundleDegree, T.chi_lattice hψ hc hdet, T.finrank_fibre ψ hc, sub_self]

/-- **The bundle of the endomorphisms that kill the invariant forms has degree zero.** -/
theorem bundleDegree_restrict_stabiliser [Algebra.FiniteType k H] {r : ℕ}
    {e : Basis (Fin r) k (adjointComodule k H)}
    (hdet : (Matrix.of (FDComod.coeff (adjointComodule k H) e)).det = 1)
    (htop : Algebra.adjoin k (Set.range fun q : Fin n × Fin n ↦ c q.1 q.2) = ⊤)
    {α : Type*} {p : α → ℕ} {β : ∀ l, (Fin (p l) → Fin n) → k} (hβ : ∀ l, IsInvariantForm c (β l))
    (hL : ∀ X : Fin n → Fin n → k, (∀ l, formDeriv X (β l) = 0) →
      ∃ δ : PointDerivation k H, ∀ i j, PointDerivation.toForm k H δ (c i j) = X i j)
    {S : StabiliserForms (T.lattice ψ c) p}
    (hS : ∀ l (v : Fin (p l) → T.Fibre ψ c), S.form l v = (T.generic ψ).rowForm (hβ l) v) :
    bundleDegree (restrict (homLattice (T.lattice ψ c) (T.lattice ψ c)) S.stabiliser) = 0 := by
  have := hψ.isCurveField
  have hc' := FDComod.isComatrix_coeff (adjointComodule k H) e
  obtain ⟨Φ, -, hΦ⟩ := exists_adjointEquiv e hc htop hβ hL T hψ S hS
  exact (bundleDegree_congr Φ hΦ (T.isLatticeFamily_lattice hψ hc'.transpose_antipode)).trans
    (bundleDegree_lattice hψ hc'.transpose_antipode (hc'.det_transpose_antipode hdet))

end SatakeTheory.CoarseFunctor.Lambda
