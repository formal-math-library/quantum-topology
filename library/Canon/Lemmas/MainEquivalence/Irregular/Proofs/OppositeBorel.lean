import Canon.Lemmas.MainEquivalence.Irregular.IntegrableModules
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.EquivariantComplexes
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegralActions
import Canon.MainEquivalence.IntegrableModule

/-!
# The opposite Borel subgroup acts on orbit integrals

The integral over a Whittaker orbit at a family of arcs that moves with an action of the group is
equivariant under the torus and under the unipotent radical of the opposite Borel subgroup.  So its
homology is integrable for this subgroup.

## Main results

* `SatakeTheory.MainEquivalence.isIntegrable_homology`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra
open SatakeTheory.CoarseFunctor.Joint
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) (b : D.P.Base) (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {b' : D.P.Base} (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {μ : X →+ ℤ}
  (hμ : ∀ i ∈ b.support, 0 < D.P.root' i μ)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R₀ : Type u} [CommRing R₀] [Algebra k R₀] {C : Type*} [Category* C] (M : LoopValues k H R₀ C)
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] (φ : R₀ →ₐ[k] R) (u : ArcGroup k H R)
  {W : RightComodule k H R} (hW : W.IsAlgebraCoaction)
  (hφ : hW.algHom.comp φ = (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] H).comp φ)
  (hu : pointsMap k H hW.algHom (pointsMap k H (PointFibre.centre R) u) =
    pointsMap k H (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] H)
        (pointsMap k H (PointFibre.centre R) u) *
      Points.ofAlgHom k H (Algebra.TensorProduct.includeRight : H →ₐ[k] R ⊗[k] H))

include hroot hev htor hpos hb' hμ hφ hu in
/-- **The opposite Borel subgroup acts** on the homology of orbit integrals. -/
theorem isIntegrable_homology (F' : TriangularFrame P.torus b') (N : C) (n : ℤ) :
    F'.IsIntegrable hW ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj
      ((M.orbitIntegral D b (fun _ ↦ -1) μ φ (ArcGroup.toLoopGroup k H R u)).obj N)) where
  weight x := by
    have : Algebra.FiniteType k (AddMonoidAlgebra k X) := AddMonoidAlgebra.finiteType_iff_group_fg.2
      (Module.Finite.iff_addGroup_fg.1 inferInstance)
    have : Algebra.Smooth k (AddMonoidAlgebra k X) := smooth_of_charZero
    obtain ⟨i⟩ := nonempty_orbitIntegral_action D F hroot hev htor b hpos hb' hμ M φ u hW hφ hu
      P.torus fun s ↦ htor ▸ D.constant_torus_mem_iwahori b' s
    obtain ⟨s, hs⟩ := hW.exists_finset_smul_eq_zero P.torus P.torus_surjective ⟨i.app N⟩ n x
    refine TriangularFrame.mem_closure_of_forall_finset hW (s := s)
      (hs (X →+ k) (torusLie P.torus) fun l a ha ↦ ?_)
    rw [toForm_torusLie, ha]
    exact map_zero _
  nilpotent x := by
    let J := F.radicalIdeal b'
    have := isHopfIdeal_generatedIdeal (F.rootSpan {i | b'.IsPos i})
    have := smooth_generatedIdeal (F.rootSpan {i | b'.IsPos i})
    obtain ⟨i⟩ := nonempty_orbitIntegral_action D F hroot hev htor b hpos hb' hμ M φ u hW hφ hu
      (Bialgebra.Quotient.mkBialgHom (R := k) J) fun s ↦
        D.constant_radical_mem_iwahori F hroot htor hpos hb' fun a ha ↦ by
          rw [Points.toAlgHom_ofAlgHom]
          exact (congrArg s (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero s)
    obtain ⟨s, hs⟩ := hW.exists_finset_smul_eq_zero (Bialgebra.Quotient.mkBialgHom (R := k) J)
      Ideal.Quotient.mk_surjective ⟨i.app N⟩ n x
    refine F'.exists_forall_prod_smul_eq_zero hW (s := s) (hs b'.support F'.e fun i a ha ↦ ?_)
    refine (F.mem_rootSpan_iff_forall_radicalIdeal b').1 ?_ a (Ideal.Quotient.eq_zero_iff_mem.1 ha)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (F.rootVec_mem_rootSpan
      (S := {i | b'.IsPos i}) (b'.isPos_of_mem_support i.2)) (F.mem_span_rootVec fun l ↦
        F'.lie_torus_e l i)

end SatakeTheory.MainEquivalence

end
