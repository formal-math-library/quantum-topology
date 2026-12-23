import Canon.Lemmas.MainEquivalence.Irregular.IwahoriArcs
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegralPoints

/-!
# Subgroups that act on orbit integrals

## Main results

* `SatakeTheory.MainEquivalence.nonempty_orbitIntegral_action`: the orbit integral at a family of arcs
  that moves with a coaction of the group is equivariant under every subgroup whose constant points
  lie in the opposite Iwahori subgroup.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra
open LaurentSeries (mapCoeffAlgHom)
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
/-- **The orbit integral is equivariant** under the subgroups whose constant points lie in the
opposite Iwahori subgroup. -/
theorem nonempty_orbitIntegral_action {S : Type u} [CommRing S] [HopfAlgebra k S]
    [Algebra.Smooth k S] (γ : H →ₐc[k] S) (hγ : ∀ s : S →ₐ[k] k,
      pointsMap k H (Algebra.ofId k (LaurentSeries k))
        (Points.ofAlgHom k H (s.comp (γ : H →ₐ[k] S))) ∈ D.iwahori b') :
    Nonempty (M.orbitIntegral D b (fun _ ↦ -1) μ φ (ArcGroup.toLoopGroup k H R u) ⋙
        derivedPullback ((Algebra.TensorProduct.map (AlgHom.id k R) (γ : H →ₐ[k] S)).comp
          hW.algHom) ≅
      M.orbitIntegral D b (fun _ ↦ -1) μ φ (ArcGroup.toLoopGroup k H R u) ⋙
        derivedPullback (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S)) := by
  have : Algebra.Smooth k (R ⊗[k] S) := .comp k R _
  let m : R ⊗[k] H →ₐ[k] R ⊗[k] S := Algebra.TensorProduct.map (AlgHom.id k R) (γ : H →ₐ[k] S)
  have hm : m.comp Algebra.TensorProduct.includeLeft = Algebra.TensorProduct.includeLeft :=
    AlgHom.ext fun r ↦ by simp [m]
  have hm' : m.comp Algebra.TensorProduct.includeRight =
      (Algebra.TensorProduct.includeRight : S →ₐ[k] R ⊗[k] S).comp (γ : H →ₐ[k] S) :=
    AlgHom.ext fun r ↦ by simp [m]
  have h : pointsMap k H m (pointsMap k H hW.algHom (pointsMap k H (PointFibre.centre R) u)) =
      pointsMap k H Algebra.TensorProduct.includeLeft (pointsMap k H (PointFibre.centre R) u) *
        Points.ofAlgHom k H (Algebra.TensorProduct.includeRight.comp (γ : H →ₐ[k] S)) := by
    rw [hu, map_mul, pointsMap_pointsMap Algebra.TensorProduct.includeLeft m, hm,
      Points.pointsMap_ofAlgHom, hm']
  refine nonempty_orbitIntegral_points D F hroot hev htor b hpos hb' hμ M φ u (m.comp hW.algHom)
    Algebra.TensorProduct.includeLeft ?_ (D.isIwahoriArc_of_centre b' fun s ↦ ?_)
  · rw [AlgHom.comp_assoc, hφ, ← AlgHom.comp_assoc, hm]
  · rw [map_mul, map_inv, pointsMap_centre, pointsMap_centre, ← pointsMap_pointsMap, h,
      inv_mul_cancel_left, Points.pointsMap_ofAlgHom, ← AlgHom.comp_assoc]
    exact hγ _

end SatakeTheory.MainEquivalence

end
