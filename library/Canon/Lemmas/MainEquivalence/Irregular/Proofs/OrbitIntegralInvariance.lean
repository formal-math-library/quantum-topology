import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.IsomorphismInverseImage
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegral
import Canon.Lemmas.MainEquivalence.Irregular.WhittakerPoints

/-!
# Invariance of the integrals over Whittaker orbits

The opposite Iwahori subgroup acts on the orbit of `t ^ μ` under the arcs in `N` that are `1` at
`t = 0`.  So an arc in this subgroup does not change the integral over the orbit.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_orbitIntegral_iso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory

open CoarseFunctor.Joint

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) (b : D.P.Base) (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]
  {b' : D.P.Base} (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {μ : X →+ ℤ}
  (hμ : ∀ i ∈ b.support, 0 < D.P.root' i μ) {c : ArcGroup k H S} (hc : D.IsIwahoriArc b' c)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R₀ : Type u} [CommRing R₀] [Algebra k R₀] {C : Type*} [Category* C] (M : LoopValues k H R₀ C)
  (φ : R₀ →ₐ[k] S) (g : LoopGroup k H S)

include hroot hev htor hpos hb' hμ hc in
/-- **The orbit integral is invariant** under the opposite Iwahori subgroup. -/
theorem nonempty_orbitIntegral_iso :
    Nonempty (M.orbitIntegral D b (fun _ ↦ -1) μ φ (g * ArcGroup.toLoopGroup k H S c) ≅
      M.orbitIntegral D b (fun _ ↦ -1) μ φ g) := by
  obtain ⟨σ, a, ha⟩ := exists_orbitPoint_mul D F hroot hev htor b hpos hb' hμ hc
  let A := MvPolynomial (D.OrbitIndex b (fun _ ↦ -1) μ) S
  let j := IsScalarTower.toAlgHom k S A
  let τ : A ≃ₐ[k] A := σ.restrictScalars k
  have h : τ.toAlgHom.comp j = j := AlgHom.ext σ.commutes
  let W := D.orbitPoint b (fun _ ↦ -1) μ S
  have h1 : pointsMap k H (mapCoeffAlgHom τ.toAlgHom) (pointsMap k H (mapCoeffAlgHom j)
      (g * ArcGroup.toLoopGroup k H S c) * W) =
        pointsMap k H (mapCoeffAlgHom j) g * W * ArcGroup.toLoopGroup k H A a := by
    have h2 := eq_mul_of_inv_mul_eq ha.symm
    rw [map_mul (pointsMap k H (mapCoeffAlgHom j)), mul_assoc, map_mul, mul_assoc,
      pointsMap_pointsMap, ← LaurentSeries.mapCoeffAlgHom_comp, h]
    exact congrArg _ h2
  obtain ⟨i⟩ := M.pullback (j.comp φ) (pointsMap k H (mapCoeffAlgHom j)
    (g * ArcGroup.toLoopGroup k H S c) * W) τ.toAlgHom
  obtain ⟨i'⟩ := M.arc (j.comp φ) (pointsMap k H (mapCoeffAlgHom j) g * W) a
  rw [h1, ← AlgHom.comp_assoc, h] at i
  exact ⟨Functor.isoWhiskerRight ((Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (asIso (directImageAdjunction τ.toAlgHom).unit) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (i ≪≫ i') _) (directImage j) ≪≫
      Functor.isoWhiskerLeft _ ((directImageComp j τ.toAlgHom).symm ≪≫
        eqToIso (congrArg directImage h))⟩

end MainEquivalence

end SatakeTheory

end
