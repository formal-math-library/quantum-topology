import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmoothBaseChange
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPointMaps
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegralInvariance

/-!
# Integrals over Whittaker orbits and changes of the base

The integral over a Whittaker orbit commutes with changes of the base. So it is the same at two
points whose arcs differ by an arc in the opposite Iwahori subgroup.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_orbitIntegral_pullback`: changes of the base.
* `SatakeTheory.MainEquivalence.nonempty_orbitIntegral_points`: points with equivalent arcs.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

section

variable {k H R₀ : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing R₀]
  [Algebra k R₀]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {C : Type*} [Category* C] (M : LoopValues k H R₀ C) {ι : Type u} [Finite ι] {X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) (m : ι → ℤ) (ν : Y)
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] (φ : R₀ →ₐ[k] S)
  (g : LoopGroup k H S)

/-- **The orbit integral commutes with changes of the base.** -/
theorem nonempty_orbitIntegral_pullback {S' : Type u} [CommRing S'] [Algebra k S']
    [Algebra.Smooth k S'] (f : S →ₐ[k] S') :
    Nonempty (M.orbitIntegral D b m ν φ g ⋙ derivedPullback f ≅
      M.orbitIntegral D b m ν (f.comp φ) (pointsMap k H (mapCoeffAlgHom f) g)) := by
  let σ := D.OrbitIndex b m ν
  let j := IsScalarTower.toAlgHom k S (MvPolynomial σ S)
  let j' := IsScalarTower.toAlgHom k S' (MvPolynomial σ S')
  let F : MvPolynomial σ S →ₐ[k] MvPolynomial σ S' := MvPolynomial.mapAlgHom f
  have hF : F.comp j = j'.comp f := AlgHom.ext fun s => MvPolynomial.map_C _ _
  have : Algebra.Smooth S (MvPolynomial σ S) := ⟨inferInstance, inferInstance⟩
  have hj : j.toRingHom.Smooth := RingHom.smooth_algebraMap.2 this
  obtain ⟨i⟩ := nonempty_directImage_comp_derivedPullback hj
    (CommAlgCat.isPushout_mvPolynomial f σ)
  obtain ⟨i'⟩ := M.pullback (j.comp φ) (pointsMap k H (mapCoeffAlgHom j) g * D.orbitPoint b m ν S) F
  have h1 : pointsMap k H (mapCoeffAlgHom F) (pointsMap k H (mapCoeffAlgHom j) g *
      D.orbitPoint b m ν S) = pointsMap k H (mapCoeffAlgHom j')
        (pointsMap k H (mapCoeffAlgHom f) g) * D.orbitPoint b m ν S' := by
    rw [map_mul, D.map_orbitPoint b m ν f, pointsMap_pointsMap, pointsMap_pointsMap,
      ← LaurentSeries.mapCoeffAlgHom_comp, ← LaurentSeries.mapCoeffAlgHom_comp, hF]
  rw [h1, ← AlgHom.comp_assoc, hF, AlgHom.comp_assoc] at i'
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i' (directImage j')⟩

end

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

include hroot hev htor hpos hb' hμ in
/-- **The orbit integral is the same at points** that differ by an arc in the opposite Iwahori
subgroup. -/
theorem nonempty_orbitIntegral_points {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]
    (f₀ f₁ : R →ₐ[k] S) (hφ : f₀.comp φ = f₁.comp φ)
    (hu : D.IsIwahoriArc b' ((pointsMap k H (PowerSeries.mapAlgHom f₁) u)⁻¹ *
      pointsMap k H (PowerSeries.mapAlgHom f₀) u)) :
    Nonempty (M.orbitIntegral D b (fun _ ↦ -1) μ φ (ArcGroup.toLoopGroup k H R u) ⋙
        derivedPullback f₀ ≅ M.orbitIntegral D b (fun _ ↦ -1) μ φ
          (ArcGroup.toLoopGroup k H R u) ⋙ derivedPullback f₁) := by
  have h (f : R →ₐ[k] S) : pointsMap k H (mapCoeffAlgHom f) (ArcGroup.toLoopGroup k H R u) =
      ArcGroup.toLoopGroup k H S (pointsMap k H (PowerSeries.mapAlgHom f) u) :=
    congr($((arcGroupToLoopGroup k H).naturality (CommAlgCat.ofHom f)) u).symm
  obtain ⟨i₀⟩ := nonempty_orbitIntegral_pullback M D b (fun _ ↦ -1) μ φ
    (ArcGroup.toLoopGroup k H R u) f₀
  obtain ⟨i₁⟩ := nonempty_orbitIntegral_pullback M D b (fun _ ↦ -1) μ φ
    (ArcGroup.toLoopGroup k H R u) f₁
  obtain ⟨i⟩ := nonempty_orbitIntegral_iso D F hroot hev htor b hpos hb' hμ hu M (f₁.comp φ)
    (pointsMap k H (mapCoeffAlgHom f₁) (ArcGroup.toLoopGroup k H R u))
  rw [h f₁, ← map_mul, mul_inv_cancel_left, ← h, ← h, ← hφ] at i
  exact ⟨i₀ ≪≫ i ≪≫ eqToIso (by rw [hφ]) ≪≫ i₁.symm⟩

end SatakeTheory.MainEquivalence

end
