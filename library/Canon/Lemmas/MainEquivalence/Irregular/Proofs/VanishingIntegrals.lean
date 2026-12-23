import Canon.Lemmas.LanglandsStatement.Satake.ArcWindow
import Canon.Lemmas.MainEquivalence.Irregular.IwahoriArcs
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.IteratedIntegrals
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.WhittakerPullback
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.WhittakerSteps

/-!
# Vanishing of Whittaker integrals

The Whittaker integrals at the bundles changed by an arc and `t ^ μ` depend only on the jet of the
arc.  So they are values of the coefficients of the inner integrals, and vanish with them.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_whittakerIntegral_iso_of_centre`: arcs with equal values.
* `SatakeTheory.MainEquivalence.isZero_whittakerIntegral`: vanishing.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry HopfAlgebra TensorProduct
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor.Joint (derivedPullback)
open SatakeTheory.OneLabel (jetArc)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- The arc of a jet of an arc has the value of the arc at `t = 0`. -/
theorem pointsMap_centre_jetArc {S : Type u} [CommRing S] [Algebra k S] {m : ℕ} (hm : 0 < m)
    (u : ArcGroup k H S) : pointsMap k H (PointFibre.centre S) (jetArc (ArcGroup.jetPoint u m)) =
      pointsMap k H (PointFibre.centre S) u :=
  Points.toAlgHom_injective (AlgHom.ext fun a =>
    (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm.trans
      ((OneLabel.coeff_jetArc _ a hm).trans ((ArcGroup.jetPoint_coordinate u hm a).trans
        (PowerSeries.coeff_zero_eq_constantCoeff_apply _))))

variable [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {ι Λ : Type u} [Fintype ι] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b b' : D.P.Base} {B : BorelTorus k H Λ}
  {F₀ : RootDecomposition B.torus D.P} (hF : D.root = F₀.rootCurve) (hD : D.torus = B.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {μ : Λ →+ ℤ} (hμ : ∀ i ∈ b.support, 0 < D.P.root' i μ)
  {R : CommAlgCat.{u} k} {C : Type*} [Category* C] (M : LoopValues k H R C)
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] (φ : R →ₐ[k] S)

include hF hD hev hlpos hb' hμ in
/-- Arcs with the same value at `t = 0` give the same Whittaker integrals. -/
theorem nonempty_whittakerIntegral_iso_of_centre {u u' : ArcGroup k H S}
    (h : pointsMap k H (PointFibre.centre S) u = pointsMap k H (PointFibre.centre S) u') :
    Nonempty (M.whittakerIntegral D b (fun i => D.P.root' i μ) 0 φ (ArcGroup.toLoopGroup k H S u *
        constantLoop k H (.of k S) (D.tpow (.ofAdd μ))) ≅
      M.whittakerIntegral D b (fun i => D.P.root' i μ) 0 φ (ArcGroup.toLoopGroup k H S u' *
        constantLoop k H (.of k S) (D.tpow (.ofAdd μ)))) := by
  let W := MvPolynomial {i // b.IsPos i} S
  let j := IsScalarTower.toAlgHom k S W
  obtain ⟨n, hn⟩ : D.rootProduct b (fun i => HahnSeries.C (MvPolynomial.X i)) ∈
      (ArcGroup.toLoopGroup k H W).range :=
    D.rootProduct_mem b fun i => ⟨D.x i.1 (PowerSeries.C (MvPolynomial.X i)),
      (D.map_x _ _ _).trans (congrArg (D.x i.1) (HahnSeries.ofPowerSeries_C _))⟩
  let v := pointsMap k H (PowerSeries.mapAlgHom j) u
  let v' := pointsMap k H (PowerSeries.mapAlgHom j) u'
  have hv (u : ArcGroup k H S) : pointsMap k H (mapCoeffAlgHom j) (ArcGroup.toLoopGroup k H S u) =
      ArcGroup.toLoopGroup k H W (pointsMap k H (PowerSeries.mapAlgHom j) u) :=
    congr($((arcGroupToLoopGroup k H).naturality (CommAlgCat.ofHom j)) u).symm
  have hc : D.IsIwahoriArc b' ((v' * n)⁻¹ * (v * n)) := D.isIwahoriArc_of_centre b' fun ψ => by
    have h' : pointsMap k H (PointFibre.centre W) (v * n) =
        pointsMap k H (PointFibre.centre W) (v' * n) := by
      rw [map_mul, map_mul, pointsMap_centre, pointsMap_centre, h]
    rw [map_mul (pointsMap k H (PointFibre.centre W)), map_inv, h', inv_mul_cancel, map_one,
      map_one]
    exact one_mem _
  obtain ⟨i₀⟩ := nonempty_whittakerIntegral_iso M hF hD hev hlpos hμ φ
    (ArcGroup.toLoopGroup k H S u)
  obtain ⟨i₁⟩ := nonempty_whittakerIntegral_iso M hF hD hev hlpos hμ φ
    (ArcGroup.toLoopGroup k H S u')
  obtain ⟨i⟩ := nonempty_orbitIntegral_iso D F₀ hF hev hD b hlpos hb' hμ hc M (j.comp φ)
    (ArcGroup.toLoopGroup k H W (v' * n))
  rw [← map_mul, mul_inv_cancel_left, map_mul, map_mul, hn, ← hv, ← hv] at i
  exact ⟨i₀ ≪≫ Functor.isoWhiskerRight i _ ≪≫ i₁.symm⟩

include hF hD hev hlpos hb' hμ in
/-- **If the inner integrals have no coefficients, all Whittaker integrals vanish.** -/
theorem isZero_whittakerIntegral {m : ℕ} (hm : 0 < m) [Algebra.Smooth k (jetBase H R m)]
    {A : RightComodule k H (jetBase H R m)} (hA : IsJetAction A) {N : C}
    (h : IsZero ((unipotentIntegral D b hA.isAlgebraCoaction).obj ((jetIntegral m M D b μ).obj N)))
    (u : ArcGroup k H S) :
    IsZero ((M.whittakerIntegral D b (fun i => D.P.root' i μ) 0 φ (ArcGroup.toLoopGroup k H S u *
      constantLoop k H (.of k S) (D.tpow (.ofAdd μ)))).obj N) := by
  let ψ : jetBase H R m →ₐ[k] S :=
    Algebra.TensorProduct.lift φ (ArcGroup.jetPoint u m) fun _ _ => .all _ _
  have h₁ : ψ.comp (ofBase H R m).hom = φ :=
    Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => .all _ _
  have h₂ : ψ.comp (ofJets H R m) = ArcGroup.jetPoint u m :=
    Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ => .all _ _
  obtain ⟨i⟩ := nonempty_whittakerIntegral_iso_of_centre hF hD hev hlpos hb' hμ M φ
    (pointsMap_centre_jetArc hm u).symm
  obtain ⟨i₁⟩ := nonempty_jetIntegral_unipotentIntegral D F₀ hF hev hD b hlpos hb' hμ hm M hA
  obtain ⟨j⟩ := nonempty_whittakerIntegral_iso M hF hD hev hlpos hμ (ofBase H R m).hom
    (ArcGroup.toLoopGroup k H _ (jetArc (ofJets H R m)))
  obtain ⟨i₂⟩ := nonempty_whittakerIntegral_pullback M D b (fun i => D.P.root' i μ) 0
    (ofBase H R m).hom (ArcGroup.toLoopGroup k H _ (jetArc (ofJets H R m)) *
      constantLoop k H (.of k _) (D.tpow (.ofAdd μ))) ψ
  have h₃ : pointsMap k H (mapCoeffAlgHom ψ) (ArcGroup.toLoopGroup k H _ (jetArc (ofJets H R m)) *
      constantLoop k H (.of k _) (D.tpow (.ofAdd μ))) = ArcGroup.toLoopGroup k H S
        (jetArc (ArcGroup.jetPoint u m)) * constantLoop k H (.of k S) (D.tpow (.ofAdd μ)) := by
    rw [← h₂, ← OneLabel.map_jetArc]
    exact (map_mul (pointsMap k H (mapCoeffAlgHom ψ)) _ _).trans (congrArg₂ (· * ·)
      congr($((arcGroupToLoopGroup k H).naturality (CommAlgCat.ofHom ψ)) (jetArc _)).symm
      (map_constantLoop k H (CommAlgCat.ofHom ψ) _))
  rw [h₁, h₃] at i₂
  exact ((derivedPullback ψ).map_isZero (h.of_iso ((j ≪≫ i₁.symm).app N))).of_iso
    ((i ≪≫ i₂.symm).app N)

end SatakeTheory.MainEquivalence

end
