import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.DimensionAtlas
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ShriekBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ShriekOnCharts

/-!
# Shriek images in the gerbe of square roots are bounded below

Let `δ` be the dimension of the stack of bundles. A crystal with unit values on a smooth affine
scheme of dimension at most `r` has a shriek image along each map to the gerbe of square roots of a
line. Its cohomology on charts vanishes below the degree `δ - r`.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_chartCohomology_of_isUniversalArrow`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet Opposite AlgebraicGeometry ClassicalLanglands
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement InfinityCat
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {δ : ℤ}
  (hδ : (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k)))).IsSmoothOfDimension δ)

include hG hδ

/-- **Shriek images in the gerbe are bounded below**: the case of crystals with unit values. -/
theorem isZero_chartCohomology_of_isUniversalArrow {R : CommAlgCat.{u} k} [Algebra.Smooth k R]
    {r : ℕ} (hr : ∀ p, Module.rankAtStalk (R := R) Ω[R⁄k] p ≤ r) {Y : Over (Spec (.of k))}
    (i : (algSpec (CommRingCat.of k)).obj (op R) ≅ Y)
    (h : (schemePointsPrestack Y).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    {M : (QCoh (schemeDeRham Y) : SSet.{u + 1}) _⦋0⦌} (hM : HasUnitValues M)
    {B : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    {e : Edge M ((underlyingPullback (deRhamMap h)).app _ B)}
    (he : IsUniversalArrow (underlyingPullback (deRhamMap h)) e) {m : ℤ} (hm : m + r < δ)
    (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
    (hw : (squareRootGerbe L).HasInfinitesimalLifting w) :
    Limits.IsZero ((chartCohomology w m).obj
      (hoObj B : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham))) := by
  obtain ⟨Λ, t, n, ht, hΛ⟩ := Vanishing.exists_dimensionAtlas hG L hδ
  have (l : Λ) := (ht l).2.1
  refine isZero_chartCohomology_of_charts t (fun x _ p => ?_)
    (hasFibreProducts_squareRootGerbe_bunStack L) (fun l => (ht l).1) (fun l => ?_) w hw
  · obtain ⟨b, m, hm, hp, l, hl⟩ := hΛ x p
    exact ⟨l, b, m, hl, hm, hp⟩
  obtain ⟨hl, _, ⟨ct⟩, hrel⟩ := ht l
  -- the universal point
  let a : (schemePointsPrestack Y).obj := ⟨R, i.hom⟩
  let T := algSpec.fullyFaithful (R := CommRingCat.of k)
  let ha : Limits.IsInitial a := Limits.IsInitial.ofUniqueHom
    (fun z => ⟨(T.preimage (X := op z.1) (Y := op R) (z.2 ≫ i.inv)).unop, by
      refine (congrArg (· ≫ i.hom) (T.map_preimage _)).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (z.2 ≫ ·) i.inv_hom_id).trans
        (Category.comp_id _))⟩)
    fun z f => CategoryOfElements.ext _ _ _ (Quiver.Hom.op_inj (T.map_injective
      ((Iso.eq_comp_inv i).2 f.2 |>.trans (T.map_preimage _).symm)))
  obtain ⟨c, m₀, m₁, hc, hfin⟩ := hasFibreProducts_squareRootGerbe_bunStack L (h.obj a) (t l)
  have ea : (squareRootGerbe L).p.obj (h.obj a) = R := h.w_obj a
  have hz : Algebra.Smooth k ((squareRootGerbe L).p.obj (h.obj a)) := by rwa [ea]
  have := hfin inferInstance inferInstance
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj c) :=
    smooth_of_smooth_map (smooth_of_coproduct hl hc)
  have hr' : ∀ p, Module.rankAtStalk (R := (squareRootGerbe L).p.obj (h.obj a))
      Ω[(squareRootGerbe L).p.obj (h.obj a)⁄k] p ≤ r := by rwa [ea]
  have hd := hrel _ c m₀ m₁ r hc hz hr'
  obtain ⟨f, N, _, η, hη⟩ := exists_isUniversalArrowTo_chartComplex h ha
    (exists_smooth_coproduct_of_lifting hG L hl) hc hM he
  let S := (chartComplex (t l)).obj (hoObj B :
    StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham))
  change Limits.IsZero ((DerivedCategory.homologyFunctor _ m).obj S)
  rcases isEmpty_or_nonempty (PrimeSpectrum ((squareRootGerbe L).p.obj c)) with hC | ⟨⟨p⟩⟩
  · have := PrimeSpectrum.isEmpty_iff_subsingleton.1 hC
    let := SmoothCrystals.functionsModule N
    have hN : Limits.IsZero N := ModuleCat.isZero_of_iff_subsingleton.2
      (Module.subsingleton ((squareRootGerbe L).p.obj c) N)
    refine Functor.map_isZero _ ((Limits.IsZero.iff_id_eq_zero S).2 ((hη S).1 ?_))
    exact (Functor.map_isZero (DerivedCategory.singleFunctor _ 0) hN).eq_of_src _ _
  · have hp := hd p
    obtain ⟨d, hd'⟩ := Int.eq_ofNat_of_zero_le (a := r + n l - δ) (by omega)
    have := isGE_of_isUniversalArrowTo (d := d) ct (fun q => by have := hd q; omega) f hη
    exact DerivedCategory.isZero_of_isGE S (n l - d) m (by omega)

end SatakeTheory.CoarseFunctor.Joint

end
