import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.InfinityCat.MarkedDescent.HomotopyInverse

/-!
# Sections descend along a pointwise equivalence of prestacks

A map of prestacks that is a weak homotopy equivalence on the spaces of points of every animated
algebra has an inverse up to homotopies over animated algebras.  So coCartesian sections of
modules descend along the map of dg points.

## Main results

* `SatakeTheory.ModuleFibre.descends_dgPointsMap`
* `SatakeTheory.ModuleFibre.descends_deRhamMap`: for the de Rham prestacks of prestacks in groupoids
  it is enough to be an equivalence over every reduced algebra.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.ModuleFibre

variable {k : Type u} [CommRing k]

/-- **Sections descend along a pointwise equivalence of prestacks.** -/
theorem descends_dgPointsMap {Y Z : Prestack k}
    [SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
    (hp : InnerFibration (moduleFamilyProj k)) (f : Y ⟶ Z)
    (hf : ∀ A : (animatedAlgebras k) _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map Y.proj (SSet.const (X := Δ[0]) A) Z.proj (SSet.const A) (Hom.points f) (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans (Hom.points_proj f).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    MarkedPair.Descends (moduleFamilyProj k)
      (lift (dgPoints.algebra Z) (SSet.const (NFin.pt 1))) (dgPointsMap f) := by
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    SSet.leftFibrations.exists_inverse_over Y.property Z.property (Hom.points f)
      (Hom.points_proj f) hf
  let g' : Z ⟶ Y := ObjectProperty.homMk (Over.homMk g hg)
  have hb : ∀ {W : SSet.{u + 1}} {K : Prestack k} (h : W ⟶ dgPoints K) (a : W ⟶ DGAlgebra k)
      (_ : h ≫ dgPoints.algebra K = a),
      h ≫ lift (dgPoints.algebra K) (SSet.const (NFin.pt 1)) = lift a (SSet.const (NFin.pt 1)) :=
    fun h a e => by rw [comp_lift, e, SSet.comp_const]
  have hY : dgPointsMap f ≫ lift (dgPoints.algebra Z) (SSet.const (NFin.pt 1)) =
      lift (dgPoints.algebra Y) (SSet.const (NFin.pt 1)) := hb _ _ (dgPointsMap_algebra f)
  have hZ : dgPointsMap g' ≫ lift (dgPoints.algebra Y) (SSet.const (NFin.pt 1)) =
      lift (dgPoints.algebra Z) (SSet.const (NFin.pt 1)) := hb _ _ (dgPointsMap_algebra g')
  have hv : ∀ {K : Prestack k} (h : (dgPoints K : SSet.{u + 1}) ⊗ Δ[1] ⟶ dgPoints K)
      (_ : h ≫ dgPoints.algebra K = fst _ _ ≫ dgPoints.algebra K),
      h ≫ lift (dgPoints.algebra K) (SSet.const (NFin.pt 1)) =
        fst _ _ ≫ lift (dgPoints.algebra K) (SSet.const (NFin.pt 1)) :=
    fun h e => (hb _ _ e).trans (hb _ _ rfl).symm
  have := MarkedPair.quasicategory_sectionsOver hp
    (lift (dgPoints.algebra Z) (SSet.const (NFin.pt 1)))
  have := MarkedPair.quasicategory_sectionsOver hp
    (dgPointsMap f ≫ lift (dgPoints.algebra Z) (SSet.const (NFin.pt 1)))
  have hs : dgPointsMap g' ≫ dgPointsMap f ≫
      lift (dgPoints.algebra Z) (SSet.const (NFin.pt 1)) =
        lift (dgPoints.algebra Z) (SSet.const (NFin.pt 1)) := by rw [hY, hZ]
  refine ⟨inferInstance, inferInstance, MarkedPair.restriction _ (dgPointsMap g') hs, ?_, ?_⟩
  · rw [MarkedPair.restriction_comp rfl hs]
    have h := MarkedPair.areNaturallyEquivalent_restriction hp (dgPointsHomotopy Ψ hΨ)
      (hv _ (dgPointsHomotopy_algebra _ _))
      ((ι₀_dgPointsHomotopy Ψ hΨ (f := 𝟙 Z) hΨ₀).trans (dgPointsMap_id _))
      ((ι₁_dgPointsHomotopy Ψ hΨ (f := g' ≫ f) hΨ₁).trans (dgPointsMap_comp _ _))
      (Category.id_comp _) ((Category.assoc _ _ _).trans hs)
    rw [MarkedPair.restriction_id] at h
    exact h
  · rw [MarkedPair.restriction_comp hs rfl]
    have h := MarkedPair.areNaturallyEquivalent_restriction hp (dgPointsHomotopy Φ hΦ)
      (v := dgPointsMap f ≫ lift (dgPoints.algebra Z) (SSet.const (NFin.pt 1)))
      (by rw [hY]; exact hv _ (dgPointsHomotopy_algebra _ _))
      ((ι₀_dgPointsHomotopy Φ hΦ (f := f ≫ g') hΦ₀).trans (dgPointsMap_comp _ _))
      ((ι₁_dgPointsHomotopy Φ hΦ (f := 𝟙 Y) hΦ₁).trans (dgPointsMap_id _))
      (by rw [Category.assoc, hs]) (Category.id_comp _)
    rw [MarkedPair.restriction_id] at h
    exact h

/-- **Sections descend along the map of de Rham prestacks** of a morphism that is an equivalence
over every reduced algebra. -/
theorem descends_deRhamMap {X Y : ClassicalPrestack k}
    [SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
    (hp : InnerFibration (moduleFamilyProj k)) (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (hF : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq F R)).IsEquivalence) :
    MarkedPair.Descends (moduleFamilyProj k)
      (lift (dgPoints.algebra Y.deRham) (SSet.const (NFin.pt 1)))
      (dgPointsMap (ClassicalPrestack.deRhamMap F)) :=
  descends_dgPointsMap hp _ (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap F hF)

end SatakeTheory.ModuleFibre
