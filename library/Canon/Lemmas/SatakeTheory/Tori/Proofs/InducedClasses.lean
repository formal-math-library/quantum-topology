import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PoincareOfModel
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport

/-!
# Classes of sheaves along induced maps of local systems

Maps of classifying stacks induced by one homomorphism are homotopic, so the maps of local systems
they give pull classes of sheaves back in the same way, and composites of induced maps are induced
by the composite homomorphism.

## Main results

* `SatakeTheory.Tori.isInducedClassifyingMap_comp`: composites.
* `SatakeTheory.Tori.pullbackClass_localSystemsMap_eq`: classes do not depend on the induced map.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
open InfinityCat (AreNaturallyEquivalentOver)

namespace SatakeTheory.Tori

section Induced

variable {k : Type u} [CommRing k] {H H₁ H₂ : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {Z Z₁ Z₂ : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} {η₁ : classifyingPoints k H₁ ⟶ Z₁.obj}
  {η₂ : classifyingPoints k H₂ ⟶ Z₂.obj} {π : H₁ →ₐc[k] H} {ρ : H₂ →ₐc[k] H₁}

/-- **A composite of induced maps is induced by the composite.** -/
theorem isInducedClassifyingMap_comp {f : Z ⟶ Z₁} {g : Z₁ ⟶ Z₂}
    (hf : IsInducedClassifyingMap π η η₁ f) (hg : IsInducedClassifyingMap ρ η₁ η₂ g) :
    IsInducedClassifyingMap (π.comp ρ) η η₂ (f ≫ g) := by
  have := animatedAlgebras.quasicategory k
  have h₁ := InfinityCat.areNaturallyEquivalentOver_comp_overHom Z₂.property g.hom hf
  have h₂ := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left
    (classifyingPointsMap π).left hg
  have h := InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans
    (SSet.leftFibrations.isCoCartesianFibration Z₂.property)
    (by simpa only [Category.assoc] using h₁) h₂
  change AreNaturallyEquivalentOver Z₂.proj (η.left ≫ f.hom.left ≫ g.hom.left) _
  rw [classifyingPointsMap_comp]
  simpa only [Category.assoc, Over.comp_left] using h

/-- Maps of classifying stacks induced by one homomorphism are homotopic. -/
theorem areNaturallyEquivalentOver_of_induced (hη : IsClassifyingStack k H η)
    (h₁ : IsClassifyingStack k H₁ η₁) {f f' : Z ⟶ Z₁} (hf : IsInducedClassifyingMap π η η₁ f)
    (hf' : IsInducedClassifyingMap π η η₁ f') :
    AreNaturallyEquivalentOver Z₁.proj f.hom.left f'.hom.left := by
  have := animatedAlgebras.quasicategory k
  have hq := SSet.leftFibrations.isCoCartesianFibration Z₁.property
  exact SSet.IsUniversalMapTo.areNaturallyEquivalentOver hη Z₁.property h₁.2.1
    (f := f.hom) (f' := f'.hom) (InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq hf
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hq hf'))

end Induced

variable {k : Type u} [Field k] [CharZero k] {H H₁ : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H₁] [HopfAlgebra k H₁] {Z Z₁ : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {η₁ : classifyingPoints k H₁ ⟶ Z₁.obj} {π : H₁ →ₐc[k] H}

/-- **Classes pulled back along induced maps of local systems depend on the homomorphism only.** -/
theorem pullbackClass_localSystemsMap_eq (X : Over (Spec (CommRingCat.of k)))
    (hη : IsClassifyingStack k H η) (h₁ : IsClassifyingStack k H₁ η₁) {f f' : Z ⟶ Z₁}
    (hf : IsInducedClassifyingMap π η η₁ f) (hf' : IsInducedClassifyingMap π η η₁ f')
    (Y : Prestack k) :
    pullbackClass (prod.map (localSystemsMap X f) (𝟙 Y)) =
      pullbackClass (prod.map (localSystemsMap X f') (𝟙 Y)) :=
  LanglandsSpectral.pullbackClass_prodMap_eq (areNaturallyEquivalentOver_localSystemsMap X
    (areNaturallyEquivalentOver_of_induced hη h₁ hf hf'))

end SatakeTheory.Tori

end
