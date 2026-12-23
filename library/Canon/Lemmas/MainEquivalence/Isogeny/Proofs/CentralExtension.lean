import Canon.Lemmas.MainEquivalence.Isogeny.LocalSystemsFibreProduct
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GerbeFibreProduct
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.UniversalModel
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.UniversalPathPairs

/-!
# Local systems along a central extension

Let `K = Spec C` be a central subgroup of an affine algebraic group `G = Spec B` over a field of
characteristic zero and `G ⟶ Q = Spec A` a torsor under `K`.  The classifying stack of `K × G` is
the fibre product of that of `G` with itself over that of `Q`, by the product of `K` and `G` and the
projection to `G`.  So local systems of `K × G` are pairs of local systems of `G` with a path
between their images in `Q`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isEquivalence_fibreProduct`: classifying stacks.
* `SatakeTheory.MainEquivalence.exists_isEquivalence_fibreProduct_localSystemsMap`: local systems.
-/

universe u

open CategoryTheory Limits SSet AlgebraicGeometry DerivedGeometry LanglandsStatement TensorProduct
open DerivedGeometry.Prestack InfinityCat RightComodule

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A B C : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [CommRing C]
  [HopfAlgebra k C] [Algebra.FiniteType k C] {φ : A →ₐc[k] B} {i : B →ₐc[k] C}
  {BA BB BCB : Prestack k} {ηA : classifyingPoints k A ⟶ BA.obj}
  {ηB : classifyingPoints k B ⟶ BB.obj} {ηCB : classifyingPoints k (C ⊗[k] B) ⟶ BCB.obj}
  (X : Over (Spec (CommRingCat.of k))) (hφ : Function.Injective φ)
  (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φ : A →ₐ[k] B).range)
  (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k B R),
    Commute (pointsPrecomp i R z) g)
  (hA : IsClassifyingStack k A ηA) (hB : IsClassifyingStack k B ηB)
  (hCB : IsClassifyingStack k (C ⊗[k] B) ηCB) {q : BB ⟶ BA}
  (hq : IsInducedClassifyingMap φ ηB ηA q) {m j : B →ₐc[k] C ⊗[k] B}
  (hm : ∀ b, m b = i.toCoalgHom.toLinearMap.rTensor B (Coalgebra.comul b))
  (hj : ∀ b, j b = 1 ⊗ₜ b) {a p : BCB ⟶ BB} (ha : IsInducedClassifyingMap m ηCB ηB a)
  (hp : IsInducedClassifyingMap j ηCB ηB p)

include hφ h hc hA hB hCB hq hm hj ha hp

/-- **Classifying stacks along a central extension**: that of `K × G` is the fibre product of that
of `G` with itself over that of `Q`. -/
theorem exists_isEquivalence_fibreProduct :
    ∃ t : BCB ⟶ fibreProduct q q, t ≫ fibreProduct.fst _ _ = a ∧ t ≫ fibreProduct.snd _ _ = p ∧
      InfinityCat.IsEquivalence t.hom.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨W, φ', e, η', hφ', he, heφ, hη', hφη, hee⟩ := exists_universalModel hB hA.1
    (f := q.hom) (g := classifyingPointsMap φ ≫ ηA) hq
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := exists_isUniversalMapTo_strict hφ h hc hm hj hA hη' hφ' hφη
  have key {b : BCB ⟶ BB} {n : B →ₐc[k] C ⊗[k] B} (hb : IsInducedClassifyingMap n ηCB ηB b) :
      AreNaturallyEquivalentOver W.hom (ηCB ≫ b.hom ≫ e).left
        (classifyingPointsMap n ≫ η').left := by
    have hW := hη'.1.isCoCartesianFibration
    have := hW.1
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom) e.left (Over.w e) hb
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (classifyingPointsMap n).left hee
    exact CatTransfer.areNaturallyEquivalentOver_trans hW h₁ h₂
  obtain ⟨t, ht₁, ht₂, ht⟩ := exists_isEquivalence_pathFibreProduct hB.1 hA.2.1 hη'.2.1 hφ' he heφ
    hCB hθ (a := a.hom) (p := p.hom) (hθ₁ ▸ key ha) (hθ₂ ▸ key hp)
  exact ⟨ObjectProperty.homMk t, ObjectProperty.hom_ext _ ht₁, ObjectProperty.hom_ext _ ht₂, ht⟩

/-- **Local systems along a central extension**: those of `K × G` are pairs of local systems of `G`
with a path between their images in `Q`. -/
theorem exists_isEquivalence_fibreProduct_localSystemsMap :
    ∃ t : localSystems X BCB ⟶ fibreProduct (localSystemsMap X q) (localSystemsMap X q),
      t ≫ fibreProduct.fst _ _ = localSystemsMap X a ∧
        t ≫ fibreProduct.snd _ _ = localSystemsMap X p ∧ InfinityCat.IsEquivalence t.hom.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨t, ht₁, ht₂, ht⟩ := exists_isEquivalence_fibreProduct hφ h hc hA hB hCB hq hm hj ha hp
  have hF : leftFibrations (fibreProduct q q).proj := (fibreProduct q q).property
  obtain ⟨-, g, hg, h₁, h₂⟩ := ht.isEquivalenceOver BCB.property.isCoCartesianFibration
    hF.isCoCartesianFibration (Over.w t.hom)
  let g' : fibreProduct q q ⟶ BCB := ObjectProperty.homMk (Over.homMk g hg)
  have he := isEquivalence_localSystemsMap X (f := t) (g := g')
    (CatTransfer.areNaturallyEquivalentOver_symm BCB.property.isCoCartesianFibration h₁) h₂
  let I := localSystemsFibreProductIso X q q
  have : IsIso I.hom.hom.left :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map I.hom))
  have := quasicategory_of_leftFibrations (localSystems X (fibreProduct q q)).property
  have := quasicategory_of_leftFibrations
    (fibreProduct (localSystemsMap X q) (localSystemsMap X q)).property
  refine ⟨localSystemsMap X t ≫ I.hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, localSystemsFibreProductIso_hom_fst, ← localSystemsMap_comp, ht₁]
  · rw [Category.assoc, localSystemsFibreProductIso_hom_snd, ← localSystemsMap_comp, ht₂]
  · exact he.comp (isEquivalence_of_isIso_map I.hom.hom.left)

end SatakeTheory.MainEquivalence
