import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.GeneratorMultiplicative
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralExtension

/-!
# Sheaves that do not see central local systems

Let `K` be a central subgroup of an affine group `G`, with quotient `Q`.  If a sheaf on the local
systems of `G` is invariant under the local systems of `K`, its inverse images along two families of
local systems with the same image in `Q` are the same.

## Main results

* `SatakeTheory.MainEquivalence.exists_areNaturallyEquivalentOver_fst_snd`: families of pairs.
* `SatakeTheory.MainEquivalence.pullbackClass_eq_of_invariant`: the theorem.
-/

universe u

open CategoryTheory SSet AlgebraicGeometry DerivedGeometry LanglandsStatement TensorProduct
open DerivedGeometry.Prestack InfinityCat RightComodule LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Families of pairs of points with one image come from a model of the fibre product. -/
theorem exists_areNaturallyEquivalentOver_fst_snd {k : Type u} [CommRing k] {P G Q Z : Prestack k}
    {f : G ⟶ Q} {t : P ⟶ fibreProduct f f} (ht : InfinityCat.IsEquivalence t.hom.left)
    {a b : Z ⟶ G} (h : AreNaturallyEquivalentOver Q.proj (a ≫ f).hom.left (b ≫ f).hom.left) :
    ∃ s : Z ⟶ P,
      AreNaturallyEquivalentOver G.proj (s ≫ t ≫ fibreProduct.fst f f).hom.left a.hom.left ∧
        AreNaturallyEquivalentOver G.proj (s ≫ t ≫ fibreProduct.snd f f).hom.left b.hom.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨l, hl, hl'⟩ := pathFibreProduct.exists_map_of_areNaturallyEquivalentOver a.hom b.hom h
  obtain ⟨-, g, hg, -, h₂⟩ := ht.isEquivalenceOver P.property.isCoCartesianFibration
    (fibreProduct f f).property.isCoCartesianFibration (Over.w t.hom)
  have := G.property.innerFibration
  have key (p : (fibreProduct f f).obj ⟶ G.obj) :
      AreNaturallyEquivalentOver G.proj (l.left ≫ (g ≫ t.hom.left) ≫ p.left)
        (l.left ≫ 𝟙 (fibreProduct f f).obj.left ≫ p.left) :=
    CatTransfer.areNaturallyEquivalentOver_comp_left l.left
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := G.proj) p.left (Over.w p) h₂)
  exact ⟨ObjectProperty.homMk (l ≫ Over.homMk g hg), hl ▸ key (pathFibreProduct.fst _ _),
    hl' ▸ key (pathFibreProduct.snd _ _)⟩

variable {k : Type u} [Field k] [CharZero k] {A B C : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [CommRing C]
  [HopfAlgebra k C] [Algebra.FiniteType k C] {φ : A →ₐc[k] B} {i : B →ₐc[k] C}
  {BA BB BCB : Prestack k} {ηA : classifyingPoints k A ⟶ BA.obj}
  {ηB : classifyingPoints k B ⟶ BB.obj} {ηCB : classifyingPoints k (C ⊗[k] B) ⟶ BCB.obj}
  (X : Over (Spec (CommRingCat.of k)))

/-- **Sheaves that do not see central local systems**: their inverse images along a family of local
systems of `G` depend only on the family of local systems of the quotient by a central subgroup. -/
theorem pullbackClass_eq_of_invariant (hφ : Function.Injective φ)
    (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φ : A →ₐ[k] B).range)
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k B R),
      Commute (pointsPrecomp i R z) g)
    (hA : IsClassifyingStack k A ηA) (hB : IsClassifyingStack k B ηB)
    (hCB : IsClassifyingStack k (C ⊗[k] B) ηCB) {q : BB ⟶ BA}
    (hq : IsInducedClassifyingMap φ ηB ηA q) {m j : B →ₐc[k] C ⊗[k] B}
    (hm : ∀ b, m b = i.toCoalgHom.toLinearMap.rTensor B (Coalgebra.comul b))
    (hj : ∀ b, j b = 1 ⊗ₜ b) {a p : BCB ⟶ BB} (ha : IsInducedClassifyingMap m ηCB ηB a)
    (hp : IsInducedClassifyingMap j ηCB ηB p) {c : SheafClasses (localSystems X BB)}
    (hac : pullbackClass (localSystemsMap X a) c = pullbackClass (localSystemsMap X p) c)
    {Z : Prestack k} {x y : Z ⟶ localSystems X BB}
    (hxy : AreNaturallyEquivalentOver (localSystems X BA).proj
      (x ≫ localSystemsMap X q).hom.left (y ≫ localSystemsMap X q).hom.left) :
    pullbackClass x c = pullbackClass y c := by
  obtain ⟨t, ht₁, ht₂, ht⟩ := exists_isEquivalence_fibreProduct_localSystemsMap X hφ h hc hA hB hCB
    hq hm hj ha hp
  obtain ⟨s, h₁, h₂⟩ := exists_areNaturallyEquivalentOver_fst_snd ht hxy
  rw [ht₁] at h₁
  rw [ht₂] at h₂
  rw [← pullbackClass_eq_of_areNaturallyEquivalentOver h₁, ← pullbackClass_pullbackClass, hac,
    pullbackClass_pullbackClass, pullbackClass_eq_of_areNaturallyEquivalentOver h₂]

end SatakeTheory.MainEquivalence
