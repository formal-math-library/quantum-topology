import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Equivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Proofs.SchemeStackFunctors
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SchemeStacks.Proofs.Product
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothDescent.AtlasVanishing

/-!
# Kernel functors along a comparison of prestacks

If pullback of sheaves along `c : Z ⟶ V × A` is an equivalence, the functor of a kernel on
`V × A` is naturally equivalent to that of its pullback on `Z`, for some right adjoint of pullback
along `Z ⟶ A`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `LanglandsSpectral.RankOne.exists_kernelFunctor_comparison`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hM : IsCoCartesianFamily (moduleFamilyProj k)) {Z V A : Prestack k}

include hM in
/-- The kernel functor on a product is that of the pulled back kernel. -/
theorem exists_kernelFunctor_comparison (c : Z ⟶ Prestack.prod V A)
    (hc : InfinityCat.IsEquivalence (underlyingPullback c)) {f : Z ⟶ V} {g : Z ⟶ A}
    (hf : c ≫ prod.fst V A = f) (hg : c ≫ prod.snd V A = g)
    {T : (QCoh Z : SSet.{u + 1}) ⊗ (QCoh Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (hT : (qcohMonoidal hM Z).IsTensorProduct T) {K : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {K₀ : (QCoh (Prestack.prod V A) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge ((underlyingPullback c).app _ K₀) K) (he : InfinityCat.IsInvertibleEdge e)
    {T₀ : (QCoh (Prestack.prod V A) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod V A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod V A) : SSet.{u + 1})} (hT₀ :
      (qcohMonoidal hM (Prestack.prod V A)).IsTensorProduct T₀)
    {S₀ : underlyingQCat (qcohMonoidal hM (Prestack.prod V A)) ⟶ underlyingQCat (qcohMonoidal hM A)}
    (adjS₀ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hM A)
      (D := qcohMonoidal hM (Prestack.prod V A)) (isSymMonFunctor_pullback hM (prod.snd V A))) S₀) :
    ∃ R : underlyingQCat (qcohMonoidal hM Z) ⟶ underlyingQCat (qcohMonoidal hM A),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback g)) R) ∧
      AreNaturallyEquivalent (underlyingPullback f ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ R.hom)
        (underlyingPullback (prod.fst V A) ≫ (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hM Z)).property
  let cc : underlyingQCat (qcohMonoidal hM (Prestack.prod V A)) ⟶
    underlyingQCat (qcohMonoidal hM Z) :=
    underlyingFunctor (C := qcohMonoidal hM (Prestack.prod V A)) (D := qcohMonoidal hM Z)
      (isSymMonFunctor_pullback hM c)
  obtain ⟨Ψ, ⟨a⟩, -, ⟨i⟩, -⟩ := exists_adjoints_of_isEquivalence (Φ := cc) hc
  obtain ⟨aS⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjS₀⟩
  have hgc : ObjectProperty.homMk (underlyingPullback g) =
      underlyingFunctor (C := qcohMonoidal hM A) (D := qcohMonoidal hM (Prestack.prod V A))
        (isSymMonFunctor_pullback hM (prod.snd V A)) ≫ cc := by
    refine ObjectProperty.hom_ext _ ?_
    change underlyingPullback g = underlyingPullback (prod.snd V A) ≫ underlyingPullback c
    rw [← hg, underlyingPullback_comp]
  refine ⟨Ψ ≫ S₀, ?_, ?_⟩
  · rw [hgc]
    exact (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨aS.comp a⟩
  have hi : AreNaturallyEquivalent (𝟙 (QCoh (Prestack.prod V A) : SSet.{u + 1}))
      (underlyingPullback c ≫ Ψ.hom) := by
    obtain ⟨h, h₀, h₁, hh⟩ := TwoCells.exists_twoCell_eq i.hom
    have : IsIso (TwoCells.twoCell h h₀ h₁) := hh ▸ i.isIso_hom
    exact ⟨h, h₀, h₁, TwoCells.isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩
  have ht := Operators.areNaturallyEquivalent_lift_comp_tensor
    (C := qcohMonoidal hM (Prestack.prod V A)) (D := qcohMonoidal hM Z) (f := Prestack.pullback c)
    (isSymMonFunctor_pullback hM c) hT₀ hT
    (𝟙 (QCoh (Prestack.prod V A) : SSet.{u + 1})) (SSet.const K₀)
  have hk : AreNaturallyEquivalent (underlyingPullback c ≫ lift (𝟙 _) (SSet.const K) ≫ T)
      ((lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ underlyingPullback c) := by
    refine AreNaturallyEquivalent.trans ?_ ht
    refine AreNaturallyEquivalent.trans ?_ ((Operators.areNaturallyEquivalent_lift
      (areNaturallyEquivalent_refl (underlyingPullback c))
      (areNaturallyEquivalent_const_of_edge (P := (QCoh (Prestack.prod V A) : SSet.{u + 1})) e
        he).symm
      ).comp_right T)
    rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    exact areNaturallyEquivalent_refl _
  have h₁ := (hk.comp_left (underlyingPullback (prod.fst V A))).comp_right (Ψ.hom ≫ S₀.hom)
  have h₂ := (hi.comp_left
    (underlyingPullback (prod.fst V A) ≫ lift (𝟙 _) (SSet.const K₀) ≫ T₀)).comp_right S₀.hom
  rw [← hf, underlyingPullback_comp]
  simp only [Category.assoc, Category.comp_id] at h₁ h₂ ⊢
  exact h₁.trans h₂.symm

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
