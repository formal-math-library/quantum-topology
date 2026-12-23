import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ConservativeFactor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TwistedSection

/-!
# A kernel with one weight after a conservative restriction

Let a line bundle on `(pt/𝔾ₘ × D) × A` have, after pullback along a map `c : A' ⟶ A` along which
pullback of sheaves on `A` is conservative, one weight and a line bundle on `D × A'` left over.
Then its functor is the pushforward of that weight followed by the functor of its restriction
along the section of a point of `pt/𝔾ₘ`: no descent of line bundles along `c` is needed.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.areNaturallyEquivalent_kernel_factor`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityFoundations DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral.RK1

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq in
/-- **The functor of a kernel with one weight after a conservative restriction.** -/
theorem areNaturallyEquivalent_kernel_factor {Z D A A' : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) (hD : IsPerfectArtinStack D)
    {G : underlyingQCat (qcohMonoidal hq (Prestack.prod Z D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adjG : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (Prestack.prod Z D)) (isSymMonFunctor_pullback hq (prod.snd Z D))) G)
    {T₁ : (QCoh (Prestack.prod Z D) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod Z D) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod Z D) : SSet.{u + 1})}
    (hT₁ : (qcohMonoidal hq (Prestack.prod Z D)).IsTensorProduct T₁) (v : (SheafClasses Z)ˣ)
    {M : (QCoh (Prestack.prod Z D) : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M = pullbackClass (prod.fst Z D) (Units.val v))
    (π : Prestack.point k ⟶ Z) (hπ : pullbackClass π (Units.val v) = 1)
    (c : A' ⟶ A) (hc : IsConservative (underlyingPullback c))
    {S : underlyingQCat (qcohMonoidal hq (Prestack.prod (Prestack.prod Z D) A)) ⟶
       underlyingQCat (qcohMonoidal hq A)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (Prestack.prod (Prestack.prod Z D) A))
      (isSymMonFunctor_pullback hq (prod.snd (Prestack.prod Z D) A))) S)
    {T : (QCoh (Prestack.prod (Prestack.prod Z D) A) : SSet.{u + 1}) ⊗
       (QCoh (Prestack.prod (Prestack.prod Z D) A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod (Prestack.prod Z D) A) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (Prestack.prod (Prestack.prod Z D) A)).IsTensorProduct T)
    {P : (QCoh (Prestack.prod (Prestack.prod Z D) A) : SSet.{u + 1}) _⦋0⦌} (hP : IsLineBundle _ P)
    {K₁ : (QCoh (Prestack.prod D A') : SSet.{u + 1}) _⦋0⦌} (hK₁ : IsLineBundle _ K₁)
    (hc₁ : pullbackClass (prod.map (𝟙 (Prestack.prod Z D)) c) (sheafClass P) =
      pullbackClass (prod.fst (Prestack.prod Z D) A' ≫ prod.fst Z D) (Units.val v) *
        pullbackClass (prod.map (prod.snd Z D) (𝟙 A')) (sheafClass K₁))
    {S₀ : underlyingQCat (qcohMonoidal hq (Prestack.prod D A)) ⟶ underlyingQCat (qcohMonoidal hq A)}
    (adjS₀ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (Prestack.prod D A)) (isSymMonFunctor_pullback hq (prod.snd D A))) S₀)
    {T₀ : (QCoh (Prestack.prod D A) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod D A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod D A) : SSet.{u + 1})}
    (hT₀ : (qcohMonoidal hq (Prestack.prod D A)).IsTensorProduct T₀)
    {K₀ : (QCoh (Prestack.prod D A) : SSet.{u + 1}) _⦋0⦌}
    (hK₀ : sheafClass K₀ =
      pullbackClass (prod.map (prod.lift (toPoint D ≫ π) (𝟙 D)) (𝟙 A)) (sheafClass P)) :
    AreNaturallyEquivalent
      (underlyingPullback (prod.fst (Prestack.prod Z D) A) ≫ (lift (𝟙 _) (SSet.const P) ≫ T) ≫
        S.hom)
      (((lift (𝟙 _) (SSet.const M) ≫ T₁) ≫ G.hom) ≫
        underlyingPullback (prod.fst D A) ≫ (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom) := by
  have hQ : ∀ U : Prestack k, Quasicategory (QCoh U : SSet.{u + 1}) :=
    fun U => (underlyingQCat (qcohMonoidal hq U)).property
  have hW := isPerfectArtinStack_prod_of_perfect (isPerfectArtinStack_classifyingStack hη) hD
  obtain ⟨l, w, hw, ⟨a⟩, hu, hs⟩ := exists_twisted_section hq hη hD adjG hT₁ v hM π hπ
  -- after the conservative restriction
  obtain ⟨S', adjS', -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW A'
  obtain ⟨S₁, adjS₁, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hD A'
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (Prestack.prod (Prestack.prod Z D) A'))
  obtain ⟨T₂, hT₂⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (Prestack.prod D A'))
  obtain ⟨P', hP'⟩ := exists_sheafClass_eq
    (pullbackClass (prod.map (𝟙 (Prestack.prod Z D)) c) (sheafClass P))
  have := hQ (Prestack.prod Z D)
  have := hQ A'
  have h₁ := areNaturallyEquivalent_kernel_restrict hq hW hW c (𝟙 (Prestack.prod Z D))
    (by rw [underlyingPullback_id]; exact isEquivalence_of_isIso _) adjS adjS' hT hT' hP P' hP'
  rw [underlyingPullback_id, Category.id_comp] at h₁
  have h₂ := areNaturallyEquivalent_kernel_twist hq hW hD (prod.snd Z D) adjS' adjS₁ adjG hT₁ hT'
    hT₂ M P' (IsLineBundle.isDualisable (isSymmetricMonoidal_qcoh _) hK₁)
    (by rw [hP', hc₁, hM, pullbackClass_pullbackClass])
  let F : underlyingQCat (qcohMonoidal hq (Prestack.prod Z D)) ⟶
    underlyingQCat (qcohMonoidal hq A) :=
    ObjectProperty.homMk
      (underlyingPullback (prod.fst (Prestack.prod Z D) A) ≫ (lift (𝟙 _) (SSet.const P) ≫ T) ≫
        S.hom)
  let f' := underlyingFunctor (C := qcohMonoidal hq A) (D := qcohMonoidal hq A')
    (isSymMonFunctor_pullback hq c)
  let Φ : underlyingQCat (qcohMonoidal hq D) ⟶ underlyingQCat (qcohMonoidal hq A') :=
    ObjectProperty.homMk
      (underlyingPullback (prod.fst D A') ≫ (lift (𝟙 _) (SSet.const K₁) ≫ T₂) ≫ S₁.hom)
  have hF : AreNaturallyEquivalent (F.hom ≫ f'.hom) (w.hom ≫ Φ.hom) := by
    rw [hw]
    have h := h₁.trans h₂
    simp only [Category.assoc] at h ⊢
    exact h
  -- the restriction along the section
  let s := prod.lift (toPoint D ≫ π) (𝟙 D)
  obtain ⟨Ps, ⟨adjPs⟩⟩ := exists_adjunction_underlyingPullback hq
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange s (hQ D) (hQ (Prestack.prod Z D)) hD hW
  obtain ⟨e, he⟩ := exists_edge_of_sheafClass_eq hq
    (x := (underlyingPullback (prod.map (𝟙 D) (𝟙 A))).app _ K₀)
    (y := (underlyingPullback (prod.map s (𝟙 A))).app _ P) (by
      rw [prod.map_id_id, underlyingPullback_id, ← pullbackClass_sheafClass]
      exact hK₀)
  have h₃ := areNaturallyEquivalent_kernel_forgetful hq hD hW (𝟙 A) s adjS₀ adjS adjPs hT₀ hT K₀
    (IsLineBundle.isDualisable (isSymmetricMonoidal_qcoh _) hP) e he
  rw [underlyingPullback_id, Category.comp_id] at h₃
  let G₀ : underlyingQCat (qcohMonoidal hq D) ⟶ underlyingQCat (qcohMonoidal hq A) :=
    ObjectProperty.homMk
      (underlyingPullback (prod.fst D A) ≫ (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom)
  have h := areNaturallyEquivalent_factor_of_section a hu (F := F) (f' := f') hc Φ hF
    (hs Ps adjPs) (G := G₀) h₃.symm
  rw [hw] at h
  exact h

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
