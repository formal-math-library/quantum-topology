/-
The positive twist of a product `N^rev ⊠ N'` is trivial on the canonical algebra of a common
braided fusion subcategory.
-/
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra
import Canon.Lemmas.TensorCat.CentralizerCharge
import Canon.Lemmas.TensorCat.DeligneCharge
import Canon.Lemmas.TensorCat.TwistScalar

/-!
# The twist of the canonical algebra

Let `B` be a braided fusion category over `ℂ` with linear braided full embeddings `ι : B ⥤ N`
and `ι' : B ⥤ N'` into braided fusion categories with positive twists, and let
`T : N^rev × N' ⥤ P` exhibit `P` as the Deligne product of the reverse of `N` and of `N'`,
compatibly with the braidings.  The canonical algebra `⨁ₓ T (ι x*, ι' x)` of
`Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra` has trivial twist for the positive twist
of `P`.

* `TensorCat.IsPositiveTwist.exists_preservesTwist`: a positive twist restricts along a linear
  braided full embedding of a fusion category to a positive twist.
* `TensorCat.CanonicalAlgebra.twist_app_pairFunctor_rightDual`: the positive twist of `P` is
  the identity on `T (ι X*, ι' X)` for every object `X` of `B` whose endomorphisms are the
  scalars: it is the pair of the inverse twist of `ι X*` and the twist of `ι' X`, both
  twists restrict to the positive twist of `B`, and a ribbon structure has the same scalar on
  an object and on its dual.
* `TensorCat.canonicalAlgebra.twist_app_eq_id`: the positive twist of `P` is the identity on
  the canonical algebra.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v₁ v u₁ u₂ u₃ u₄

namespace TensorCat

section Pullback

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A]
  {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  (α : A ⥤ C) [α.Braided] [α.Additive] [α.Linear ℂ] [α.Full] [α.Faithful]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- **A positive twist restricts along a braided full embedding.**  Over `ℂ`, for a linear
braided full embedding of a fusion category into a braided category with a positive twist
`θ`, the source has a positive twist that the embedding carries to `θ`. -/
theorem IsPositiveTwist.exists_preservesTwist (hA : IsFusion ℂ A)
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) :
    ∃ θ' : 𝟭 A ≅ 𝟭 A, IsPositiveTwist (RingHom.id ℂ) θ' ∧ PreservesTwist α θ' θ := by
  let θ'' : 𝟭 A ≅ 𝟭 A := NatIso.ofComponents (fun X => α.preimageIso (θ.app (α.obj X)))
    (fun {X Y} f => by
      apply α.map_injective
      simp only [Functor.id_obj, Functor.id_map, Functor.map_comp, Functor.preimageIso_hom,
        Functor.map_preimage]
      exact θ.hom.naturality (α.map f))
  have h'' : PreservesTwist α θ'' θ := fun X => by
    simp [θ'']
  obtain ⟨hK, I, hIb, hIa, hIl, hIe, hI⟩ := exists_equivalence_essImage α hA h''
  let _ := α.essImage.rightRigidFullSubcategory fun _ hW => essImage_rightDual α hW
  have hpos : IsPositiveTwist (RingHom.id ℂ) (TensorCat.restrictTwist α.essImage θ) :=
    hθ.restrictTwist α.essImage _
  exact ⟨θ'', (isPositiveTwist_map_iff I hI).2 hpos, h''⟩

end Pullback

section Twist

open CanonicalAlgebra

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [IsFusion ℂ B]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [RightRigidCategory N]
  {N' : Type u₃} [Category.{v} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N'] [RightRigidCategory N']
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [HasFiniteBiproducts P] [RightRigidCategory P]
  (ι : B ⥤ N) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  (ι' : B ⥤ N') [ι'.Braided] [ι'.Additive] [ι'.Linear ℂ] [ι'.Full] [ι'.Faithful]
  (T : RevBraided N × N' ⥤ P) [T.Monoidal]
  {θN : 𝟭 N ≅ 𝟭 N} {θN' : 𝟭 N' ≅ 𝟭 N'} {θP : 𝟭 P ≅ 𝟭 P}

omit [MonoidalPreadditive P] [HasFiniteBiproducts P] in
/-- The positive twist of a product `N^rev ⊠ N'` is the identity on the object
`T (ι X*, ι' X)`, for `X` an object of `B` whose endomorphisms are the scalars. -/
theorem CanonicalAlgebra.twist_app_pairFunctor_rightDual (hT : IsDeligneProduct ℂ T)
    (hb : IsProdBraided T) (hθN : IsPositiveTwist (RingHom.id ℂ) θN)
    (hθN' : IsPositiveTwist (RingHom.id ℂ) θN') (hθP : IsPositiveTwist (RingHom.id ℂ) θP)
    {X : B} (hX : Function.Bijective (algebraMap ℂ (End X))) :
    θP.hom.app ((pairFunctor ι ι' T).obj ((Xᘁ : B), X)) = 𝟙 _ := by
  have hB : IsFusion ℂ B := inferInstance
  obtain ⟨θB, hθB, h1⟩ := hθN.exists_preservesTwist ι hB
  obtain ⟨θB', hθB', h2⟩ := hθN'.exists_preservesTwist ι' hB
  have e : θB' = θB := IsPositiveTwist.eq_of_isPremodular hθB'.1 hθB.1 hθB' hθB
  rw [e] at h2
  have hprod : IsProdTwist T (RevBraided.twist θN) θN' θP :=
    hθP.isProdTwist hT hb ((RevBraided.isPositiveTwist_twist_iff (RingHom.id ℂ)).2 hθN) hθN'
  have ht : twistScalar ℂ θB X ≠ 0 := twistScalar_ne_zero ℂ θB hX
  have hX1 : θB.hom.app X = twistScalar ℂ θB X • 𝟙 X := (twistScalar_smul_id ℂ θB hX).symm
  have hX2 : θB.hom.app (Xᘁ : B) = twistScalar ℂ θB X • 𝟙 (Xᘁ : B) := by
    rw [← hθB.1.2.2 X, hX1]
    exact rightAdjointMate_smul_id ℂ _ X
  have hN' : θN'.hom.app (ι'.obj X) = twistScalar ℂ θB X • 𝟙 (ι'.obj X) := by
    rw [← h2 X, hX1, Functor.map_smul]
    exact congrArg _ (ι'.map_id X)
  have hN : θN.inv.app (ι.obj (Xᘁ : B)) = (twistScalar ℂ θB X)⁻¹ • 𝟙 (ι.obj (Xᘁ : B)) := by
    have h3 : θN.hom.app (ι.obj (Xᘁ : B)) = twistScalar ℂ θB X • 𝟙 (ι.obj (Xᘁ : B)) := by
      rw [← h1, hX2, Functor.map_smul]
      exact congrArg _ (ι.map_id (Xᘁ : B))
    have h4 : θN.inv.app (ι.obj (Xᘁ : B)) ≫ θN.hom.app (ι.obj (Xᘁ : B)) =
        𝟙 (ι.obj (Xᘁ : B)) := θN.inv_hom_id_app _
    rw [h3, Linear.comp_smul] at h4
    have h4' : twistScalar ℂ θB X • θN.inv.app (ι.obj (Xᘁ : B)) = 𝟙 (ι.obj (Xᘁ : B)) := by
      rw [← h4]
      exact congrArg _ (Category.comp_id _).symm
    rw [← h4', smul_smul, inv_mul_cancel₀ ht, one_smul]
  have h5 := hprod ((RevBraided.toRev ι).obj (Xᘁ : B)) (ι'.obj X)
  rw [RevBraided.twist_hom_app] at h5
  have h6 : θN.inv.app ((RevBraided.toRev ι).obj (Xᘁ : B)) =
      (twistScalar ℂ θB X)⁻¹ • 𝟙 ((RevBraided.toRev ι).obj (Xᘁ : B)) := hN
  rw [h6, hN', hT.map_smul_id_smul_id, inv_mul_cancel₀ ht, one_smul] at h5
  exact h5

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

omit [MonoidalPreadditive P] in
/-- **The twist of the canonical algebra is trivial.**  Let `ι : B ⥤ N` and `ι' : B ⥤ N'` be
linear braided full embeddings of a braided fusion category over `ℂ` into braided fusion
categories with positive twists, and let `T` exhibit `P` as the Deligne product of the reverse
of `N` and of `N'`, compatibly with the braidings.  Then the positive twist of `P` is the
identity on the canonical algebra `⨁ₓ T (ι x*, ι' x)`. -/
theorem canonicalAlgebra.twist_app_eq_id (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T)
    (hθN : IsPositiveTwist (RingHom.id ℂ) θN) (hθN' : IsPositiveTwist (RingHom.id ℂ) θN')
    (hθP : IsPositiveTwist (RingHom.id ℂ) θP) :
    θP.hom.app (canonicalAlgebra ι ι' T) = 𝟙 (canonicalAlgebra ι ι' T) := by
  apply biproduct.hom_ext'
  intro c
  have hnat := θP.hom.naturality (biproduct.ι (summand (pairFunctor ι ι' T)
    (fun c : SimpleClass B => c.out) (fun c : SimpleClass B => (c.out)ᘁ)) c)
  simp only [Functor.id_obj, Functor.id_map] at hnat
  have hs := twist_app_pairFunctor_rightDual ι ι' T hT hb hθN hθN' hθP
    (IsLocallyFinite.bijective_algebraMap_end ℂ c.out)
  refine (hnat.trans ?_).trans (Category.comp_id _).symm
  rw [hs]
  exact Category.id_comp _

end Twist

end TensorCat
