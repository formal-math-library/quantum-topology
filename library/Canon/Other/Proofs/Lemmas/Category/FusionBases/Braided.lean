import Canon.Other.Proofs.Lemmas.Category.FusionBases.Equivalence
import Canon.Other.Proofs.Lemmas.Category.FusionSymbols.Braiding
import Canon.Other.Proofs.Lemmas.Category.TensorEquivalence

/-!
# Braidings in bases of the fusion spaces

In bases of the fusion spaces a braiding is given by one scalar for each summand of a product.
Two braided categories with bases that have the same 6j-symbols and the same scalars are braided
tensor equivalent.
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal

namespace Canon.FusionBases

universe v v₁ v₂ u₁ u₂ w

variable {k : Type v} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] {L : Type w} (S : FusionSymbols k L)
  (B : FusionBases k C S.fusion S.unit) (hcomm : ∀ x y, S.fusion x y = S.fusion y x)
  (R : L → L → L → kˣ)

set_option backward.isDefEq.respectTransparency false in
omit [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C] in
/-- A braided linear equivalence has a braided linear quasi-inverse. -/
theorem exists_braided_inverse {A : Type u₂} [Category.{v₂} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] (e : A ≌ C) [hb : e.functor.Braided]
    [ha : e.functor.Additive] [hl : e.functor.Linear k] :
    ∃ (G : C ⥤ A) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear k) (_ : G.IsEquivalence),
      Nonempty (e.functor ⋙ G ≅ 𝟭 A) := by
  let _ := e.inverseMonoidal
  have : e.IsMonoidal := inferInstance
  exact ⟨e.inverse, inverseBraided e, inferInstance, inferInstance, inferInstance,
    ⟨e.unitIso.symm⟩⟩

omit [MonoidalLinear k C] in
/-- The braiding in bases of the fusion spaces is the monomial map of the scalars. -/
theorem tensoratorInv_braiding_tensoratorHom
    (hR : ∀ x y z, z ∈ S.fusion x y →
      B.incl x y z ≫ (β_ (B.obj x) (B.obj y)).hom ≫ B.proj y x z = (R x y z : k) • 𝟙 _)
    (X Y : GradedVect k L) :
    B.tensoratorInv S X Y ≫ (β_ (B.realizeObj S X) (B.realizeObj S Y)).hom ≫
        B.tensoratorHom S Y X =
      B.realizeMap S (FusionSymbols.braidIso hcomm R X Y).hom := by
  classical
  refine B.realize_hom_ext S fun a b => ?_
  rw [ι_realizeMap_π, FusionSymbols.matrix_braid]
  simp only [tensoratorInv, tensoratorHom, Category.assoc, biproduct.ι_desc_assoc,
    biproduct.lift_π]
  rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc]
  obtain ⟨⟨s, t⟩, z, hz⟩ := a
  obtain ⟨⟨t', s'⟩, z', hz'⟩ := b
  dsimp only at hz hz' ⊢
  by_cases h : t = t' ∧ s = s'
  · obtain ⟨rfl, rfl⟩ := h
    rw [biproduct.ι_π_self, biproduct.ι_π_self, id_tensorHom_id, Category.id_comp]
    by_cases hzz : z = z'
    · subst hzz
      rw [hR _ _ _ hz, if_pos]
      · exact (B.scalarHom_self S z _).symm
      · exact FusionSymbols.tensor_index_ext.2 ⟨rfl, rfl, rfl⟩
    · rw [B.isSplittingFamily.eq_zero _ _ hzz
        (B.incl (X.degree s) (Y.degree t) z ≫ _), if_neg fun e =>
          hzz (FusionSymbols.tensor_index_ext.1 e).2.2]
      simp [scalarHom]
  · rw [if_neg fun e => h ⟨(FusionSymbols.tensor_index_ext.1 e).1,
      (FusionSymbols.tensor_index_ext.1 e).2.1⟩]
    rcases not_and_or.1 h with h | h <;>
      simp [biproduct.ι_π_ne _ h, scalarHom]

omit [MonoidalLinear k C] in
/-- The comparison functor carries the monomial map of the scalars to the braiding. -/
theorem tensoratorHom_realizeMap_braidIso
    (hR : ∀ x y z, z ∈ S.fusion x y →
      B.incl x y z ≫ (β_ (B.obj x) (B.obj y)).hom ≫ B.proj y x z = (R x y z : k) • 𝟙 _)
    (X Y : GradedVect k L) :
    B.tensoratorHom S X Y ≫ B.realizeMap S (FusionSymbols.braidIso hcomm R X Y).hom =
      (β_ (B.realizeObj S X) (B.realizeObj S Y)).hom ≫ B.tensoratorHom S Y X := by
  rw [← B.tensoratorInv_braiding_tensoratorHom S hcomm R hR, ← Category.assoc,
    B.tensoratorHom_inv, Category.id_comp]

include hcomm in
/-- Two braided categories with bases of their fusion spaces with the same 6j-symbols and the same
scalars of the braidings have a braided linear equivalence between them carrying the simple object
of each label to that of the same label. -/
theorem exists_braidedEquivalence_of_symbol_eq {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D]
    [MonoidalLinear k D] [HasFiniteBiproducts D] (B' : FusionBases k D S.fusion S.unit)
    (hF : ∀ x y z w p q, B.symbol x y z w p q = S.F x y z w p q)
    (hF' : ∀ x y z w p q, B'.symbol x y z w p q = S.F x y z w p q)
    (hR : ∀ x y z, z ∈ S.fusion x y →
      B.incl x y z ≫ (β_ (B.obj x) (B.obj y)).hom ≫ B.proj y x z = (R x y z : k) • 𝟙 _)
    (hR' : ∀ x y z, z ∈ S.fusion x y →
      B'.incl x y z ≫ (β_ (B'.obj x) (B'.obj y)).hom ≫ B'.proj y x z = (R x y z : k) • 𝟙 _) :
    ∃ (G : C ⥤ D) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear k),
      G.IsEquivalence ∧ ∀ x, Nonempty (G.obj (B.obj x) ≅ B'.obj x) := by
  let F := B.skeletalFunctor S
  let F' := B'.skeletalFunctor S
  let _ : F.Monoidal := (B.skeletalCoreMonoidal S hF).toMonoidal
  let _ : F'.Monoidal := (B'.skeletalCoreMonoidal S hF').toMonoidal
  let β : ∀ X Y : S.Cat, X ⊗ Y ≅ Y ⊗ X := fun X Y => FusionSymbols.braidIso hcomm R X Y
  have w : ∀ X Y, μ F X Y ≫ F.map (β X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X :=
    fun X Y => B.tensoratorHom_realizeMap_braidIso S hcomm R hR X Y
  have w' : ∀ X Y, μ F' X Y ≫ F'.map (β X Y).hom = (β_ (F'.obj X) (F'.obj Y)).hom ≫ μ F' Y X :=
    fun X Y => B'.tensoratorHom_realizeMap_braidIso S hcomm R hR' X Y
  let _ : BraidedCategory S.Cat := BraidedCategory.ofFaithful F β w
  let hb : F.Braided := { braided := w }
  let _ : F'.Braided := { braided := w' }
  obtain ⟨G, _, _, _, _, ⟨j⟩⟩ := exists_braided_inverse (k := k) F.asEquivalence
    (hb := hb) (ha := inferInstanceAs F.Additive) (hl := inferInstanceAs (F.Linear k))
  refine ⟨G ⋙ F', inferInstance, inferInstance, inferInstance, inferInstance, fun x => ⟨?_⟩⟩
  let l : S.Cat := (GradedVect.single x : GradedVect k L)
  exact F'.mapIso (G.mapIso (biproductUniqueIso fun _ : PUnit.{w + 1} => B.obj x).symm ≪≫
    j.app l) ≪≫ biproductUniqueIso fun _ : PUnit.{w + 1} => B'.obj x

include hcomm in
/-- Two braided categories with bases of their fusion spaces are braided tensor equivalent if the
6j-symbols and the scalars of the two braidings agree. -/
theorem braidedTensorEquivalent_of_symbol_eq {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D]
    [MonoidalLinear k D] [HasFiniteBiproducts D] (B' : FusionBases k D S.fusion S.unit)
    (hF : ∀ x y z w p q, B.symbol x y z w p q = S.F x y z w p q)
    (hF' : ∀ x y z w p q, B'.symbol x y z w p q = S.F x y z w p q)
    (hR : ∀ x y z, z ∈ S.fusion x y →
      B.incl x y z ≫ (β_ (B.obj x) (B.obj y)).hom ≫ B.proj y x z = (R x y z : k) • 𝟙 _)
    (hR' : ∀ x y z, z ∈ S.fusion x y →
      B'.incl x y z ≫ (β_ (B'.obj x) (B'.obj y)).hom ≫ B'.proj y x z = (R x y z : k) • 𝟙 _) :
    BraidedTensorEquivalent k C D := by
  obtain ⟨G, hG, ha, hl, he, -⟩ :=
    B.exists_braidedEquivalence_of_symbol_eq S hcomm R B' hF hF' hR hR'
  exact ⟨G, hG, ha, hl, he⟩

end Canon.FusionBases
