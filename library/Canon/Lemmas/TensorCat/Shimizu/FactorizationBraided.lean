/-
The functor from the Deligne square of a braided category to its centre is a braided tensor functor.
-/
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.BraidedProduct
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.CentreFunctors
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.BraidedUnique
import Canon.Lemmas.TensorCat.Shimizu.FactorizationExists

/-!
# `C ⊠ C^rev ⥤ Z(C)` is a braided tensor functor

Let `C` be a braided finite linear rigid category and `C^rev` the same tensor category with the
reversed braiding.  The functor `G : C ⊠ C^rev ⥤ Z(C)` of `TensorCat.IsFactorizationFunctor` is
given as a right exact linear functor.  The Deligne product is a braided tensor category with the
componentwise structure, and `G` is a braided tensor functor.

## Main results

* `TensorCat.IsFactorizationFunctor.exists_braidedCategory`: the structure of `C ⊠ C^rev`.
* `TensorCat.IsFactorizationFunctor.exists_braided`: `G` is a braided tensor functor.
* `TensorCat.IsFactorizationFunctor.existsUnique_iso`: it is determined by its values `G (X ⊠ Y)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open BraidedDualizability.ProductExtension (pairBraiding)

universe w v

namespace TensorCat.IsFactorizationFunctor

variable {k : Type w} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsFiniteAbelian k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]
  {T : C ⥤ C ⥤ P} {G : P ⥤ DrinfeldCenter C}

/-- `C ⊠ C^rev` is a braided monoidal category with the componentwise structure. -/
theorem exists_braidedCategory (h : IsFactorizationFunctor k T G)
    (hrig : Nonempty (RigidCategory C)) :
    ∃ (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : (Functor.uncurry.obj T).Monoidal),
      IsRightExactBilinear k (curriedTensor P) ∧
        @IsProdBraided C _ _ _ C _ _ (reverseBraiding C) P _ _ _ (Functor.uncurry.obj T) _ := by
  have hC := isRightExactBilinear_curriedTensor_of_rigid k C hrig
  have hT := h.isDeligneTensorProduct
  obtain ⟨_, _, hP⟩ := hT.exists_monoidalCategory hC hC
  let _ : BraidedCategory (C × C) := @pairBraiding C _ _ _ C _ _ (reverseBraiding C)
  obtain ⟨b, hb⟩ := ComparisonTheorems.MonoidalBimodule.exists_braidedCategory_of_isRexDense
    hT.isRexDense hT.abelian hP
  exact ⟨inferInstance, b, inferInstance, hP, fun x x' y y' => hb (x, y) (x', y')⟩

/-- **`G : C ⊠ C^rev ⥤ Z(C)` is a braided tensor functor**, and `G (X ⊠ Y) ≅ (X ⊗ Y, σ)` is
an isomorphism of tensor functors. -/
theorem exists_braided (h : IsFactorizationFunctor k T G) (hrig : Nonempty (RigidCategory C))
    [MonoidalCategory P] [BraidedCategory P] [(Functor.uncurry.obj T).Monoidal]
    (hP : IsRightExactBilinear k (curriedTensor P))
    (hT : @IsProdBraided C _ _ _ C _ _ (reverseBraiding C) P _ _ _ (Functor.uncurry.obj T) _) :
    ∃ (_ : G.Braided) (i : Functor.uncurry.obj T ⋙ G ≅
        (DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C) ⋙
          tensor (DrinfeldCenter C)), NatTrans.IsMonoidal i.hom := by
  obtain ⟨_⟩ := hrig
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨ν⟩ := h.nonempty_iso
  let i : Functor.uncurry.obj T ⋙ G ≅
      (DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C) ⋙
        tensor (DrinfeldCenter C) :=
    NatIso.ofComponents (fun p => (ν.app p.1).app p.2) fun {p q} f => by
      have h₁ : G.map ((T.map f.1).app p.2) ≫ (ν.hom.app q.1).app p.2 =
          (ν.hom.app p.1).app p.2 ≫ ((factorizationBifunctor C).map f.1).app p.2 :=
        congrArg (fun σ => NatTrans.app σ p.2) (ν.hom.naturality f.1)
      have h₂ : G.map ((T.obj q.1).map f.2) ≫ (ν.hom.app q.1).app q.2 =
          (ν.hom.app q.1).app p.2 ≫ ((factorizationBifunctor C).obj q.1).map f.2 :=
        (ν.hom.app q.1).naturality f.2
      change G.map ((T.map f.1).app p.2 ≫ (T.obj q.1).map f.2) ≫ (ν.hom.app q.1).app q.2 =
        (ν.hom.app p.1).app p.2 ≫ ((DrinfeldCenter.ofBraided C).map f.1 ⊗ₘ
          (DrinfeldCenter.ofReverseBraided C).map f.2)
      rw [G.map_comp, Category.assoc, h₂, reassoc_of% h₁, MonoidalCategory.tensorHom_def]
      rfl
  obtain ⟨b, hb⟩ := @FurtherTheorems.SymmetricCentre.exists_braided k _ C _ _ _ _ C _ _ _ _ P _ _ _ _
    (DrinfeldCenter C) _ _ _ _ (Functor.uncurry.obj T) _
    ((DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C) ⋙
      tensor (DrinfeldCenter C)) _ (by
        rw [Functor.curry_obj_uncurry_obj]; exact h.isDeligneTensorProduct) hP
    (DrinfeldCenter.exists_abelian_and_exact_forget C).1
    (isRightExactBilinear_curriedTensor_of_rigid k (DrinfeldCenter C) ⟨inferInstance⟩) G
    ⟨h.additive, h.linear, h.preservesFiniteColimits⟩ i _ (reverseBraiding C) _ _ hT
    DrinfeldCenter.isProdBraided_ofBraided_ofReverseBraided
  exact ⟨b, i, hb⟩

/-- **`G` is determined as a tensor functor by the isomorphism `G (X ⊠ Y) ≅ (X ⊗ Y, σ)`**: two
such functors are isomorphic by exactly one isomorphism that respects it, and this one is an
isomorphism of tensor functors. -/
theorem existsUnique_iso {G' : P ⥤ DrinfeldCenter C} (h : IsFactorizationFunctor k T G)
    (h' : IsFactorizationFunctor k T G') (hrig : Nonempty (RigidCategory C)) [MonoidalCategory P]
    [(Functor.uncurry.obj T).Monoidal] (hP : IsRightExactBilinear k (curriedTensor P))
    [G.Monoidal] [G'.Monoidal] {F : C × C ⥤ DrinfeldCenter C} [F.Monoidal]
    (i : Functor.uncurry.obj T ⋙ G ≅ F) (i' : Functor.uncurry.obj T ⋙ G' ≅ F)
    [NatTrans.IsMonoidal i.hom] [NatTrans.IsMonoidal i'.hom] :
    ∃ α : G ≅ G', NatTrans.IsMonoidal α.hom ∧
      ∀ γ : G ≅ G', Functor.isoWhiskerLeft (Functor.uncurry.obj T) γ ≪≫ i' = i ↔ γ = α := by
  have hC := isRightExactBilinear_curriedTensor_of_rigid k C hrig
  obtain ⟨_⟩ := hrig
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hf := (DrinfeldCenter.exists_abelian_and_exact_forget C).2.2
  have hG : ∀ {K : P ⥤ DrinfeldCenter C}, IsFactorizationFunctor k T K →
      IsRightExactLinear k (K ⋙ DrinfeldCenter.forget C) := fun {K} hK =>
    IsRightExactLinear.comp ⟨hK.additive, hK.linear, hK.preservesFiniteColimits⟩
      ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, hf⟩
  have hT : IsDeligneTensorProduct k (Functor.curry.obj (Functor.uncurry.obj T)) := by
    rw [Functor.curry_obj_uncurry_obj]
    exact h.isDeligneTensorProduct
  obtain ⟨α, hα, hu⟩ := ComparisonTheorems.MonoidalBimodule.existsUnique_natIso_centre hT ⟨a, rfl⟩
    (hG h) (hG h') hC (i ≪≫ i'.symm)
  refine ⟨α, ComparisonTheorems.MonoidalBimodule.isMonoidal_of_pairs hT hP ⟨a, rfl⟩ hC (hG h) (hG h')
    α.hom ?_, fun γ => ⟨fun e => hu γ ?_, fun e => ?_⟩⟩
  · change NatTrans.IsMonoidal (Functor.isoWhiskerLeft (Functor.uncurry.obj T) α).hom
    rw [hα]
    exact inferInstanceAs (NatTrans.IsMonoidal (i.hom ≫ i'.inv))
  · rw [← e, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  · rw [e]
    refine (congrArg (· ≪≫ i') hα).trans ?_
    rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

end TensorCat.IsFactorizationFunctor
