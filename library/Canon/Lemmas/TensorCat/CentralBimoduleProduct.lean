/-
Monoidal bimodules over braided categories as braided functors on the Deligne tensor product.
-/
import Canon.Lemmas.ComparisonTheorems.MonoidalBimodule.Pairs
import Canon.TensorCat.CentralBimodule

/-!
# Monoidal bimodules are braided functors on the Deligne tensor product

Kong and Zheng define a monoidal `A`-`B`-bimodule, for finite braided monoidal categories `A` and
`B`, as a finite monoidal category `P` with a right exact linear braided functor `Ā ⊠ B ⥤ Z(P)`. The
bimodules of `TensorCat.CentralBimodule` have a functor on `A × B`. This is the same.

* `TensorCat.CentralBimodule.ofDeligneFunctor`: the bimodule of a braided functor on `Ā ⊠ B`.
* `TensorCat.CentralBimodule.exists_ofDeligneFunctor_iso`: every bimodule is of this kind, for a
  braided functor that is unique up to a unique isomorphism.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory ComparisonTheorems.MonoidalBimodule

universe w v u

variable {k : Type w} [Field k] {A B E : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [bA : BraidedCategory A]
  [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B]
  [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
  {K : A × B ⥤ E} [K.Monoidal] (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
  (bK : @IsProdBraided A _ _ (reverseBraiding A) B _ _ _ E _ _ _ K _)

/-- The monoidal bimodule of a right exact linear braided functor `Φ` from the Deligne tensor
product `E` of `A`, with the reversed braiding, and `B` to the Drinfeld centre of `P`: its functor
is `(a, b) ↦ Φ (a ⊠ b)`. -/
def ofDeligneFunctor {P : LinearMonoidalCat.{w, v, u} k} (Φ : E ⥤ DrinfeldCenter P) [Φ.Braided]
    [Φ.Additive] [Φ.Linear k] [Limits.PreservesFiniteColimits Φ] : CentralBimodule k A B where
  carrier := P
  functor := K ⋙ Φ
  preservesFiniteColimits_left b :=
    have := (hK.isRightExactBilinear.2 b).2.2
    Limits.comp_preservesFiniteColimits ((Functor.curry.obj K).flip.obj b) Φ
  preservesFiniteColimits_right a :=
    have := (hK.isRightExactBilinear.1 a).2.2
    Limits.comp_preservesFiniteColimits ((Functor.curry.obj K).obj a) Φ
  additive_left b :=
    have := (hK.isRightExactBilinear.2 b).1
    inferInstanceAs ((Functor.curry.obj K).flip.obj b ⋙ Φ).Additive
  linear_left b :=
    have := (hK.isRightExactBilinear.2 b).2.1
    inferInstanceAs (((Functor.curry.obj K).flip.obj b ⋙ Φ).Linear k)
  additive_right a :=
    have := (hK.isRightExactBilinear.1 a).1
    inferInstanceAs ((Functor.curry.obj K).obj a ⋙ Φ).Additive
  linear_right a :=
    have := (hK.isRightExactBilinear.1 a).2.1
    inferInstanceAs (((Functor.curry.obj K).obj a ⋙ Φ).Linear k)
  isProdBraided :=
    letI := reverseBraiding A
    comp_braided_braiding K Φ bK

omit bA in
/-- A braided functor of two variables to a Drinfeld centre extends to a braided functor on the
Deligne tensor product. -/
theorem exists_braided_extension_of_prod [BraidedCategory A] {P : LinearMonoidalCat.{w, v, u} k}
    [IsFiniteMonoidal k P] (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
    (bK : IsProdBraided K) (hE : IsRightExactBilinear k (curriedTensor E))
    (F : A × B ⥤ DrinfeldCenter P) [F.Monoidal] (bF : IsProdBraided F)
    (hF : IsRightExactBilinear k (Functor.curry.obj (F ⋙ DrinfeldCenter.forget P))) :
    ∃ (Φ : E ⥤ DrinfeldCenter P) (_ : Φ.Braided) (i : K ⋙ Φ ≅ F),
      IsRightExactLinear k (Φ ⋙ DrinfeldCenter.forget P) ∧ NatTrans.IsMonoidal i.hom := by
  obtain ⟨Φ, hm, i, hΦ, hi⟩ := exists_monoidal_extension hK (IsLocallyFinite.abelian k)
    IsFiniteMonoidal.tensor_bilinear hE F hF
  have h := braided_of_pairs hK hE (IsLocallyFinite.abelian k) IsFiniteMonoidal.tensor_bilinear bK
    hΦ (isProdBraided_of_iso i hi bF)
  exact ⟨Φ, { hm with braided := h }, i, hΦ, hi⟩

include hK bK in
/-- **A monoidal bimodule is a braided functor on the Deligne tensor product.** Let `K`,
`(a, b) ↦ a ⊠ b`, exhibit `E` as the Deligne tensor product of `A`, with the reversed braiding, and
`B`. Every monoidal bimodule `M` is given by a right exact linear braided functor `Φ` from `E` to
the Drinfeld centre, with the values `Φ (a ⊠ b)`, and `Φ` is unique up to a unique isomorphism. -/
theorem exists_ofDeligneFunctor_iso (hE : IsRightExactBilinear k (curriedTensor E))
    (M : CentralBimodule.{w, v, u} k A B) [IsFiniteMonoidal k M.carrier] :
    ∃ (Φ : E ⥤ DrinfeldCenter M.carrier) (_ : Φ.Braided) (_ : Φ.Additive) (_ : Φ.Linear k)
      (_ : Limits.PreservesFiniteColimits Φ) (i : K ⋙ Φ ≅ M.functor),
      NatTrans.IsMonoidal i.hom ∧
      ∀ (Ψ : E ⥤ DrinfeldCenter M.carrier) [Ψ.Braided] [Ψ.Additive] [Ψ.Linear k]
        [Limits.PreservesFiniteColimits Ψ] (j : K ⋙ Ψ ≅ M.functor),
        NatTrans.IsMonoidal j.hom →
          ∃! α : Φ ≅ Ψ, NatTrans.IsMonoidal α.hom ∧ Functor.isoWhiskerLeft K α ≪≫ j = i := by
  have hF : IsRightExactBilinear k
      (Functor.curry.obj (M.functor ⋙ DrinfeldCenter.forget M.carrier)) :=
    ⟨fun a => (isRightExactLinear_forget_iff (Prod.sectR a B ⋙ M.functor)).2
        ⟨M.additive_right a, M.linear_right a, M.preservesFiniteColimits_right a⟩,
      fun b => (isRightExactLinear_forget_iff (Prod.sectL A b ⋙ M.functor)).2
        ⟨M.additive_left b, M.linear_left b, M.preservesFiniteColimits_left b⟩⟩
  obtain ⟨Φ, hb, i, hΦ, hi⟩ := @exists_braided_extension_of_prod k _ A B E _ _ _ _ _ _ _ _ _ _ _ _ _
    _ K _ (reverseBraiding A) M.carrier _ hK bK hE M.functor M.monoidal M.isProdBraided hF
  obtain ⟨h₁, h₂, h₃⟩ := (isRightExactLinear_forget_iff Φ).1 hΦ
  refine ⟨Φ, hb, h₁, h₂, h₃, i, hi, fun Ψ _ _ _ _ j hj => ?_⟩
  have hΨ := (isRightExactLinear_forget_iff Ψ).2 ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨α, hα, hu⟩ := existsUnique_natIso_centre hK (IsLocallyFinite.abelian k) hΦ hΨ
    IsFiniteMonoidal.tensor_bilinear (i ≪≫ j.symm)
  have h : Functor.whiskerLeft K α.hom = i.hom ≫ j.inv := congrArg Iso.hom hα
  refine ⟨α, ⟨isMonoidal_of_pairs hK hE (IsLocallyFinite.abelian k)
    IsFiniteMonoidal.tensor_bilinear hΦ hΨ α.hom ?_, ?_⟩, fun β hβ => hu β ?_⟩
  · rw [h]
    infer_instance
  · rw [hα, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  · rw [← hβ.2, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end TensorCat.CentralBimodule
