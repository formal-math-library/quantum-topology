/-
Equivalence of braided G-crossed extensions with a given lift is symmetric and transitive.
-/
import Canon.TensorCat.Picard.LiftedExtension
import Canon.Lemmas.TensorCat.Picard.CrossedExtensionEquivalence

/-!
# Equivalence of extensions with a given lift is symmetric and transitive

* `TensorCat.LiftedExtension.IsEquivalent.trans`: equivalences of extensions with lift `L`
  compose.
* `TensorCat.LiftedExtension.IsEquivalent.symm`: the quasi-inverse of an equivalence of extensions
  with lift `L` is one, since its unit is compatible with the actions.
-/

noncomputable section

namespace TensorCat.LiftedExtension

open CategoryTheory MonoidalCategory

universe w v u t

/-- A commutative square along an equivariant functor is carried back by an inverse whose unit is
compatible with the endofunctors. -/
private theorem map_comp_inverse {A B : Type*} [Category A] [Category B] {T : A ⥤ A} {T' : B ⥤ B}
    {F : A ⥤ B} {F' : B ⥤ A} (η : T ⋙ F ≅ F ⋙ T') (η' : T' ⋙ F' ≅ F' ⋙ T) (u : F ⋙ F' ≅ 𝟭 A)
    (hc : ∀ X, η'.hom.app (F.obj X) ≫ T.map (u.hom.app X) =
      F'.map (η.inv.app X) ≫ u.hom.app (T.obj X))
    {X Y : A} {X' Y' : B} (t : F.obj X ≅ X') (s : F.obj Y ≅ Y') (f : T.obj X ⟶ Y)
    (f' : T'.obj X' ⟶ Y') (h : F.map f ≫ s.hom = η.hom.app X ≫ T'.map t.hom ≫ f') :
    F'.map f' ≫ F'.map s.inv ≫ u.hom.app Y =
      η'.hom.app X' ≫ T.map (F'.map t.inv ≫ u.hom.app X) ≫ f := by
  have hf : f' ≫ s.inv = T'.map t.inv ≫ η.inv.app X ≫ F.map f := by
    rw [← cancel_mono s.hom]
    simp only [Category.assoc]
    rw [h]
    simp [← Functor.map_comp_assoc]
  have n₁ := η'.hom.naturality t.inv
  have n₂ := u.hom.naturality f
  dsimp at n₁ n₂
  rw [← F'.map_comp_assoc, hf]
  simp only [Functor.map_comp, Category.assoc]
  rw [n₂, ← reassoc_of% (hc X), reassoc_of% n₁]

/-- Two commutative squares along equivariant functors give one along the composite. -/
private theorem map_comp_map {A B D : Type*} [Category A] [Category B] [Category D] {T : A ⥤ A}
    {T' : B ⥤ B} {T'' : D ⥤ D} {F : A ⥤ B} {F' : B ⥤ D} (η : T ⋙ F ≅ F ⋙ T')
    (η' : T' ⋙ F' ≅ F' ⋙ T'') {X Y : A} {X' Y' : B} {X'' Y'' : D} (t : F.obj X ⟶ X')
    (t' : F'.obj X' ⟶ X'') (s : F.obj Y ⟶ Y') (s' : F'.obj Y' ⟶ Y'') (f : T.obj X ⟶ Y)
    (f' : T'.obj X' ⟶ Y') (f'' : T''.obj X'' ⟶ Y'')
    (h : F.map f ≫ s = η.hom.app X ≫ T'.map t ≫ f')
    (h' : F'.map f' ≫ s' = η'.hom.app X' ≫ T''.map t' ≫ f'') :
    F'.map (F.map f) ≫ F'.map s ≫ s' =
      (F'.map (η.hom.app X) ≫ η'.hom.app (F.obj X)) ≫ T''.map (F'.map t ≫ t') ≫ f'' := by
  have n := η'.hom.naturality t
  dsimp at n
  rw [← F'.map_comp_assoc, h]
  simp only [Functor.map_comp, Category.assoc]
  rw [h', reassoc_of% n]

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  {E E' E'' : LiftedExtension L}

/-- Equivalence of extensions with lift `L` is transitive. -/
theorem IsEquivalent.trans (h : E.IsEquivalent E') (h' : E'.IsEquivalent E'') :
    E.IsEquivalent E'' := by
  obtain ⟨F, hF, θ, hθ, hl⟩ := h
  obtain ⟨F', hF', θ', hθ', hl'⟩ := h'
  refine ⟨F.comp F', inferInstanceAs (F.functor ⋙ F'.functor).IsEquivalence,
    (Functor.associator _ F.functor F'.functor).symm ≪≫
      Functor.isoWhiskerRight θ F'.functor ≪≫ θ', inferInstanceAs (NatTrans.IsMonoidal
        ((Functor.associator _ F.functor F'.functor).inv ≫
          Functor.whiskerRight θ.hom F'.functor ≫ θ'.hom)), fun g b => ?_⟩
  have key := map_comp_map (F.η g) (F'.η g) (θ.hom.app b) (θ'.hom.app b)
    (θ.hom.app ((autFunctor L g).obj b)) (θ'.hom.app ((autFunctor L g).obj b))
    ((E.liftIso g).hom.app b).hom ((E'.liftIso g).hom.app b).hom ((E''.liftIso g).hom.app b).hom
    (hl g b) (hl' g b)
  dsimp [BraidedGCrossed.Hom.comp] at key ⊢
  simp only [Category.id_comp]
  exact key

/-- Equivalence of extensions with lift `L` is symmetric. -/
theorem IsEquivalent.symm (h : E.IsEquivalent E') : E'.IsEquivalent E := by
  obtain ⟨F, hF, θ, hθ, hl⟩ := h
  obtain ⟨F', hF', u, hu, hc⟩ := F.exists_inverse
  refine ⟨F', hF', Functor.isoWhiskerRight θ.symm F'.functor ≪≫
    Functor.associator _ F.functor F'.functor ≪≫
      Functor.isoWhiskerLeft _ u ≪≫ Functor.rightUnitor _, inferInstanceAs (NatTrans.IsMonoidal
        (Functor.whiskerRight θ.inv F'.functor ≫ (Functor.associator _ F.functor F'.functor).hom ≫
          Functor.whiskerLeft _ u.hom ≫ (Functor.rightUnitor _).hom)), fun g b => ?_⟩
  have key := map_comp_inverse (F.η g) (F'.η g) u (fun X => hc g X) (θ.app b)
    (θ.app ((autFunctor L g).obj b)) ((E.liftIso g).hom.app b).hom
    ((E'.liftIso g).hom.app b).hom (hl g b)
  dsimp at key ⊢
  simp only [Category.id_comp, Category.comp_id]
  exact key

end TensorCat.LiftedExtension

end
