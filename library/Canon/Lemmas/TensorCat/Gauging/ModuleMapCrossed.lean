/-
Pushing modules forward respects the crossed structures.
-/
import Canon.Lemmas.TensorCat.Gauging.ModuleMapTensor

/-!
# Pushing modules forward is a crossed functor

Pushing modules forward along a braided functor and an isomorphism of regular algebras commutes
with the translations by monoidal isomorphisms compatible with the composition of translations,
and carries the crossed braiding to the crossed braiding.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂ u

namespace TensorCat.Gauging.AlgebraMap

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  [IsIdempotentComplete D]
  {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D'] [BraidedCategory D']
  [IsIdempotentComplete D']
  {F : D ⥤ D'} [F.Braided] {T : CentralFunctor (Rep.FinDim k G) D}
  {T' : CentralFunctor (Rep.FinDim k G) D'} (P : AlgebraMap F T T')

variable [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal]
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)
  (hβ' : ∀ X : D', T'.regularBraiding X = β_ T'.regularAlgebra.X X)
  (h : T.IsRelativeTensor inferInstance inferInstance)
  (h' : T'.IsRelativeTensor inferInstance inferInstance)

/-- The tensorator of pushing forward a translated module, on the projection. -/
theorem proj_δ_mapMod (M N : Mod D T.regularAlgebra.X) :
    letI := P.mapModMonoidal hβ hβ' h h'
    Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (proj T M N) ≫
        (Functor.OplaxMonoidal.δ P.mapMod M N).hom =
      proj T' (P.mapMod.obj M) (P.mapMod.obj N) := by
  let _ := P.mapModMonoidal hβ hβ' h h'
  have e : (Functor.LaxMonoidal.μ P.mapMod M N).hom ≫
      (Functor.OplaxMonoidal.δ P.mapMod M N).hom = 𝟙 _ :=
    congrArg Mod.Hom.hom (Functor.Monoidal.μ_δ P.mapMod M N)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (P.proj_μ_mapMod hβ hβ' h h' M N).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg _ e).trans (Category.comp_id _))))

section Translation

variable [∀ a : G, (T.translationFunctor a).Monoidal]
  [∀ a : G, (T'.translationFunctor a).Monoidal]
  (hs : ∀ a : G, T.IsTranslationMonoidal inferInstance inferInstance a inferInstance)
  (hs' : ∀ a : G, T'.IsTranslationMonoidal inferInstance inferInstance a inferInstance)

include hs hs' in
/-- The comparison with a translation is monoidal. -/
theorem isMonoidal_mapTranslationIso (g : G) :
    letI := P.mapModMonoidal hβ hβ' h h'
    NatTrans.IsMonoidal (P.mapTranslationIso g).hom := by
  let _ := P.mapModMonoidal hβ hβ' h h'
  have : ∀ A B, Epi (Functor.LaxMonoidal.μ (Mod.forget (D := D') T'.regularAlgebra.X) A B) :=
    fun A B => ⟨fun _ _ he => proj_hom_ext h' A B he⟩
  let τ₁ : (T.translationFunctor g ⋙ P.mapMod) ⋙ Mod.forget (D := D') T'.regularAlgebra.X ⟶
      Mod.forget (D := D) T.regularAlgebra.X ⋙ F :=
    { app := fun M => 𝟙 (F.obj M.X)
      naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  let τ₂ : (P.mapMod ⋙ T'.translationFunctor g) ⋙ Mod.forget (D := D') T'.regularAlgebra.X ⟶
      Mod.forget (D := D) T.regularAlgebra.X ⋙ F :=
    { app := fun M => 𝟙 (F.obj M.X)
      naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  have : ∀ M, Mono (τ₂.app M) := fun M => inferInstanceAs (Mono (𝟙 (F.obj M.X)))
  refine NatTrans.isMonoidal_of_over (𝟙 F) τ₁ τ₂ (P.mapTranslationIso g).hom
    (fun M => rfl) ?_ ?_ ?_ ?_
  · refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
    change Functor.LaxMonoidal.ε (Mod.forget (D := D') T'.regularAlgebra.X) ≫
      (Functor.LaxMonoidal.ε P.mapMod).hom ≫
        F.map (Functor.LaxMonoidal.ε (T.translationFunctor g)).hom = _
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (P.ε_mapMod hβ hβ' h h'))).trans
      ((Category.assoc _ _ _).trans (congrArg (ε F ≫ ·)
        ((F.map_comp _ _).symm.trans (congrArg F.map (hs g).1))))
  · refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
    change Functor.LaxMonoidal.ε (Mod.forget (D := D') T'.regularAlgebra.X) ≫
      (Functor.LaxMonoidal.ε (T'.translationFunctor g)).hom ≫
        (Functor.LaxMonoidal.ε P.mapMod).hom = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hs' g).1).trans (P.ε_mapMod hβ hβ' h h'))
  · intro M N
    refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
    refine Eq.trans ?_ (((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm)
    change proj T' (P.mapMod.obj ((T.translationFunctor g).obj M))
        (P.mapMod.obj ((T.translationFunctor g).obj N)) ≫
      (Functor.LaxMonoidal.μ P.mapMod ((T.translationFunctor g).obj M)
        ((T.translationFunctor g).obj N)).hom ≫
        F.map (Functor.LaxMonoidal.μ (T.translationFunctor g) M N).hom = _
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (P.proj_μ_mapMod hβ hβ' h h' ((T.translationFunctor g).obj M)
        ((T.translationFunctor g).obj N)))).trans
      ((Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.μ F M.X N.X ≫ ·)
        ((F.map_comp _ _).symm.trans (congrArg F.map ((hs g).2 M N)))))
  · intro M N
    refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
    refine Eq.trans ?_ (((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((hs' g).2 (P.mapMod.obj M) (P.mapMod.obj N))).trans
        (P.proj_μ_mapMod hβ hβ' h h' M N))

end Translation

omit [IsIdempotentComplete D] [IsIdempotentComplete D'] [Finite G]
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal] in
/-- A braided functor carries a map over the braiding to one, on plain morphisms. -/
theorem map_over_braiding {X Y Q Q' : D} {W W' : D'} {p : X ⊗ Y ⟶ Q} {c : Q ⟶ Q'}
    {q : Y ⊗ X ⟶ Q'} {d : F.obj Q' ⟶ W} {e : W ⟶ W'} {q' : F.obj Y ⊗ F.obj X ⟶ W}
    {r : F.obj Y ⊗ F.obj X ⟶ W'} (hc : p ≫ c = (β_ X Y).hom ≫ q)
    (hd : Functor.LaxMonoidal.μ F Y X ≫ F.map q ≫ d = q') (he : q' ≫ e = r) :
    (Functor.LaxMonoidal.μ F X Y ≫ F.map p) ≫ F.map c ≫ d ≫ e =
      (β_ (F.obj X) (F.obj Y)).hom ≫ r := by
  rw [Category.assoc, ← F.map_comp_assoc, hc, F.map_comp, Category.assoc,
    Functor.LaxBraided.braided_assoc, reassoc_of% hd, he]

/-- Pushing forward carries the crossed braiding to the crossed braiding. -/
theorem map_crossedBraiding [IsCommMonObj T.regularAlgebra.X] [IsCommMonObj T'.regularAlgebra.X]
    {g : G} {M : Mod D T.regularAlgebra.X}
    (hM : IsTwisted (translationEnd T g) (T.regularRightAction M))
    (hM' : IsTwisted (translationEnd T' g) (T'.regularRightAction (P.mapMod.obj M)))
    (N : Mod D T.regularAlgebra.X) :
    letI := P.mapModMonoidal hβ hβ' h h'
    P.mapMod.map (crossedBraiding hβ h hM N).hom ≫
        Functor.OplaxMonoidal.δ P.mapMod ((T.translationFunctor g).obj N) M ≫
          (P.mapTranslationIso g).hom.app N ▷ P.mapMod.obj M =
      Functor.OplaxMonoidal.δ P.mapMod M N ≫
        (crossedBraiding hβ' h' hM' (P.mapMod.obj N)).hom := by
  let _ := P.mapModMonoidal hβ hβ' h h'
  rw [← cancel_epi (Functor.LaxMonoidal.μ P.mapMod M N), Functor.Monoidal.μ_δ_assoc]
  refine Mod.hom_ext _ _ (proj_hom_ext h' _ _ ?_)
  refine Eq.trans ?_ (proj_crossedBraiding hβ' h' hM' (P.mapMod.obj N)).symm
  have e2 : proj T' (P.mapMod.obj ((T.translationFunctor g).obj N)) (P.mapMod.obj M) ≫
      ((P.mapTranslationIso g).hom.app N ▷ P.mapMod.obj M).hom =
        tproj T' g (P.mapMod.obj N) (P.mapMod.obj M) :=
    (proj_whiskerRight ((P.mapTranslationIso g).hom.app N) (P.mapMod.obj M)).trans
      ((congrArg (· ≫ _) (id_whiskerRight (F.obj N.X) (F.obj M.X))).trans (Category.id_comp _))
  change proj T' (P.mapMod.obj M) (P.mapMod.obj N) ≫ (Functor.LaxMonoidal.μ P.mapMod M N).hom ≫
    F.map (crossedBraiding hβ h hM N).hom.hom ≫
      (Functor.OplaxMonoidal.δ P.mapMod ((T.translationFunctor g).obj N) M).hom ≫
        ((P.mapTranslationIso g).hom.app N ▷ P.mapMod.obj M).hom = _
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (P.proj_μ_mapMod hβ hβ' h h' M N))).trans
    (map_over_braiding (F := F) (proj_crossedBraiding hβ h hM N)
      (P.proj_δ_mapMod hβ hβ' h h' ((T.translationFunctor g).obj N) M) e2)

end TensorCat.Gauging.AlgebraMap
