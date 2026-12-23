/-
Composites of tensorators between crossed categories.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedTensorator

/-!
# Composites of twisted functors of crossed categories

* `TensorCat.BraidedGCrossed.Tensorator.trans`: the composite, twisted by the product, with the
  families carrying the crossed braiding to the crossed braiding.
-/

noncomputable section

universe w w' v v' v'' u u' u''

namespace TensorCat.BraidedGCrossed.Tensorator

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {B : Type u''} [Category.{v''} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D} {S'' : BraidedGCrossed k G B}
  {ω ω' : G → G → G → kˣ}

/-- The composite, twisted by the product. -/
@[reducible]
def trans (t : Tensorator ω S S') (t' : Tensorator ω' S' S'') :
    Tensorator (fun g h l => ω g h l * ω' g h l) S S'' where
  functor := t.functor ⋙ t'.functor
  map_component g X h := t'.map_component g _ (t.map_component g X h)
  tensorIso X Y :=
    t'.tensorIso (t.functor.obj X) (t.functor.obj Y) ≪≫ t'.functor.mapIso (t.tensorIso X Y)
  tensorIso_naturality f f' := by
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% t'.tensorIso_naturality (t.functor.map f) (t.functor.map f'),
      ← Functor.map_comp, t.tensorIso_naturality, Functor.map_comp]
  tensorIso_assoc {g h l X Y Z} hX hY hZ := by
    have h₁ := congrArg t'.functor.map (t.tensorIso_assoc hX hY hZ)
    have h₂ := t'.tensorIso_assoc (t.map_component g X hX) (t.map_component h Y hY)
      (t.map_component l Z hZ)
    have n₁ := t'.tensorIso_naturality_left (t.tensorIso X Y).hom (t.functor.obj Z)
    have n₂ := t'.tensorIso_naturality_right (t.functor.obj X) (t.tensorIso Y Z).hom
    simp only [Functor.map_comp, Functor.map_smul, Linear.comp_smul] at h₁ h₂
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Functor.map_smul, Units.val_mul,
      Linear.comp_smul, Category.assoc]
    rw [reassoc_of% n₁, reassoc_of% n₂, ← reassoc_of% h₂]
    simp only [Linear.smul_comp, Category.assoc]
    rw [← h₁]
    simp only [Linear.comp_smul, smul_smul, mul_comm]

/-- A composite of functors carrying crossed braiding to crossed braiding does so. -/
theorem MapsBraiding.trans {t : Tensorator ω S S'} {t' : Tensorator ω' S' S''}
    {e : ∀ g : G, S.action.F g ⋙ t.functor ≅ t.functor ⋙ S'.action.F g}
    {e' : ∀ g : G, S'.action.F g ⋙ t'.functor ≅ t'.functor ⋙ S''.action.F g}
    (he : t.MapsBraiding e) (he' : t'.MapsBraiding e') :
    (t.trans t').MapsBraiding (Equivariant.compComparison e e') := fun g X hX Y => by
  have h₁ := congrArg t'.functor.map (he g X hX Y)
  have h₂ := he' g (t.functor.obj X) (t.map_component g X hX) (t.functor.obj Y)
  simp only [Functor.map_comp, Functor.comp_obj] at h₁ h₂
  simp only [Functor.comp_obj, Functor.comp_map, Equivariant.compComparison_hom_app,
    Iso.trans_inv, Functor.mapIso_inv, comp_whiskerRight, Category.assoc]
  rw [← t'.tensorIso_inv_naturality_left_assoc, reassoc_of% h₁, h₂]

omit [Preadditive C] [MonoidalCategory C] [Preadditive D] [MonoidalCategory D] [Preadditive B]
  [MonoidalCategory B] in
/-- Squares with the translations compose. -/
theorem map_comp_square {F : C ⥤ D} {F' : D ⥤ B} {T : C ⥤ C} {T' : D ⥤ D} {T'' : B ⥤ B}
    {P Q : C} {P' Q' : D} {P'' Q'' : B} {e : T ⋙ F ⟶ F ⋙ T'} {e' : T' ⋙ F' ⟶ F' ⋙ T''}
    {p : F.obj P ⟶ P'} {q : F.obj Q ⟶ Q'} {l : T.obj P ⟶ Q} {l' : T'.obj P' ⟶ Q'}
    {p' : F'.obj P' ⟶ P''} {q' : F'.obj Q' ⟶ Q''} {l'' : T''.obj P'' ⟶ Q''}
    (h : F.map l ≫ q = e.app P ≫ T'.map p ≫ l')
    (h' : F'.map l' ≫ q' = e'.app P' ≫ T''.map p' ≫ l'') :
    F'.map (F.map l) ≫ F'.map q ≫ q' =
      (F'.map (e.app P) ≫ e'.app (F.obj P)) ≫ T''.map (F'.map p ≫ p') ≫ l'' := by
  have n := e'.naturality p
  simp only [Functor.comp_map] at n
  rw [← F'.map_comp_assoc, h, Functor.map_comp_assoc, Functor.map_comp_assoc, h',
    reassoc_of% n, Functor.map_comp, Category.assoc, Category.assoc]

end TensorCat.BraidedGCrossed.Tensorator

end
