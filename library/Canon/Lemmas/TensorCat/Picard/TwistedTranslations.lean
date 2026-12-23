/-
Tensor structures and composition of the translations along a twisted functor.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedTensorator
import Canon.TensorCat.Picard.LiftedExtension

/-!
# The translations along a twisted functor

Let `F` be a functor of braided `G`-crossed categories with a tensorator coherent up to `ω`, and
let `e g : T_g ⋙ F ≅ F ⋙ T'_g` carry the crossed braiding to the crossed braiding.  Then `e` is
monoidal up to the scalar `translationTensorScalar ω` and compatible with the composition
isomorphisms of the actions up to `translationCompScalar ω`: the two cochains by which twisting
the associator by `ω` changes the tensor structures and the composition of the translations.

* `TensorCat.BraidedGCrossed.Tensorator.tensor_of_mapsBraiding_twisted`: the monoidality.
* `TensorCat.BraidedGCrossed.Tensorator.compatible_γ_of_mapsBraiding_twisted`: the compatibility.
-/

noncomputable section

universe w w' v v' u u'

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {ω : G → G → G → kˣ} {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
  {t : Tensorator ω S S'}
  {e : ∀ g : G, S.action.F g ⋙ t.functor ≅ t.functor ⋙ S'.action.F g}

namespace Tensorator

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The coherence at homogeneous objects, with the scalar moved to the left. -/
theorem coherence_smul {g h l : G} {X Y Z : C} (hX : S.grading.component g X)
    (hY : S.grading.component h Y) (hZ : S.grading.component l Z) :
    (ω g h l : k) • ((t.tensorIso X Y).hom ▷ t.functor.obj Z ≫ (t.tensorIso (X ⊗ Y) Z).hom ≫
        t.functor.map (α_ X Y Z).hom) =
      (α_ (t.functor.obj X) (t.functor.obj Y) (t.functor.obj Z)).hom ≫
        t.functor.obj X ◁ (t.tensorIso Y Z).hom ≫ (t.tensorIso X (Y ⊗ Z)).hom := by
  rw [← t.tensorIso_assoc hX hY hZ, Functor.map_smul]
  simp only [Linear.comp_smul]

/-- **Isomorphisms carrying the braiding to the braiding are monoidal up to
`translationTensorScalar ω`.** -/
theorem tensor_of_mapsBraiding_twisted (a' : ∀ g, Grading.Anchor k S'.grading g)
    (he : t.MapsBraiding e) (g h l : G)
    (Y Z : C) (hY : S.grading.component h Y) (hZ : S.grading.component l Z) :
    (translationTensorScalar ω g h l : k) •
      ((t.tensorIso ((S.action.F g).obj Y) ((S.action.F g).obj Z)).hom ≫
        t.functor.map (μ (S.action.F g) Y Z) ≫ (e g).hom.app (Y ⊗ Z)) =
      ((e g).hom.app Y ⊗ₘ (e g).hom.app Z) ≫
        μ (S'.action.F g) (t.functor.obj Y) (t.functor.obj Z) ≫
          (S'.action.F g).map (t.tensorIso Y Z).hom := by
  have key : t.functor.map (δ (S.action.F g) Y Z) ≫
      (t.tensorIso ((S.action.F g).obj Y) ((S.action.F g).obj Z)).inv ≫
        ((e g).hom.app Y ⊗ₘ (e g).hom.app Z) ≫
          μ (S'.action.F g) (t.functor.obj Y) (t.functor.obj Z) =
      (translationTensorScalar ω g h l : k) •
        ((e g).hom.app (Y ⊗ Z) ≫ (S'.action.F g).map (t.tensorIso Y Z).inv) := by
    refine t.eq_of_whiskerRight_map (a' := a') g fun X hX => ?_
    have hFX := t.map_component g X hX
    have hTY := S.map_component g h Y hY
    have hTZ := S.map_component g l Z hZ
    rw [← cancel_epi (t.functor.obj X ◁ (t.tensorIso Y Z).hom ≫ (t.tensorIso X (Y ⊗ Z)).hom ≫
      t.functor.map (S.braiding g X hX (Y ⊗ Z)).hom ≫
        (t.tensorIso ((S.action.F g).obj (Y ⊗ Z)) X).inv)]
    simp only [Functor.comp_obj, Category.assoc, MonoidalLinear.smul_whiskerRight,
      Linear.comp_smul]
    have m₁ := congrArg (fun f => (α_ _ _ _).inv ≫ f ≫ t.functor.map (α_ X Y Z).inv)
      (coherence_smul (t := t) hX hY hZ)
    have m₂ := congrArg (fun f => (t.tensorIso ((S.action.F g).obj Y) X).inv ▷ _ ≫ f)
      (coherence_smul (t := t) hTY hX hZ)
    have m₃ := congrArg (fun f => (t.tensorIso (((S.action.F g).obj Y) ⊗ _) X).inv ≫
        (t.tensorIso ((S.action.F g).obj Y) _).inv ▷ _ ≫ f ≫
          (t.tensorIso ((S.action.F g).obj Y) _).inv ≫
            _ ◁ (t.tensorIso ((S.action.F g).obj Z) X).inv ≫ (α_ _ _ _).inv)
      (coherence_smul (t := t) hTY hTZ hX)
    simp only [Category.assoc, Linear.comp_smul, Linear.smul_comp, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, Category.comp_id,
      Iso.map_hom_inv_id, Iso.hom_inv_id_assoc] at m₁ m₂ m₃
    have hS : (S.braiding g X hX (Y ⊗ Z)).hom ≫ δ (S.action.F g) Y Z ▷ X =
        (α_ X Y Z).inv ≫ (S.braiding g X hX Y).hom ▷ Z ≫ (α_ _ X Z).hom ≫
          (S.action.F g).obj Y ◁ (S.braiding g X hX Z).hom ≫ (α_ _ _ X).inv := by
      rw [← reassoc_of% S.hexagon_forward g X hX Y Z]
      simp
    have hS' : (S'.braiding g _ hFX (t.functor.obj Y ⊗ t.functor.obj Z)).hom =
        (α_ _ _ _).inv ≫ (S'.braiding g _ hFX (t.functor.obj Y)).hom ▷ t.functor.obj Z ≫
          (α_ _ _ _).hom ≫ (S'.action.F g).obj (t.functor.obj Y) ◁
            (S'.braiding g _ hFX (t.functor.obj Z)).hom ≫ (α_ _ _ _).inv ≫
          μ (S'.action.F g) (t.functor.obj Y) (t.functor.obj Z) ▷ t.functor.obj X := by
      rw [← reassoc_of% S'.hexagon_forward g _ hFX (t.functor.obj Y) (t.functor.obj Z)]
      simp [← comp_whiskerRight]
    have hY' : (S'.braiding g _ hFX (t.functor.obj Y)).hom = (t.tensorIso X Y).hom ≫
        t.functor.map (S.braiding g X hX Y).hom ≫ (t.tensorIso ((S.action.F g).obj Y) X).inv ≫
          (e g).hom.app Y ▷ t.functor.obj X := by
      rw [he g X hX Y, Iso.hom_inv_id_assoc]
    have hZ' : (S'.braiding g _ hFX (t.functor.obj Z)).hom = (t.tensorIso X Z).hom ≫
        t.functor.map (S.braiding g X hX Z).hom ≫ (t.tensorIso ((S.action.F g).obj Z) X).inv ≫
          (e g).hom.app Z ▷ t.functor.obj X := by
      rw [he g X hX Z, Iso.hom_inv_id_assoc]
    have hn := S'.braiding_naturality_right g _ hFX (t.tensorIso Y Z).inv
    rw [comp_whiskerRight ((e g).hom.app (Y ⊗ Z)), reassoc_of% he g X hX (Y ⊗ Z),
      Iso.hom_inv_id_assoc, ← hn, whiskerLeft_hom_inv_assoc, hS']
    simp only [comp_whiskerRight]
    rw [← t.tensorIso_inv_naturality_left_assoc, ← Functor.map_comp_assoc, hS]
    simp only [Functor.map_comp, Category.assoc]
    have n₂ : ∀ {W} (f : _ ⟶ W), (t.tensorIso ((S.action.F g).obj Y ⊗ X) Z).hom ≫
        t.functor.map (α_ ((S.action.F g).obj Y) X Z).hom ≫ f =
      ((ω (g * h * g⁻¹) g l : k))⁻¹ • ((t.tensorIso ((S.action.F g).obj Y) X).inv ▷ _ ≫
        (α_ _ _ _).hom ≫ t.functor.obj ((S.action.F g).obj Y) ◁ (t.tensorIso X Z).hom ≫
          (t.tensorIso ((S.action.F g).obj Y) (X ⊗ Z)).hom ≫ f) := fun f => by
      rw [eq_inv_smul_iff₀ (Units.ne_zero _), ← reassoc_of% m₂, Linear.smul_comp, Category.assoc]
    rw [← reassoc_of% m₁]
    simp only [Linear.smul_comp, Category.assoc]
    rw [← t.tensorIso_naturality_left_assoc, n₂]
    simp only [Linear.comp_smul, smul_smul]
    rw [← t.tensorIso_naturality_right_assoc, ← reassoc_of% m₃]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc,
      Iso.map_inv_hom_id_assoc, Iso.hom_inv_id_assoc, hY', hZ']
    congr 1
    · simp only [translationTensorScalar, Units.val_mul, Units.val_inv_eq_inv_val]
      ring
    · simp [MonoidalCategory.tensorHom_def]
      simp only [associator_naturality_left_assoc, Iso.inv_hom_id_assoc,
        ← whisker_exchange_assoc]
  rw [← cancel_mono ((S'.action.F g).map (t.tensorIso Y Z).inv)]
  simp only [Category.assoc, Linear.smul_comp, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← Linear.comp_smul, ← Linear.comp_smul, ← key, ← Functor.map_comp_assoc,
    Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc]

/-- **Isomorphisms carrying the braiding to the braiding are compatible with the composition
isomorphisms of the actions up to `translationCompScalar ω`.** -/
theorem compatible_γ_of_mapsBraiding_twisted (a' : ∀ g, Grading.Anchor k S'.grading g)
    (he : t.MapsBraiding e) (g h l : G) (Y : C) (hY : S.grading.component l Y) :
    (translationCompScalar ω g h l : k) •
      ((e g).hom.app ((S.action.F h).obj Y) ≫ (S'.action.F g).map ((e h).hom.app Y) ≫
        (S'.action.γ g h).hom.app (t.functor.obj Y)) =
      t.functor.map ((S.action.γ g h).hom.app Y) ≫ (e (g * h)).hom.app Y := by
  have key : ∀ X X', S.grading.component g X → S.grading.component h X' →
      (translationCompScalar ω g h l : k) •
        ((t.functor.map ((S.action.γ g h).inv.app Y) ≫ (e g).hom.app ((S.action.F h).obj Y) ≫
          (S'.action.F g).map ((e h).hom.app Y) ≫
            (S'.action.γ g h).hom.app (t.functor.obj Y)) ▷
              (t.functor.obj X ⊗ t.functor.obj X')) =
      (e (g * h)).hom.app Y ▷ (t.functor.obj X ⊗ t.functor.obj X') := by
    intro X X' hX hX'
    have hFX := t.map_component g X hX
    have hFX' := t.map_component h X' hX'
    have hTY := S.map_component h l Y hY
    have hTTY := S.map_component g _ _ hTY
    have hXX' := S.grading.tensor_mem hX hX'
    have hgh := he (g * h) (X ⊗ X') hXX' Y
    have hn := S'.braiding_naturality_left (g * h) (S'.grading.tensor_mem hFX hFX')
      (t.map_component _ _ hXX') (t.tensorIso X X').hom (t.functor.obj Y)
    have hx := whisker_exchange ((e (g * h)).hom.app Y) (t.tensorIso X X').inv
    dsimp only [Functor.comp_obj] at hx hgh
    have H₁ := coherence_smul (t := t) hX hX' hY
    have m₂ := congrArg (fun f => t.functor.obj X ◁ (t.tensorIso _ X').inv ≫ (α_ _ _ _).inv ≫ f ≫
      t.functor.map (α_ X ((S.action.F h).obj Y) X').inv) (coherence_smul (t := t) hX hTY hX')
    have m₃ := congrArg (fun f => (t.tensorIso _ X).inv ▷ t.functor.obj X' ≫ f ≫
      (t.tensorIso _ (X ⊗ X')).inv ≫ _ ◁ (t.tensorIso X X').inv)
        (coherence_smul (t := t) hTTY hX hX')
    simp only [Category.assoc, Linear.comp_smul, Linear.smul_comp, Iso.inv_hom_id_assoc,
      inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, Iso.map_hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc, whiskerLeft_hom_inv] at m₂ m₃
    have hS : (S.braiding (g * h) (X ⊗ X') hXX' Y).hom ≫ (S.action.γ g h).inv.app Y ▷ (X ⊗ X') =
        (α_ X X' Y).hom ≫ X ◁ (S.braiding h X' hX' Y).hom ≫ (α_ X _ X').inv ≫
          (S.braiding g X hX ((S.action.F h).obj Y)).hom ▷ X' ≫ (α_ _ X X').hom := by
      rw [← reassoc_of% S.hexagon_reverse g h X X' hX hX' Y]
      simp
    have hS' : (S'.braiding (g * h) _ (S'.grading.tensor_mem hFX hFX') (t.functor.obj Y)).hom =
        (α_ _ _ _).hom ≫ t.functor.obj X ◁ (S'.braiding h _ hFX' (t.functor.obj Y)).hom ≫
          (α_ _ _ _).inv ≫
          (S'.braiding g _ hFX ((S'.action.F h).obj (t.functor.obj Y))).hom ▷ t.functor.obj X' ≫
          (α_ _ _ _).hom ≫
          (S'.action.γ g h).hom.app (t.functor.obj Y) ▷ (t.functor.obj X ⊗ t.functor.obj X') := by
      rw [← reassoc_of% S'.hexagon_reverse g h _ _ hFX hFX' (t.functor.obj Y)]
      simp
    have hY' : (S'.braiding h _ hFX' (t.functor.obj Y)).hom = (t.tensorIso X' Y).hom ≫
        t.functor.map (S.braiding h X' hX' Y).hom ≫ (t.tensorIso ((S.action.F h).obj Y) X').inv ≫
          (e h).hom.app Y ▷ t.functor.obj X' := by
      rw [he h X' hX' Y, Iso.hom_inv_id_assoc]
    have hZ : (S'.braiding g _ hFX (t.functor.obj ((S.action.F h).obj Y))).hom =
        (t.tensorIso X _).hom ≫
          t.functor.map (S.braiding g X hX ((S.action.F h).obj Y)).hom ≫
            (t.tensorIso _ X).inv ≫ (e g).hom.app _ ▷ t.functor.obj X := by
      rw [he g X hX _, Iso.hom_inv_id_assoc]
    rw [← cancel_epi ((t.tensorIso X X').hom ▷ t.functor.obj Y ≫ (t.tensorIso (X ⊗ X') Y).hom ≫
      t.functor.map (S.braiding (g * h) (X ⊗ X') hXX' Y).hom ≫
        (t.tensorIso _ (X ⊗ X')).inv ≫ _ ◁ (t.tensorIso X X').inv)]
    simp only [Category.assoc, Functor.comp_obj, Linear.comp_smul]
    rw [comp_whiskerRight (t.functor.map ((S.action.γ g h).inv.app Y)),
      whisker_exchange_assoc, ← t.tensorIso_inv_naturality_left_assoc, ← Functor.map_comp_assoc,
      hS, hx, reassoc_of% hgh, Iso.hom_inv_id_assoc, reassoc_of% hn,
      whiskerLeft_hom_inv, Category.comp_id, hS']
    simp only [Functor.map_comp, Category.assoc, Functor.comp_obj]
    have n₁ : ∀ {W} (f : _ ⟶ W), (t.tensorIso X X').hom ▷ t.functor.obj Y ≫
        (t.tensorIso (X ⊗ X') Y).hom ≫ t.functor.map (α_ X X' Y).hom ≫ f =
      (ω g h l : k)⁻¹ • ((α_ _ _ _).hom ≫ t.functor.obj X ◁ (t.tensorIso X' Y).hom ≫
        (t.tensorIso X (X' ⊗ Y)).hom ≫ f) := fun f => by
      rw [eq_inv_smul_iff₀ (Units.ne_zero _), ← reassoc_of% H₁, Linear.smul_comp, Category.assoc,
        Category.assoc]
    rw [n₁]
    simp only [smul_smul]
    rw [← t.tensorIso_naturality_right_assoc, ← reassoc_of% m₂]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
    have n₃ : ∀ {W} (f : _ ⟶ W),
        (t.tensorIso ((S.action.F g).obj ((S.action.F h).obj Y) ⊗ X) X').hom ≫
          t.functor.map (α_ ((S.action.F g).obj ((S.action.F h).obj Y)) X X').hom ≫
            (t.tensorIso ((S.action.F g).obj ((S.action.F h).obj Y)) (X ⊗ X')).inv ≫
              t.functor.obj ((S.action.F g).obj ((S.action.F h).obj Y)) ◁
                (t.tensorIso X X').inv ≫ f =
        (ω (g * (h * l * h⁻¹) * g⁻¹) g h : k)⁻¹ • ((t.tensorIso _ X).inv ▷ t.functor.obj X' ≫
          (α_ _ _ _).hom ≫ f) := fun f => by
      rw [eq_inv_smul_iff₀ (Units.ne_zero _), ← reassoc_of% m₃, Linear.smul_comp, Category.assoc,
        Category.assoc, Category.assoc]
    rw [← t.tensorIso_naturality_left_assoc, n₃, hY']
    simp only [Linear.comp_smul, smul_smul]
    rw [show (translationCompScalar ω g h l : k) * (ω g h l : k)⁻¹ * ω g (h * l * h⁻¹) h *
        (ω (g * (h * l * h⁻¹) * g⁻¹) g h : k)⁻¹ = 1 by
      have := Units.ne_zero (ω g h l)
      have := Units.ne_zero (ω g (h * l * h⁻¹) h)
      have := Units.ne_zero (ω (g * (h * l * h⁻¹) * g⁻¹) g h)
      simp only [translationCompScalar, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp, one_smul]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have m₄ := associator_inv_naturality_middle (t.functor.obj X) ((e h).hom.app Y)
      (t.functor.obj X')
    have m₅ := S'.braiding_naturality_right g _ hFX ((e h).hom.app Y)
    dsimp only [Functor.comp_obj] at m₄ m₅
    rw [reassoc_of% m₄, ← comp_whiskerRight_assoc (_ ◁ _), m₅, hZ]
    simp
  rw [← cancel_epi (t.functor.map ((S.action.γ g h).inv.app Y)), ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  refine t.eq_of_whiskerRight_map (a' := a') g fun X hX => ?_
  refine t.eq_of_whiskerRight_map (a' := a') h fun X' hX' => ?_
  have h' := congrArg (fun f => (α_ _ _ _).hom ≫ f ≫ (α_ _ _ _).inv) (key X X' hX hX')
  simpa [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.smul_whiskerRight] using h'

end Tensorator

end BraidedGCrossed

end TensorCat

end
