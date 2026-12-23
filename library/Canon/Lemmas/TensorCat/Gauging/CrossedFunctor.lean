/-
Composites and quasi-inverses of equivariant and of crossed braided functors.
-/
import Canon.TensorCat.GCrossed
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap

/-!
# Composites and quasi-inverses of crossed braided functors

Let `E` be an equivalence between categories with actions of a group whose functor is
equivariant. Its inverse is equivariant for `Equivariant.inverseComparison E e`, the unit and
the counit are compatible with the actions, and the comparison is monoidal when `E` is. If
moreover the functor preserves the degrees and the crossed braiding of braided `G`-crossed
categories, so does its inverse; composites of such functors are such functors.

## Main definitions

* `TensorCat.Equivariant.inverseComparison E e`: the isomorphisms of the inverse.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' v'' u u' u''

namespace TensorCat

namespace Equivariant

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {T : GroupAction G C} {T' : GroupAction G D} (E : C ≌ D)
  (e : ∀ g : G, T.F g ⋙ E.functor ≅ E.functor ⋙ T'.F g)

/-- The isomorphisms of the inverse of an equivariant equivalence. -/
def inverseComparison (g : G) : T'.F g ⋙ E.inverse ≅ E.inverse ⋙ T.F g :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight E.counitIso.symm (T'.F g ⋙ E.inverse) ≪≫
    Functor.associator E.inverse E.functor (T'.F g ⋙ E.inverse) ≪≫
    Functor.isoWhiskerLeft E.inverse
      ((Functor.associator E.functor (T'.F g) E.inverse).symm ≪≫
        Functor.isoWhiskerRight (e g).symm E.inverse ≪≫
        Functor.associator (T.F g) E.functor E.inverse) ≪≫
    (Functor.associator E.inverse (T.F g) (E.functor ⋙ E.inverse)).symm ≪≫
    Functor.isoWhiskerLeft (E.inverse ⋙ T.F g) E.unitIso.symm ≪≫
    Functor.rightUnitor _

/-- The isomorphisms of the inverse, written out. -/
theorem inverseComparison_hom_app (g : G) (Y : D) :
    (inverseComparison E e g).hom.app Y =
      E.inverse.map ((T'.F g).map (E.counitInv.app Y)) ≫
        E.inverse.map ((e g).inv.app (E.inverse.obj Y)) ≫
          E.unitInv.app ((T.F g).obj (E.inverse.obj Y)) := by
  simp [inverseComparison]

/-- The isomorphisms of the inverse are characterised by the counit. -/
theorem functor_map_inverseComparison (g : G) (Y : D) :
    E.functor.map ((inverseComparison E e g).hom.app Y) ≫ (e g).hom.app (E.inverse.obj Y) ≫
        (T'.F g).map (E.counit.app Y) = E.counit.app ((T'.F g).obj Y) := by
  have n₁ := E.counit.naturality ((e g).inv.app (E.inverse.obj Y))
  have n₂ := E.counit.naturality ((T'.F g).map (E.counitInv.app Y))
  dsimp at n₁ n₂
  rw [inverseComparison_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [← E.counit_app_functor, reassoc_of% n₁, reassoc_of% n₂]
  simp [← Functor.map_comp]

variable {E e}

/-- The inverse of an equivariant equivalence is equivariant. -/
theorem CompatibleWithγ.inverse (hγ : CompatibleWithγ E.functor e) :
    CompatibleWithγ E.inverse (inverseComparison E e) := fun g h Y => by
  apply E.functor.map_injective
  rw [← cancel_mono ((e (g * h)).hom.app (E.inverse.obj Y) ≫
    (T'.F (g * h)).map (E.counit.app Y))]
  simp only [Functor.map_comp, Category.assoc]
  have h₀ := E.counit.naturality ((T'.γ g h).hom.app Y)
  dsimp at h₀
  rw [functor_map_inverseComparison E e (g * h) Y, h₀]
  have h₁ := hγ g h (E.inverse.obj Y)
  have h₂ := (e g).hom.naturality ((inverseComparison E e h).hom.app Y)
  have h₃ := (T'.γ g h).hom.naturality (E.counit.app Y)
  dsimp at h₂ h₃
  rw [← reassoc_of% h₁, reassoc_of% h₂, ← h₃]
  rw [← (T'.F g).map_comp_assoc, ← (T'.F g).map_comp_assoc, Category.assoc,
    functor_map_inverseComparison E e h Y,
    reassoc_of% (functor_map_inverseComparison E e g ((T'.F h).obj Y))]

variable (E e)

/-- The unit of an equivariant equivalence is compatible with the actions. -/
theorem compatibleWithAction_unit :
    CompatibleWithAction (idComparison T) (compComparison e (inverseComparison E e))
      E.unit := fun g X => by
  have n := (e g).hom.naturality (E.unit.app X)
  dsimp at n
  simp only [compComparison_hom_app, inverseComparison_hom_app, Functor.comp_obj,
    Functor.id_obj, E.counitInv_app_functor]
  rw [← E.inverse.map_comp_assoc, ← E.inverse.map_comp_assoc, ← n]
  simp [idComparison]

variable [E.functor.Monoidal] [E.inverse.Monoidal] [E.IsMonoidal]
  [∀ g, NatTrans.IsMonoidal (e g).hom]

/-- The isomorphisms of the inverse of a monoidal equivariant equivalence are monoidal. -/
instance inverseComparison_isMonoidal (g : G) :
    NatTrans.IsMonoidal (inverseComparison E e g).hom := by
  dsimp only [inverseComparison, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

end Equivariant

namespace BraidedGCrossed

open Equivariant (inverseComparison functor_map_inverseComparison compComparison)

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {B : Type u''} [Category.{v''} B] [Preadditive B] [Linear k B] [MonoidalCategory B]

/-- A faithful additive functor that preserves degrees reflects them: if `F X` has degree `g`
then so has `X`. -/
theorem component_of_component_map {γ : Grading G C} {γ' : Grading G D} (F : C ⥤ D)
    [F.Additive] [F.Faithful]
    (hF : ∀ (g : G) (X : C), γ.component g X → γ'.component g (F.obj X)) {g : G} {X : C}
    (hX : γ'.component g (F.obj X)) : γ.component g X := by
  obtain ⟨n, gs, Xs, b, hXs, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine γ.of_iso e.symm (γ.biproduct_mem g b hb fun i => ?_)
  by_cases hi : gs i = g
  · exact hi ▸ hXs i
  · have h1 : γ'.component g (F.obj (Xs i)) :=
      γ'.of_retract (F.map (b.ι i ≫ e.inv)) (F.map (e.hom ≫ b.π i))
        (by rw [← F.map_comp]; simp) hX
    have h2 : Limits.IsZero (F.obj (Xs i)) := γ'.isZero_of_mem_of_mem hi (hF _ _ (hXs i)) h1
    refine γ.of_isZero g ?_
    rw [Limits.IsZero.iff_id_eq_zero]
    apply F.map_injective
    rw [F.map_id, F.map_zero]
    exact (Limits.IsZero.iff_id_eq_zero _).1 h2

variable {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

section Inverse

variable {E : C ≌ D} (e : ∀ g : G, S.action.F g ⋙ E.functor ≅ E.functor ⋙ S'.action.F g)

/-- The inverse of a degree preserving additive equivalence preserves degrees. -/
theorem component_inverse_obj [E.functor.Additive]
    (hdeg : ∀ (g : G) (X : C), S.grading.component g X →
      S'.grading.component g (E.functor.obj X)) (g : G) (Y : D)
    (hY : S'.grading.component g Y) : S.grading.component g (E.inverse.obj Y) :=
  component_of_component_map E.functor hdeg (S'.grading.of_iso (E.counitIso.app Y).symm hY)

variable [E.functor.Monoidal] [E.inverse.Monoidal] [E.IsMonoidal]

/-- The inverse of an equivalence of crossed categories carries crossed braiding to crossed
braiding. -/
theorem inverse_map_braiding
    (hdeg : ∀ (g : G) (X : C), S.grading.component g X →
      S'.grading.component g (E.functor.obj X))
    (hdeg' : ∀ (g : G) (Y : D), S'.grading.component g Y →
      S.grading.component g (E.inverse.obj Y))
    (hc : ∀ (g : G) (X : C) (hX : S.grading.component g X) (Y : C),
      E.functor.map (S.braiding g X hX Y).hom ≫ δ E.functor ((S.action.F g).obj Y) X ≫
          (e g).hom.app Y ▷ E.functor.obj X =
        δ E.functor X Y ≫ (S'.braiding g (E.functor.obj X) (hdeg g X hX) (E.functor.obj Y)).hom)
    (g : G) (Y : D) (hY : S'.grading.component g Y) (Z : D) :
    E.inverse.map (S'.braiding g Y hY Z).hom ≫ δ E.inverse ((S'.action.F g).obj Z) Y ≫
        (inverseComparison E e g).hom.app Z ▷ E.inverse.obj Y =
      δ E.inverse Y Z ≫
        (S.braiding g (E.inverse.obj Y) (hdeg' g Y hY) (E.inverse.obj Z)).hom := by
  have cm : ∀ X₁ X₂ : D, E.functor.map (δ E.inverse X₁ X₂) ≫
      δ E.functor (E.inverse.obj X₁) (E.inverse.obj X₂) ≫
        (E.counit.app X₁ ⊗ₘ E.counit.app X₂) = E.counit.app (X₁ ⊗ X₂) := by
    intro X₁ X₂
    rw [← E.functor_map_μ_inverse_comp_counit_app_tensor, ← Functor.map_comp_assoc,
      Functor.Monoidal.δ_μ, E.functor.map_id, Category.id_comp]
  let W : E.functor.obj ((S.action.F g).obj (E.inverse.obj Z) ⊗ E.inverse.obj Y) ⟶
      (S'.action.F g).obj Z ⊗ Y :=
    δ E.functor _ _ ≫ (e g).hom.app (E.inverse.obj Z) ▷ E.functor.obj (E.inverse.obj Y) ≫
      (S'.action.F g).map (E.counit.app Z) ▷ E.functor.obj (E.inverse.obj Y) ≫
      (S'.action.F g).obj Z ◁ E.counit.app Y
  have hW : IsIso W := by
    dsimp only [W]
    infer_instance
  have hL : E.functor.map (E.inverse.map (S'.braiding g Y hY Z).hom ≫
      δ E.inverse ((S'.action.F g).obj Z) Y ≫
        (inverseComparison E e g).hom.app Z ▷ E.inverse.obj Y) ≫ W =
        E.counit.app (Y ⊗ Z) ≫ (S'.braiding g Y hY Z).hom := by
    have n := E.counit.naturality (S'.braiding g Y hY Z).hom
    have n' := δ_natural_left (F := E.functor) ((inverseComparison E e g).hom.app Z)
      (E.inverse.obj Y)
    have t := tensorHom_def (E.counit.app ((S'.action.F g).obj Z)) (E.counit.app Y)
    have c := cm ((S'.action.F g).obj Z) Y
    dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at n n' t c
    dsimp only [W]
    simp only [Functor.map_comp, Category.assoc]
    rw [← reassoc_of% n', ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      Category.assoc, functor_map_inverseComparison E e g Z, ← t, c, n]
  have hR : E.functor.map (δ E.inverse Y Z ≫
      (S.braiding g (E.inverse.obj Y) (hdeg' g Y hY) (E.inverse.obj Z)).hom) ≫ W =
        E.counit.app (Y ⊗ Z) ≫ (S'.braiding g Y hY Z).hom := by
    have h₁ := hc g (E.inverse.obj Y) (hdeg' g Y hY) (E.inverse.obj Z)
    have h₂ := S'.braiding_naturality_right g (E.functor.obj (E.inverse.obj Y))
      (hdeg g _ (hdeg' g Y hY)) (E.counit.app Z)
    have h₃ := S'.braiding_naturality_left g (hdeg g _ (hdeg' g Y hY)) hY (E.counit.app Y) Z
    have t := tensorHom_def' (E.counit.app Y) (E.counit.app Z)
    have c := cm Y Z
    dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map]
      at h₂ h₃ t c
    dsimp only [W]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% h₁, ← reassoc_of% h₂, ← h₃, ← reassoc_of% t, reassoc_of% c]
  exact E.functor.map_injective ((cancel_mono W).1 (hL.trans hR.symm))

end Inverse

/-- A composite of functors that carry crossed braiding to crossed braiding does so. -/
theorem comp_map_braiding {S'' : BraidedGCrossed k G B} {F : C ⥤ D} [F.Monoidal] {F' : D ⥤ B}
    [F'.Monoidal] {e : ∀ g : G, S.action.F g ⋙ F ≅ F ⋙ S'.action.F g}
    {e' : ∀ g : G, S'.action.F g ⋙ F' ≅ F' ⋙ S''.action.F g}
    {hdeg : ∀ (g : G) (X : C), S.grading.component g X → S'.grading.component g (F.obj X)}
    {hdeg' : ∀ (g : G) (X : D), S'.grading.component g X → S''.grading.component g (F'.obj X)}
    (hc : ∀ (g : G) (X : C) (hX : S.grading.component g X) (Y : C),
      F.map (S.braiding g X hX Y).hom ≫ δ F ((S.action.F g).obj Y) X ≫
          (e g).hom.app Y ▷ F.obj X =
        δ F X Y ≫ (S'.braiding g (F.obj X) (hdeg g X hX) (F.obj Y)).hom)
    (hc' : ∀ (g : G) (X : D) (hX : S'.grading.component g X) (Y : D),
      F'.map (S'.braiding g X hX Y).hom ≫ δ F' ((S'.action.F g).obj Y) X ≫
          (e' g).hom.app Y ▷ F'.obj X =
        δ F' X Y ≫ (S''.braiding g (F'.obj X) (hdeg' g X hX) (F'.obj Y)).hom)
    (g : G) (X : C) (hX : S.grading.component g X) (Y : C) :
    (F ⋙ F').map (S.braiding g X hX Y).hom ≫ δ (F ⋙ F') ((S.action.F g).obj Y) X ≫
        (compComparison e e' g).hom.app Y ▷ (F ⋙ F').obj X =
      δ (F ⋙ F') X Y ≫
        (S''.braiding g ((F ⋙ F').obj X) (hdeg' g _ (hdeg g X hX)) ((F ⋙ F').obj Y)).hom := by
  have h₁ := hc g X hX Y
  have h₂ := hc' g (F.obj X) (hdeg g X hX) (F.obj Y)
  dsimp
  simp only [Equivariant.compComparison_hom_app, Category.assoc, comp_whiskerRight]
  rw [δ_natural_left_assoc, ← F'.map_comp_assoc, ← F'.map_comp_assoc, Category.assoc, h₁,
    F'.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) h₂

end BraidedGCrossed

end TensorCat
