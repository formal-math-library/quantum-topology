/-
The crossed braiding with the unit object.
-/
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent
import Canon.TensorCat.Equivariantization.Basic

/-!
# The crossed braiding with the unit object

For a braided `G`-crossed structure the crossed braiding of a homogeneous object with the unit
object, and that of the unit object with any object, are the unit constraints.

* `TensorCat.BraidedGCrossed.braiding_unit_right`: `c_{X,𝟙}` followed by `η (T_g) ▷ X` is
  `ρ_X ≫ λ_X⁻¹`;
* `TensorCat.BraidedGCrossed.trivialBraiding_unit_left`: the braiding of the unit object with
  `Y` is `λ_Y ≫ ρ_Y⁻¹`;
* `TensorCat.Equivariant.u_one_hom`: the structure morphism of an equivariant object at the
  unit element is the unit isomorphism of the action.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The crossed braiding of a homogeneous object with the unit object is the unit constraint,
up to the unit comparison map of the action. -/
theorem braiding_unit_right (S : BraidedGCrossed k G C) (g : G) (X : C)
    (hX : S.grading.component g X) :
    (S.braiding g X hX (𝟙_ C)).hom ≫ η (S.action.F g) ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by
  set s : X ⟶ X := (ρ_ X).inv ≫ (S.braiding g X hX (𝟙_ C)).hom ≫ η (S.action.F g) ▷ X ≫
    (λ_ X).hom with hs
  have hiso : IsIso s := by rw [hs]; infer_instance
  suffices hid : s = 𝟙 X by
    calc (S.braiding g X hX (𝟙_ C)).hom ≫ η (S.action.F g) ▷ X
        = (ρ_ X).hom ≫ s ≫ (λ_ X).inv := by simp [hs]
      _ = _ := by simp [hid]
  have hn := S.braiding_naturality_right g X hX (λ_ (𝟙_ C)).hom
  have hf := S.hexagon_forward g X hX (𝟙_ C) (𝟙_ C)
  have hu : (S.action.F g).map (λ_ (𝟙_ C)).hom ▷ X ≫ η (S.action.F g) ▷ X =
      δ (S.action.F g) (𝟙_ C) (𝟙_ C) ▷ X ≫ (α_ _ _ X).hom ≫
        η (S.action.F g) ▷ ((S.action.F g).obj (𝟙_ C) ⊗ X) ≫
        𝟙_ C ◁ (η (S.action.F g) ▷ X) ≫ (λ_ (𝟙_ C ⊗ X)).hom := by
    have h1 := Functor.OplaxMonoidal.left_unitality_hom (S.action.F g) (𝟙_ C)
    rw [← h1]
    monoidal
  -- both sides computed from the hexagon
  have key : s = s ≫ s := by
    calc s = (ρ_ X).inv ≫ (ρ_ X).inv ▷ 𝟙_ C ≫ (α_ X _ _).hom ≫ (X ◁ (λ_ (𝟙_ C)).hom ≫
          (S.braiding g X hX (𝟙_ C)).hom) ≫ η (S.action.F g) ▷ X ≫ (λ_ X).hom := by
          rw [hs]; monoidal
      _ = (ρ_ X).inv ≫ (ρ_ X).inv ▷ 𝟙_ C ≫ ((α_ X _ _).hom ≫
            (S.braiding g X hX (𝟙_ C ⊗ 𝟙_ C)).hom ≫ δ (S.action.F g) (𝟙_ C) (𝟙_ C) ▷ X ≫
              (α_ _ _ X).hom) ≫
            η (S.action.F g) ▷ ((S.action.F g).obj (𝟙_ C) ⊗ X) ≫ 𝟙_ C ◁ (η (S.action.F g) ▷ X) ≫
              (λ_ (𝟙_ C ⊗ X)).hom ≫
              (λ_ X).hom := by
          rw [hn]
          simp only [Category.assoc, reassoc_of% hu]
      _ = (ρ_ X).inv ≫ (ρ_ X).inv ▷ 𝟙_ C ≫ ((S.braiding g X hX (𝟙_ C)).hom ▷ 𝟙_ C ≫
            (α_ ((S.action.F g).obj (𝟙_ C)) X (𝟙_ C)).hom ≫
              ((S.action.F g).obj (𝟙_ C) ◁ (S.braiding g X hX (𝟙_ C)).hom ≫
                η (S.action.F g) ▷ ((S.action.F g).obj (𝟙_ C) ⊗ X))) ≫
            𝟙_ C ◁ (η (S.action.F g) ▷ X) ≫ (λ_ (𝟙_ C ⊗ X)).hom ≫ (λ_ X).hom := by
          rw [hf]
          simp only [Category.assoc]
      _ = s ≫ s := by
          rw [whisker_exchange, hs]
          monoidal
  rw [← cancel_epi s, Category.comp_id, ← key]

/-- The braiding of the unit object, which has degree `1`, with any object is the unit
constraint. -/
theorem trivialBraiding_unit_left (S : BraidedGCrossed k G C) (Y : C) :
    (S.trivialBraiding (𝟙_ C) S.grading.unit_mem Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv := by
  have h11 : S.grading.component 1 (𝟙_ C ⊗ 𝟙_ C) := by
    simpa using S.grading.tensor_mem S.grading.unit_mem S.grading.unit_mem
  have hr := S.trivialBraiding_hexagon_reverse (𝟙_ C) (𝟙_ C) S.grading.unit_mem
    S.grading.unit_mem h11 Y
  have hn := S.trivialBraiding_naturality_left h11 S.grading.unit_mem (λ_ (𝟙_ C)).hom Y
  set t := (S.trivialBraiding (𝟙_ C) S.grading.unit_mem Y).hom with ht
  set s : Y ⟶ Y := (λ_ Y).inv ≫ t ≫ (ρ_ Y).hom with hs
  have hiso : IsIso s := by rw [hs, ht]; infer_instance
  suffices hid : s = 𝟙 Y by
    calc t = (λ_ Y).hom ≫ s ≫ (ρ_ Y).inv := by simp [hs]
      _ = _ := by simp [hid]
  have key : s = s ≫ s := by
    calc s = (λ_ Y).inv ≫ (λ_ (𝟙_ C ⊗ Y)).inv ≫ (α_ _ _ Y).inv ≫
          ((λ_ (𝟙_ C)).hom ▷ Y ≫ t) ≫ (ρ_ Y).hom := by
          rw [hs]; monoidal
      _ = (λ_ Y).inv ≫ (λ_ (𝟙_ C ⊗ Y)).inv ≫ ((α_ _ _ Y).inv ≫
            (S.trivialBraiding (𝟙_ C ⊗ 𝟙_ C) h11 Y).hom ≫ (α_ Y _ _).inv) ≫
            (ρ_ (Y ⊗ 𝟙_ C)).hom ≫ (ρ_ Y).hom := by
          rw [hn]
          monoidal
      _ = _ := by
          rw [hr, hs]
          monoidal
  rw [← cancel_epi s, Category.comp_id, ← key]

end BraidedGCrossed

namespace Equivariant

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : GroupAction G C}

/-- The structure morphisms at two equal elements agree up to `eqToHom`. -/
theorem u_hom_congr (X : Equivariant T) {g g' : G} (h : g = g') :
    (X.u g).hom = eqToHom (congrArg (fun m => (T.F m).obj X.obj) h) ≫ (X.u g').hom := by
  subst h
  simp

/-- The structure morphism of an equivariant object at the unit element is the unit isomorphism
of the action. -/
theorem u_one_hom (X : Equivariant T) : (X.u 1).hom = T.unitIso.hom.app X.obj := by
  have h := X.comm 1 1
  rw [X.u_hom_congr (one_mul 1), ← Category.assoc, cancel_mono] at h
  apply (T.F 1).map_injective
  rw [h, T.map_unitIso_hom_app, NatTrans.comp_app, T.congrIso_hom_app]

end Equivariant

end TensorCat
