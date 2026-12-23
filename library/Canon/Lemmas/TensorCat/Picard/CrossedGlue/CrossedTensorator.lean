/-
Graded functors between crossed categories with tensorators coherent up to a twist.
-/
import Canon.Lemmas.TensorCat.GCentre.Anchor
import Canon.Lemmas.TensorCat.GradedProjection
import Canon.Lemmas.TensorCat.Gauging.CrossedFunctor
import Canon.Lemmas.TensorCat.GCrossed.TrivialComponent

/-!
# Functors of crossed categories that are coherent up to a twist

Let `F` be a linear equivalence of braided `G`-crossed categories preserving degrees, with natural
isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` coherent up to `ω` on homogeneous objects.  If `F` carries
the braiding of the objects of degree `1` with all objects to the same, then there is a
family of isomorphisms `T_g ⋙ F ≅ F ⋙ T'_g` under which it carries the crossed braiding to the
crossed braiding: whiskering with an anchor of degree `g` is faithful, and the morphisms that
the braidings give form a natural family commuting with tensoring by objects of degree `1`.

* `TensorCat.BraidedGCrossed.Tensorator ω S S'`: the functor with its tensorator.
* `TensorCat.BraidedGCrossed.Tensorator.η`: the isomorphisms `T_g ⋙ F ≅ F ⋙ T'_g`, with
  `Tensorator.mapsBraiding_η`.
* `TensorCat.BraidedGCrossed.Tensorator.tensor_of_mapsBraiding`,
  `Tensorator.compatible_γ_of_mapsBraiding`: their compatibilities.
* `TensorCat.BraidedGCrossed.Tensorator.carriesTrivialBraiding_of_mapsBraiding`: conversely such
  isomorphisms force the braiding of the objects of degree `1` to be carried to the same.
* `TensorCat.BraidedGCrossed.Tensorator.map_comp_eq_of_braiding`: squares with the translations
  commute when they do so after braiding.
-/

noncomputable section

universe w w' v v' u u'

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Grading

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- Morphisms out of the image of an object under an additive functor agree when they agree on
the images of homogeneous objects. -/
theorem eq_of_forall_component (γ : Grading G C) (P : C ⥤ D) [P.Additive] {X : C} {Z : D}
    {f f' : P.obj X ⟶ Z}
    (h : ∀ (g : G) (W : C) (i : W ⟶ X), γ.component g W → P.map i ≫ f = P.map i ≫ f') :
    f = f' := by
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  rw [← Category.id_comp f, ← Category.id_comp f', ← P.map_id, ← sum_bicone_idem hb e, P.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [P.map_comp, Category.assoc]
  have h' := h (d i) (Y i) (b.ι i ≫ e.inv) (hY i)
  simp only [P.map_comp, Category.assoc] at h'
  rw [h']

namespace Anchor

variable {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} {g : G} (a : Anchor k γ g) {P Q : C}
  (φ : ∀ W, γ.component g W → (P ⊗ W ≅ Q ⊗ W))
  (nat : ∀ {W W' : C} (hW : γ.component g W) (hW' : γ.component g W') (f : W ⟶ W'),
    P ◁ f ≫ (φ W' hW').hom = (φ W hW).hom ≫ Q ◁ f)
  (tens : ∀ W Y (hW : γ.component g W), γ.component 1 Y → ∀ h : γ.component g (W ⊗ Y),
    (φ (W ⊗ Y) h).hom = (α_ P W Y).inv ≫ (φ W hW).hom ▷ Y ≫ (α_ Q W Y).hom)

omit [MonoidalPreadditive C] in
include nat in
theorem inv_family_naturality {W W' : C} (hW : γ.component g W) (hW' : γ.component g W')
    (f : W ⟶ W') : Q ◁ f ≫ (φ W' hW').inv = (φ W hW).inv ≫ P ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, nat hW hW' f, Iso.inv_hom_id_assoc]

omit [MonoidalPreadditive C] in
include tens in
theorem inv_family_tensor (W Y : C) (hW : γ.component g W) (hY : γ.component 1 Y)
    (h : γ.component g (W ⊗ Y)) :
    (φ (W ⊗ Y) h).inv = (α_ Q W Y).inv ≫ (φ W hW).inv ▷ Y ≫ (α_ P W Y).hom := by
  have t := tens W Y hW hY h
  rw [← cancel_epi (φ (W ⊗ Y) h).hom, Iso.hom_inv_id]
  simp [t]

/-- The isomorphism whose whiskerings are a family of isomorphisms `P ⊗ W ≅ Q ⊗ W`, natural in
`W` of degree `g` and commuting with tensoring by objects of degree `1` on the right. -/
def restrictIso : P ≅ Q where
  hom := a.restrict fun W hW => (φ W hW).hom
  inv := a.restrict fun W hW => (φ W hW).inv
  hom_inv_id := a.eq_of_whiskerRight (by
    rw [comp_whiskerRight, ← a.eq_whiskerRight _ nat tens a.V a.mem,
      ← a.eq_whiskerRight _ (inv_family_naturality φ nat) (inv_family_tensor φ tens) a.V a.mem]
    simp)
  inv_hom_id := a.eq_of_whiskerRight (by
    rw [comp_whiskerRight, ← a.eq_whiskerRight _ nat tens a.V a.mem,
      ← a.eq_whiskerRight _ (inv_family_naturality φ nat) (inv_family_tensor φ tens) a.V a.mem]
    simp)

/-- The isomorphism whiskers to the family. -/
theorem restrictIso_hom_whiskerRight (W : C) (hW : γ.component g W) :
    (a.restrictIso φ nat tens).hom ▷ W = (φ W hW).hom :=
  (a.eq_whiskerRight _ nat tens W hW).symm

end Anchor

end Grading

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- The braiding of a tensor product of objects of degrees `g` and `1` is made from those of the
factors. -/
theorem braiding_tensor_one (S : BraidedGCrossed k G C) (g : G) (X U : C)
    (hX : S.grading.component g X) (hU : S.grading.component 1 U)
    (hXU : S.grading.component g (X ⊗ U)) (Y : C) :
    (α_ X U Y).inv ≫ (S.braiding g (X ⊗ U) hXU Y).hom ≫ (α_ ((S.action.F g).obj Y) X U).inv =
      X ◁ (S.trivialBraiding U hU Y).hom ≫ (α_ X Y U).inv ≫ (S.braiding g X hX Y).hom ▷ U := by
  have hr := S.hexagon_reverse g 1 X U hX hU Y
  have hc := S.braiding_comp_eqToHom (mul_one g) (X ⊗ U) (S.grading.tensor_mem hX hU) hXU Y
  have hn := S.braiding_naturality_right g X hX (S.action.unitIso.hom.app Y)
  have key : eqToHom (congrArg (fun m => (S.action.F m).obj Y) (mul_one g)) =
      (S.action.γ g 1).inv.app Y ≫ (S.action.F g).map (S.action.unitIso.hom.app Y) := by
    rw [← cancel_epi ((S.action.γ g 1).hom.app Y), Iso.hom_inv_id_app_assoc, S.action.γ_app_one,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [key] at hc
  dsimp only [Functor.id_obj, Functor.comp_obj] at hc hn hr ⊢
  rw [← hc, trivialBraiding_hom]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_left,
    reassoc_of% hr, ← comp_whiskerRight, ← hn]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_middle_assoc]

/-- A functor of braided `G`-crossed categories, linear, an equivalence and preserving degrees,
with a tensorator that is coherent up to `ω` on homogeneous objects. -/
structure Tensorator (ω : G → G → G → kˣ) (S : BraidedGCrossed k G C)
    (S' : BraidedGCrossed k G D) where
  /-- The functor. -/
  functor : C ⥤ D
  /-- It is additive. -/
  [additive : functor.Additive]
  /-- It is linear. -/
  [linear : functor.Linear k]
  /-- It is an equivalence. -/
  [isEquivalence : functor.IsEquivalence]
  /-- It preserves degrees. -/
  map_component (g : G) (X : C) (hX : S.grading.component g X) :
    S'.grading.component g (functor.obj X)
  /-- The tensorator. -/
  tensorIso (X Y : C) : functor.obj X ⊗ functor.obj Y ≅ functor.obj (X ⊗ Y)
  /-- It is natural. -/
  tensorIso_naturality {X X' Y Y' : C} (f : X ⟶ X') (f' : Y ⟶ Y') :
    (functor.map f ⊗ₘ functor.map f') ≫ (tensorIso X' Y').hom =
      (tensorIso X Y).hom ≫ functor.map (f ⊗ₘ f')
  /-- It is coherent up to `ω`. -/
  tensorIso_assoc {g h l : G} {X Y Z : C} :
    S.grading.component g X → S.grading.component h Y → S.grading.component l Z →
      (tensorIso X Y).hom ▷ functor.obj Z ≫ (tensorIso (X ⊗ Y) Z).hom ≫
          functor.map ((ω g h l : k) • (α_ X Y Z).hom) =
        (α_ (functor.obj X) (functor.obj Y) (functor.obj Z)).hom ≫
          functor.obj X ◁ (tensorIso Y Z).hom ≫ (tensorIso X (Y ⊗ Z)).hom

namespace Tensorator

variable {ω : G → G → G → kˣ} {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
  (t : Tensorator ω S S')

instance : t.functor.Additive := t.additive

instance : t.functor.Linear k := t.linear

instance : t.functor.IsEquivalence := t.isEquivalence

/-- The tensorator commutes with the associators at three objects. -/
def Coherent (X Y Z : C) : Prop :=
  (t.tensorIso X Y).hom ▷ t.functor.obj Z ≫ (t.tensorIso (X ⊗ Y) Z).hom ≫
      t.functor.map (α_ X Y Z).hom =
    (α_ (t.functor.obj X) (t.functor.obj Y) (t.functor.obj Z)).hom ≫
      t.functor.obj X ◁ (t.tensorIso Y Z).hom ≫ (t.tensorIso X (Y ⊗ Z)).hom

/-- The inverse of the tensorator is natural. -/
@[reassoc]
theorem tensorIso_inv_naturality {X X' Y Y' : C} (f : X ⟶ X') (f' : Y ⟶ Y') :
    t.functor.map (f ⊗ₘ f') ≫ (t.tensorIso X' Y').inv =
      (t.tensorIso X Y).inv ≫ (t.functor.map f ⊗ₘ t.functor.map f') := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← t.tensorIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The tensorator is natural in its first argument. -/
@[reassoc]
theorem tensorIso_naturality_left {X X' : C} (f : X ⟶ X') (Y : C) :
    t.functor.map f ▷ t.functor.obj Y ≫ (t.tensorIso X' Y).hom =
      (t.tensorIso X Y).hom ≫ t.functor.map (f ▷ Y) := by
  rw [← tensorHom_id, ← tensorHom_id, ← t.functor.map_id, t.tensorIso_naturality]

/-- The tensorator is natural in its second argument. -/
@[reassoc]
theorem tensorIso_naturality_right (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    t.functor.obj X ◁ t.functor.map f ≫ (t.tensorIso X Y').hom =
      (t.tensorIso X Y).hom ≫ t.functor.map (X ◁ f) := by
  rw [← id_tensorHom, ← id_tensorHom, ← t.functor.map_id, t.tensorIso_naturality]

/-- The inverse of the tensorator is natural in its first argument. -/
@[reassoc]
theorem tensorIso_inv_naturality_left {X X' : C} (f : X ⟶ X') (Y : C) :
    t.functor.map (f ▷ Y) ≫ (t.tensorIso X' Y).inv =
      (t.tensorIso X Y).inv ≫ t.functor.map f ▷ t.functor.obj Y := by
  rw [← tensorHom_id, ← tensorHom_id, t.tensorIso_inv_naturality, t.functor.map_id]

/-- The inverse of the tensorator is natural in its second argument. -/
@[reassoc]
theorem tensorIso_inv_naturality_right (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    t.functor.map (X ◁ f) ≫ (t.tensorIso X Y').inv =
      (t.tensorIso X Y).inv ≫ t.functor.obj X ◁ t.functor.map f := by
  rw [← id_tensorHom, ← id_tensorHom, t.tensorIso_inv_naturality, t.functor.map_id]

/-- Where the twist is `1` the tensorator is coherent. -/
theorem coherent_of_mem {g h l : G} {X Y Z : C} (hX : S.grading.component g X)
    (hY : S.grading.component h Y) (hZ : S.grading.component l Z) (hω : ω g h l = 1) :
    t.Coherent X Y Z := by
  have h' := t.tensorIso_assoc hX hY hZ
  rw [hω, Units.val_one, one_smul] at h'
  exact h'

variable {t}

/-- Coherence at three objects gives it after a morphism into them. -/
theorem Coherent.map_comp {X X' Y Y' Z Z' : C} (H : t.Coherent X Y Z) (i : X ⟶ X') (j : Y ⟶ Y')
    (l : Z ⟶ Z') :
    ((t.functor.map i ⊗ₘ t.functor.map j) ⊗ₘ t.functor.map l) ≫
        (t.tensorIso X' Y').hom ▷ t.functor.obj Z' ≫ (t.tensorIso (X' ⊗ Y') Z').hom ≫
          t.functor.map (α_ X' Y' Z').hom =
      ((t.functor.map i ⊗ₘ t.functor.map j) ⊗ₘ t.functor.map l) ≫
        (α_ (t.functor.obj X') (t.functor.obj Y') (t.functor.obj Z')).hom ≫
          t.functor.obj X' ◁ (t.tensorIso Y' Z').hom ≫ (t.tensorIso X' (Y' ⊗ Z')).hom := by
  rw [tensorHom_comp_whiskerRight_assoc, t.tensorIso_naturality, ← whiskerRight_comp_tensorHom_assoc,
    reassoc_of% t.tensorIso_naturality, ← Functor.map_comp, associator_naturality,
    Functor.map_comp, reassoc_of% H, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc, t.tensorIso_naturality, ← whiskerLeft_comp_tensorHom_assoc,
    t.tensorIso_naturality]

variable [MonoidalPreadditive D]

/-- Coherence in the first argument passes from homogeneous objects to all. -/
theorem coherent_of_forall_left {X Y Z : C}
    (H : ∀ (g : G) (W : C), S.grading.component g W → t.Coherent W Y Z) : t.Coherent X Y Z := by
  refine S.grading.eq_of_forall_component
    (t.functor ⋙ tensorRight (t.functor.obj Y) ⋙ tensorRight (t.functor.obj Z)) fun g W i hW => ?_
  simpa using (H g W hW).map_comp i (𝟙 Y) (𝟙 Z)

/-- Coherence in the middle argument passes from homogeneous objects to all. -/
theorem coherent_of_forall_middle {X Y Z : C}
    (H : ∀ (g : G) (W : C), S.grading.component g W → t.Coherent X W Z) : t.Coherent X Y Z := by
  refine S.grading.eq_of_forall_component
    (t.functor ⋙ tensorLeft (t.functor.obj X) ⋙ tensorRight (t.functor.obj Z)) fun g W i hW => ?_
  simpa using (H g W hW).map_comp (𝟙 X) i (𝟙 Z)

/-- Coherence in the last argument passes from homogeneous objects to all. -/
theorem coherent_of_forall_right {X Y Z : C}
    (H : ∀ (g : G) (W : C), S.grading.component g W → t.Coherent X Y W) : t.Coherent X Y Z := by
  refine S.grading.eq_of_forall_component
    (t.functor ⋙ tensorLeft (t.functor.obj X ⊗ t.functor.obj Y)) fun g W i hW => ?_
  simpa using (H g W hW).map_comp (𝟙 X) (𝟙 Y) i

/-- A trivial twist gives coherence at all objects. -/
theorem coherent_of_eq_one (hω : ∀ g h l, ω g h l = 1) (X Y Z : C) : t.Coherent X Y Z :=
  coherent_of_forall_left fun _ _ hX => coherent_of_forall_middle fun _ _ hY =>
    coherent_of_forall_right fun _ _ hZ => t.coherent_of_mem hX hY hZ (hω _ _ _)

variable (t)

/-- The functor carries the braidings of the objects of degree `1` with all objects to the
same. -/
def CarriesTrivialBraiding : Prop :=
  ∀ (U : C) (hU : S.grading.component 1 U) (X : C),
    t.functor.map (S.trivialBraiding U hU X).hom ≫ (t.tensorIso X U).inv =
      (t.tensorIso U X).inv ≫
        (S'.trivialBraiding (t.functor.obj U) (t.map_component 1 U hU) (t.functor.obj X)).hom

/-- The functor carries the crossed braiding to the crossed braiding through a given family of
isomorphisms of its composites with the translations. -/
def MapsBraiding (e : ∀ g : G, S.action.F g ⋙ t.functor ≅ t.functor ⋙ S'.action.F g) : Prop :=
  ∀ (g : G) (X : C) (hX : S.grading.component g X) (Y : C),
    t.functor.map (S.braiding g X hX Y).hom ≫ (t.tensorIso ((S.action.F g).obj Y) X).inv ≫
        (e g).hom.app Y ▷ t.functor.obj X =
      (t.tensorIso X Y).inv ≫
        (S'.braiding g (t.functor.obj X) (t.map_component g X hX) (t.functor.obj Y)).hom

/-- The isomorphism `F (T_g Y) ⊗ F X ≅ T'_g (F Y) ⊗ F X` that the two crossed braidings give. -/
def crossing (g : G) (X : C) (hX : S.grading.component g X) (Y : C) :
    t.functor.obj ((S.action.F g).obj Y) ⊗ t.functor.obj X ≅
      (S'.action.F g).obj (t.functor.obj Y) ⊗ t.functor.obj X :=
  t.tensorIso _ X ≪≫ t.functor.mapIso (S.braiding g X hX Y).symm ≪≫ (t.tensorIso X Y).symm ≪≫
    S'.braiding g (t.functor.obj X) (t.map_component g X hX) (t.functor.obj Y)

omit [MonoidalPreadditive D] in
/-- The isomorphisms are natural in the object of degree `g`. -/
theorem crossing_naturality_left (g : G) {X X' : C} (hX : S.grading.component g X)
    (hX' : S.grading.component g X') (f : X ⟶ X') (Y : C) :
    t.functor.obj ((S.action.F g).obj Y) ◁ t.functor.map f ≫ (t.crossing g X' hX' Y).hom =
      (t.crossing g X hX Y).hom ≫
        (S'.action.F g).obj (t.functor.obj Y) ◁ t.functor.map f := by
  have h1 : (S.action.F g).obj Y ◁ f ≫ (S.braiding g X' hX' Y).inv =
      (S.braiding g X hX Y).inv ≫ f ▷ Y := by
    rw [Iso.comp_inv_eq, Category.assoc, S.braiding_naturality_left g hX hX' f Y,
      Iso.inv_hom_id_assoc]
  simp only [crossing, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [t.tensorIso_naturality_right_assoc, ← Functor.map_comp_assoc, h1, Functor.map_comp_assoc,
    t.tensorIso_inv_naturality_left_assoc,
    S'.braiding_naturality_left g (t.map_component g X hX) (t.map_component g X' hX')]

omit [MonoidalPreadditive D] in
/-- The isomorphisms are natural in the translated object. -/
theorem crossing_naturality_right (g : G) (X : C) (hX : S.grading.component g X) {Y Y' : C}
    (f : Y ⟶ Y') :
    t.functor.map ((S.action.F g).map f) ▷ t.functor.obj X ≫ (t.crossing g X hX Y').hom =
      (t.crossing g X hX Y).hom ≫
        (S'.action.F g).map (t.functor.map f) ▷ t.functor.obj X := by
  have h1 : (S.action.F g).map f ▷ X ≫ (S.braiding g X hX Y').inv =
      (S.braiding g X hX Y).inv ≫ X ◁ f := by
    rw [Iso.comp_inv_eq, Category.assoc, S.braiding_naturality_right, Iso.inv_hom_id_assoc]
  simp only [crossing, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [t.tensorIso_naturality_left_assoc, ← Functor.map_comp_assoc, h1, Functor.map_comp_assoc,
    t.tensorIso_inv_naturality_right_assoc, S'.braiding_naturality_right]

/-- The isomorphisms commute with tensoring by objects of degree `1` on the right. -/
theorem crossing_tensor (hω : ∀ g h, ω g 1 h = 1 ∧ ω g h 1 = 1) (hc : t.CarriesTrivialBraiding)
    (g : G) (X U : C) (hX : S.grading.component g X) (hU : S.grading.component 1 U)
    (hXU : S.grading.component g (X ⊗ U)) (Y : C) :
    t.functor.obj ((S.action.F g).obj Y) ◁ (t.tensorIso X U).hom ≫
        (t.crossing g (X ⊗ U) hXU Y).hom =
      (α_ _ _ _).inv ≫ (t.crossing g X hX Y).hom ▷ t.functor.obj U ≫ (α_ _ _ _).hom ≫
        (S'.action.F g).obj (t.functor.obj Y) ◁ (t.tensorIso X U).hom := by
  have hFX := t.map_component g X hX
  have hFU := t.map_component 1 U hU
  have hFXU : S'.grading.component g (t.functor.obj X ⊗ t.functor.obj U) := by
    simpa using S'.grading.tensor_mem hFX hFU
  have T₁ : t.Coherent X U Y :=
    coherent_of_forall_right fun _ _ hW => t.coherent_of_mem hX hU hW (hω g _).1
  have T₂ : t.Coherent X Y U :=
    coherent_of_forall_middle fun _ _ hW => t.coherent_of_mem hX hW hU (hω g _).2
  have T₃ : t.Coherent ((S.action.F g).obj Y) X U :=
    coherent_of_forall_left fun a _ hW => t.coherent_of_mem hW hX hU (hω a g).2
  have c₁ : (α_ ((S.action.F g).obj Y) X U).hom ≫ (S.braiding g (X ⊗ U) hXU Y).inv ≫
      (α_ X U Y).hom = (S.braiding g X hX Y).inv ▷ U ≫ (α_ X Y U).hom ≫
        X ◁ (S.trivialBraiding U hU Y).inv := by
    have := congrArg (fun f => (α_ ((S.action.F g).obj Y) X U).hom ≫
      (S.braiding g (X ⊗ U) hXU Y).inv ≫ (α_ X U Y).hom ≫ f)
        (S.braiding_tensor_one g X U hX hU hXU Y)
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id] at this
    rw [← cancel_mono (X ◁ (S.trivialBraiding U hU Y).hom ≫ (α_ X Y U).inv ≫
      (S.braiding g X hX Y).hom ▷ U)]
    simp only [Category.assoc]
    rw [← this]
    simp
  -- the braiding of the image
  have d₁ := S'.braiding_tensor_one g _ _ hFX hFU hFXU (t.functor.obj Y)
  have d₂ := S'.braiding_naturality_left g hFXU (t.map_component g _ hXU) (t.tensorIso X U).hom
    (t.functor.obj Y)
  -- the middle part
  have m₁ : t.functor.map (α_ X U Y).inv ≫ (t.tensorIso (X ⊗ U) Y).inv ≫
      (t.tensorIso X U).inv ▷ t.functor.obj Y =
      (t.tensorIso X (U ⊗ Y)).inv ≫ t.functor.obj X ◁ (t.tensorIso U Y).inv ≫ (α_ _ _ _).inv := by
    have := congrArg (fun f => (t.tensorIso X (U ⊗ Y)).inv ≫
      t.functor.obj X ◁ (t.tensorIso U Y).inv ≫ (α_ _ _ _).inv ≫ f ≫
        t.functor.map (α_ X U Y).inv ≫ (t.tensorIso (X ⊗ U) Y).inv ≫
          (t.tensorIso X U).inv ▷ t.functor.obj Y) T₁
    simpa using this.symm
  have m₂ : t.functor.map (α_ X Y U).hom ≫ (t.tensorIso X (Y ⊗ U)).inv ≫
      t.functor.obj X ◁ (t.tensorIso Y U).inv ≫ (α_ _ _ _).inv =
      (t.tensorIso (X ⊗ Y) U).inv ≫ (t.tensorIso X Y).inv ▷ t.functor.obj U := by
    have := congrArg (fun f => (t.tensorIso (X ⊗ Y) U).inv ≫
      (t.tensorIso X Y).inv ▷ t.functor.obj U ≫ f ≫ (t.tensorIso X (Y ⊗ U)).inv ≫
        t.functor.obj X ◁ (t.tensorIso Y U).inv ≫ (α_ _ _ _).inv) T₂
    simpa using this
  have m₃ : t.functor.obj ((S.action.F g).obj Y) ◁ (t.tensorIso X U).hom ≫
      (t.tensorIso ((S.action.F g).obj Y) (X ⊗ U)).hom ≫
        t.functor.map (α_ ((S.action.F g).obj Y) X U).inv =
      (α_ _ _ _).inv ≫ (t.tensorIso _ X).hom ▷ t.functor.obj U ≫ (t.tensorIso _ U).hom := by
    have := congrArg (fun f => (α_ _ _ _).inv ≫ f ≫
      t.functor.map (α_ ((S.action.F g).obj Y) X U).inv) T₃
    simpa using this.symm
  have m₄ : t.functor.map (S.trivialBraiding U hU Y).inv ≫ (t.tensorIso U Y).inv ≫
      (S'.trivialBraiding _ hFU (t.functor.obj Y)).hom = (t.tensorIso Y U).inv := by
    rw [← hc U hU Y, ← Functor.map_comp_assoc, Iso.inv_hom_id, t.functor.map_id, Category.id_comp]
  have c₂ : (S.braiding g (X ⊗ U) hXU Y).inv = (α_ ((S.action.F g).obj Y) X U).inv ≫
      (S.braiding g X hX Y).inv ▷ U ≫ (α_ X Y U).hom ≫
        X ◁ (S.trivialBraiding U hU Y).inv ≫ (α_ X U Y).inv := by
    rw [← reassoc_of% c₁]
    simp
  have d₃ : (S'.braiding g _ (t.map_component g _ hXU) (t.functor.obj Y)).hom =
      (t.tensorIso X U).inv ▷ t.functor.obj Y ≫ (α_ _ _ _).hom ≫
        t.functor.obj X ◁ (S'.trivialBraiding _ hFU (t.functor.obj Y)).hom ≫ (α_ _ _ _).inv ≫
        (S'.braiding g _ hFX (t.functor.obj Y)).hom ▷ t.functor.obj U ≫ (α_ _ _ _).hom ≫
          (S'.action.F g).obj (t.functor.obj Y) ◁ (t.tensorIso X U).hom := by
    rw [← reassoc_of% d₁]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    rw [← d₂, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  simp only [crossing, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, comp_whiskerRight,
    Category.assoc]
  rw [d₃, c₂]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% m₃, reassoc_of% m₁, t.tensorIso_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, m₄, reassoc_of% m₂, t.tensorIso_inv_naturality_left_assoc, Iso.hom_inv_id_assoc]

section Anchors

variable [MonoidalLinear k D]
  {a' : ∀ g, Grading.Anchor k S'.grading g}

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The object of the source whose image is isomorphic to a given object of degree `g` has
degree `g`. -/
theorem objPreimage_mem {g : G} {W : D} (hW : S'.grading.component g W) :
    S.grading.component g (t.functor.objPreimage W) :=
  component_of_component_map t.functor t.map_component
    (S'.grading.of_iso (t.functor.objObjPreimageIso W).symm hW)

/-- The crossings, transported to all objects of degree `g` of the target. -/
def crossingFamily (g : G) (Y : C) (W : D) (hW : S'.grading.component g W) :
    t.functor.obj ((S.action.F g).obj Y) ⊗ W ≅ (S'.action.F g).obj (t.functor.obj Y) ⊗ W :=
  whiskerLeftIso _ (t.functor.objObjPreimageIso W).symm ≪≫
    t.crossing g _ (t.objPreimage_mem hW) Y ≪≫ whiskerLeftIso _ (t.functor.objObjPreimageIso W)

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The transported crossings are natural. -/
theorem crossingFamily_naturality (g : G) (Y : C) {W W' : D} (hW : S'.grading.component g W)
    (hW' : S'.grading.component g W') (f : W ⟶ W') :
    t.functor.obj ((S.action.F g).obj Y) ◁ f ≫ (t.crossingFamily g Y W' hW').hom =
      (t.crossingFamily g Y W hW).hom ≫ (S'.action.F g).obj (t.functor.obj Y) ◁ f := by
  obtain ⟨f₀, hf₀⟩ := t.functor.map_surjective
    ((t.functor.objObjPreimageIso W).hom ≫ f ≫ (t.functor.objObjPreimageIso W').inv)
  have h := t.crossing_naturality_left g (t.objPreimage_mem hW) (t.objPreimage_mem hW') f₀ Y
  rw [hf₀] at h
  simp only [crossingFamily, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi (t.functor.obj ((S.action.F g).obj Y) ◁
    (t.functor.objObjPreimageIso W).hom)]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h
  rw [reassoc_of% h]
  simp

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- At an image the transported crossing is the crossing. -/
theorem crossingFamily_obj (g : G) (Y X : C) (hX : S.grading.component g X)
    (hW : S'.grading.component g (t.functor.obj X)) :
    (t.crossingFamily g Y (t.functor.obj X) hW).hom = (t.crossing g X hX Y).hom := by
  obtain ⟨f₀, hf₀⟩ := t.functor.map_surjective
    (t.functor.objObjPreimageIso (t.functor.obj X)).hom
  have h := t.crossing_naturality_left g (t.objPreimage_mem hW) hX f₀ Y
  rw [hf₀] at h
  simp only [crossingFamily, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← h, whiskerLeft_inv_hom_assoc]

omit [MonoidalLinear k D] in
/-- The transported crossings commute with tensoring by objects of degree `1`. -/
theorem crossingFamily_tensor (hω : ∀ g h, ω g 1 h = 1 ∧ ω g h 1 = 1)
    (hc : t.CarriesTrivialBraiding) (g : G) (Y : C) (W U : D)
    (hW : S'.grading.component g W) (hU : S'.grading.component 1 U)
    (h : S'.grading.component g (W ⊗ U)) :
    (t.crossingFamily g Y (W ⊗ U) h).hom =
      (α_ _ W U).inv ≫ (t.crossingFamily g Y W hW).hom ▷ U ≫ (α_ _ W U).hom := by
  let e := t.functor.objObjPreimageIso W
  let e' := t.functor.objObjPreimageIso U
  have hX : S.grading.component g (t.functor.objPreimage W) := t.objPreimage_mem hW
  have hU₀ : S.grading.component 1 (t.functor.objPreimage U) := t.objPreimage_mem hU
  have hXU : S.grading.component g (t.functor.objPreimage W ⊗ t.functor.objPreimage U) := by
    simpa using S.grading.tensor_mem hX hU₀
  let i : t.functor.obj (t.functor.objPreimage W ⊗ t.functor.objPreimage U) ≅ W ⊗ U :=
    (t.tensorIso _ _).symm ≪≫ MonoidalCategory.tensorIso e e'
  have h₁ := t.crossingFamily_naturality g Y (t.map_component g _ hXU) h i.hom
  rw [t.crossingFamily_obj g Y _ hXU] at h₁
  have h₂ := t.crossing_tensor hω hc g _ _ hX hU₀ hXU Y
  rw [← cancel_epi (t.functor.obj ((S.action.F g).obj Y) ◁ i.hom), h₁,
    ← cancel_epi (t.functor.obj ((S.action.F g).obj Y) ◁ (t.tensorIso _ _).hom), reassoc_of% h₂]
  simp only [i, crossingFamily, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    whiskerLeft_hom_inv_assoc, MonoidalCategory.tensorIso_hom]
  simp [MonoidalCategory.tensorHom_def, e, e']
  rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (W ◁ _), whisker_exchange,
    MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    hom_inv_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, whisker_exchange]

variable (a')

/-- The isomorphism `F (T_g Y) ≅ T'_g (F Y)` that the braidings determine. -/
def ηApp (hω : ∀ g h, ω g 1 h = 1 ∧ ω g h 1 = 1) (hc : t.CarriesTrivialBraiding)
    (g : G) (Y : C) :
    t.functor.obj ((S.action.F g).obj Y) ≅ (S'.action.F g).obj (t.functor.obj Y) :=
  (a' g).restrictIso (t.crossingFamily g Y) (t.crossingFamily_naturality g Y)
    (t.crossingFamily_tensor hω hc g Y)

theorem ηApp_whiskerRight (hω : ∀ g h, ω g 1 h = 1 ∧ ω g h 1 = 1)
    (hc : t.CarriesTrivialBraiding) (g : G) (X : C) (hX : S.grading.component g X) (Y : C) :
    (t.ηApp a' hω hc g Y).hom ▷ t.functor.obj X = (t.crossing g X hX Y).hom := by
  rw [ηApp, Grading.Anchor.restrictIso_hom_whiskerRight _ _ _ _ _ (t.map_component g X hX),
    t.crossingFamily_obj g Y X hX]

variable {a'}

include a' in
/-- Whiskering with the images of the objects of degree `g` is faithful. -/
theorem eq_of_whiskerRight_map (g : G) {P Q : D} {f f' : P ⟶ Q}
    (h : ∀ X, S.grading.component g X → f ▷ t.functor.obj X = f' ▷ t.functor.obj X) : f = f' := by
  let e := t.functor.objObjPreimageIso (a' g).V
  apply (a' g).eq_of_whiskerRight
  rw [← cancel_epi (P ◁ e.hom), whisker_exchange, whisker_exchange,
    h _ (t.objPreimage_mem (a' g).mem)]

variable (a')

/-- **The isomorphisms `T_g ⋙ F ≅ F ⋙ T'_g`** that the braidings determine. -/
def η (hω : ∀ g h, ω g 1 h = 1 ∧ ω g h 1 = 1) (hc : t.CarriesTrivialBraiding) (g : G) :
    S.action.F g ⋙ t.functor ≅ t.functor ⋙ S'.action.F g :=
  NatIso.ofComponents (t.ηApp a' hω hc g) fun {Y Y'} f =>
    t.eq_of_whiskerRight_map (a' := a') g fun X hX => by
      simp only [Functor.comp_map, comp_whiskerRight, t.ηApp_whiskerRight a' hω hc g X hX,
        t.crossing_naturality_right]

/-- The functor carries the crossed braiding to the crossed braiding through them. -/
theorem mapsBraiding_η (hω : ∀ g h, ω g 1 h = 1 ∧ ω g h 1 = 1)
    (hc : t.CarriesTrivialBraiding) : t.MapsBraiding (t.η a' hω hc) := by
  intro g X hX Y
  simp only [η, NatIso.ofComponents_hom_app]
  rw [t.ηApp_whiskerRight a' hω hc g X hX]
  simp only [crossing, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, t.functor.map_id, Category.id_comp]

variable {a'} {e : ∀ g : G, S.action.F g ⋙ t.functor ≅ t.functor ⋙ S'.action.F g}

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- A family carrying braidings to braidings whiskers to the crossings. -/
theorem MapsBraiding.whiskerRight {t : Tensorator ω S S'}
    {e : ∀ g : G, S.action.F g ⋙ t.functor ≅ t.functor ⋙ S'.action.F g}
    (he : t.MapsBraiding e) (g : G) (X : C) (hX : S.grading.component g X) (Y : C) :
    (e g).hom.app Y ▷ t.functor.obj X = (t.crossing g X hX Y).hom := by
  simp only [crossing, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← he g X hX Y, ← Functor.map_comp_assoc, Iso.inv_hom_id, t.functor.map_id,
    Category.id_comp, Iso.hom_inv_id_assoc]

include a' in
/-- Isomorphisms carrying the braiding to the braiding are compatible with the tensor
products. -/
theorem tensor_of_mapsBraiding (hω : ∀ g h l, ω g h l = 1) (he : t.MapsBraiding e) (g : G)
    (Y Z : C) :
    (t.tensorIso ((S.action.F g).obj Y) ((S.action.F g).obj Z)).hom ≫
        t.functor.map (μ (S.action.F g) Y Z) ≫ (e g).hom.app (Y ⊗ Z) =
      ((e g).hom.app Y ⊗ₘ (e g).hom.app Z) ≫
        μ (S'.action.F g) (t.functor.obj Y) (t.functor.obj Z) ≫
          (S'.action.F g).map (t.tensorIso Y Z).hom := by
  have key : t.functor.map (δ (S.action.F g) Y Z) ≫
      (t.tensorIso ((S.action.F g).obj Y) ((S.action.F g).obj Z)).inv ≫
        ((e g).hom.app Y ⊗ₘ (e g).hom.app Z) ≫
          μ (S'.action.F g) (t.functor.obj Y) (t.functor.obj Z) =
      (e g).hom.app (Y ⊗ Z) ≫ (S'.action.F g).map (t.tensorIso Y Z).inv := by
    refine t.eq_of_whiskerRight_map (a' := a') g fun X hX => ?_
    have hFX := t.map_component g X hX
    rw [← cancel_epi (t.functor.obj X ◁ (t.tensorIso Y Z).hom ≫ (t.tensorIso X (Y ⊗ Z)).hom ≫
      t.functor.map (S.braiding g X hX (Y ⊗ Z)).hom ≫
        (t.tensorIso ((S.action.F g).obj (Y ⊗ Z)) X).inv)]
    simp only [Functor.comp_obj, Category.assoc]
    have m₁ := congrArg (fun f => (α_ _ _ _).inv ≫ f ≫ t.functor.map (α_ X Y Z).inv)
      (coherent_of_eq_one (t := t) hω X Y Z)
    have m₂ := congrArg (fun f => (t.tensorIso ((S.action.F g).obj Y) X).inv ▷ _ ≫ f)
      (coherent_of_eq_one (t := t) hω ((S.action.F g).obj Y) X Z)
    have m₃ := congrArg (fun f => (t.tensorIso (((S.action.F g).obj Y) ⊗ _) X).inv ≫
        (t.tensorIso ((S.action.F g).obj Y) _).inv ▷ _ ≫ f ≫
          (t.tensorIso ((S.action.F g).obj Y) _).inv ≫
            _ ◁ (t.tensorIso ((S.action.F g).obj Z) X).inv ≫ (α_ _ _ _).inv)
      (coherent_of_eq_one (t := t) hω ((S.action.F g).obj Y) ((S.action.F g).obj Z) X)
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, Category.comp_id, Iso.map_hom_inv_id,
      Iso.hom_inv_id_assoc] at m₁ m₂ m₃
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
    have hY : (S'.braiding g _ hFX (t.functor.obj Y)).hom = (t.tensorIso X Y).hom ≫
        t.functor.map (S.braiding g X hX Y).hom ≫ (t.tensorIso ((S.action.F g).obj Y) X).inv ≫
          (e g).hom.app Y ▷ t.functor.obj X := by
      rw [he g X hX Y, Iso.hom_inv_id_assoc]
    have hZ : (S'.braiding g _ hFX (t.functor.obj Z)).hom = (t.tensorIso X Z).hom ≫
        t.functor.map (S.braiding g X hX Z).hom ≫ (t.tensorIso ((S.action.F g).obj Z) X).inv ≫
          (e g).hom.app Z ▷ t.functor.obj X := by
      rw [he g X hX Z, Iso.hom_inv_id_assoc]
    have hn := S'.braiding_naturality_right g _ hFX (t.tensorIso Y Z).inv
    rw [comp_whiskerRight ((e g).hom.app (Y ⊗ Z)), reassoc_of% he g X hX (Y ⊗ Z),
      Iso.hom_inv_id_assoc, ← hn, whiskerLeft_hom_inv_assoc, hS']
    simp only [comp_whiskerRight]
    rw [← t.tensorIso_inv_naturality_left_assoc, ← Functor.map_comp_assoc, hS]
    simp only [Functor.map_comp, Category.assoc]
    rw [← reassoc_of% m₁, ← t.tensorIso_naturality_left_assoc, reassoc_of% m₂,
      ← t.tensorIso_naturality_right_assoc, ← reassoc_of% m₃,
      Iso.map_inv_hom_id_assoc, Iso.hom_inv_id_assoc, hY, hZ]
    simp [MonoidalCategory.tensorHom_def]
    simp only [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc]
  rw [← cancel_mono ((S'.action.F g).map (t.tensorIso Y Z).inv)]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  rw [← key, ← Functor.map_comp_assoc, Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id_assoc]

include a' in
/-- Isomorphisms carrying the braiding to the braiding are compatible with the composition
isomorphisms of the actions, at degrees where the twist is `1`. -/
theorem compatible_γ_of_mapsBraiding (g h : G)
    (hω : ∀ a, ω g h a = 1 ∧ ω g a h = 1 ∧ ω a g h = 1) (he : t.MapsBraiding e) (Y : C) :
    (e g).hom.app ((S.action.F h).obj Y) ≫ (S'.action.F g).map ((e h).hom.app Y) ≫
        (S'.action.γ g h).hom.app (t.functor.obj Y) =
      t.functor.map ((S.action.γ g h).hom.app Y) ≫ (e (g * h)).hom.app Y := by
  have key : ∀ X X', S.grading.component g X → S.grading.component h X' →
      (t.functor.map ((S.action.γ g h).inv.app Y) ≫ (e g).hom.app ((S.action.F h).obj Y) ≫
        (S'.action.F g).map ((e h).hom.app Y) ≫
          (S'.action.γ g h).hom.app (t.functor.obj Y)) ▷ (t.functor.obj X ⊗ t.functor.obj X') =
      (e (g * h)).hom.app Y ▷ (t.functor.obj X ⊗ t.functor.obj X') := by
    intro X X' hX hX'
    have hFX := t.map_component g X hX
    have hFX' := t.map_component h X' hX'
    have hXX' := S.grading.tensor_mem hX hX'
    have hgh := he (g * h) (X ⊗ X') hXX' Y
    have hn := S'.braiding_naturality_left (g * h) (S'.grading.tensor_mem hFX hFX')
      (t.map_component _ _ hXX') (t.tensorIso X X').hom (t.functor.obj Y)
    have hx := whisker_exchange ((e (g * h)).hom.app Y) (t.tensorIso X X').inv
    dsimp only [Functor.comp_obj] at hx hgh
    have H₁ : t.Coherent X X' Y :=
      coherent_of_forall_right fun _ _ hW => t.coherent_of_mem hX hX' hW (hω _).1
    have H₂ : t.Coherent X ((S.action.F h).obj Y) X' :=
      coherent_of_forall_middle fun _ _ hW => t.coherent_of_mem hX hW hX' (hω _).2.1
    have H₃ : t.Coherent ((S.action.F g).obj ((S.action.F h).obj Y)) X X' :=
      coherent_of_forall_left fun _ _ hW => t.coherent_of_mem hW hX hX' (hω _).2.2
    have m₂ := congrArg (fun f => t.functor.obj X ◁ (t.tensorIso _ X').inv ≫ (α_ _ _ _).inv ≫ f ≫
      t.functor.map (α_ X ((S.action.F h).obj Y) X').inv) H₂
    have m₃ := congrArg (fun f => (t.tensorIso _ X).inv ▷ t.functor.obj X' ≫ f ≫
      (t.tensorIso _ (X ⊗ X')).inv ≫ _ ◁ (t.tensorIso X X').inv) H₃
    simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
      whiskerLeft_inv_hom_assoc, Iso.map_hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
      whiskerLeft_hom_inv] at m₂ m₃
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
    have hY : (S'.braiding h _ hFX' (t.functor.obj Y)).hom = (t.tensorIso X' Y).hom ≫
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
    simp only [Category.assoc, Functor.comp_obj]
    rw [comp_whiskerRight (t.functor.map ((S.action.γ g h).inv.app Y)),
      whisker_exchange_assoc, ← t.tensorIso_inv_naturality_left_assoc, ← Functor.map_comp_assoc,
      hS, hx, reassoc_of% hgh, Iso.hom_inv_id_assoc, reassoc_of% hn,
      whiskerLeft_hom_inv, Category.comp_id, hS']
    simp only [Functor.map_comp, Category.assoc, Functor.comp_obj]
    rw [reassoc_of% H₁, ← t.tensorIso_naturality_right_assoc, ← reassoc_of% m₂,
      ← t.tensorIso_naturality_left_assoc, reassoc_of% m₃, hY]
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
  simpa using h'

include a' in
/-- Isomorphisms carrying the braiding to the braiding force the functor to carry the braidings
of the objects of degree `1` to the same. -/
theorem carriesTrivialBraiding_of_mapsBraiding
    (hω : ∀ a, ω 1 1 a = 1 ∧ ω 1 a 1 = 1 ∧ ω a 1 1 = 1) (he : t.MapsBraiding e) :
    t.CarriesTrivialBraiding := by
  have key : ∀ X, (e 1).hom.app X ≫ S'.action.unitIso.hom.app (t.functor.obj X) =
      t.functor.map (S.action.unitIso.hom.app X) := by
    intro X
    apply (S'.action.F 1).map_injective
    rw [← cancel_epi ((e 1).hom.app ((S.action.F 1).obj X)), Functor.map_comp]
    have h₁ := t.compatible_γ_of_mapsBraiding (a' := a') 1 1 hω he X
    have h₂ := (e 1).hom.naturality (S.action.unitIso.hom.app X)
    have h₃ : ∀ {g g' : G} (p : g = g'),
        t.functor.map (eqToHom (congrArg (fun m => (S.action.F m).obj X) p)) ≫ (e g').hom.app X =
          (e g).hom.app X ≫
            eqToHom (congrArg (fun m => (S'.action.F m).obj (t.functor.obj X)) p) := by
      rintro g _ rfl
      simp
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at h₁ h₂ ⊢
    rw [S.action.γ_app_one 1 X, S'.action.γ_app_one 1 (t.functor.obj X), Functor.map_comp,
      Category.assoc, h₃ (mul_one (1 : G)).symm, reassoc_of% h₂, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, cancel_mono, Category.assoc] at h₁
    exact h₁
  intro U hU X
  rw [trivialBraiding_hom, trivialBraiding_hom, Functor.map_comp, Category.assoc,
    ← reassoc_of% he 1 U hU X, ← comp_whiskerRight, key]
  exact congrArg (_ ≫ ·) (t.tensorIso_inv_naturality_left _ U)

include a' in
/-- A square with the translations commutes when it does so after braiding with the objects of
degree `g`. -/
theorem map_comp_eq_of_braiding (he : t.MapsBraiding e) (g : G) {P Q : C} {P' Q' : D}
    (p : t.functor.obj P ⟶ P') (q : t.functor.obj Q ⟶ Q') (l : (S.action.F g).obj P ⟶ Q)
    (l' : (S'.action.F g).obj P' ⟶ Q')
    (h : ∀ (X : C) (hX : S.grading.component g X),
      t.functor.map ((S.braiding g X hX P).hom ≫ l ▷ X) ≫ (t.tensorIso Q X).inv ≫
          q ▷ t.functor.obj X =
        (t.tensorIso X P).inv ≫ t.functor.obj X ◁ p ≫
          (S'.braiding g (t.functor.obj X) (t.map_component g X hX) P').hom ≫
            l' ▷ t.functor.obj X) :
    t.functor.map l ≫ q = (e g).hom.app P ≫ (S'.action.F g).map p ≫ l' := by
  refine t.eq_of_whiskerRight_map (a' := a') g fun X hX => ?_
  have h₁ := he g X hX P
  have h₂ := S'.braiding_naturality_right g (t.functor.obj X) (t.map_component g X hX) p
  have h₃ := h X hX
  dsimp only [Functor.comp_obj] at h₁ h₂ ⊢
  simp only [Functor.map_comp, Category.assoc] at h₃
  rw [← cancel_epi (t.functor.map (S.braiding g X hX P).hom ≫
    (t.tensorIso ((S.action.F g).obj P) X).inv)]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h₁, ← reassoc_of% h₂, ← t.tensorIso_inv_naturality_left_assoc]
  exact h₃

end Anchors

end Tensorator

end BraidedGCrossed

end TensorCat

end
