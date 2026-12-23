import Canon.Other.Proofs.Category.Center.Basic
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Rigid
import Canon.Other.Proofs.Lemmas.Category.ScalarExtension.Monoidal

/-!
# Objects of the centre after extension of scalars

A half-braiding extends to the extension of scalars, and from there to the idempotent completion.
-/

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

namespace Canon

universe w v u

attribute [local instance] karoubiMonoidal

namespace DrinfeldCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding at an idempotent. -/
noncomputable def karoubiHalfBraiding (X : DrinfeldCenter C) :
    HalfBraiding (⟨X.1, 𝟙 X.1, Category.comp_id _⟩ : Karoubi C) where
  β U :=
    { hom := ⟨X.1 ◁ U.p ≫ (X.2.β U.X).hom, by
        change (𝟙 X.1 ⊗ₘ U.p) ≫ (X.1 ◁ U.p ≫ (X.2.β U.X).hom) ≫ (U.p ⊗ₘ 𝟙 X.1) = _
        rw [id_tensorHom, tensorHom_id, Category.assoc, ← HalfBraiding.naturality X.2 U.p,
          ← MonoidalCategory.whiskerLeft_comp_assoc, U.idem,
          ← MonoidalCategory.whiskerLeft_comp_assoc, U.idem]⟩
      inv := ⟨U.p ▷ X.1 ≫ (X.2.β U.X).inv, by
        change (U.p ⊗ₘ 𝟙 X.1) ≫ (U.p ▷ X.1 ≫ (X.2.β U.X).inv) ≫ (𝟙 X.1 ⊗ₘ U.p) = _
        have h : U.p ▷ X.1 ≫ (X.2.β U.X).inv = (X.2.β U.X).inv ≫ X.1 ◁ U.p := by
          rw [Iso.comp_inv_eq, Category.assoc, HalfBraiding.naturality X.2 U.p,
            Iso.inv_hom_id_assoc]
        rw [id_tensorHom, tensorHom_id, Category.assoc, ← h, ← comp_whiskerRight_assoc, U.idem,
          ← comp_whiskerRight_assoc, U.idem]⟩
      hom_inv_id := Karoubi.hom_ext _ _ <| by
        change (X.1 ◁ U.p ≫ (X.2.β U.X).hom) ≫ U.p ▷ X.1 ≫ (X.2.β U.X).inv = 𝟙 X.1 ⊗ₘ U.p
        rw [Category.assoc, ← reassoc_of% HalfBraiding.naturality X.2 U.p, Iso.hom_inv_id,
          Category.comp_id, ← MonoidalCategory.whiskerLeft_comp, U.idem, id_tensorHom]
      inv_hom_id := Karoubi.hom_ext _ _ <| by
        change (U.p ▷ X.1 ≫ (X.2.β U.X).inv) ≫ X.1 ◁ U.p ≫ (X.2.β U.X).hom = U.p ⊗ₘ 𝟙 X.1
        rw [Category.assoc, HalfBraiding.naturality X.2 U.p, Iso.inv_hom_id_assoc,
          ← comp_whiskerRight, U.idem, tensorHom_id] }
  monoidal U V := Karoubi.hom_ext _ _ <| by
    change X.1 ◁ (U.p ⊗ₘ V.p) ≫ (X.2.β (U.X ⊗ V.X)).hom =
      ((𝟙 X.1 ⊗ₘ (U.p ⊗ₘ V.p)) ≫ (α_ _ _ _).inv) ≫
        ((X.1 ◁ U.p ≫ (X.2.β U.X).hom) ⊗ₘ V.p) ≫
        (((U.p ⊗ₘ 𝟙 X.1) ⊗ₘ V.p) ≫ (α_ _ _ _).hom) ≫
        (U.p ⊗ₘ (X.1 ◁ V.p ≫ (X.2.β V.X).hom)) ≫
        ((U.p ⊗ₘ (V.p ⊗ₘ 𝟙 X.1)) ≫ (α_ _ _ _).inv)
    have hα : X.1 ◁ (U.p ⊗ₘ V.p) ≫ (α_ _ _ _).inv =
        (α_ _ _ _).inv ≫ ((X.1 ◁ U.p) ⊗ₘ V.p) := by
      rw [← id_tensorHom, associator_inv_naturality, id_tensorHom]
    have he : ((X.1 ◁ U.p) ⊗ₘ V.p) ≫ ((X.1 ◁ U.p) ⊗ₘ V.p) = (X.1 ◁ U.p) ⊗ₘ V.p := by
      rw [tensorHom_comp_tensorHom, ← MonoidalCategory.whiskerLeft_comp, U.idem, V.idem]
    have hA : (X.1 ◁ U.p ≫ (X.2.β U.X).hom) ⊗ₘ V.p =
        ((X.1 ◁ U.p) ⊗ₘ V.p) ≫ (X.2.β U.X).hom ▷ V.X := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have hC : (X.2.β U.X).hom ▷ V.X ≫ (α_ _ _ _).hom ≫ (U.p ⊗ₘ (X.1 ◁ V.p)) =
        ((X.1 ◁ U.p) ⊗ₘ V.p) ≫ (X.2.β U.X).hom ▷ V.X ≫ (α_ _ _ _).hom := by
      rw [← id_tensorHom X.1 V.p, ← associator_naturality, ← Category.assoc, ← tensorHom_id,
        tensorHom_comp_tensorHom, Category.id_comp, tensorHom_id,
        ← HalfBraiding.naturality X.2 U.p, hA, tensorHom_id, Category.assoc]
    have hU : ((X.1 ◁ U.p ≫ (X.2.β U.X).hom) ⊗ₘ V.p) ≫ ((U.p ⊗ₘ 𝟙 X.1) ⊗ₘ V.p) =
        (X.1 ◁ U.p ≫ (X.2.β U.X).hom) ⊗ₘ V.p := by
      rw [tensorHom_comp_tensorHom, tensorHom_id, HalfBraiding.naturality X.2 U.p,
        Category.assoc, ← comp_whiskerRight, U.idem, V.idem]
    have hV : (U.p ⊗ₘ (X.1 ◁ V.p ≫ (X.2.β V.X).hom)) ≫ (U.p ⊗ₘ (V.p ⊗ₘ 𝟙 X.1)) =
        U.p ⊗ₘ (X.1 ◁ V.p ≫ (X.2.β V.X).hom) := by
      rw [tensorHom_comp_tensorHom, tensorHom_id, HalfBraiding.naturality X.2 V.p,
        Category.assoc, ← comp_whiskerRight, U.idem, V.idem]
    have hB : U.p ⊗ₘ (X.1 ◁ V.p ≫ (X.2.β V.X).hom) =
        (U.p ⊗ₘ (X.1 ◁ V.p)) ≫ U.X ◁ (X.2.β V.X).hom := by
      rw [← id_tensorHom, ← id_tensorHom U.X, tensorHom_comp_tensorHom, Category.comp_id]
    simp only [Category.assoc]
    rw [reassoc_of% hV, reassoc_of% hU, hA, hB, X.2.monoidal, id_tensorHom]
    simp only [Category.assoc]
    rw [reassoc_of% hC, reassoc_of% he, reassoc_of% hα, reassoc_of% hα, reassoc_of% he]
  naturality {U V} f := Karoubi.hom_ext _ _ <| by
    change (𝟙 X.1 ⊗ₘ f.f) ≫ X.1 ◁ V.p ≫ (X.2.β V.X).hom =
      (X.1 ◁ U.p ≫ (X.2.β U.X).hom) ≫ (f.f ⊗ₘ 𝟙 X.1)
    rw [id_tensorHom, tensorHom_id, Category.assoc, ← HalfBraiding.naturality X.2 f.f,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Karoubi.comp_p, Karoubi.p_comp]

/-- An object of the centre, seen in the centre of the idempotent completion. -/
noncomputable def karoubiObj (X : DrinfeldCenter C) : DrinfeldCenter (Karoubi C) :=
  ⟨_, karoubiHalfBraiding X⟩

/-- A morphism of the centre, seen in the centre of the idempotent completion. -/
noncomputable def karoubiMap {X Y : DrinfeldCenter C} (f : X ⟶ Y) :
    karoubiObj X ⟶ karoubiObj Y where
  f := ⟨f.f, (Category.id_comp _).trans (Category.comp_id _)⟩
  comm U := Karoubi.hom_ext _ _ <| by
    change (f.f ⊗ₘ U.p) ≫ Y.1 ◁ U.p ≫ (Y.2.β U.X).hom =
      (X.1 ◁ U.p ≫ (X.2.β U.X).hom) ≫ (U.p ⊗ₘ f.f)
    rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, U.idem,
      ← whisker_exchange_assoc, f.comm, tensorHom_def, Category.assoc,
      ← reassoc_of% HalfBraiding.naturality X.2 U.p,
      ← MonoidalCategory.whiskerLeft_comp_assoc, U.idem]

end DrinfeldCenter

namespace ScalarExtension

variable {k : Type w} [Field k] {K : Type v} [CommRing K] [Algebra k K] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

variable (k K) in
/-- The half-braiding after extension of scalars. -/
noncomputable def halfBraiding (X : DrinfeldCenter C) :
    HalfBraiding (⟨X.1⟩ : ScalarExtension k K C) where
  β U := mapIso (X.2.β U.obj)
  monoidal U V := by
    change homMk (1 : K) (X.2.β (U.obj ⊗ V.obj)).hom =
      homMk 1 (α_ X.1 U.obj V.obj).inv ≫
        (homMk (1 : K) (X.2.β U.obj).hom ▷ (⟨V.obj⟩ : ScalarExtension k K C)) ≫
        homMk 1 (α_ U.obj X.1 V.obj).hom ≫
        ((⟨U.obj⟩ : ScalarExtension k K C) ◁ homMk 1 (X.2.β V.obj).hom) ≫
        homMk 1 (α_ U.obj V.obj X.1).inv
    rw [X.2.monoidal]
    simp
  naturality {U V} f := by
    induction f using induction_hom with
    | zero => simp
    | add f f' hf hf' => simp only [MonoidalPreadditive.whiskerLeft_add,
        MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, hf, hf']
    | tmul a f =>
      change ((⟨X.1⟩ : ScalarExtension k K C) ◁ homMk a f) ≫ homMk (1 : K) (X.2.β V.obj).hom =
        homMk (1 : K) (X.2.β U.obj).hom ≫ (homMk a f ▷ (⟨X.1⟩ : ScalarExtension k K C))
      simp [HalfBraiding.naturality X.2 f]

variable (k K) in
/-- An object of the centre, seen in the centre of the extension of scalars. -/
noncomputable def centerObj (X : DrinfeldCenter C) :
    DrinfeldCenter (ScalarExtension k K C) :=
  ⟨_, halfBraiding k K X⟩

variable (k K) in
/-- A morphism of the centre, seen in the centre of the extension of scalars. -/
noncomputable def centerMap {X Y : DrinfeldCenter C} (f : X ⟶ Y) :
    centerObj k K X ⟶ centerObj k K Y where
  f := homMk 1 f.f
  comm U := by
    change (homMk (1 : K) f.f ▷ (⟨U.obj⟩ : ScalarExtension k K C)) ≫ homMk 1 (Y.2.β U.obj).hom =
      homMk 1 (X.2.β U.obj).hom ≫ ((⟨U.obj⟩ : ScalarExtension k K C) ◁ homMk (1 : K) f.f)
    simp [f.comm U.obj]

/-- Descending a morphism of the centre of the extension of scalars gives one of the centre. -/
theorem descend_comm (l : K →ₗ[k] k) {X Y : DrinfeldCenter C}
    (t : (centerObj k K X) ⟶ (centerObj k K Y)) (U : C) :
    descend l t.f ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ descend l t.f := by
  have hw : ∀ s : (⟨X.1⟩ : ScalarExtension k K C) ⟶ ⟨Y.1⟩,
      descend l (s ▷ (⟨U⟩ : ScalarExtension k K C)) = descend l s ▷ U ∧
        descend l ((⟨U⟩ : ScalarExtension k K C) ◁ s) = U ◁ descend l s := fun s => by
    induction s using induction_hom with
    | zero => simp
    | tmul a g => simp
    | add g g' hg hg' => simp [hg.1, hg.2, hg'.1, hg'.2]
  let g : (⟨X.1⟩ : ScalarExtension k K C) ⟶ ⟨Y.1⟩ := t.f
  have h : (g ▷ (⟨U⟩ : ScalarExtension k K C)) ≫ homMk 1 (Y.2.β U).hom =
      homMk 1 (X.2.β U).hom ≫ ((⟨U⟩ : ScalarExtension k K C) ◁ g) := t.comm ⟨U⟩
  exact ((congrArg (· ≫ _) (hw g).1).symm.trans ((descend_comp l _ _).symm.trans
    ((congrArg (descend l) h).trans ((comp_descend l _ _).trans
      (congrArg ((X.2.β U).hom ≫ ·) (hw g).2)))))

end ScalarExtension

end Canon
