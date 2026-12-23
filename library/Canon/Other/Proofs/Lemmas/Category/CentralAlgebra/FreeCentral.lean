import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Completion
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Center

/-!
# Central objects give central free modules

If an object `X` of the centre crosses the central algebra `A` by the inverse of the crossing of
`A` past it, the free module on `X` is central among modules by the crossings of `X`. If `A`
contains an object of order two on whose square it multiplies by the given isomorphism, the free
module on that object is the unit. A functor stays fully faithful after the free module functor when
maps into its values tensored with `A` factor through the unit of `A`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)

namespace Canon

universe v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Center C} [MonObj A]

open CentralAlgebra

namespace FreeModule

/-- A free map followed by an extension is an extension. -/
theorem map_comp_extend {X Y : C} {Z : FreeModule A} (g : X ⟶ Y) (h : Y ⟶ Z.of ⊗ A.1) :
    (free A).map g ≫ extend (X := ⟨Y⟩) h = extend (g ≫ h) := by
  refine hom_ext ?_
  change g ▷ A.1 ≫ h ▷ A.1 ≫ _ = (g ≫ h) ▷ A.1 ≫ _
  rw [comp_whiskerRight_assoc]

variable [IsCommMonObj A]

/-- Whiskering a free map on the right, in `C`. -/
theorem free_map_whiskerRight {X Y : C} (g : X ⟶ Y) (Z : FreeModule A) :
    ((free A).map g ▷ Z).map = g ▷ Z.of ▷ A.1 := by
  have h := congrArg Hom.map (Functor.LaxMonoidal.μ_natural_left (free A) g Z.of)
  refine Eq.trans ?_ (h.trans (Category.id_comp _))
  exact (Category.comp_id _).symm

variable (X : Center C)
  (hX : (X.2.β A.1).hom ≫ (A.2.β X.1).hom = 𝟙 (X.1 ⊗ A.1))

omit [IsCommMonObj A] in
include hX in
/-- The crossings of `X` are natural for maps of free modules. -/
theorem crossing_naturality {Y Z : FreeModule A} (f : Y ⟶ Z) :
    (⟨X.1⟩ : FreeModule A) ◁ f ≫ (free A).map (X.2.β Z.of).hom =
      (free A).map (X.2.β Y.of).hom ≫ f ▷ (⟨X.1⟩ : FreeModule A) := by
  obtain ⟨f₀, rfl⟩ := (homEquiv Y Z).symm.surjective f
  change whiskerLeftHom X.1 (extend f₀) ≫ _ = _ ≫ whiskerRightHom (extend f₀) X.1
  rw [whiskerLeftHom_extend, whiskerRightHom_extend]
  refine (extend_comp _ _).trans (Eq.trans ?_ (map_comp_extend _ _).symm)
  refine congrArg extend ?_
  have hn := X.2.naturality f₀
  rw [← reassoc_of% hn, X.2.monoidal]
  simp only [free_map_map, swap, Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hX]
  simp

omit hX in
/-- The crossing of a product, among free modules. -/
theorem crossing_tensor (U V : FreeModule A) :
    (free A).map (X.2.β (U ⊗ V).of).hom =
      (α_ (⟨X.1⟩ : FreeModule A) U V).inv ≫ (free A).map (X.2.β U.of).hom ▷ V ≫
        (α_ U ⟨X.1⟩ V).hom ≫ U ◁ (free A).map (X.2.β V.of).hom ≫ (α_ U V ⟨X.1⟩).inv := by
  refine hom_ext ?_
  change (X.2.β (U.of ⊗ V.of)).hom ▷ A.1 = (α_ X.1 U.of V.of).inv ▷ A.1 ≫
    ((free A).map (X.2.β U.of).hom ▷ V).map ≫ (α_ U.of X.1 V.of).hom ▷ A.1 ≫
      ((α_ U.of (X.1 ⊗ V.of) A.1).hom ≫ U.of ◁ (X.2.β V.of).hom ▷ A.1 ≫
        (α_ U.of (V.of ⊗ X.1) A.1).inv) ≫ (α_ U.of V.of X.1).inv ▷ A.1
  rw [free_map_whiskerRight, X.2.monoidal]
  simp
  rfl

end FreeModule

namespace ModuleCompletion

variable [IsCommMonObj A] (X : Center C)
  (hX : (X.2.β A.1).hom ≫ (A.2.β X.1).hom = 𝟙 (X.1 ⊗ A.1))

/-- The free module on a central object, in the centre of the category of modules. -/
def liftCentre : Center (ModuleCompletion A) :=
  ⟨(free A).obj X.1,
    karoubiHalfBraiding _ (fun U => (FreeModule.free A).mapIso (X.2.β U.of))
      (fun f =>
        ((congrArg (· ≫ _) (id_tensorHom (⟨X.1⟩ : FreeModule A) f)).trans
          (FreeModule.crossing_naturality X hX f)).trans
            (congrArg (_ ≫ ·) (tensorHom_id f (⟨X.1⟩ : FreeModule A)).symm))
      fun U V => FreeModule.crossing_tensor X U V⟩

/-- The crossing of a lifted object with a free module is the image of its crossing. -/
theorem liftCentre_β_free (Z : C) :
    ((liftCentre X hX).2.β ((free A).obj Z)).hom =
      μ (free A) X.1 Z ≫ (free A).map (X.2.β Z).hom ≫ δ (free A) Z X.1 := by
  refine Karoubi.hom_ext _ _ ?_
  change (𝟙 (⟨X.1⟩ : FreeModule A) ⊗ₘ 𝟙 (⟨Z⟩ : FreeModule A)) ≫
      (FreeModule.free A).map (X.2.β Z).hom =
    (𝟙 (⟨X.1 ⊗ Z⟩ : FreeModule A) ≫ 𝟙 (⟨X.1 ⊗ Z⟩ : FreeModule A)) ≫
      (FreeModule.free A).map (X.2.β Z).hom ≫
        (𝟙 (⟨Z ⊗ X.1⟩ : FreeModule A) ≫ 𝟙 (⟨Z ⊗ X.1⟩ : FreeModule A))
  simp only [id_tensorHom_id]
  have e : ∀ {P Q : FreeModule A} (t : P ⟶ Q), 𝟙 P ≫ t = (𝟙 P ≫ 𝟙 P) ≫ t ≫ 𝟙 Q ≫ 𝟙 Q :=
    fun t => by simp
  exact e _

section Boson

variable {n : C} (j : n ⟶ A.1) (u : n ⊗ n ≅ 𝟙_ C)
  (hassoc : u.hom ▷ n ≫ (λ_ n).hom = (α_ n n n).hom ≫ n ◁ u.hom ≫ (ρ_ n).hom)
  (hj : (j ⊗ₘ j) ≫ mul A = u.hom ≫ one A)

include j hassoc hj in
omit [IsCommMonObj A] in
/-- The free module on an object of order two inside the algebra is the unit. -/
theorem nonempty_free_iso_unit :
    Nonempty ((free A).obj n ≅ (free A).obj (𝟙_ C)) := by
  let f : n ⟶ 𝟙_ C ⊗ A.1 := j ≫ (λ_ A.1).inv
  let g : 𝟙_ C ⟶ n ⊗ A.1 := u.inv ≫ n ◁ j
  refine ⟨(toKaroubi (FreeModule A)).mapIso
    ⟨FreeModule.extend (X := ⟨n⟩) (Y := ⟨𝟙_ C⟩) f,
      FreeModule.extend (X := ⟨𝟙_ C⟩) (Y := ⟨n⟩) g, ?_, ?_⟩⟩
  · refine (FreeModule.extend_comp _ _).trans ?_
    refine ((FreeModule.homEquiv _ _).symm_apply_eq).2 ?_
    change f ≫ g ▷ A.1 ≫ (α_ _ _ _).hom ≫ n ◁ mul A = (ρ_ n).inv ≫ n ◁ one A ≫ 𝟙 (n ⊗ A.1)
    have ha : (α_ n n n).hom ≫ n ◁ u.hom = u.hom ▷ n ≫ (λ_ n).hom ≫ (ρ_ n).inv := by
      rw [reassoc_of% hassoc, Iso.hom_inv_id, Category.comp_id]
    calc _ = (λ_ n).inv ≫ (𝟙_ C ◁ j ≫ (u.inv ≫ n ◁ j) ▷ A.1) ≫ (α_ _ _ _).hom ≫
          n ◁ mul A := by simp [f, g]
      _ = (λ_ n).inv ≫ u.inv ▷ n ≫ (α_ n n n).hom ≫ n ◁ ((j ⊗ₘ j) ≫ mul A) := by
          rw [whisker_exchange, MonoidalCategory.whiskerLeft_comp, tensorHom_def']
          simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange]
          simp
      _ = (λ_ n).inv ≫ u.inv ▷ n ≫ ((α_ n n n).hom ≫ n ◁ u.hom) ≫ n ◁ one A := by
          rw [hj]; simp
      _ = _ := by rw [ha]; simp [← comp_whiskerRight_assoc]
  · refine (FreeModule.extend_comp _ _).trans ?_
    refine ((FreeModule.homEquiv _ _).symm_apply_eq).2 ?_
    change g ≫ f ▷ A.1 ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ mul A =
      (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ one A ≫ 𝟙 (𝟙_ C ⊗ A.1)
    calc _ = u.inv ≫ ((j ⊗ₘ j) ≫ mul A) ≫ (λ_ A.1).inv := by
          simp [f, g, tensorHom_def']
      _ = one A ≫ (λ_ A.1).inv := by rw [hj]; simp
      _ = _ := by simp [← unitors_inv_equal]

end Boson

section FullyFaithful

variable {D : Type u'} [Category.{v'} D] (i : D ⥤ C) [i.Full] [i.Faithful]
  (r : A.1 ⟶ 𝟙_ C) (hr : one A ≫ r = 𝟙 _)
  (h : ∀ x y (g : i.obj x ⟶ i.obj y ⊗ A.1), g = g ≫ i.obj y ◁ (r ≫ one A))

include hr h in
omit [IsCommMonObj A] in
/-- A fully faithful functor stays so after the free module functor when maps into its values
tensored with `A` factor through the unit of `A`. -/
theorem full_and_faithful_comp_free : (i ⋙ free A).Full ∧ (i ⋙ free A).Faithful := by
  have key : ∀ {X Y : C} (w : X ⟶ Y), FreeModule.restrict ((FreeModule.free A).map w) =
      w ≫ (ρ_ Y).inv ≫ Y ◁ one A := fun {X Y} w => by
    change (ρ_ X).inv ≫ X ◁ one A ≫ w ▷ A.1 = _
    rw [whisker_exchange, rightUnitor_inv_naturality_assoc]
  refine ⟨⟨fun {x y} m => ?_⟩, ⟨fun {x y} a b hab => i.map_injective ?_⟩⟩
  · obtain ⟨f, hf⟩ := i.map_surjective (FreeModule.restrict m.f ≫ i.obj y ◁ r ≫ (ρ_ _).hom)
    refine ⟨f, Karoubi.hom_ext _ _ ((FreeModule.homEquiv _ _).injective ?_)⟩
    refine (key (i.map f)).trans ?_
    have aux : ∀ {W : C} (t : W ⟶ i.obj y ⊗ A.1), (t ≫ i.obj y ◁ r ≫ (ρ_ (i.obj y)).hom) ≫
        (ρ_ (i.obj y)).inv ≫ i.obj y ◁ one A = t ≫ i.obj y ◁ (r ≫ one A) := by simp
    rw [hf]
    exact (aux _).trans (h x y _).symm
  · have h' : i.map a ≫ (ρ_ (i.obj y)).inv ≫ i.obj y ◁ one A =
        i.map b ≫ (ρ_ (i.obj y)).inv ≫ i.obj y ◁ one A := by
      rw [← key, ← key]
      exact congrArg (fun t => FreeModule.restrict t.f) hab
    have := congrArg (· ≫ i.obj y ◁ r ≫ (ρ_ _).hom) h'
    simpa [← MonoidalCategory.whiskerLeft_comp_assoc, hr] using this

end FullyFaithful

end ModuleCompletion

end Canon
