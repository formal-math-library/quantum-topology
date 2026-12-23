import Canon.Other.Proofs.Category.Center.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Sections of transformations to the identity, linear on both sides

An endofunctor `G` of a monoidal category that is linear for tensoring on either side, compatibly,
is given by the object `G 𝟙` of the centre, and a linear transformation from it to the identity by
a morphism of the centre. If morphisms of the centre to the unit object with a section in the
category have one in the centre, such a transformation has a linear section as soon as its
component at the unit has one.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.6.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon.DrinfeldCenter

universe w v u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction

section Object

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (G : C ⥤ C) [G.LeftLinear C]
  [G.RightLinear C]

/-- The comparison `a ⊗ G x ⟶ G (a ⊗ x)`. -/
abbrev leftComparison (a x : C) : a ⊗ G.obj x ⟶ G.obj (a ⊗ x) := μₗ G a x

/-- The comparison `G x ⊗ b ⟶ G (x ⊗ b)`. -/
abbrev rightComparison (x b : C) : G.obj x ⊗ b ⟶ G.obj (x ⊗ b) := μᵣ G x b

variable (hmid : ∀ a x b : C,
  leftComparison G a x ▷ b ≫ rightComparison G (a ⊗ x) b ≫ G.map (α_ a x b).hom =
    (α_ a (G.obj x) b).hom ≫ a ◁ rightComparison G x b ≫ leftComparison G a (x ⊗ b))

omit [G.RightLinear C] in
theorem leftComparison_naturality (a : C) {x x' : C} (f : x ⟶ x') :
    a ◁ G.map f ≫ leftComparison G a x' = leftComparison G a x ≫ G.map (a ◁ f) :=
  μₗ_naturality_right G a f

omit [G.LeftLinear C] in
theorem rightComparison_naturality {x x' : C} (f : x ⟶ x') (b : C) :
    G.map f ▷ b ≫ rightComparison G x' b = rightComparison G x b ≫ G.map (f ▷ b) :=
  μᵣ_naturality_left G f b

omit [G.RightLinear C] in
theorem leftComparison_assoc (a b x : C) :
    (α_ a b (G.obj x)).inv ≫ leftComparison G (a ⊗ b) x =
      a ◁ leftComparison G b x ≫ leftComparison G a (b ⊗ x) ≫ G.map (α_ a b x).inv := by
  have h : leftComparison G (a ⊗ b) x ≫ G.map (α_ a b x).hom =
      (α_ a b (G.obj x)).hom ≫ a ◁ leftComparison G b x ≫ leftComparison G a (b ⊗ x) :=
    μₗ_associativity G a b x
  rw [Iso.inv_comp_eq, ← reassoc_of% h, ← G.map_comp, Iso.hom_inv_id, G.map_id, Category.comp_id]

omit [G.LeftLinear C] in
theorem rightComparison_assoc (x b b' : C) :
    rightComparison G x (b ⊗ b') ≫ G.map (α_ x b b').inv =
      (α_ (G.obj x) b b').inv ≫ rightComparison G x b ▷ b' ≫ rightComparison G (x ⊗ b) b' :=
  μᵣ_associativity G x b b'

include hmid in
theorem centerObj_monoidal (U V : C) :
    rightComparison G (𝟙_ C) (U ⊗ V) ≫ G.map ((λ_ (U ⊗ V)).hom ≫ (ρ_ (U ⊗ V)).inv) ≫
        Functor.OplaxLeftLinear.δₗ G (U ⊗ V) (𝟙_ C) =
      (α_ (G.obj (𝟙_ C)) U V).inv ≫
        (rightComparison G (𝟙_ C) U ≫ G.map ((λ_ U).hom ≫ (ρ_ U).inv) ≫
          Functor.OplaxLeftLinear.δₗ G U (𝟙_ C)) ▷ V ≫
        (α_ U (G.obj (𝟙_ C)) V).hom ≫
        U ◁ (rightComparison G (𝟙_ C) V ≫ G.map ((λ_ V).hom ≫ (ρ_ V).inv) ≫
          Functor.OplaxLeftLinear.δₗ G V (𝟙_ C)) ≫
        (α_ U V (G.obj (𝟙_ C))).inv := by
  rw [← cancel_mono (leftComparison G (U ⊗ V) (𝟙_ C))]
  simp only [Category.assoc]
  have hl : Functor.OplaxLeftLinear.δₗ G (U ⊗ V) (𝟙_ C) ≫ leftComparison G (U ⊗ V) (𝟙_ C) =
      𝟙 _ := Functor.LeftLinear.δₗ_comp_μₗ G _ _
  have hV : U ◁ Functor.OplaxLeftLinear.δₗ G V (𝟙_ C) ≫ U ◁ leftComparison G V (𝟙_ C) = 𝟙 _ :=
    (MonoidalCategory.whiskerLeft_comp U _ _).symm.trans
      ((congrArg (U ◁ ·) (Functor.LeftLinear.δₗ_comp_μₗ G V (𝟙_ C))).trans
        (MonoidalCategory.whiskerLeft_id U _))
  have hU : Functor.OplaxLeftLinear.δₗ G U (𝟙_ C) ▷ V ≫ leftComparison G U (𝟙_ C) ▷ V = 𝟙 _ :=
    (comp_whiskerRight _ _ V).symm.trans
      ((congrArg (· ▷ V) (Functor.LeftLinear.δₗ_comp_μₗ G U (𝟙_ C))).trans (id_whiskerRight _ V))
  simp only [hl, leftComparison_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, reassoc_of% hV, reassoc_of% leftComparison_naturality G U, comp_whiskerRight]
  rw [← reassoc_of% hmid U (𝟙_ C) V, reassoc_of% hU, reassoc_of% rightComparison_naturality G,
    ← reassoc_of% rightComparison_assoc G (𝟙_ C) U V]
  simp only [← G.map_comp]
  refine congrArg (rightComparison G (𝟙_ C) (U ⊗ V) ≫ ·) ((Category.comp_id _).trans ?_)
  refine congrArg G.map ?_
  monoidal

/-- The object `G 𝟙` of the centre. -/
noncomputable def ofBilinearEndofunctor : DrinfeldCenter C :=
  ⟨G.obj (𝟙_ C),
    { β := fun U =>
        Functor.RightLinear.μᵣIso G (𝟙_ C) U ≪≫ G.mapIso (λ_ U ≪≫ (ρ_ U).symm) ≪≫
          (Functor.LeftLinear.μₗIso G U (𝟙_ C)).symm
      monoidal := fun U V => centerObj_monoidal G hmid U V
      naturality := fun {U V} f => by
        change G.obj (𝟙_ C) ◁ f ≫ rightComparison G (𝟙_ C) V ≫
            G.map ((λ_ V).hom ≫ (ρ_ V).inv) ≫ Functor.OplaxLeftLinear.δₗ G V (𝟙_ C) =
          (rightComparison G (𝟙_ C) U ≫ G.map ((λ_ U).hom ≫ (ρ_ U).inv) ≫
            Functor.OplaxLeftLinear.δₗ G U (𝟙_ C)) ≫ f ▷ G.obj (𝟙_ C)
        have h1 : G.obj (𝟙_ C) ◁ f ≫ rightComparison G (𝟙_ C) V =
            rightComparison G (𝟙_ C) U ≫ G.map (𝟙_ C ◁ f) := μᵣ_naturality_right G (𝟙_ C) f
        have h2 : G.map (f ▷ 𝟙_ C) ≫ Functor.OplaxLeftLinear.δₗ G V (𝟙_ C) =
            Functor.OplaxLeftLinear.δₗ G U (𝟙_ C) ≫ f ▷ G.obj (𝟙_ C) :=
          Functor.OplaxLeftLinear.δₗ_naturality_left G f (𝟙_ C)
        rw [reassoc_of% h1, Category.assoc, Category.assoc, ← h2, ← G.map_comp_assoc,
          ← G.map_comp_assoc, leftUnitor_naturality_assoc, rightUnitor_inv_naturality,
          Category.assoc] }⟩

include hmid in
/-- The half-braiding of `G 𝟙`, followed by the left comparison. -/
theorem ofBilinearEndofunctor_β (U : C) :
    ((ofBilinearEndofunctor G hmid).2.β U).hom ≫ leftComparison G U (𝟙_ C) =
      rightComparison G (𝟙_ C) U ≫ G.map ((λ_ U).hom ≫ (ρ_ U).inv) := by
  change (rightComparison G (𝟙_ C) U ≫ G.map ((λ_ U).hom ≫ (ρ_ U).inv) ≫
    Functor.OplaxLeftLinear.δₗ G U (𝟙_ C)) ≫ μₗ G U (𝟙_ C) = _
  simp

end Object

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If split morphisms of the centre to the unit object split in the centre, a transformation to
the identity that is linear on both sides has a section that is linear on both sides, if it has a
section at the unit. -/
theorem exists_bilinear_section (G : C ⥤ C) [G.LeftLinear C] [G.RightLinear C]
    (hsec : ∀ {Z : DrinfeldCenter C} (p : Z ⟶ 𝟙_ (DrinfeldCenter C)) (r : 𝟙_ C ⟶ Z.1),
      r ≫ p.f = 𝟙 (𝟙_ C) → ∃ t : 𝟙_ (DrinfeldCenter C) ⟶ Z, t ≫ p = 𝟙 _)
    (hmid : ∀ a x b : C,
      leftComparison G a x ▷ b ≫ rightComparison G (a ⊗ x) b ≫ G.map (α_ a x b).hom =
        (α_ a (G.obj x) b).hom ≫ a ◁ rightComparison G x b ≫ leftComparison G a (x ⊗ b))
    (ε : G ⟶ 𝟭 C) (hεl : ∀ a x : C, leftComparison G a x ≫ ε.app (a ⊗ x) = a ◁ ε.app x)
    (hεr : ∀ x b : C, rightComparison G x b ≫ ε.app (x ⊗ b) = ε.app x ▷ b)
    (r : 𝟙_ C ⟶ G.obj (𝟙_ C)) (hr : r ≫ ε.app (𝟙_ C) = 𝟙 _) :
    ∃ δ : 𝟭 C ⟶ G, δ ≫ ε = 𝟙 _ ∧
      (∀ a x : C, δ.app (a ⊗ x) = a ◁ δ.app x ≫ leftComparison G a x) ∧
      ∀ x b : C, δ.app (x ⊗ b) = δ.app x ▷ b ≫ rightComparison G x b := by
  have hε : ∀ {x y : C} (f : x ⟶ y), G.map f ≫ ε.app y = ε.app x ≫ f := fun f =>
    ε.naturality f
  let p : ofBilinearEndofunctor G hmid ⟶ 𝟙_ (DrinfeldCenter C) :=
    { f := ε.app (𝟙_ C)
      comm := fun U => by
        change ε.app (𝟙_ C) ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
          ((ofBilinearEndofunctor G hmid).2.β U).hom ≫ U ◁ ε.app (𝟙_ C)
        let q : G.obj (𝟙_ C) ⊗ U ⟶ U ⊗ G.obj (𝟙_ C) :=
          ((ofBilinearEndofunctor G hmid).2.β U).hom
        have hq : q ≫ leftComparison G U (𝟙_ C) =
            rightComparison G (𝟙_ C) U ≫ G.map ((λ_ U).hom ≫ (ρ_ U).inv) :=
          ofBilinearEndofunctor_β G hmid U
        change _ = q ≫ U ◁ ε.app (𝟙_ C)
        rw [← hεl U (𝟙_ C), reassoc_of% hq, hε, reassoc_of% hεr] }
  obtain ⟨t, ht⟩ := hsec p r hr
  let s : 𝟙_ C ⟶ G.obj (𝟙_ C) := t.f
  have hs : s ≫ ε.app (𝟙_ C) = 𝟙 _ := congrArg (fun q => q.f) ht
  have hcen : ∀ b : C, s ▷ b ≫ rightComparison G (𝟙_ C) b =
      (λ_ b).hom ≫ (ρ_ b).inv ≫ b ◁ s ≫ leftComparison G b (𝟙_ C) ≫
        G.map ((ρ_ b).hom ≫ (λ_ b).inv) := fun b => by
    let q : G.obj (𝟙_ C) ⊗ b ⟶ b ⊗ G.obj (𝟙_ C) := ((ofBilinearEndofunctor G hmid).2.β b).hom
    have hq : q ≫ leftComparison G b (𝟙_ C) =
        rightComparison G (𝟙_ C) b ≫ G.map ((λ_ b).hom ≫ (ρ_ b).inv) :=
      ofBilinearEndofunctor_β G hmid b
    have h : s ▷ b ≫ q = ((λ_ b).hom ≫ (ρ_ b).inv) ≫ b ◁ s := t.comm b
    have h' := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ leftComparison G b (𝟙_ C)) h)
    rw [hq] at h'
    simp only [Category.assoc] at h'
    rw [← reassoc_of% h', ← G.map_comp]
    simp
  let δ : 𝟭 C ⟶ G :=
    { app := fun x => (ρ_ x).inv ≫ x ◁ s ≫ leftComparison G x (𝟙_ C) ≫ G.map (ρ_ x).hom
      naturality := fun x y f => by
        have h1 : f ▷ G.obj (𝟙_ C) ≫ leftComparison G y (𝟙_ C) =
            leftComparison G x (𝟙_ C) ≫ G.map (f ▷ 𝟙_ C) := μₗ_naturality_left G f (𝟙_ C)
        change f ≫ (ρ_ y).inv ≫ y ◁ s ≫ _ = ((ρ_ x).inv ≫ x ◁ s ≫ _ ≫ _) ≫ G.map f
        simp only [Category.assoc]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, reassoc_of% h1,
          ← G.map_comp, ← G.map_comp, rightUnitor_naturality] }
  have hδ : ∀ x : C, δ.app x =
      (ρ_ x).inv ≫ x ◁ s ≫ leftComparison G x (𝟙_ C) ≫ G.map (ρ_ x).hom := fun _ => rfl
  refine ⟨δ, NatTrans.ext (funext fun x => ?_), fun a x => ?_, fun x b => ?_⟩
  · change ((ρ_ x).inv ≫ x ◁ s ≫ _ ≫ _) ≫ ε.app x = 𝟙 x
    simp only [Category.assoc, hε, reassoc_of% hεl]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hs]
    simp
  · rw [hδ, hδ]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftComparison_naturality]
    have h := leftComparison_assoc G a x (𝟙_ C)
    rw [Iso.inv_comp_eq] at h
    rw [h]
    simp only [Category.assoc, ← G.map_comp]
    have h' : (α_ a x (𝟙_ C)).inv ≫ (ρ_ (a ⊗ x)).hom = a ◁ (ρ_ x).hom := by monoidal
    rw [h']
    monoidal
  · rw [hδ, hδ]
    simp only [comp_whiskerRight, Category.assoc, rightComparison_naturality]
    have hm : leftComparison G x (𝟙_ C) ▷ b ≫ rightComparison G (x ⊗ 𝟙_ C) b =
        (α_ x (G.obj (𝟙_ C)) b).hom ≫ x ◁ rightComparison G (𝟙_ C) b ≫
          leftComparison G x (𝟙_ C ⊗ b) ≫ G.map (α_ x (𝟙_ C) b).inv := by
      rw [← reassoc_of% hmid x (𝟙_ C) b, ← G.map_comp, Iso.hom_inv_id, G.map_id,
        Category.comp_id]
    rw [reassoc_of% hm, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hcen]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      reassoc_of% leftComparison_naturality G x]
    have h := leftComparison_assoc G x b (𝟙_ C)
    rw [Iso.inv_comp_eq] at h
    rw [h]
    simp only [Category.assoc, ← G.map_comp]
    have h' : (α_ x b (𝟙_ C)).inv ≫ (ρ_ (x ⊗ b)).hom =
        x ◁ ((ρ_ b).hom ≫ (λ_ b).inv) ≫ (α_ x (𝟙_ C) b).inv ≫ (ρ_ x).hom ▷ b := by monoidal
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h'
    rw [h']
    monoidal

end Canon.DrinfeldCenter
