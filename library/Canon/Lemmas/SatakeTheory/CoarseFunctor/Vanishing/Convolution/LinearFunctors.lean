import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.UnitScalars
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Linear structures from endomorphisms of the unit, and functors

A monoidal functor carries endomorphisms of the unit to endomorphisms of the unit, and it is linear
for a ring that acts on the units.  A fully faithful additive functor to a linear category makes
its source linear.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.mapUnit`: endomorphisms of the unit under a monoidal functor.
* `SatakeTheory.CoarseFunctor.linear_of_mapUnit`: monoidal functors are linear.
* `SatakeTheory.CoarseFunctor.linearOfFaithful`: the linear structure on the source of a functor.

-/

universe w

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Monoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [Preadditive C] [Preadditive D] [Preadditive E]
  (F : C ⥤ D) [F.Monoidal] [F.Additive]

/-- Endomorphisms of the unit under a monoidal functor. -/
def mapUnit : End (𝟙_ C) →+* End (𝟙_ D) where
  toFun a := ε F ≫ F.map a ≫ η F
  map_one' := by simp [End.one_def]
  map_mul' a b := by simp [End.mul_def]
  map_zero' := by simp
  map_add' a b := by
    refine (congrArg (ε F ≫ · ≫ η F) (F.map_add (f := a) (g := b))).trans ?_
    exact (congrArg (ε F ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
      (Preadditive.comp_add _ _ _ _ _ _)

theorem mapUnit_apply (a : End (𝟙_ C)) : mapUnit F a = ε F ≫ F.map a ≫ η F := rfl

/-- A monoidal functor respects the action of the endomorphisms of the unit. -/
theorem map_unitScalar (a : End (𝟙_ C)) (X : C) :
    F.map (unitScalar a X) = unitScalar (mapUnit F a) (F.obj X) := by
  rw [unitScalar, unitScalar, mapUnit_apply, F.map_comp, F.map_comp,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv,
    Functor.Monoidal.map_whiskerRight]
  simp

omit [Preadditive D] in
/-- An endomorphism of the unit acts on objects isomorphic to the unit. -/
theorem unitScalar_of_iso {X : D} (e : X ≅ 𝟙_ D) (a : End (𝟙_ D)) :
    unitScalar a X = e.hom ≫ a ≫ e.inv := by
  have h : unitScalar a (𝟙_ D) = a := by simp [unitScalar, unitors_equal, unitors_inv_equal]
  rw [← cancel_mono e.hom, ← comp_unitScalar, h]
  simp

/-- Composites of monoidal functors on endomorphisms of the unit. -/
theorem mapUnit_mapUnit {G : D ⥤ E} [G.Monoidal] [G.Additive] {H : C ⥤ E} [H.Monoidal] [H.Additive]
    (e : F ⋙ G ⟶ H) [NatTrans.IsMonoidal e] (a : End (𝟙_ C)) :
    mapUnit G (mapUnit F a) = mapUnit H a := by
  have h₁ : ε (F ⋙ G) ≫ e.app _ = ε H := NatTrans.IsMonoidal.unit
  have h₂ : e.app _ ≫ η H = η (F ⋙ G) := by
    rw [← cancel_epi (ε (F ⋙ G)), reassoc_of% h₁]
    simp
  rw [mapUnit_apply, mapUnit_apply, mapUnit_apply, ← h₁, Category.assoc,
    ← NatTrans.naturality_assoc, h₂]
  simp

variable [MonoidalPreadditive C] [MonoidalPreadditive D] {K : Type w} [Ring K]

/-- **A monoidal functor is linear** for a ring that acts on the units. -/
theorem linear_of_mapUnit {ρ : K →+* End (𝟙_ C)} {σ : K →+* End (𝟙_ D)}
    (h : ∀ c, mapUnit F (ρ c) = σ c) :
    letI := linearOfUnit ρ
    letI := linearOfUnit σ
    F.Linear K :=
  letI := linearOfUnit ρ
  letI := linearOfUnit σ
  { map_smul {X Y} f c := by
      change F.map (unitScalar (ρ c) X ≫ f) = unitScalar (σ c) (F.obj X) ≫ F.map f
      rw [F.map_comp, map_unitScalar, h] }

end Monoidal

section Faithful

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] (K : Type w)
  [Ring K] [Linear K D] (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]

/-- **The linear structure on the source** of a fully faithful additive functor. -/
@[reducible] def linearOfFaithful : Linear K C where
  homModule X Y :=
    letI : SMul K (X ⟶ Y) := ⟨fun c f => F.preimage (c • F.map f)⟩
    F.map_injective.module K F.mapAddHom fun _ _ => F.map_preimage _
  smul_comp _ _ _ c f g := F.map_injective <| (F.map_comp _ _).trans <|
    (congrArg (· ≫ F.map g) (F.map_preimage _)).trans <| (Linear.smul_comp _ _ _ _ _ _).trans <|
      (congrArg (c • ·) (F.map_comp f g).symm).trans (F.map_preimage _).symm
  comp_smul _ _ _ f c g := F.map_injective <| (F.map_comp _ _).trans <|
    (congrArg (F.map f ≫ ·) (F.map_preimage _)).trans <| (Linear.comp_smul _ _ _ _ _ _).trans <|
      (congrArg (c • ·) (F.map_comp f g).symm).trans (F.map_preimage _).symm

theorem linear_linearOfFaithful :
    letI := linearOfFaithful K F
    F.Linear K :=
  letI := linearOfFaithful K F
  ⟨fun _ _ => F.map_preimage _⟩

end Faithful

section Descend

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C] [Preadditive D]
  [Preadditive E] {K : Type w} [Ring K] [Linear K C] [Linear K D] [Linear K E]

/-- A functor is linear if it is so after a faithful linear functor. -/
theorem linear_of_comp_iso {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (e : F ⋙ G ≅ H) [G.Faithful]
    [G.Linear K] [H.Linear K] : F.Linear K :=
  have := Functor.linear_of_iso K e.symm
  ⟨fun f c => G.map_injective (((F ⋙ G).map_smul c f).trans (G.map_smul c (F.map f)).symm)⟩

end Descend

end SatakeTheory.CoarseFunctor

end
