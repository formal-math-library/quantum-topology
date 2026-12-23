/-
Counting points along a lifted homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.BuildPointData

/-!
# Counting points

A pseudofunctor out of a monoidal 2-category has a counting point if some endomorphism `a` of the
unit with a unit has a point of its image that sees all 2-morphisms into the image of the identity
and the 2-morphisms between images are as many as those into extensions by the twist by `a`.  The
property passes to a lift along a linear pseudofunctor that is an equivalence on 1-morphisms, and
for a central homomorphism it gives point data.

* `FarTopology.Fusion.HasCountingPoint`: the property.
* `FarTopology.Fusion.HasCountingPoint.lift`: lifts.
* `FarTopology.Fusion.HasCountingPoint.nonempty_pointData`: the point data.
-/

universe z w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.GradedTwoVect UnitTransport

section OverCell

variable {k : Type z} [Field k] {A : Type u₁} [Bicategory.{w₁, v₁} A]
  [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] {F : A ⥤ᵖ D} (hF : F.IsLinear k)

include hF in
/-- Lying over is linear. -/
theorem overCell_add_smul {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {u u' : z ⟶ w}
    {p p' : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p} {n' : u' ≫ e' ≅ e ≫ F.map p'} {t t' : u ⟶ u'}
    {s s' : p ⟶ p'} (l : k) (h : F.OverCell n n' t s) (h' : F.OverCell n n' t' s') :
    F.OverCell n n' (t + l • t') (s + l • s') := by
  have := hF.additive X Y
  have := hF.linear X Y
  have e₂ : F.map₂ (s + l • s') = F.map₂ s + l • F.map₂ s' := by
    change (F.mapFunctor X Y).map (s + l • s') = _
    rw [Functor.map_add, Functor.map_smul]
    rfl
  unfold Pseudofunctor.OverCell LegsComm at *
  rw [e₂, LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight (k := k),
    LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.whiskerLeft_smul (k := k),
    Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, h, h']

variable [∀ a b : A, (F.mapFunctor a b).IsEquivalence]

include hF in
/-- The 2-cells between two cells and those over them are as many. -/
theorem finrank_over {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}
    (he : Bicategory.IsEquivalence e) (he' : Bicategory.IsEquivalence e') {u u' : z ⟶ w}
    {p p' : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p') :
    Module.finrank k (u ⟶ u') = Module.finrank k (p ⟶ p') := by
  let T := fun t : u ⟶ u' => F.reflect₂ he n n' t
  have hT : ∀ t, F.OverCell n n' t (T t) := fun t => F.overCell_reflect₂ he n n' t
  have hadd : ∀ (l : k) t t', T (t + l • t') = T t + l • T t' := fun l t t' =>
    Pseudofunctor.OverCell.unique he (hT _) (overCell_add_smul hF l (hT t) (hT t')) rfl
  have h0 : T 0 = 0 := by
    have h := hadd 1 0 0
    simp only [one_smul, add_zero] at h
    exact left_eq_add.1 h
  let L : (u ⟶ u') →ₗ[k] (p ⟶ p') :=
    { toFun := T
      map_add' := fun t t' => by simpa using hadd 1 t t'
      map_smul' := fun l t => by simpa [h0] using hadd l 0 t }
  refine (LinearEquiv.ofBijective L ⟨fun t t' h => ?_, fun s => ?_⟩).finrank_eq
  · exact (F.existsUnique_underCell he' n n' (T t)).unique (hT t)
      ((show T t = T t' from h) ▸ hT t')
  · obtain ⟨t, ht, -⟩ := F.existsUnique_underCell he' n n' s
    exact ⟨t, Pseudofunctor.OverCell.unique he (hT t) ht rfl⟩

end OverCell

variable {k : Type z} [Field k] {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)]

variable (k MZ) in
/-- A point that sees all 2-morphisms into the image of the identity of the unit and counts the
2-morphisms between images. -/
def HasCountingPoint (G : Z ⥤ᵖ D) : Prop :=
  ∃ (a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) (η : 𝟙 _ ⟶ a)
    (r : G.map a ⟶ G.map (𝟙 MZ.tensorUnit.unit)),
    G.map₂ η ≫ r = 𝟙 _ ∧
      (∀ X : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit,
        Function.Bijective fun φ : X ⟶ a => G.map₂ φ ≫ r) ∧
      ∀ (x y : Z) (f f' : x ⟶ y), Module.finrank k (f ⟶ f' ≫ twist MZ a y) =
        Module.finrank k (G.map f ⟶ G.map f')

/-- **Counting points pass to a lift.** -/
theorem HasCountingPoint.lift [LocallyLinear k D] {G : Z ⥤ᵖ D} (hG : HasCountingPoint k MZ G)
    {A : Type u₁} [Bicategory.{w₁, v₁} A] [∀ a b : A, Preadditive (a ⟶ b)]
    [∀ a b : A, Linear k (a ⟶ b)] {F : A ⥤ᵖ D} [∀ a b : A, (F.mapFunctor a b).IsEquivalence]
    (hF : F.IsLinear k) (E : Pseudofunctor.Ends F G) : HasCountingPoint k MZ E.lift := by
  obtain ⟨a, η, r, h1, hb, hdim⟩ := hG
  let I := MZ.tensorUnit.unit
  let r' : E.lift.map a ⟶ E.lift.map (𝟙 I) :=
    F.reflect₂ (E.isEquivalence I) (E.square a) (E.square (𝟙 I)) r
  have hr' (X : I ⟶ I) (φ : X ⟶ a) : F.OverCell (E.square X) (E.square (𝟙 I))
      (G.map₂ φ ≫ r) (E.lift.map₂ φ ≫ r') :=
    (E.overCell_map₂ φ).comp (F.overCell_reflect₂ (E.isEquivalence I) _ _ _)
  refine ⟨a, η, r', Pseudofunctor.OverCell.unique (E.isEquivalence I) (hr' (𝟙 I) η) (.refl _) h1,
    fun X => ⟨fun φ ψ h => (hb X).1 ?_, fun t => ?_⟩,
    fun x y f f' => (hdim x y f f').trans ?_⟩
  · change E.lift.map₂ φ ≫ r' = E.lift.map₂ ψ ≫ r' at h
    exact (F.existsUnique_underCell (E.isEquivalence I) _ _ _).unique
      ((hr' X φ).of_eq rfl (congrArg F.map₂ h)) (hr' X ψ)
  · obtain ⟨s, hs, -⟩ := F.existsUnique_underCell (E.isEquivalence I) (E.square X)
      (E.square (𝟙 I)) t
    obtain ⟨φ, hφ⟩ := (hb X).2 s
    exact ⟨φ, Pseudofunctor.OverCell.unique (E.isEquivalence I) (hr' X φ) hs hφ⟩
  · exact finrank_over hF (E.isEquivalence x) (E.isEquivalence y) (E.square f) (E.square f')

/-- **A counting point gives point data** for a central homomorphism. -/
theorem HasCountingPoint.nonempty_pointData {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
    {hω : IsNormalizedCocycle ω}
    {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
      MZ.tensorUnit MZ.twoUnitors}
    (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω))
    (hK : K.toPseudofunctor.IsLinear k) (hMZ : MZ.IsLinear k)
    [∀ b b' : Z, IsPresemisimple (b ⟶ b')] [Simple (𝟙 MZ.tensorUnit.unit)]
    (hadj : ∀ a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit, HasAdjoints a)
    (h : HasCountingPoint k MZ K.toPseudofunctor)
    (hfull : ∀ (a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) (η : 𝟙 _ ⟶ a)
      (r : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit)), K.map₂ η ≫ r = 𝟙 _ →
      (∀ ψ : 𝟙 MZ.tensorUnit.unit ⟶ a, ∃ c : k, ψ = c • η) →
      (∀ X : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit,
        Function.Bijective fun φ : X ⟶ a => K.map₂ φ ≫ r) →
      ∀ (f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)
        (θ : K.map f ⟶ K.map (𝟙 MZ.tensorUnit.unit)),
        CellCompatible (K.cell f) (K.cell (𝟙 MZ.tensorUnit.unit)) θ → ∃ π, K.map₂ π = θ) :
    Nonempty (PointData K) := by
  obtain ⟨a, η, r, h1, hb, hdim⟩ := h
  exact exists_pointData K hK hMZ h1 (hadj a) hb (fun {b b'} f f' => hdim b b' f f')
    (hfull a η r h1 (exists_smul_unit K hK h1 (hb _).1) hb)

end FarTopology.Fusion

end
