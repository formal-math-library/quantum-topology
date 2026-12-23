/-
Classes of simple objects, rank and fusion multiplicities under equivalences.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# Simple classes, rank and fusion multiplicities under an equivalence

An equivalence of categories `F : C ⥤ D` induces a map `TensorCat.SimpleClass.map F` on the
isomorphism classes of simple objects, `[X] ↦ [F X]`, which is a bijection
(`TensorCat.SimpleClass.equivOfEquivalence`), so that equivalent categories have the same
rank (`TensorCat.rank_eq_of_equivalence`).

A fully faithful linear monoidal functor preserves the fusion multiplicities
(`TensorCat.fusionCoeff_map`). For a monoidal equivalence the bijection on simple classes
sends the unit class to the unit class and commutes with duals
(`TensorCat.SimpleClass.map_unit`, `TensorCat.SimpleClass.map_dual`), and when the
equivalence is linear it preserves the fusion multiplicities of the chosen representatives
(`TensorCat.SimpleClass.fusionCoeff_out_map`).

Consequences for `TensorCat.IsTensorEquivalent` are collected at the end: equal ranks and a
bijection of simple classes respecting the fusion multiplicities.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

section Classes

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- The map `[X] ↦ [F X]` induced by an equivalence of categories on the isomorphism
classes of simple objects. -/
def SimpleClass.map (F : C ⥤ D) [F.IsEquivalence] : SimpleClass C → SimpleClass D :=
  Quotient.map (fun X : {X : C // Simple X} =>
      (⟨F.obj X.1, @simple_obj C _ _ D _ _ F _ X.1 X.2⟩ : {Y : D // Simple Y}))
    (fun _ _ ⟨f⟩ => ⟨F.mapIso f⟩)

/-- The induced map sends the class of a simple object `X` to the class of `F X`. -/
theorem SimpleClass.map_mk (F : C ⥤ D) [F.IsEquivalence] (X : C) [Simple X] :
    SimpleClass.map F (SimpleClass.mk X) = @SimpleClass.mk D _ _ (F.obj X) (simple_obj F X) :=
  rfl

/-- The induced map sends the class of a simple object `X` to the class of any simple
object isomorphic to `F X`. -/
theorem SimpleClass.map_mk_eq (F : C ⥤ D) [F.IsEquivalence] (X : C) [Simple X] (Y : D)
    [Simple Y] (f : F.obj X ≅ Y) : SimpleClass.map F (SimpleClass.mk X) = SimpleClass.mk Y :=
  Quotient.sound (a := (⟨F.obj X, simple_obj F X⟩ : {Y : D // Simple Y}))
    (b := ⟨Y, inferInstance⟩) ⟨f⟩

/-- The chosen representative of the image of a class is isomorphic to the image of the
chosen representative of the class. -/
theorem SimpleClass.nonempty_out_map_iso (F : C ⥤ D) [F.IsEquivalence] (a : SimpleClass C) :
    Nonempty ((SimpleClass.map F a).out ≅ F.obj a.out) := by
  have h := @SimpleClass.nonempty_out_mk_iso D _ _ (F.obj a.out) (simple_obj F a.out)
  rwa [← SimpleClass.map_mk F a.out, SimpleClass.mk_out] at h

/-- An equivalence of categories induces a bijection between the isomorphism classes of
simple objects. -/
def SimpleClass.equivOfEquivalence (e : C ≌ D) : SimpleClass C ≃ SimpleClass D where
  toFun := SimpleClass.map e.functor
  invFun := SimpleClass.map e.inverse
  left_inv a := by
    obtain ⟨X, hX, rfl⟩ := a.exists_rep
    rw [SimpleClass.map_mk]
    exact @SimpleClass.map_mk_eq D _ _ C _ _ e.inverse _ (e.functor.obj X)
      (simple_obj e.functor X) X hX (e.unitIso.app X).symm
  right_inv b := by
    obtain ⟨Y, hY, rfl⟩ := b.exists_rep
    rw [SimpleClass.map_mk]
    exact @SimpleClass.map_mk_eq C _ _ D _ _ e.functor _ (e.inverse.obj Y)
      (simple_obj e.inverse Y) Y hY (e.counitIso.app Y)

/-- The bijection of simple classes induced by an equivalence is `[X] ↦ [F X]`. -/
theorem SimpleClass.equivOfEquivalence_apply (e : C ≌ D) (a : SimpleClass C) :
    SimpleClass.equivOfEquivalence e a = SimpleClass.map e.functor a :=
  rfl

/-- The map `[X] ↦ [F X]` induced by an equivalence on simple classes is bijective. -/
theorem SimpleClass.map_bijective (F : C ⥤ D) [F.IsEquivalence] :
    Function.Bijective (SimpleClass.map F) :=
  (SimpleClass.equivOfEquivalence F.asEquivalence).bijective

/-- The map `[X] ↦ [F X]` induced by an equivalence on simple classes is injective. -/
theorem SimpleClass.map_injective (F : C ⥤ D) [F.IsEquivalence] :
    Function.Injective (SimpleClass.map F) :=
  (SimpleClass.map_bijective F).1

/-- Equivalent categories have the same rank. -/
theorem rank_eq_of_equivalence (e : C ≌ D) : rank C = rank D :=
  Nat.card_congr (SimpleClass.equivOfEquivalence e)

end Classes

section Fusion

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- A fully faithful linear functor preserves the dimensions of the morphism spaces. -/
theorem finrank_hom_map (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (X Y : C) : Module.finrank k (F.obj X ⟶ F.obj Y) = Module.finrank k (X ⟶ Y) :=
  (LinearEquiv.ofBijective (F.mapLinearMap k (X := X) (Y := Y))
    ⟨F.map_injective, F.map_surjective⟩).finrank_eq.symm

variable [MonoidalCategory C] [MonoidalCategory D]

/-- A fully faithful linear monoidal functor preserves the fusion multiplicities:
`N_{F X, F Y}^{F Z} = N_{X Y}^Z`. -/
theorem fusionCoeff_map (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full]
    [F.Faithful] (X Y Z : C) :
    fusionCoeff k (F.obj X) (F.obj Y) (F.obj Z) = fusionCoeff k X Y Z := by
  unfold fusionCoeff
  rw [← finrank_hom_map k F Z (X ⊗ Y)]
  exact (Linear.homCongr k (Iso.refl (F.obj Z)) (Functor.Monoidal.μIso F X Y)).finrank_eq

/-- Under a linear monoidal equivalence, the fusion multiplicities of the chosen
representatives of three simple classes equal those of their images. -/
theorem SimpleClass.fusionCoeff_out_map (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.IsEquivalence] (a b c : SimpleClass C) :
    fusionCoeff k (SimpleClass.map F a).out (SimpleClass.map F b).out
      (SimpleClass.map F c).out = fusionCoeff k a.out b.out c.out := by
  obtain ⟨fa⟩ := SimpleClass.nonempty_out_map_iso F a
  obtain ⟨fb⟩ := SimpleClass.nonempty_out_map_iso F b
  obtain ⟨fc⟩ := SimpleClass.nonempty_out_map_iso F c
  rw [← fusionCoeff_map k F a.out b.out c.out]
  exact (Linear.homCongr k fc (fa ⊗ᵢ fb)).finrank_eq

/-- A monoidal equivalence between fusion categories sends the unit class to the unit
class. -/
theorem SimpleClass.map_unit (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [IsFusion k C]
    [IsFusion k D] : SimpleClass.map F (SimpleClass.unit k C) = SimpleClass.unit k D :=
  @SimpleClass.map_mk_eq C _ _ D _ _ F _ (𝟙_ C) (IsFusion.simple_unit k C) (𝟙_ D)
    (IsFusion.simple_unit k D) (Functor.Monoidal.εIso F).symm

/-- A monoidal equivalence between multifusion categories commutes with the passage to
the dual class. -/
theorem SimpleClass.map_dual (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [IsMultifusion k C]
    [IsMultifusion k D] (a : SimpleClass C) :
    SimpleClass.map F (SimpleClass.dual k a) = SimpleClass.dual k (SimpleClass.map F a) := by
  obtain ⟨X, hX, rfl⟩ := a.exists_rep
  obtain ⟨Y, ⟨p⟩⟩ := IsMultitensor.exists_rightDual k X
  have hY : Simple Y := IsMultitensor.simple_of_exactPairing k X Y
  have hFX : Simple (F.obj X) := simple_obj F X
  have hFY : Simple (F.obj Y) := simple_obj F Y
  let q : ExactPairing (F.obj X) (F.obj Y) := Functor.Monoidal.mapExactPairing F X Y
  rw [SimpleClass.dual_mk k X Y, SimpleClass.map_mk, SimpleClass.map_mk,
    SimpleClass.dual_mk k (F.obj X) (F.obj Y)]

end Fusion

namespace IsTensorEquivalent

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Tensor equivalent categories have the same rank. -/
theorem rank_eq (h : IsTensorEquivalent k C D) : rank C = rank D := by
  obtain ⟨F, _, _, hE⟩ := h
  exact rank_eq_of_equivalence F.asEquivalence

/-- Tensor equivalent categories have the same fusion rules: some bijection between
their simple classes preserves the fusion multiplicities of the chosen representatives. -/
theorem exists_simpleClass_equiv (h : IsTensorEquivalent k C D) :
    ∃ φ : SimpleClass C ≃ SimpleClass D, ∀ a b c : SimpleClass C,
      fusionCoeff k (φ a).out (φ b).out (φ c).out = fusionCoeff k a.out b.out c.out := by
  obtain ⟨F, _, hF, hE⟩ := h
  have := hF.additive
  have := hF.linear
  exact ⟨SimpleClass.equivOfEquivalence F.asEquivalence,
    fun a b c => SimpleClass.fusionCoeff_out_map k F a b c⟩

end IsTensorEquivalent

end TensorCat
