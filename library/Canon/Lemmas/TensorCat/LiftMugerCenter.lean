/-
Lifting functors onto the Müger centre along braided equivalences.
-/
import Canon.Lemmas.TensorCat.CentralizerFunctor

/-!
# Functors onto the Müger centre

A fully faithful braided functor onto the Müger centre of `B` lifts along a braided equivalence
`A ⥤ B` to one onto the Müger centre of `A`, together with a monoidal square that it is part of.

* `TensorCat.exists_lift_mugerCenter`: the lift.
-/

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory

namespace TensorCat

variable (k : Type w) [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B] {E : Type u₃} [Category.{v₃} E]
  [MonoidalCategory E] {F : Type u₄} [Category.{v₄} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F]

/-- A functor onto the Müger centre lifts along a braided equivalence, with its square. -/
theorem exists_lift_mugerCenter (G : A ⥤ B) [G.IsEquivalence] [G.Braided] [G.Additive]
    [G.Linear k] {π : E ⥤ F} [π.Monoidal] {J : E ⥤ A} [J.Monoidal] {c : F ⥤ B} [c.Braided]
    (hc : c.Additive ∧ c.Linear k ∧ c.Full ∧ c.Faithful) (hc' : c.essImage = mugerCenter B)
    (s : J ⋙ G ≅ π ⋙ c) [NatTrans.IsMonoidal s.hom] :
    ∃ (c' : F ⥤ A) (_ : c'.Braided), (c'.Additive ∧ c'.Linear k ∧ c'.Full ∧ c'.Faithful) ∧
      c'.essImage = mugerCenter A ∧ ∃ s' : J ≅ π ⋙ c', NatTrans.IsMonoidal s'.hom ∧
        ∃ δ : c' ⋙ G ≅ c, ∀ x : E, G.map (s'.hom.app x) ≫ δ.hom.app (π.obj x) =
          s.hom.app x := by
  obtain ⟨e, rfl⟩ : ∃ e : A ≌ B, e.functor = G := ⟨G.asEquivalence, rfl⟩
  let _ := inverseBraided e
  have := isMonoidal_inverseMonoidal e
  obtain ⟨_, _, _, _⟩ := hc
  refine ⟨c ⋙ e.inverse, inferInstance, ⟨inferInstance, inferInstance, inferInstance,
    inferInstance⟩, ?_, J.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft J e.unitIso ≪≫
      (Functor.associator J e.functor e.inverse).symm ≪≫ Functor.isoWhiskerRight s e.inverse ≪≫
        Functor.associator π c e.inverse, ?_, Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft c e.counitIso ≪≫ c.rightUnitor, fun x => ?_⟩
  · ext a
    have h : (c ⋙ e.inverse).essImage a ↔ c.essImage (e.functor.obj a) :=
      ⟨fun ⟨f, ⟨i⟩⟩ => ⟨f, ⟨(e.counitIso.app _).symm ≪≫ e.functor.mapIso i⟩⟩,
        fun ⟨f, ⟨i⟩⟩ => ⟨f, ⟨e.inverse.mapIso i ≪≫ (e.unitIso.app a).symm⟩⟩⟩
    rw [h, hc']
    exact ⟨mugerCenter_of_map e.functor, mugerCenter_map_of_essSurj e.functor⟩
  · have : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  · simp

end TensorCat
