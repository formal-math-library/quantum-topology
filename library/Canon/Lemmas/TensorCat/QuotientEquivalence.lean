/-
Equivalences of quotients by tensor ideals.
-/
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.QuotientLift

/-!
# Equivalences between quotients by tensor ideals

* `CategoryTheory.TensorIdeal.isTensorEquivalent_quotient`: a full and essentially surjective linear
  monoidal functor under which two tensor ideals correspond induces an equivalence of the quotients.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

namespace TensorIdeal

variable {k C D : Type*} [Field k]
  [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]
  [Category* D] [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalLinear k D]

/-- A full and essentially surjective linear monoidal functor under which two tensor ideals
correspond induces an equivalence of linear monoidal categories between the quotients. -/
theorem isTensorEquivalent_quotient (I : TensorIdeal k C) (J : TensorIdeal k D) (G : C ⥤ D)
    [G.Additive] [G.Linear k] [G.Monoidal] [G.Full] [G.EssSurj]
    (h : ∀ {X Y : C} (f : X ⟶ Y), G.map f ∈ J.hom (G.obj X) (G.obj Y) ↔ f ∈ I.hom X Y) :
    TensorCat.IsTensorEquivalent k I.Quotient J.Quotient := by
  have h0 : ∀ {X Y : C} (f : X ⟶ Y), (G ⋙ J.quotientFunctor).map f = 0 ↔ f ∈ I.hom X Y :=
    fun f => (J.quotientFunctor_map_eq_zero_iff (G.map f)).trans (h f)
  have := I.liftMonoidal (G ⋙ J.quotientFunctor) fun f hf => (h0 f).2 hf
  have := I.lift_isEquivalence (G ⋙ J.quotientFunctor) (fun f hf => (h0 f).2 hf)
    (fun f hf => (h0 f).1 hf)
    (fun g => by
      obtain ⟨g, rfl⟩ := J.quotientFunctor_map_surjective _ _ g
      obtain ⟨f, rfl⟩ := G.map_surjective g
      exact ⟨f, rfl⟩)
    (fun N => by
      obtain ⟨N, rfl⟩ := J.quotientFunctor_obj_surjective N
      exact ⟨G.objPreimage N, ⟨J.quotientFunctor.mapIso (G.objObjPreimageIso N)⟩⟩)
  exact ⟨I.lift (G ⋙ J.quotientFunctor) fun f hf => (h0 f).2 hf, inferInstance,
    TensorCat.IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end TensorIdeal

end CategoryTheory
