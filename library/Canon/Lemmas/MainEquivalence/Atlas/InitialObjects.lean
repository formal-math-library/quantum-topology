import Canon.MainEquivalence.FreeAtlas

/-!
# Initial objects are free atlases

The coproduct of an object with an initial one is the object itself, a polynomial algebra in no
variables.

## Main result

* `MainEquivalence.isFreeAtlas_of_isInitial`
-/

universe u

open CategoryTheory Limits

namespace MainEquivalence

/-- An initial object is a free atlas. -/
theorem isFreeAtlas_of_isInitial {k : Type u} [CommRing k] {E : Type*} [Category* E]
    (p : E ⥤ CommAlgCat.{u} k) {b : E} (hb : IsInitial b) : IsFreeAtlas p b := fun a =>
  ⟨BinaryCofan.mk (𝟙 a) (hb.to a), BinaryCofan.IsColimit.mk _ (fun f _ => f)
    (fun f _ => Category.id_comp f) (fun _ _ => hb.hom_ext _ _)
    (fun _ _ m h _ => (Category.id_comp m).symm.trans h), 0, Fin.elim0,
    (p.map_id a).symm ▸ BunUnipotent.isFreeExtension_id _⟩

end MainEquivalence
