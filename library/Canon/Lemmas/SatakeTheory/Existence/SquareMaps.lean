import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.HomCongr

/-!
# Maps in a square of functors

If a functor extends another one along fully faithful functors, then one of the two is bijective on
maps between objects that correspond to each other as soon as the other one is.

## Main results

* `SatakeTheory.bijective_map_of_square`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory

namespace SatakeTheory

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃}
  [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D] {T : A ⥤ B} {F : A ⥤ C} {F' : B ⥤ D} {H : C ⥤ D}

/-- A functor that extends another one along fully faithful functors is bijective on the maps
between two objects if that one is. -/
theorem bijective_map_of_square [F.Full] [F.Faithful] [F'.Full] [F'.Faithful]
    (α : F ⋙ H ≅ T ⋙ F') {a b : A} (hT : Function.Bijective (T.map : (a ⟶ b) → _)) {x y : C}
    (e : x ≅ F.obj a) (e' : y ≅ F.obj b) : Function.Bijective (H.map : (x ⟶ y) → _) := by
  let φ := (e.homCongr e').trans (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm
  let ψ := (Functor.FullyFaithful.ofFullyFaithful F').homEquiv.trans
    (((α.app a).symm ≪≫ H.mapIso e.symm).homCongr ((α.app b).symm ≪≫ H.mapIso e'.symm))
  have h : (H.map : (x ⟶ y) → _) = ψ ∘ T.map ∘ φ := by
    funext f
    obtain ⟨g, rfl⟩ := φ.symm.surjective f
    have h' : α.hom.app a ≫ F'.map (T.map g) ≫ α.inv.app b = H.map (F.map g) := by
      rw [← Category.assoc, ← Functor.comp_map T F', ← α.hom.naturality]
      simp
    simp [φ, ψ, Functor.FullyFaithful.homEquiv, reassoc_of% h']
  exact h ▸ ψ.bijective.comp (hT.comp φ.bijective)

end SatakeTheory
