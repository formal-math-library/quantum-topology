/-
The simple objects of a category equivalent to the unit category.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Homomorphism

/-!
# The simple objects of a category equivalent to the unit category

The unit category has one simple object up to isomorphism, so a category equivalent to it has one.

* `ShortProofs.TuraevViroConstant.nonempty_iso_of_equivalence_unitCat`: two simple objects of a
  category equivalent to the unit category are isomorphic.
-/

universe v u v₁ u₁

open CategoryTheory Limits MonoidalCategory TensorCat
open BordismPresentation.DeligneUnit

noncomputable section

namespace ShortProofs.TuraevViroConstant

variable (k : Type) [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A]

/-- A simple object of a category equivalent to the unit category is the preimage of `1`. -/
theorem nonempty_iso_inverse_one (e : A ≌ FinSum (Line.{v, u} k)) [e.functor.Additive]
    {X : A} [Simple X] : Nonempty (e.inverse.obj (one.{v, u} k) ≅ X) := by
  obtain ⟨n, b, ⟨hb⟩, ⟨φ⟩⟩ := exists_biproduct_one.{v, u} k (e.functor.obj X)
  cases n with
  | zero =>
    refine absurd (e.functor.map_injective ?_) (id_nonzero X)
    have h0 : 𝟙 b.pt = 0 := by simpa using (IsBilimit.total hb).symm
    rw [CategoryTheory.Functor.map_id, Functor.map_zero, ← φ.inv_hom_id,
      ← Category.comp_id φ.inv, h0]
    simp
  | succ m =>
    let f : e.inverse.obj (one.{v, u} k) ⟶ X :=
      e.inverse.map (b.ι 0 ≫ φ.hom) ≫ e.unitIso.inv.app X
    let g : X ⟶ e.inverse.obj (one.{v, u} k) :=
      e.unitIso.hom.app X ≫ e.inverse.map (φ.inv ≫ b.π 0)
    have hab : (b.ι 0 ≫ φ.hom) ≫ φ.inv ≫ b.π 0 = 𝟙 (one.{v, u} k) := by simp
    have hfg : f ≫ g = 𝟙 _ :=
      calc f ≫ g = e.inverse.map (b.ι 0 ≫ φ.hom) ≫
            (e.unitIso.inv.app X ≫ e.unitIso.hom.app X) ≫ e.inverse.map (φ.inv ≫ b.π 0) := by
              simp only [f, g, Category.assoc]
        _ = e.inverse.map ((b.ι 0 ≫ φ.hom) ≫ φ.inv ≫ b.π 0) := by
              rw [Iso.inv_hom_id_app, e.inverse.map_comp (b.ι 0 ≫ φ.hom) (φ.inv ≫ b.π 0)]
              exact congrArg _ (Category.id_comp _)
        _ = 𝟙 _ := (congrArg _ hab).trans (e.inverse.map_id _)
    have : IsSplitMono f := IsSplitMono.mk' ⟨g, hfg⟩
    have hf : f ≠ 0 := fun h => by
      have hone : 𝟙 (one.{v, u} k) ≠ 0 := fun h1 =>
        one_ne_zero ((smul_id_one_bijective.{v, u} k).1
          (show (1 : k) • 𝟙 (one.{v, u} k) = (0 : k) • 𝟙 _ by rw [h1, smul_zero, smul_zero]))
      rw [h, zero_comp] at hfg
      refine hone ?_
      have h1 := congrArg (fun t => (e.counitIso.app (one.{v, u} k)).inv ≫ e.functor.map t ≫
        (e.counitIso.app (one.{v, u} k)).hom) hfg
      simpa using h1.symm
    have : IsIso f := isIso_of_mono_of_nonzero hf
    exact ⟨asIso f⟩

/-- Two simple objects of a category equivalent to the unit category are isomorphic. -/
theorem nonempty_iso_of_equivalence_unitCat (e : A ≌ FinSum (Line.{v, u} k))
    [e.functor.Additive] (X Y : A) [Simple X] [Simple Y] : Nonempty (X ≅ Y) := by
  obtain ⟨φ⟩ := nonempty_iso_inverse_one.{v, u} k e (X := X)
  obtain ⟨ψ⟩ := nonempty_iso_inverse_one.{v, u} k e (X := Y)
  exact ⟨φ.symm ≪≫ ψ⟩


end ShortProofs.TuraevViroConstant

end
