import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Coproducts of the objects over one object

Let a category lie over another.  Maps over the identity of an object form a coproduct when maps
over it out of their common target are families of maps.

## Main definitions and results

* `SatakeTheory.IsFiberSum P X i`: the maps `i` form a coproduct of objects over `X`.
* `SatakeTheory.isFiberSum_iff`: it is a coproduct in the fibre.
* `SatakeTheory.IsFiberSum.of_iso`: coproducts of isomorphic objects.
* `SatakeTheory.IsFiberSum.sigma`: coproducts of coproducts.
-/

universe v₁ v₂ u₁ u₂ w

open CategoryTheory Limits Functor

namespace SatakeTheory

variable {O : Type u₁} [Category.{v₁} O] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ O} {X : O}
  {Λ : Type w}

variable (P X) in
/-- Maps over the identity of an object out of `S` are families of maps out of the `F l`. -/
def IsFiberSum {F : Λ → 𝒳} {S : 𝒳} (i : ∀ l, F l ⟶ S) : Prop :=
  ∀ ⦃D : 𝒳⦄, P.obj D = X → ∀ φ : ∀ l, F l ⟶ D, (∀ l, P.IsHomLift (𝟙 X) (φ l)) →
    ∃! ψ : S ⟶ D, P.IsHomLift (𝟙 X) ψ ∧ ∀ l, i l ≫ ψ = φ l

/-- These are the coproducts in the fibre. -/
theorem isFiberSum_iff {F : Λ → P.Fiber X} {S : P.Fiber X} (i : ∀ l, F l ⟶ S) :
    (IsFiberSum P X fun l => (i l).1) ↔ Nonempty (IsColimit (Cofan.mk S i)) := by
  refine ⟨fun h => ?_, fun ⟨h⟩ D hD φ hφ => ?_⟩
  · choose d hd hu using fun s : Cofan F => h s.pt.2 (fun l => (s.inj l).1) fun l => (s.inj l).2
    exact ⟨Cofan.IsColimit.mk _ (fun s => ⟨d s, (hd s).1⟩) (fun s l => Subtype.ext ((hd s).2 l))
      fun s m hm => Subtype.ext (hu s m.1 ⟨m.2, fun l => congrArg Subtype.val (hm l)⟩)⟩
  · let s : Cofan F := Cofan.mk (⟨D, hD⟩ : P.Fiber X) fun l => ⟨φ l, hφ l⟩
    refine ⟨(h.desc s).1, ⟨(h.desc s).2, fun l => congrArg Subtype.val (h.fac s ⟨l⟩)⟩, ?_⟩
    rintro ψ ⟨hψ, hφψ⟩
    let ψ' : S ⟶ s.pt := ⟨ψ, hψ⟩
    exact congrArg Subtype.val (h.uniq s ψ' fun l => Subtype.ext (hφψ l.as))

/-- **Coproducts of isomorphic objects** are isomorphic. -/
theorem IsFiberSum.of_iso {F F' : Λ → 𝒳} {S S' : 𝒳} {i : ∀ l, F l ⟶ S} (h : IsFiberSum P X i)
    {i' : ∀ l, F' l ⟶ S'} (e : ∀ l, F l ≅ F' l) (s : S ≅ S')
    (he : ∀ l, P.IsHomLift (𝟙 X) (e l).hom) (hs : P.IsHomLift (𝟙 X) s.hom)
    (hi : ∀ l, (e l).hom ≫ i' l = i l ≫ s.hom) : IsFiberSum P X i' := by
  have hs' : P.IsHomLift (𝟙 X) s.inv := IsHomLift.lift_id_inv P X s
  have hc : ∀ {A B D : 𝒳} (f : A ⟶ B) (g : B ⟶ D), P.IsHomLift (𝟙 X) f → P.IsHomLift (𝟙 X) g →
      P.IsHomLift (𝟙 X) (f ≫ g) := fun f g _ _ =>
    Category.comp_id (𝟙 X) ▸ (inferInstance : P.IsHomLift (𝟙 X ≫ 𝟙 X) (f ≫ g))
  intro D hD φ hφ
  obtain ⟨ψ, ⟨hψ, hiψ⟩, hu⟩ := h hD (fun l => (e l).hom ≫ φ l) fun l => hc _ _ (he l) (hφ l)
  refine ⟨s.inv ≫ ψ, ⟨hc _ _ hs' hψ, fun l => ?_⟩, ?_⟩
  · rw [← cancel_epi (e l).hom, reassoc_of% hi l, s.hom_inv_id_assoc, hiψ]
  · rintro χ ⟨hχ, hiχ⟩
    refine (Iso.eq_inv_comp s).2 (hu _ ⟨hc _ _ hs hχ, fun l => ?_⟩)
    rw [← reassoc_of% hi l, hiχ]

/-- **Coproducts of coproducts** are coproducts. -/
theorem IsFiberSum.sigma {J : Λ → Type*} {E : Λ → 𝒳} {G : ∀ l, J l → 𝒳} {S : 𝒳}
    {i : ∀ l, E l ⟶ S} (h : IsFiberSum P X i) (hi : ∀ l, P.IsHomLift (𝟙 X) (i l))
    {j : ∀ l a, G l a ⟶ E l} (hj : ∀ l, IsFiberSum P X (j l)) :
    IsFiberSum P X fun x : Σ l, J l => j x.1 x.2 ≫ i x.1 := by
  intro D hD φ hφ
  choose d hd hu using fun l => hj l hD (fun a => φ ⟨l, a⟩) fun a => hφ ⟨l, a⟩
  obtain ⟨ψ, ⟨hψ, hiψ⟩, hψu⟩ := h hD d fun l => (hd l).1
  refine ⟨ψ, ⟨hψ, fun ⟨l, a⟩ => ?_⟩, fun χ ⟨hχ, hjχ⟩ => hψu χ ⟨hχ, fun l => ?_⟩⟩
  · rw [Category.assoc, hiψ, (hd l).2]
  · have := hi l
    exact hu l _ ⟨inferInstance, fun a => (Category.assoc _ _ _).symm.trans (hjχ ⟨l, a⟩)⟩

/-- Sums do not depend on the names of the summands. -/
theorem IsFiberSum.comp_equiv {Λ' : Type*} {F : Λ → 𝒳} {S : 𝒳} {i : ∀ l, F l ⟶ S}
    (h : IsFiberSum P X i) (e : Λ' ≃ Λ) : IsFiberSum P X fun l => i (e l) := fun D hD φ hφ => by
  obtain ⟨φ, rfl⟩ := (Equiv.piCongrLeft (fun l => F l ⟶ D) e).symm.surjective φ
  refine (h hD φ (e.surjective.forall.2 hφ)).imp fun ψ ⟨⟨h₁, h₂⟩, hu⟩ => ?_
  exact ⟨⟨h₁, fun l => h₂ _⟩, fun ψ' ⟨h₁', h₂'⟩ => hu ψ' ⟨h₁', e.surjective.forall.2 h₂'⟩⟩

end SatakeTheory
