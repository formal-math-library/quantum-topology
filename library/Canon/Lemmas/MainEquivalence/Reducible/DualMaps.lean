import Canon.Lemmas.MainEquivalence.Reducible.DualFunctors
import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Sums and scalars for functors with dual values

Let the values of a functor `V` and those of a functor `V'` on the opposite category be naturally
dual.  If `V` is additive, so is `V'`.  If `V` takes a map to the multiplication by a central
element, so does `V'`.

## Main definition

* `SatakeTheory.MainEquivalence.AreDual`: naturally dual values.

## Main results

* `SatakeTheory.MainEquivalence.AreDual.additive`: sums.
* `SatakeTheory.MainEquivalence.AreDual.map_center`: central elements.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite

namespace SatakeTheory.MainEquivalence

variable {𝒰 𝒱 𝒮 : Type*} [Category* 𝒰] [Category* 𝒱] [Category* 𝒮] [MonoidalCategory 𝒮]

/-- The values of two functors, one of them on the opposite category, are **naturally dual**: they
have exact pairings for which the maps are adjoint. -/
def AreDual (V : 𝒱 ⥤ 𝒮) (V' : 𝒱ᵒᵖ ⥤ 𝒮) : Prop :=
  ∃ p : ∀ U, ExactPairing (V'.obj (op U)) (V.obj U), ∀ {U W : 𝒱} (f : U ⟶ W),
    AreMates (p U).evaluation' (p W).evaluation' (V.map f) (V'.map f.op)

/-- Natural and multiplicative pairings are natural. -/
theorem DualPairing.areDual [MonoidalCategory 𝒱] [BraidedCategory 𝒮] {V : 𝒱 ⥤ 𝒮} [V.Monoidal]
    {V' : 𝒱ᵒᵖ ⥤ 𝒮} [V'.Monoidal] (h : DualPairing V V') : AreDual V V' :=
  ⟨h.exact, h.map_evaluation⟩

namespace AreDual

variable {V : 𝒱 ⥤ 𝒮} {V' : 𝒱ᵒᵖ ⥤ 𝒮} (h : AreDual V V')

include h

/-- Dual values at the images of a functor. -/
theorem precomp (N : 𝒰 ⥤ 𝒱) : AreDual (N ⋙ V) (N.op ⋙ V') :=
  h.elim fun p hp => ⟨fun U => p (N.obj U), fun f => hp (N.map f)⟩

/-- **Functors with dual values are additive** if one of them is. -/
theorem additive [Preadditive 𝒱] [Preadditive 𝒮] [MonoidalPreadditive 𝒮] [V.Additive] :
    V'.Additive where
  map_add {X Y f g} := by
    obtain ⟨p, hp⟩ := h
    let _ := p Y.unop
    refine (hp (f.unop + g.unop)).unique (A := V.obj Y.unop) (A' := V'.obj Y) ?_ rfl
    rw [V.map_add, AreMates, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.add_comp]
    exact congrArg₂ (· + ·) (hp f.unop) (hp g.unop)

/-- **Dual values at central elements**: if one functor takes a map to the multiplication by a
central element, so does the other one. -/
theorem map_center [BraidedCategory 𝒮] {s : CatCenter 𝒮} (hs : ∀ A B, s.app A ▷ B = s.app (A ⊗ B))
    {U : 𝒱} {f : U ⟶ U} (hf : V.map f = s.app _) : V'.map f.op = s.app _ := by
  obtain ⟨p, hp⟩ := h
  have key (A B : 𝒮) : A ◁ s.app B = s.app (A ⊗ B) := by
    rw [← cancel_mono (β_ A B).hom, BraidedCategory.braiding_naturality_right, hs]
    exact s.naturality (β_ A B).hom
  let _ := p U
  refine (hp f).unique (A := V.obj U) (A' := V'.obj (op U)) ?_ rfl
  rw [hf, AreMates, hs, key]
  rfl

end AreDual

end SatakeTheory.MainEquivalence

end
