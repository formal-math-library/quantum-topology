import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries

/-!
# Transports in a family and in its part of all objects

Transports between objects of a family are the transports between them as objects of the full part
of all objects.  So statements about full parts of a family apply to the whole family.

See more: Lurie, *Higher topos theory*, Section 2.4.

## Main results

* `SatakeTheory.carries_of_all`
-/

universe u v

open CategoryTheory SSet Simplicial InfinityCat

namespace SatakeTheory

/-- All objects of a family, as a full part of it. -/
abbrev allObjects (E : SSet.{u}) : E.Subcomplex := InfinityCat.fullSubcomplex E Set.univ

/-- All objects form a coCartesian fibration. -/
theorem isCoCartesianFibration_allObjects {E B : SSet.{u}} {q : E ⟶ B}
    (hq : IsCoCartesianFibration q) : IsCoCartesianFibration ((allObjects E).ι ≫ q) :=
  isCoCartesianFibration_fullSubfamily hq fun _ _ _ => Set.mem_univ _

/-- Families of objects of a fibre are families of objects of the fibre of the part of all. -/
theorem exists_allObjects {E B K : SSet.{u}} {q : E ⟶ B} {s : B _⦋0⦌}
    (a : K ⟶ (fibre q s : SSet.{u})) :
    ∃ a' : K ⟶ (fibre ((allObjects E).ι ≫ q) s : SSet.{u}),
      a' ≫ (fibre _ _).ι ≫ (allObjects E).ι = a ≫ (fibre q s).ι := by
  let b : K ⟶ (allObjects E : SSet.{u}) :=
    Subcomplex.lift (a ≫ (fibre q s).ι) (range_le_fullSubcomplex _ fun _ => Set.mem_univ _)
  have hb : b ≫ (allObjects E).ι = a ≫ (fibre q s).ι := Subcomplex.lift_ι _ _
  refine ⟨Subcomplex.lift b (range_le_fibre _ _ _ ?_), ?_⟩
  · rw [reassoc_of% hb, fibre_ι_comp, SSet.comp_const]
  · rw [Subcomplex.lift_ι_assoc, hb]

variable {C : Type max u v} [Category.{v} C] {E K : SSet.{max u v}} {q : E ⟶ nerve C} {x y : C}
  {f : x ⟶ y}

/-- **Families are carried along a map as objects of the part of all objects.** -/
theorem carries_of_all (hq : IsCoCartesianFibration q)
    {a : K ⟶ (fibre q (nerveEquiv.symm x) : SSet.{max u v})}
    {b : K ⟶ (fibre q (nerveEquiv.symm y) : SSet.{max u v})}
    {a' : K ⟶ (fibre ((allObjects E).ι ≫ q) (nerveEquiv.symm x) : SSet.{max u v})}
    {b' : K ⟶ (fibre ((allObjects E).ι ≫ q) (nerveEquiv.symm y) : SSet.{max u v})}
    (ha : a' ≫ (fibre _ _).ι ≫ (allObjects E).ι = a ≫ (fibre q _).ι)
    (hb : b' ≫ (fibre _ _).ι ≫ (allObjects E).ι = b ≫ (fibre q _).ι)
    (h : Carries ((allObjects E).ι ≫ q) f a' b') : Carries q f a b := by
  have h' := h.map (S := (allObjects E).ι) rfl fun e he =>
    isCoCartesianEdge_of_fullSubfamily hq (fun _ _ _ => Set.mem_univ _) he
  have key : ∀ {s} {c : K ⟶ (fibre q s : SSet.{max u v})}
      {c' : K ⟶ (fibre ((allObjects E).ι ≫ q) s : SSet.{max u v})},
      c' ≫ (fibre _ _).ι ≫ (allObjects E).ι = c ≫ (fibre q s).ι →
        c' ≫ fibreMap (allObjects E).ι rfl s = c := fun {s c c'} hc => by
    rw [← cancel_mono (fibre q s).ι, ← hc, Category.assoc]
    exact congrArg (c' ≫ ·) (Subcomplex.lift_ι _ _)
  rwa [key ha, key hb] at h'

end SatakeTheory
