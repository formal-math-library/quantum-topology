import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Order.ULift

universe u

noncomputable section

namespace OptionFibrantReplacement

open CategoryTheory Limits

/-- The functor `X ↦ Option X` on `Type u`, acting on maps by `Option.map`. -/
def optionFunctor : Type u ⥤ Type u where
  obj X := Option X
  map f := TypeCat.ofHom (Option.map f)
  map_id X := by
    ext x
    cases x <;> rfl
  map_comp f g := by
    ext x
    cases x <;> rfl

/-- On a map `f`, `optionFunctor` acts by `Option.map f`. -/
theorem optionFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (x : Option X) :
    optionFunctor.map f x = Option.map f x :=
  rfl

/-- The inclusion `some : X → Option X`, natural in `X`. -/
def someTrans : 𝟭 (Type u) ⟶ optionFunctor where
  app X := TypeCat.ofHom (@Option.some X)
  naturality X Y f := by
    ext x
    rfl

/-- The component of `someTrans` at `X` is `Option.some`. -/
theorem someTrans_app_apply (X : Type u) (x : X) : someTrans.app X x = some x :=
  rfl

/-- `X ↦ Option X` preserves filtered colimits: an element of `Option (colim K)` is `none` or
comes from some stage, and two elements from stages agree in the colimit exactly when they
agree at a later stage. -/
theorem preservesFilteredColimits_optionFunctor :
    PreservesFilteredColimits optionFunctor.{u} := by
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro x
    cases x with
    | none => exact ⟨IsFiltered.nonempty.some, none, rfl⟩
    | some y =>
      obtain ⟨j, yj, h⟩ := Types.jointly_surjective K hc y
      exact ⟨j, some yj, by rw [← h]; rfl⟩
  · intro i j xi xj h
    cases xi with
    | none =>
      cases xj with
      | none =>
        exact ⟨IsFiltered.max i j, IsFiltered.leftToMax i j, IsFiltered.rightToMax i j, rfl⟩
      | some b => exact absurd h (by intro h'; cases h')
    | some a =>
      cases xj with
      | none => exact absurd h (by intro h'; cases h')
      | some b =>
        have h' : c.ι.app i a = c.ι.app j b := Option.some_injective _ h
        obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff K hc).1 h'
        exact ⟨k, f, g, congrArg some hfg⟩

/-- A type with a point has the extension property against every injective map: a map from the
source extends to the target (send the new points to the chosen point). -/
theorem exists_extension {Y A B : Type u} (y₀ : Y) (i : A ⟶ B) (hi : Function.Injective i)
    (f : A ⟶ Y) : ∃ g : B ⟶ Y, i ≫ g = f := by
  classical
  refine ⟨TypeCat.ofHom (fun b => if h : ∃ a, i a = b then f h.choose else y₀), ?_⟩
  ext a
  have h : ∃ a', i a' = i a := ⟨a, rfl⟩
  change (if h : ∃ a', i a' = i a then f h.choose else y₀) = f a
  rw [dif_pos h, hi h.choose_spec]

/-- For any terminal object, the map `Option X → ∗` has the right lifting property against every
monomorphism of `Type u`: `Option X` is fibrant. -/
theorem rlp_terminal_from_option [HasTerminal (Type u)] (X : Type u) :
    (MorphismProperty.monomorphisms (Type u)).rlp (terminal.from (optionFunctor.obj X)) := by
  intro A B i hi
  have hinj : Function.Injective i := (mono_iff_injective i).1 hi
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨l, hl⟩ := exists_extension (Y := optionFunctor.obj X) none i hinj f
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- For any terminal object, a type with a point is fibrant: its map to the terminal object has
the right lifting property against every monomorphism of `Type u`. -/
theorem rlp_terminal_from_of_point [HasTerminal (Type u)] {Y : Type u} (y₀ : Y) :
    (MorphismProperty.monomorphisms (Type u)).rlp (terminal.from Y) := by
  intro A B i hi
  have hinj : Function.Injective i := (mono_iff_injective i).1 hi
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨l, hl⟩ := exists_extension y₀ i hinj f
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- The inclusion `some : X → Option X` is a monomorphism. -/
theorem monomorphisms_someTrans_app (X : Type u) :
    MorphismProperty.monomorphisms (Type u) (someTrans.app X) :=
  (mono_iff_injective _).2 (Option.some_injective X)

/-- The inclusion `some : X → Option X` is never an isomorphism: `none` is not hit. -/
theorem not_isIso_someTrans_app (X : Type u) : ¬ IsIso (someTrans.app X) := by
  rw [isIso_iff_bijective]
  rintro ⟨-, hs⟩
  obtain ⟨x, hx⟩ := hs none
  cases hx

/-- The empty type is not fibrant: `∅ → ∗` does not lift against the monomorphism `∅ → ∗`. -/
theorem not_rlp_terminal_from_pEmpty [HasTerminal (Type u)] :
    ¬ (MorphismProperty.monomorphisms (Type u)).rlp (terminal.from PEmpty.{u + 1}) := by
  intro h
  have hi : MorphismProperty.monomorphisms (Type u)
      (TypeCat.ofHom (fun e : PEmpty.{u + 1} => e.elim) : PEmpty.{u + 1} ⟶ PUnit.{u + 1}) :=
    (mono_iff_injective _).2 (fun e => e.elim)
  have := h _ hi
  have sq : CommSq (𝟙 PEmpty.{u + 1}) (TypeCat.ofHom (fun e : PEmpty.{u + 1} => e.elim))
      (terminal.from PEmpty.{u + 1}) (terminal.from PUnit.{u + 1}) :=
    ⟨terminal.hom_ext _ _⟩
  exact (sq.lift PUnit.unit).elim

/-- A fibrant type (one whose map to the terminal object lifts against every monomorphism) is
nonempty: lift against the monomorphism `∅ → ∗`. -/
theorem nonempty_of_rlp [HasTerminal (Type u)] {Y : Type u}
    (h : (MorphismProperty.monomorphisms (Type u)).rlp (terminal.from Y)) : Nonempty Y := by
  have hi : MorphismProperty.monomorphisms (Type u)
      (TypeCat.ofHom (fun e : PEmpty.{u + 1} => e.elim) : PEmpty.{u + 1} ⟶ PUnit.{u + 1}) :=
    (mono_iff_injective _).2 (fun e => e.elim)
  have := h _ hi
  have sq : CommSq (TypeCat.ofHom (fun e : PEmpty.{u + 1} => e.elim) : PEmpty.{u + 1} ⟶ Y)
      (TypeCat.ofHom (fun e : PEmpty.{u + 1} => e.elim))
      (terminal.from Y) (terminal.from PUnit.{u + 1}) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift PUnit.unit⟩

/-- The functor constant at the one-point type `PUnit`. -/
def pointFunctor : Type u ⥤ Type u :=
  (Functor.const (Type u)).obj PUnit.{u + 1}

/-- The unique transformation from the identity to the functor constant at a point. -/
def toPointTrans : 𝟭 (Type u) ⟶ pointFunctor where
  app X := TypeCat.ofHom (fun _ : X => PUnit.unit)

/-- The functor constant at a point preserves filtered colimits: a filtered category is nonempty
and any two of its objects map to a common one. -/
theorem preservesFilteredColimits_pointFunctor :
    PreservesFilteredColimits pointFunctor.{u} := by
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} _ => ⟨?_⟩⟩⟩⟩
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro x
    exact ⟨IsFiltered.nonempty.some, PUnit.unit, rfl⟩
  · intro i j _ _ _
    exact ⟨IsFiltered.max i j, IsFiltered.leftToMax i j, IsFiltered.rightToMax i j, rfl⟩

/-- The point is fibrant: its map to the terminal object lifts against every monomorphism. -/
theorem rlp_terminal_from_pointFunctor [HasTerminal (Type u)] (X : Type u) :
    (MorphismProperty.monomorphisms (Type u)).rlp (terminal.from (pointFunctor.obj X)) :=
  rlp_terminal_from_of_point (Y := pointFunctor.obj X) PUnit.unit

/-- The map from a two-point type to the point is not a monomorphism. -/
theorem not_monomorphisms_toPointTrans_app :
    ¬ MorphismProperty.monomorphisms (Type u) (toPointTrans.app (ULift.{u} Bool)) := by
  intro h
  have hinj : Function.Injective (toPointTrans.app (ULift.{u} Bool)) := (mono_iff_injective _).1 h
  have h' : (ULift.up false : ULift.{u} Bool) = ULift.up true := @hinj (ULift.up false)
    (ULift.up true) rfl
  exact Bool.false_ne_true (congrArg ULift.down h')

/-- The functor `X ↦ Option (ℕ → X)`, acting on maps by composition inside `Option`. -/
def optionSeqFunctor : Type u ⥤ Type u where
  obj X := Option (ℕ → X)
  map f := TypeCat.ofHom (Option.map (fun s n => f (s n)))
  map_id X := by
    ext x
    cases x <;> rfl
  map_comp f g := by
    ext x
    cases x <;> rfl

/-- The inclusion `x ↦ some (fun _ => x)` of `X` into `Option (ℕ → X)`, natural in `X`. -/
def someConstTrans : 𝟭 (Type u) ⟶ optionSeqFunctor where
  app X := TypeCat.ofHom (fun x : X => some (fun _ : ℕ => x))

/-- `Option (ℕ → X)` is fibrant: it has the point `none`. -/
theorem rlp_terminal_from_optionSeqFunctor [HasTerminal (Type u)] (X : Type u) :
    (MorphismProperty.monomorphisms (Type u)).rlp (terminal.from (optionSeqFunctor.obj X)) :=
  rlp_terminal_from_of_point (Y := optionSeqFunctor.obj X) none

/-- The inclusion `x ↦ some (fun _ => x)` is a monomorphism. -/
theorem monomorphisms_someConstTrans_app (X : Type u) :
    MorphismProperty.monomorphisms (Type u) (someConstTrans.app X) :=
  (mono_iff_injective _).2 (fun x y h => congrFun (Option.some_injective _ h) 0)

/-- The initial segments `{m | m ≤ n}` of `ℕ`, as a diagram indexed by `ℕ`. -/
def stage : ULift.{u} ℕ ⥤ Type u where
  obj n := {m : ULift.{u} ℕ // m ≤ n}
  map f := TypeCat.ofHom (fun x => ⟨x.1, x.2.trans (leOfHom f)⟩)

/-- `ℕ` under its initial segments, by the inclusions. -/
def stageCocone : Cocone stage.{u} where
  pt := ULift.{u} ℕ
  ι := { app n := TypeCat.ofHom (fun x => x.1) }

/-- `ℕ` is the filtered colimit of its initial segments. -/
def stageCoconeIsColimit : IsColimit stageCocone.{u} := by
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro x
    exact ⟨x, ⟨x, le_rfl⟩, rfl⟩
  · intro i j xi xj h
    exact ⟨IsFiltered.max i j, IsFiltered.leftToMax i j, IsFiltered.rightToMax i j,
      Subtype.ext h⟩

/-- `X ↦ Option (ℕ → X)` does not preserve filtered colimits: the sequence `n ↦ n` of `ℕ` takes
values in no single initial segment of `ℕ`. -/
theorem not_preservesFilteredColimits_optionSeqFunctor :
    ¬ PreservesFilteredColimits optionSeqFunctor.{u} := by
  intro hP
  have hc := isColimitOfPreserves optionSeqFunctor.{u} stageCoconeIsColimit.{u}
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective _ hc (some (fun n : ℕ => ULift.up n))
  cases y with
  | none => cases hy
  | some g =>
    have h := congrFun (Option.some_injective _ hy) (j.down + 1)
    have hle : (g (j.down + 1)).1 ≤ j := (g (j.down + 1)).2
    change (g (j.down + 1)).1 = ULift.up (j.down + 1) at h
    rw [h] at hle
    exact absurd (ULift.up_le.1 hle) (by omega)

/-- A fibrant type has the extension property against every injective map. -/
theorem exists_extension_of_rlp [HasTerminal (Type u)] {Y A B : Type u}
    (h : (MorphismProperty.monomorphisms (Type u)).rlp (terminal.from Y)) (i : A ⟶ B)
    (hi : Function.Injective i) (f : A ⟶ Y) : ∃ g : B ⟶ Y, i ≫ g = f :=
  exists_extension (nonempty_of_rlp h).some i hi f

end OptionFibrantReplacement
