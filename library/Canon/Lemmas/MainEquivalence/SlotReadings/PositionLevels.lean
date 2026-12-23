import Canon.InfinityCat.RestrictedFamily
import Mathlib.CategoryTheory.Functor.Currying

/-!
# All positions, and those that are kept

Let a functor of categories of operators keep some of the positions.  The others can be forgotten.
So there are two levels of reading an operator: at all its positions, and at those that are kept.

## Main definitions

* `InfinityCat.PositionEmbedding.forgetOthers`: the other positions are forgotten.
* `InfinityCat.PositionEmbedding.levels`: the positions at both levels.
* `InfinityCat.PositionEmbedding.atLevels`: they are some of all positions.
-/

universe w

open CategoryTheory

noncomputable section

namespace InfinityCat.PositionEmbedding

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π')

/-- The kept position at a given one. -/
def position (X : O) (p : Fin (π.obj X).card) : Option (Fin (π'.obj (Φ.obj X)).card) :=
  open Classical in if h : ∃ a, ι.toFun X a = p then some h.choose else none

theorem position_eq_some {X : O} {p : Fin (π.obj X).card} {a : Fin (π'.obj (Φ.obj X)).card} :
    ι.position X p = some a ↔ ι.toFun X a = p := by
  unfold position
  refine ⟨fun h => ?_, fun h => ?_⟩
  · split at h
    · next h' => exact Option.some_injective _ h ▸ h'.choose_spec
    · cases h
  · have h' : ∃ a, ι.toFun X a = p := ⟨a, h⟩
    rw [dif_pos h']
    exact congrArg some ((ι.strictMono X).injective (h'.choose_spec.trans h.symm))

/-- The positions that are not kept are forgotten. -/
def forgetOthers : π ⟶ Φ ⋙ π' where
  app X := ι.position X
  naturality X Y f := funext fun p => Option.ext fun b => by
    refine Option.bind_eq_some_iff.trans (Iff.trans ?_ Option.bind_eq_some_iff.symm)
    refine Iff.trans ?_ ((ι.map_eq_some f p b).trans
      (exists_congr fun a => and_congr_left' ι.position_eq_some.symm))
    exact ⟨fun ⟨q, h, h'⟩ => (ι.position_eq_some.1 h') ▸ h, fun h =>
      ⟨_, h, ι.position_eq_some.2 rfl⟩⟩

/-- The positions of an operator: at the first level all, at the second those that are kept. -/
abbrev levels : Fin 2 × O ⥤ FinPtd.{w} :=
  Functor.uncurry.obj (ComposableArrows.mk₁ ι.forgetOthers)

/-- The positions at both levels are some of all positions. -/
def atLevels :
    PositionEmbedding ι.levels (CategoryTheory.Prod.snd (Fin 2) O ⋙ π) (𝟭 FinPtd.{w}) where
  toFun
    | (0, _) => id
    | (1, X) => ι.toFun X
  strictMono
    | (0, _) => strictMono_id
    | (1, X) => ι.strictMono X
  map_eq_some {X Y} f p b := by
    obtain ⟨i, X⟩ := X
    obtain ⟨j, Y⟩ := Y
    obtain ⟨g, f⟩ := f
    match i, j, g with
    | 0, 0, g =>
      have h : ι.levels.map ((g, f) : ((0 : Fin 2), X) ⟶ ((0 : Fin 2), Y)) = π.map f :=
        Category.id_comp _
      exact ⟨fun e => ⟨p, rfl, (congrFun h p).trans e⟩,
        fun ⟨_, e, e'⟩ => e ▸ (congrFun h _).symm.trans e'⟩
    | 0, 1, g =>
      have h : ι.levels.map ((g, f) : ((0 : Fin 2), X) ⟶ ((1 : Fin 2), Y)) =
        π.map f ≫ ι.forgetOthers.app Y := (ι.forgetOthers.naturality f).symm
      refine Iff.trans ?_ ⟨fun e => ⟨p, rfl, (congrFun h p).trans e⟩,
        fun ⟨_, e, e'⟩ => e ▸ (congrFun h _).symm.trans e'⟩
      refine Iff.trans ?_ Option.bind_eq_some_iff.symm
      exact ⟨fun e => ⟨_, e, ι.position_eq_some.2 rfl⟩, fun ⟨_, e, e'⟩ =>
        e.trans (congrArg some (ι.position_eq_some.1 e').symm)⟩
    | 1, 1, g =>
      have h : ι.levels.map ((g, f) : ((1 : Fin 2), X) ⟶ ((1 : Fin 2), Y)) = π'.map (Φ.map f) :=
        Category.id_comp _
      refine (ι.map_eq_some f p b).trans (exists_congr fun a => and_congr_right' ?_)
      exact ⟨fun e => (congrFun h a).trans e, fun e => (congrFun h a).symm.trans e⟩

end InfinityCat.PositionEmbedding

end
