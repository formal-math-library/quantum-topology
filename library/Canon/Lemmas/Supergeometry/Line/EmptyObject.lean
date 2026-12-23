import Canon.Lemmas.Supergeometry.EmptyManifold
import Canon.Supergeometry.EuclideanLine.Bordism

/-!
# The empty object

Over every parameter space there is the object without points.  An object with empty core has
exactly one map to every other one, so that there is, up to isomorphism, only the empty one.

## Main definitions

* `Supermanifold.emptyObject S`: the empty object over `S`.
* `Supermanifold.emptyBordism S`: the empty bordism over `S`.

## Main results

* `Supermanifold.LineObject.isUnion_empty`, `Supermanifold.LineBordism.isUnion_empty`: an object or
  bordism is the disjoint union of the empty one and itself.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {S' S : Supermanifold.{u}}

/-- The empty object over `S`. -/
def emptyObject (S : Supermanifold.{u}) : LineObject S where
  total := emptyManifold (S.evenDim + 1) (S.oddDim + 1)
  proj := default
  atlas := ∅
  isOpenEmbedding _ h := h.elim
  exists_chart y := isEmptyElim y
  isometricAt _ h := h.elim
  core := emptyManifold S.evenDim (S.oddDim + 1)
  incl := default
  isEmbedding_incl := ⟨.of_subsingleton _, fun _ _ x => isEmptyElim x⟩
  evenDim_core := rfl
  oddDim_core := rfl
  time_eq_zero _ h := h.elim
  isProperMap_core := Continuous.isProperMap continuous_of_discreteTopology
  plus := ⊥
  minus := ⊥
  disjoint_sides := disjoint_bot_left
  compl_core := Subsingleton.elim _ _
  core_subset_closure := by
    rintro _ ⟨x, -⟩
    exact isEmptyElim x

instance : IsEmpty (emptyObject S).total.space := inferInstanceAs (IsEmpty PEmpty)

instance : IsEmpty (emptyObject S).core.space := inferInstanceAs (IsEmpty PEmpty)

namespace LineObject

variable {f : Hom S' S}

/-- An object with empty core has exactly one map to each object. -/
instance {Y' : LineObject S'} {Y : LineObject S} [IsEmpty Y'.core.space] : Unique (Map f Y' Y) where
  default :=
    { germ := default
      exists_isMap := ⟨_, rfl, LineFamily.isIsometry_default _ _ _,
        ⟨fun y => isEmptyElim y, default, Subsingleton.elim _ _⟩,
        (LocalHom.image_default _).subset.trans (empty_subset _),
        (LocalHom.image_default _).subset.trans (empty_subset _)⟩ }
  uniq _ := Map.ext (Subsingleton.elim _ _)

/-- Every map to an object with empty core is fibrewise invertible. -/
theorem Map.isFibrewise_of_isEmpty {Y' : LineObject S'} {Y : LineObject S} [IsEmpty Y.core.space]
    (φ : Map f Y' Y) : φ.IsFibrewise :=
  φ.germ.isFibrewise_of_isEmpty _ _ _

/-- An object is the disjoint union of the empty one and itself. -/
theorem isUnion_empty (Y : LineObject S) :
    Map.IsUnion (default : Map (.id S) (emptyObject S) Y) (.id Y) :=
  ⟨.sumElim (fun x => isEmptyElim x) Function.injective_id fun x => isEmptyElim x,
    fun y => ⟨.inr y, rfl⟩⟩

end LineObject

/-- The empty bordism over `S`. -/
abbrev emptyBordism (S : Supermanifold.{u}) : LineBordism (emptyObject S) (emptyObject S) :=
  (emptyObject S).refl

namespace LineBordism

variable {f : Hom S' S} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}

instance : IsEmpty (emptyBordism S).core :=
  ⟨fun x => isEmptyElim (α := (emptyObject S).total.space) x.1⟩

theorem isEmpty_source (B : LineBordism Y₀ Y₁) [IsEmpty B.core] : IsEmpty Y₀.core.space :=
  ⟨fun y => isEmptyElim (B.incoming.toFun ⟨_, y, rfl⟩)⟩

theorem isEmpty_target (B : LineBordism Y₀ Y₁) [IsEmpty B.core] : IsEmpty Y₁.core.space :=
  ⟨fun y => isEmptyElim (B.outgoing.toFun ⟨_, y, rfl⟩)⟩

/-- A bordism with empty core has exactly one map to each bordism. -/
instance {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} [IsEmpty B'.core] :
    Unique (Map f B' B) :=
  have := B'.isEmpty_source
  have := B'.isEmpty_target
  { default :=
      { onFamily := default
        isIsometric := ⟨_, rfl, LineFamily.isIsometry_default _ _ _⟩
        onSource := default
        onTarget := default
        incoming_comp := Subsingleton.elim _ _
        outgoing_comp := Subsingleton.elim _ _ }
    uniq := fun _ => Map.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) }

/-- Every map to a bordism with empty core is fibrewise invertible. -/
theorem Map.isFibrewise_of_isEmpty {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    [IsEmpty B.core]
    (φ : Map f B' B) : φ.IsFibrewise :=
  have := B.isEmpty_source
  have := B.isEmpty_target
  ⟨φ.onSource.isFibrewise_of_isEmpty, φ.onTarget.isFibrewise_of_isEmpty,
    φ.onFamily.isFibrewise_of_isEmpty _ _ _⟩

/-- A bordism is the disjoint union of the empty one and itself. -/
theorem isUnion_empty (B : LineBordism Y₀ Y₁) :
    Map.IsUnion (default : Map (.id S) (emptyBordism S) B) (.id B) :=
  ⟨Y₀.isUnion_empty, Y₁.isUnion_empty, .sumElim (fun x => isEmptyElim x) Function.injective_id
    fun x => isEmptyElim x, fun y => ⟨.inr y, rfl⟩⟩

end LineBordism

end Supermanifold

end
