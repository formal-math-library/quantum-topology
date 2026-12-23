import Canon.Lemmas.MainEquivalence.Families.Proofs.ComposedComparisons

/-!
# Arrows that are given by their readings

The inputs of an operation that go to its output and the output are tuples through which it factors,
and the operation is a map between them.  So arrows over an operation have a reading at it.

## Main definitions

* `SatakeTheory.MainEquivalence.RootTuple.operation`: the operation, from its inputs to its output.
* `SatakeTheory.MainEquivalence.ImagedReadings.KeepsSelections`: readings that keep selections.
* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsArrows`: arrows over an operation are the same as
  their readings.
-/

universe u w

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace RootTuple

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} (ρ : Operation π)

/-- **The inputs of an operation** that go to its output. -/
def inputs : RootTuple ρ where
  tuple := PartTuple.ofSet ρ.src {i | positionMap π ρ.hom i = some ρ.root}
  pre := 𝟙 _
  post := ρ.hom
  fac := Category.id_comp _
  positionMap_eq s := PartTuple.position_mem_ofSet s

/-- **The output of an operation.** -/
def output : RootTuple ρ where
  tuple := PartTuple.ofSet ρ.tgt {ρ.root}
  pre := ρ.hom
  post := 𝟙 _
  fac := Category.comp_id _
  positionMap_eq s := (congrFun (positionMap_id π ρ.tgt) _).trans
    (congrArg some (PartTuple.position_mem_ofSet (s := {ρ.root}) s))

/-- **The operation**, from its inputs to its output. -/
def operation : inputs ρ ⟶ output ρ where
  map := PartTuple.homMk ρ.hom fun _ hi => Option.bind_eq_none_iff.2 fun _ hj =>
    PartTuple.select_ofSet.2 fun h => PartTuple.select_ofSet.1 hi (hj.trans (congrArg some h))
  pre_map := Category.id_comp _
  map_post := Category.comp_id _

end RootTuple

namespace ImagedReadings

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O} (R : ImagedReadings hlift hfac P)

/-- **Readings keep selections**: an identity over a selection of positions selects the sheaves at
these positions. -/
def KeepsSelections : Prop :=
  ∀ {ρ : Operation π} {x : 𝒴} {Y Y' : RootTuple ρ} (f : Y ⟶ Y') (h h')
    (e : P.IsHomLift ((RootTuple.operator ρ).map f) (𝟙 x)),
    (imagedIndex hlift hfac ρ).IsStronglyCocartesian ((RootTuple.part ρ).map f)
      ((R.read ρ).map (⟨f, 𝟙 x, e⟩ : (⟨Y, x, h⟩ : BaseChange _ P) ⟶ ⟨Y', x, h'⟩))

/-- **The arrows over an operation are the same as their readings at it.** -/
def ReadsArrows (ρ : Operation π) (x y : 𝒴) : Prop :=
  ∀ (hx : P.obj x = ρ.src) (hy : P.obj y = ρ.tgt)
    (g : (R.read ρ).obj ⟨RootTuple.inputs ρ, x, hx⟩ ⟶ (R.read ρ).obj ⟨RootTuple.output ρ, y, hy⟩),
    (imagedIndex hlift hfac ρ).IsHomLift ((RootTuple.part ρ).map (RootTuple.operation ρ)) g →
      ∃! a : x ⟶ y, ∃ h : P.IsHomLift ρ.hom a, (R.read ρ).map
        (⟨RootTuple.operation ρ, a, h⟩ : (⟨_, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, y, hy⟩) = g

end ImagedReadings

end SatakeTheory.MainEquivalence

end
