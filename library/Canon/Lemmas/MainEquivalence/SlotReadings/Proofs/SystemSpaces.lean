import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleRead
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ModuleMaps
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions

/-!
# Local systems with points of the curve as spaces with points

Objects over operators of Hecke actions with labels, read as tuples of sheaves on local systems with
points, are read on spaces with points when there are no Hecke colours.  Here all sheaves are
modules.

## Main definitions

* `SatakeTheory.MainEquivalence.systemSpaces`: the local systems with points of the curve.
* `SatakeTheory.MainEquivalence.SystemReading.bundleRead`: the readings on them.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The points of local systems with points, at other labels. -/
theorem tupleChange_comp_snd {ι κ : Type u} (φ : ι → κ) :
    tupleChange X W φ ≫ prod.snd (localSystems X W) (tuplesDeRham X ι) =
      prod.snd (localSystems X W) (tuplesDeRham X κ) ≫ tuplesDiagonal X φ := by
  rw [Tori.tupleChange_eq_map]
  exact prod.map_snd _ _

/-- The local systems with `n` points of the curve. -/
def systemSpaces : PointedSpaces X where
  space n := localSystemsWithTuples X W (ULift.{u} (Fin n))
  relabel q := tupleChange X W fun i => ⟨q i.down⟩
  relabel_comp {l m n} q r := tupleChange_comp X W (fun i : ULift.{u} (Fin l) =>
    (⟨q i.down⟩ : ULift.{u} (Fin m))) fun i => (⟨r i.down⟩ : ULift.{u} (Fin n))
  tuple _ := prod.snd _ _
  relabel_tuple _ := tupleChange_comp_snd X W _

end

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴]
  {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading (isCoCartesianFamily_moduleFamilyProj k) X W P' O}
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}

/-- Objects over operators without Hecke colours. -/
abbrev BaseSlots.toSlots (P : 𝒴 ⥤ HeckeActionOperad.{u + 1}) (n : ℕ) :
    BaseChange (BaseSlots.forget.{u} (Fin n)) P ⥤
      BaseChange (CommonSlots.forget.{u + 1} (Fin n)) P :=
  BaseChange.lift (CommonSlots.forget.{u + 1} (Fin n)) P
    (BaseChange.toBase _ P ⋙ ObjectProperty.ι _)
      (BaseChange.toTotal (BaseSlots.forget.{u} (Fin n)) P) fun f => f.isHomLift

/-- **Readings on local systems with points**, for operators without Hecke colours. -/
def SystemReading.bundleRead (T : SystemReading R P c Z) :
    BundleRead (systemSpaces X W) P Z fun _ => 𝟭 _ where
  exists_lift := T.exists_lift
  read n := BaseSlots.toSlots P n ⋙ T.slots n
  read_comp n := congrArg (BaseSlots.toSlots P n ⋙ ·) (T.slots_comp n)
  isUniversalArrow_read _ _ hf := T.isUniversalArrow_slots hf
  pull q := T.pull q
  relabel_read {m _} q :=
    congrArg (BaseSlots.toSlots P m ⋙ levelObjects P 0 m ⋙ ·) (T.relabel_read q)
  isOperatorCategory := T.isOperatorCategory
  sheaf n := T.sheaf n
  sheaf_pull q := T.sheaf_pull q
  bijective_sheaf := T.bijective_sheaf
  bijective_map := Function.bijective_id
  module n := T.module n
  isHomLift_module f := T.isHomLift_module f
  module_read n := T.module_read n
  existsUnique h := T.existsUnique h
  exists_iso h := T.exists_iso h

end SatakeTheory.MainEquivalence

end
