import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalOver
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadArrows
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ArrowValues

/-!
# Readings at the output of an operation

An operation maps to the identity of its output.  So objects over the output are read at the
operation by inverse images, and arrows to them may have universal readings.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ImagedReadings.read_output`: readings at the output.
* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsUniversally`: arrows with universal readings.
* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsMaps`: maps that are given by their readings.
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}

/-- The output of an operation is that of its end. -/
theorem RootTuple.along_output (ρ : Operation π) :
    (RootTuple.along (toOutput ρ.hom ρ.root)).obj
      (RootTuple.output (Operation.identity ρ.tgt ρ.root)) = RootTuple.output ρ := by
  have key : ∀ {f : ρ.src ⟶ ρ.tgt} {g : ρ.tgt ⟶ ρ.tgt} (hf : f = ρ.hom) (hg : g = 𝟙 _) h h',
      (⟨PartTuple.ofSet ρ.tgt {ρ.root}, f, g, h, h'⟩ : RootTuple ρ) = RootTuple.output ρ := by
    rintro _ _ rfl rfl _ _
    rfl
  exact key (Category.comp_id _) (Category.comp_id _) _ _

namespace ImagedReadings

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O} (R : ImagedReadings hlift hfac P)

/-- The reading of an object at the output of an operation is the inverse image of that at the
identity. -/
theorem read_output (ρ : Operation π) {z : 𝒴} (hz : P.obj z = ρ.tgt) :
    (R.read ρ).obj ⟨RootTuple.output ρ, z, hz⟩ = (pullImaged (toOutput ρ.hom ρ.root)).obj
      ((R.read (Operation.identity ρ.tgt ρ.root)).obj ⟨RootTuple.output _, z, hz⟩) := by
  have key : ∀ {Y : RootTuple ρ} (_ : Y = RootTuple.output ρ) (h : P.obj z = Y.tuple.whole),
      (R.read ρ).obj ⟨RootTuple.output ρ, z, hz⟩ = (R.read ρ).obj ⟨Y, z, h⟩ := by
    rintro _ rfl _
    rfl
  exact (key (RootTuple.along_output ρ) hz).trans (Functor.congr_obj
    (R.moveBase_read (toOutput ρ.hom ρ.root)) ⟨RootTuple.output _, z, hz⟩)

/-- **An arrow over an operation has a universal reading**: it is universal for inverse images from
the identity of the output. -/
def ReadsUniversally (ρ : Operation π) {x z : 𝒴} (φ : x ⟶ z) : Prop :=
  ∀ (hx : P.obj x = ρ.src) (hz : P.obj z = ρ.tgt) (h : P.IsHomLift ρ.hom φ),
    LanglandsSpectral.IsUniversalOver (imagedIndex hlift hfac ρ) (imagedIndex hlift hfac _)
      (pullImaged (toOutput ρ.hom ρ.root)) ((RootTuple.part ρ).map (RootTuple.operation ρ)) (𝟙 _)
      ((R.read ρ).map (⟨RootTuple.operation ρ, φ, h⟩ :
        (⟨_, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, z, hz⟩) ≫ eqToHom (R.read_output ρ hz))

/-- **Maps of objects over one tuple are the same as their readings** at the identity of a
position. -/
def ReadsMaps {t : O} (r : Fin (π.obj t).card) (z y : 𝒴) : Prop :=
  ∀ (hz : P.obj z = t) (hy : P.obj y = t)
    (g : (R.read (Operation.identity t r)).obj ⟨RootTuple.output _, z, hz⟩ ⟶
      (R.read (Operation.identity t r)).obj ⟨RootTuple.output _, y, hy⟩),
    (imagedIndex hlift hfac _).IsHomLift
        (𝟙 ((RootTuple.part _).obj (RootTuple.output (Operation.identity t r)))) g →
      ∃! b : z ⟶ y, ∃ h : P.IsHomLift (𝟙 t) b, (R.read (Operation.identity t r)).map
        (⟨𝟙 _, b, h⟩ : (⟨RootTuple.output _, z, hz⟩ : BaseChange _ P) ⟶ ⟨_, y, hy⟩) = g

end ImagedReadings

end SatakeTheory.MainEquivalence

end
