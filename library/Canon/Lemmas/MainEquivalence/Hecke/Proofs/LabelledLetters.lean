import Canon.Lemmas.MainEquivalence.Families.IsomorphismsOver
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LetterKernels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingSteps

/-!
# The sheaves of colours beside all their labels

A colour acts on a module without labels, as the Hecke map.  It also acts on the module with all
its labels.  The sheaf of the colour for the first action is the inverse image of that for the
second.

## Main definitions and results

* `SatakeTheory.MainEquivalence.relabelLetter`: the position of the colour.
* `SatakeTheory.MainEquivalence.ColourReadings.IsRead.exists_letters_iso`: the sheaf of the colour.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
  SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.HeckeSteps (IsKeptColour)
open MainEquivalence (toWholeAction)
open SatakeTheory.ModuleFibre (mapOperation colourAction relabelModule
  relabelModule_comp_colourAction)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable (n : ℕ)

/-- The colour keeps its place if the module gets its labels. -/
def relabelLetter :
    RootTuple.single (toActingColour (heckeMap.{u + 1} n) (i := (0 : Fin 1)) rfl) ⟶
      (RootTuple.along (ModuleOperation.toOperation.map (toWholeAction.{u} n))).obj
        (RootTuple.single (toColourPart.{u} (id : Fin (n + 1) → _))) where
  map := PartTuple.homMk (relabelModule _ Fin.elim0) fun _ hi =>
    Option.bind_eq_none_iff.2 fun _ hj => PartTuple.select_ofSet.2 fun h =>
      PartTuple.select_ofSet.1 hi
        ((positionsMap_relabelModule _ _ _).1 (hj.trans (congrArg some h)))
  pre_map := (Category.id_comp _).trans (Category.comp_id _).symm
  map_post := (congrArg (relabelModule _ Fin.elim0 ≫ ·) (Category.comp_id _)).trans
    (relabelModule_comp_colourAction n)

variable {n} {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 𝒜 : Type*} [Category* 𝒳] [Category* 𝒜] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}

/-- The sheaves of colours are tuples in one position. -/
theorem ColourReadings.isHomLift_readColours (R : ColourReadings hlift hfac P) {c : 𝒜 ⥤ 𝒳}
    {X : PlainOperator.{u + 1}}
    (hc : ∀ {A B : 𝒜} (f : A ⟶ B), P.IsHomLift (𝟙 X.points) (c.map f))
    {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} {i : Fin X.operator.positions}
    (v : ρ ⟶ Operation.identity X.operator i) {A B : 𝒜} (f : A ⟶ B) :
    (imagedIndex hlift hfac ρ).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1))
      ((R.readColours c hc v).map f) := by
  have e : R.readColours c hc v ⋙ imagedIndex hlift hfac ρ =
      (Functor.const 𝒜).obj (RootTuple.single v) ⋙ RootTuple.part ρ :=
    congrArg (singleColours c hc v ⋙ ·) (R.read_index ρ)
  have h := isHomLift_of_comp_eq e f
  exact part_single_eq v ▸ (RootTuple.part ρ).map_id (RootTuple.single v) ▸ h

/-- **The sheaves of colours for the Hecke map** are inverse images of those for the action at all
labels. -/
theorem ColourReadings.IsRead.exists_letters_iso {R : ColourReadings hlift hfac P} (hR : R.IsRead)
    {c : 𝒜 ⥤ 𝒳}
    (hc : ∀ {A B : 𝒜} (f : A ⟶ B), P.IsHomLift (𝟙 (heckeObject.{u + 1} n).points) (c.map f))
    {V : 𝒜 ⥤ ((SSet.truncation 2).obj (ImagedTuples hlift hfac (ModuleOperation.toOperation.obj
      (mapOperation (colourAction.{u + 1} n id))))).HomotopyCategory}
    (h : ∃ ν : R.readColours (X₀ := ⟨(heckeObject n).points, n + 1⟩) c hc (toColourPart.{u} id) ≅ V,
      ∀ A, (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (ν.hom.app A)) :
    ∃ ν : R.readColours (X₀ := ⟨(heckeObject n).points, 0⟩) c hc
        (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl) ≅
          V ⋙ pullImaged (ModuleOperation.toOperation.map (toWholeAction n)),
      ∀ A, (imagedIndex hlift hfac _).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (ν.hom.app A) := by
  let g : (⟨(heckeObject.{u + 1} n).points, 0⟩ : PlainOperator.{u + 1}) ⟶
    ⟨(heckeObject n).points, n + 1⟩ := relabelModule (heckeObject n).points Fin.elim0
  have hg (A) : P.IsHomLift (PlainOperator.colours.map g) (𝟙 (c.obj A)) :=
    IsHomLift.id (@IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ (hc (𝟙 A)))
  have hj : IsKeptColour g (0 : Fin 1) :=
    isKeptColour_relabelModule (P := (heckeObject.{u + 1} n).points) Fin.elim0 (0 : Fin 1)
  obtain ⟨ν, hν⟩ := hR.exists_readColours_iso hc hc g hg rfl
    (ModuleOperation.toOperation.map (toWholeAction n)) hj _ (toColourPart id) (relabelLetter n)
      rfl
  obtain ⟨μ, hμ⟩ := h
  exact exists_iso_trans_over ⟨ν, fun A => isHomLift_one (part_single_eq _)
      (part_single_eq (toColourPart id)) (ν.app A) (hν A)⟩
    ⟨Functor.isoWhiskerRight μ _, fun A =>
      LanglandsTheory.Hecke.isHomLift_map (pullImaged_index _) (hμ A)⟩

end SatakeTheory.MainEquivalence

end
