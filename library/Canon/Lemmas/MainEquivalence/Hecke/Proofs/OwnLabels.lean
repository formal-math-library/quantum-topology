import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.StepOperations

/-!
# Colours with changed labels

If the labels of a colour are changed, its action begins with the action of the colour.  So the
sheaf of the colour with changed labels should be the inverse image of the sheaf of the colour.

## Main definitions

* `SatakeTheory.MainEquivalence.toOwnLabels`: the action of a colour with changed labels begins with
  the action of the colour.
* `SatakeTheory.MainEquivalence.ColourReadings.ChangesLabels`: the sheaves are inverse images.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open SatakeTheory.CoarseFunctor (partOfFac)
open SatakeTheory.ModuleFibre (mapOperation relabelModule)

noncomputable section

namespace SatakeTheory.MainEquivalence

open NewLabels

section Operations

variable {n m : ℕ} (s : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩)

/-- A change of the labels of a colour may follow its action. -/
theorem heckeMap_comp_changedLabels :
    heckeMap.{u + 1} n ≫ relabelModule (moduleObject.{u + 1} (n + 1)).points (Hom.label s) =
      PlainOperator.toHecke.map (PlainOperator.besideModule.map (colour.map s)) ≫ heckeMap m :=
  LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) =>
    (compAct_of_none (heckeMap n) (relabelModule _ (Hom.label s)) (a := a) rfl).trans
      (compAct_of_index (PlainOperator.toHecke.map (PlainOperator.besideModule.map (colour.map s)))
        (heckeMap m) (a := a) (b := (0 : Fin 1)) rfl).symm)
    (funext fun i => Fin.elim0 i) fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

/-- **The action of a colour with changed labels** begins with the action of the colour. -/
def toOwnLabels : joinedAction (colour.map s) ⟶ mapOperation (heckeMap n) :=
  partOfFac (𝟙 _) (heckeMap n) (relabelModule _ (Hom.label s))
    ((Category.id_comp _).trans (heckeMap_comp_changedLabels s))

end Operations

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}

/-- **Colours with changed labels are read as inverse images.** -/
def ColourReadings.ChangesLabels (R : ColourReadings hlift hfac P) : Prop :=
  ∀ ⦃n m : ℕ⦄ (s : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩) {T K : 𝒳}
    (hT : P.obj T = (heckeObject n).points) (hK : P.obj K = (heckeObject m).points) {a : T ⟶ K}
    (ha : P.IsStronglyCocartesian (colour.map s) a), IsIso (R.joined hT hK ha.toIsHomLift)

end SatakeTheory.MainEquivalence

end
