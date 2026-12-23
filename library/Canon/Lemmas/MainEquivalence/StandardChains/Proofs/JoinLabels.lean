import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.JoinedSteps
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.StandardEnds
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.StepValues

/-!
# The labels of a join of steps

The join of `n + 1` steps, one for each label, has an image for each label: the step with this
label.  In a standard chain over the join this step modifies the bundle by the cocharacter.

## Main definitions and results

* `MainEquivalence.joinOperation`: the join with its output.
* `MainEquivalence.toLabel`: its part with one label.
* `MainEquivalence.labelPoint_of_hom`: the labels of chains under an image.
* `MainEquivalence.IsStandard.isCocharacterStep_toLabel`: the steps of a standard join.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat
open LanglandsStatement.FactorisationOperation (Reaches Label labelMap)
open LanglandsSpectral LanglandsTheory.Hecke
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory SatakeTheory.OneLabel SatakeTheory.OpenWindow SatakeTheory.MainEquivalence
open SatakeTheory.LocalHecke

namespace MainEquivalence

/-- The join of steps, one for each label, with its output. -/
@[reducible] def joinOperation (n : ℕ) : FactorisationOperation.{u + 1} :=
  ⟨steps (n + 1), FactorisationOperad.single (heckeColour n), joinSteps n (Equiv.refl _),
    (0 : Fin 1)⟩

/-- Each step has its own label, once. -/
def ownLabel (n : ℕ) (a i : Fin (n + 1)) : ℤ :=
  if i = a then 1 else 0

theorem reaches_ownLabel (n : ℕ) (a i : Fin (n + 1)) (h : ownLabel n a i ≠ 0) :
    Reaches (joinOperation.{u} n) a i := by
  obtain rfl : i = a := by
    by_contra hi
    exact h (if_neg hi)
  exact ⟨rfl, (0 : Fin 1), rfl⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}

/-- The labels of an image are those of the chain. -/
theorem labelPoint_localTransport {ρ τ : FactorisationOperation.{u + 1}} (o : ρ ⟶ τ) (i : Label τ)
    (a : (localFibre hL ρ).obj) : labelPoint hL i ((localTransport hL o).obj a) =
      testHom (eqToHom ((localTransport hL o).w_obj a).symm) ≫ labelPoint hL (labelMap o i) a := by
  have h := isMapOver_transportHom (p := RootedChainPoint.toBase k H X)
    (LanglandsTheory.exists_isHomLift_of_leftFibrations hL) o a
  refine (labelPoint_of_isMapOver hL h i).symm.trans (congrArg (testHom · ≫ _) ?_)
  obtain ⟨_, _, _, e⟩ := h
  exact congrArg Prod.snd e

/-- The labels of chains under an image. -/
theorem labelPoint_of_hom {ρ τ : FactorisationOperation.{u + 1}} (o : ρ ⟶ τ) (i : Label τ)
    {a : (localFibre hL ρ).obj} {v : (localFibre hL τ).obj} (m : (localTransport hL o).obj a ⟶ v) :
    testHom (eqToHom ((localTransport hL o).w_obj a).symm ≫ (localFibre hL τ).p.map m) ≫
      labelPoint hL (labelMap o i) a = labelPoint hL i v := by
  rw [← labelPoint_map hL i m, labelPoint_localTransport, PuncturedDiscData.testHom_comp,
    Category.assoc]

/-- Every step of the join goes to its output. -/
theorem positionMap_joinSteps (n : ℕ) (a : Fin (n + 1)) :
    InfinityCat.positionMap FactorisationOperad.toFinPtd (joinSteps.{u + 1} n (Equiv.refl _)) a =
      some (0 : Fin 1) :=
  rfl

/-- The part of the join with one label. -/
@[reducible] def toLabel (n : ℕ) (j : Fin (n + 1)) :
    joinOperation.{u} n ⟶ colourIdentity (steps.{u + 1} (n + 1)) j :=
  toInputIdentity (positionMap_joinSteps.{u} n j)

theorem labelPoint_toLabel {n : ℕ} (j : Fin (n + 1))
    (w : (localFibre hL (joinOperation.{u} n)).obj) :
    labelPoint hL (0 : Fin 1) ((localTransport hL (toLabel.{u} n j)).obj w) =
      testHom (eqToHom ((localTransport hL (toLabel.{u} n j)).w_obj w).symm) ≫
        labelPoint hL (j : Fin (n + 1)) w :=
  labelPoint_localTransport (toLabel.{u} n j) (0 : Fin 1) w

/-- The algebra of a chain with a smooth image is smooth. -/
theorem smooth_of_localTransport_iso {ρ τ : FactorisationOperation.{u + 1}} {o : ρ ⟶ τ}
    {w : (localFibre hL ρ).obj} {v : (localFibre hL τ).obj} (i : (localTransport hL o).obj w ≅ v)
    [Algebra.Smooth k ((localFibre hL τ).p.obj v)] :
    Algebra.Smooth k ((localFibre hL ρ).p.obj w) := by
  have h : Algebra.Smooth k ((localFibre hL τ).p.obj ((localTransport hL o).obj w)) :=
    .of_equiv (CommAlgCat.algEquivOfIso ((localFibre hL τ).p.mapIso i)).symm
  exact (localTransport hL o).w_obj w ▸ h

variable [IsAlgClosed k] [LocallyOfFinitePresentation (hopfGroup k H).hom] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {κ : Λ →+ ℤ}

/-- **The step with a label in a standard join** modifies a bundle by the cocharacter. -/
theorem IsStandard.isCocharacterStep_toLabel {n : ℕ} {j : Fin (n + 1)}
    {w : (localFibre hL (joinOperation.{u} n)).obj}
    (hw : IsStandard hL T κ (ownLabel n) (reaches_ownLabel n) w) {V : X.left.Opens}
    (hV : ⊤ ≤ (labelPoint hL (j : Fin (n + 1)) w).left ⁻¹ᵁ V) :
    IsCocharacterStep T κ V ((localTransport hL (toLabel.{u} n j)).obj w).1.chain := by
  refine ⟨fun i => ?_, (hw.isCocharacterStep_toInputIdentity (V := ⊤) (fun i => le_rfl)
    (positionMap_joinSteps.{u} n j) rfl (j := (0 : Fin 1))
      (fun i => Subsingleton.elim (α := Fin 1) i 0) fun i => rfl).2⟩
  have : Subsingleton (Label ((localTransport hL (toLabel.{u} n j)).obj w).1.chain.operation) :=
    (congrArg (fun ρ => Subsingleton (Label ρ)) ((localTransport hL (toLabel.{u} n j)).obj w).2).mpr
      (inferInstanceAs (Subsingleton (Fin 1)))
  have h := (congrArg ((localTransport hL (toLabel.{u} n j)).obj w).1.chain.points
    (Subsingleton.elim i _)).trans (labelPoint_toLabel j w)
  rw [h]
  exact le_preimage_comp _ hV

end MainEquivalence

end
