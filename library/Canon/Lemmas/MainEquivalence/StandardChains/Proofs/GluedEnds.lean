import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.StepMoves
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JointDiscs
import Canon.Lemmas.MainEquivalence.StandardChains.GluedChains
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.StandardEnds

/-!
# Chains of modifications that are glued by a cocharacter

A colour acts on a bundle on the curve by a modification at its labels.  If this is glued by the
value of a cocharacter at the product of equations of the points with the labels, then the chain on
the disc of the colour is the outer part of a standard chain.

## Main results

* `MainEquivalence.isStandardEnd_of_isGluedBy`: the chain is the outer part of a standard chain.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry SSet HopfAlgebra
open ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry LanglandsStatement.HeckeActionOperad
open LanglandsStatement.FactorisationOperation (Label Reaches heckeInputs labelMap inputsBelow)
open SatakeTheory SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence

namespace MainEquivalence

section Outputs

variable {ρ σ : FactorisationOperation.{u + 1}}

/-- Every Hecke input is below the outer part, up to equality of operations. -/
theorem inputsBelow_toOutputPart_eqToHom (h : outputPart ρ = σ) :
    inputsBelow (toOutputPart ρ ≫ eqToHom h) = heckeInputs ρ := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact inputsBelow_toOutputPart ρ

/-- The outer part has all labels, up to equality of operations. -/
theorem surjective_labelMap_toOutputPart (h : outputPart ρ = σ) :
    Function.Surjective (labelMap (toOutputPart ρ ≫ eqToHom h)) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact fun i => ⟨i, labelMap_toOutputPart ρ i⟩

/-- The labels of the outer part, up to equality of operations. -/
theorem labelMap_eqToHom_toOutputPart (h : σ = outputPart ρ) (i : Label σ) :
    labelMap (eqToHom h) (@labelMap ρ σ (toOutputPart ρ ≫ eqToHom h.symm) i) = i := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

end Outputs

/-- Points over equal algebras. -/
theorem testHom_eqToHom_comp {k : Type u} [Field k] {R S : CommAlgCat.{u} k} (h : S = R)
    {f : R ⟶ S} (hf : f ≫ eqToHom h = 𝟙 _) {X : Over (Spec (CommRingCat.of k))}
    (x : testScheme S ⟶ X) : testHom f ≫ testHom (eqToHom h) ≫ x = x := by
  subst h
  obtain rfl : f = 𝟙 _ := (Category.comp_id f).symm.trans hf
  rw [eqToHom_refl, PuncturedDiscData.testHom_id, Category.id_comp, Category.id_comp]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n q : ℕ} {l : Fin (n + 1) → Fin q}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ} {Y : FactorisationOperad.{u + 1}}
  {f : Y ⟶ FactorisationOperad.single.{u + 1} (heckeColour n)}
  {e : Fin Y.index.card → Label ⟨Y, _, f, (0 : Fin 1)⟩ → ℤ}
  {he : ∀ a j, e a j ≠ 0 → Reaches ⟨Y, _, f, (0 : Fin 1)⟩ a j}

/-- A chain by which a colour acts is the outer part of a standard chain if its modification is
glued by the cocharacter. -/
theorem isStandardEnd_of_isGluedBy
    (he' : ∀ i, setMultiplicity e (heckeInputs ⟨Y, _, f, (0 : Fin 1)⟩) i = 1)
    {c : (labelsActionFibre L l).obj} (hc : IsGluedBy T κ
      ((stepFunctor X H (isStep_colourAction l)).obj ((forgetCurveRoots L _).obj c))) :
    IsStandardEnd (ρ := ⟨Y, _, f, (0 : Fin 1)⟩) hL T κ e he ((actionDisc hG hL l).obj c) := by
  obtain ⟨φ, h, hh, -, hψ, h₀, h₁, h₂, hp⟩ := exists_labelsCross hL hG c
  let ρ : FactorisationOperation.{u + 1} := ⟨Y, _, f, (0 : Fin 1)⟩
  let V := (actionDisc hG hL l).obj c
  let a := (forgetCurveRoots L _).obj c
  have ht : (ChainPoint.endNode hh).offPoints Set.univ ≤ topNode hh :=
    ⟨subset_rfl, fun _ hj _ => hj, fun _ _ _ _ _ => trivial⟩
  have hN : nodeAt a (offNode (actionLabels.{u} l)) ≤
      φ.operation.lift (ColourChain.node _ (topNode hh)) :=
    h₂.trans (φ.operation.lift_mono (ColourChain.node_mono _ ht)
      (ColourChain.node_support_nonempty _ ⟨⟨0, Nat.succ_pos _⟩, trivial⟩))
  have hp' (i) : V.1.chain.points i = testHom φ.map ≫ c.1.chain.points
      (labelAt a (actionLabels l ⟨labelMap (toOutputPart ρ ≫ eqToHom V.2.symm) i⟩)) := by
    refine Eq.trans ?_ (congrArg (testHom φ.map ≫ ·) (hp _))
    refine Eq.trans ?_ (testHom_eqToHom_comp h.symm hψ _).symm
    exact congrArg V.1.chain.points (labelMap_eqToHom_toOutputPart (ρ := ρ) V.2 i).symm
  obtain ⟨z, m, hm, hz⟩ := exists_chainHom_of_isGluedBy (T := T) (κ := κ) (ρ := ρ) φ
    (d := cutAt a (GlobalCut.start _)) (c := cutAt a (finish _))
    (l := fun i => labelAt a (actionLabels.{u} l i)) hc (fun i j h => (h trivial).elim) he he' hh
    (labelsCut_eq_or_eq (s := q) (labelsDiscPoint_operation hG _) hh)
    (o := toOutputPart ρ ≫ eqToHom V.2.symm) (inputsBelow_toOutputPart_eqToHom _)
    (surjective_labelMap_toOutputPart _) hp' h₀.ge h₁.ge
    ((cutAt_le_nodeAt a (start_le_offNode _)).trans hN)
    ((cutAt_le_nodeAt a (isStep_colourAction l).finish_le_offNode).trans hN)
    (matches_discToCut φ hN)
  exact ⟨_, _, _, z, m, hm, fun i n hn _ => hz i n hn⟩

end MainEquivalence

end
