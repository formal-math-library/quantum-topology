import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.ColoursInTurn
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.LabelChange

/-!
# Colours whose convolution is trivial undo each other

Let two Hecke colours with one label be the values of a Satake functor at colours whose convolution
is trivial.  On half-twisted crystals that come from bundles without points, the action of the first
at some label is undone by that of the second.

## Main results

* `SatakeTheory.Tori.exists_crystal`: objects over the module with labels are crystals.
* `SatakeTheory.Tori.exists_isAction_undo`: the actions in turn.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsStatement.HeckeActionOperad
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all stepInert)
open SatakeTheory.ModuleFibre

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ}

/-- Every object over the module with labels is equivalent to a crystal. -/
theorem exists_crystal
    (a : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) :
      SSet.{u + 1})) :
    ∃ M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌,
      AreNaturallyEquivalent a (SSet.const M ≫ crystalsToFibre hG s) := by
  obtain ⟨-, hQ, G, -, hG'⟩ := isEquivalence_crystalsToFibre (hχ := hχ) hG s
  obtain ⟨x, rfl⟩ : ∃ x, a = SSet.const x :=
    ⟨SSet.yonedaEquiv a, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm⟩
  exact ⟨G.app _ x, ((congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ crystalsToFibre hG s) (SSet.const_comp x G))) (Category.comp_id _)).mp
      (hG'.comp_left (SSet.const x))).symm⟩

/-- Transport along a map of labels takes crystals to their pullbacks. -/
theorem carries_labelPullback (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {m n : ℕ} (φ : Fin m → Fin n)
    (M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin m))) : SSet.{u + 1}) _⦋0⦌) :
    Carries (K := Δ[0]) (globalAutomorphicFamily.proj χ hχ) (relabelModule _ φ)
      (SSet.const M ≫ crystalsToFibre hG m)
      (SSet.const ((labelPullback L φ).app _ M) ≫ crystalsToFibre hG n) :=
  SSet.const_comp M (labelPullback L φ) ▸ carries_crystalsToFibre hG hA (relabelModule _ φ)
    ((congrArg (AreNaturallyEquivalent _) ((Category.assoc _ _ _).trans
      (congrArg (SSet.const M ≫ ·) (labelPullback_ι L φ)))).mpr (areNaturallyEquivalent_refl _))

/-- **Colours with trivial convolution undo each other** on crystals that come from bundles without
points. -/
theorem exists_isAction_undo
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) {U : ℕ → (representationFamily X BG) _⦋0⦌ → Prop}
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) U)
    {w : (fibre (representationFamily.proj X BG) (nerveEquiv.symm (steps 2)) : SSet.{u + 1}) _⦋0⦌}
    {v v' v'' : (fibre (representationFamily.proj X BG)
      (nerveEquiv.symm (heckeObject 0).points) : SSet.{u + 1}) _⦋0⦌}
    (hv : Carries (K := Δ[0]) (representationFamily.proj X BG) (stepInert (p := 1) 0)
      (SSet.const w) (SSet.const v))
    (hv' : Carries (K := Δ[0]) (representationFamily.proj X BG) (stepInert (p := 1) 1)
      (SSet.const w) (SSet.const v'))
    (hv'' : Carries (K := Δ[0]) (representationFamily.proj X BG)
      (stepsMap (all 2) (surjective_all 1)) (SSet.const w) (SSet.const v'')) (hu : U 0 v''.1)
    {c c' : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject 0).points) :
      SSet.{u + 1}) _⦋0⦌} (hc : c.1 = S.app _ v.1) (hc' : c'.1 = S.app _ v'.1)
    (e : Fin 1 → Fin s)
    (M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 0))) : SSet.{u + 1}) _⦋0⦌) :
    ∃ N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌,
      IsAction χ hχ e (SSet.const c : Δ[0] ⟶ _)
        (SSet.const ((labelPullback L e).app _ ((labelPullback L Fin.elim0).app _ M)) ≫
          crystalsToFibre hG s) (SSet.const N ≫ crystalsToFibre hG s) ∧
      IsAction χ hχ e (SSet.const c' : Δ[0] ⟶ _) (SSet.const N ≫ crystalsToFibre hG s)
        (SSet.const ((labelPullback L e).app _ ((labelPullback L Fin.elim0).app _ M)) ≫
          crystalsToFibre hG s) := by
  have hl := carries_labelPullback (L := L) hG hA e
  obtain ⟨a, ha⟩ := exists_isAction hG hL hA id (SSet.const c : Δ[0] ⟶ _)
    (SSet.const ((labelPullback L Fin.elim0).app _ M) ≫ crystalsToFibre hG 1)
  obtain ⟨N, hN⟩ := exists_crystal hG a
  have hR := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have h := ha.of_areNaturallyEquivalent hA hR (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _) hN
  obtain ⟨a', ha'⟩ := exists_isAction hG hL hA id (SSet.const c' : Δ[0] ⟶ _)
    (SSet.const N ≫ crystalsToFibre hG 1)
  have h' := ha'.of_areNaturallyEquivalent hA hR (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _) (IsAction.cancel hG hL hA hS hU hv hv' hv'' hu hc hc'
      (carries_labelPullback hG hA Fin.elim0 M) h ha')
  exact ⟨(labelPullback L e).app _ N, h.relabel hG hL hA (hl _) (hl _),
    h'.relabel hG hL hA (hl _) (hl _)⟩

end SatakeTheory.Tori
