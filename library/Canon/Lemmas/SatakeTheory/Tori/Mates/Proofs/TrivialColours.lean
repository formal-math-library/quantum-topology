import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialActions
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions

/-!
# Structure sheaves as colours act trivially

In the family over the sources of a Satake map of a torus, a structure sheaf, as a Hecke colour,
acts trivially on every module, at all labels.  So every object is the value of one colour that acts
at all labels of the module.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.Tori.isAction_trivial`: the action of structure sheaves on half-twisted crystals.
* `SatakeTheory.Tori.exists_edge_actOn_satakeFamily`: objects as values of one colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.Tori

open LabelledOperator

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Λ : Type u} [AddCommGroup Λ] {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
  {D : ∀ s, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶
    (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}

include hL hA in
/-- **Structure sheaves with one label act trivially** on all modules. -/
theorem isAction_trivial (h₁ : ActsAtPoints (hχ := hχ) hS hG ψ D) (hD : ∀ s, IsEquivalence (D s))
    {s : ℕ} (e : Fin (0 + 1) → Fin s)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    (N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1})) :
    IsAction χ hχ e (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have := hA.1
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ) (moduleTuple.{u} s) :
      SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨-, -, G, -, hG'⟩ := (hD s).comp (isEquivalence_crystalsToFibre (hχ := hχ) hG s)
  obtain ⟨M, hM⟩ := exists_eq_const (N ≫ G)
  have h := (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ D s ≫ crystalsToFibre hG s) hM)) (Category.comp_id N)).mp (hG'.comp_left N)
  have he : (fun _ => e 0) = e := funext fun i => congrArg e (Subsingleton.elim (α := Fin 1) _ _)
  exact he ▸ (h₁ (e 0) 0 (hO.trans
    (congrArg Units.val (map_one (characterClass X ψ (Labels.{u} 0)))).symm)
    (M := M) (M' := M) (by rw [ofAdd_zero, map_one, Units.val_one, map_one, mul_one])
      ).of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _) h h

include hL hA in
/-- **Structure sheaves act trivially** on modules over the sources of a Satake map. -/
theorem carries_colourAction_of_isPair (h₁ : ActsAtPoints (hχ := hχ) hS hG ψ D)
    (hD : ∀ s, IsEquivalence (D s)) {n : ℕ}
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    {N : Δ[0] ⟶ (fibre (satakeFamily.proj hχ S)
      (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1})}
    {g : Δ[0] ⟶ (fibre (satakeFamily.proj hχ S)
      (nerveEquiv.symm (ModuleFibre.withModule (wholeObj n) (n + 1))) : SSet.{u + 1})}
    (hg : IsPair (satakeFamily_colours_proj hχ hS) (forgetColours (wholeObj n) (n + 1))
      (SSet.const O ≫ fromSpreadSheaves X BG n) N g) :
    Carries (satakeFamily.proj hχ S) (colourAction n id) g N :=
  CoarseFunctor.carries_colourAction_of_isPair hS hG hL hA
    (fun e _ hO N => isAction_trivial (hS := hS) hL hA h₁ hD e hO N) hO hg

include hS hG hL hA in
/-- **Every object of the family over the sources is the value of one colour.** -/
theorem exists_edge_actOn_satakeFamily (h₁ : ActsAtPoints (hχ := hχ) hS hG ψ D)
    (hD : ∀ s, IsEquivalence (D s)) (P : FactorisationOperad.{u + 1}) (m : ℕ)
    (x : (relabelled (plainProj (satakeFamily.proj hχ S))) _⦋0⦌)
    (hx : (pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap LabelledOperator.relabel)).app _ x = nerveEquiv.symm (labelled P m)) :
    ∃ e : (relabelled (plainProj (satakeFamily.proj hχ S))) _⦋1⦌,
      IsCoCartesianEdge (pullback.snd _ _) e ∧
        (relabelled (plainProj (satakeFamily.proj hχ S))).δ 0 e = x ∧
        (pullback.snd _ (nerveMap LabelledOperator.relabel)).app _ e =
          ComposableArrows.mk₁ (actOn P m) :=
  CoarseFunctor.exists_edge_actOn_satakeFamily hS hG hL hA
    (fun e _ hO N => isAction_trivial (hS := hS) hL hA h₁ hD e hO N) P m x hx

end SatakeTheory.Tori

end
