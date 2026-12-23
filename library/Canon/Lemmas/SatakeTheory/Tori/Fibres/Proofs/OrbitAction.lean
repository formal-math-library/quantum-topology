import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SatakeGeneration
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitActions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions

/-!
# The orbit of a module consists of actions

The orbit of a module in a Satake family sends a representation with new labels to the action of
its value under the Satake map on the module with those labels.

## Main results

* `SatakeTheory.ModuleFibre.isAction_orbit`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory
open LanglandsStatement.HeckeActionOperad (heckeMap heckeObject moduleObject)
open LanglandsSpectral (isCoCartesianFibration_representationFamily)

noncomputable section

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {n : ℕ} {K : SSet.{u + 1}}

include hS hG hL hA in
/-- **The orbit of a module consists of actions** of the values of a Satake map. -/
theorem isAction_orbit {y : (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌}
    (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) y)
    {y₀ : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject 0)) : SSet.{u + 1}) _⦋0⦌}
    (hy : y₀.1 = (pullback.fst _ (nerveMap PlainOperator.toHecke.{u + 1})).app _ y.1) {s m : ℕ}
    {l : Fin s → Fin (m + 1)}
    {v : K ⟶ (fibre (pullback.snd (representationFamily.proj X BG)
      (nerveMap LabelledOperator.colours)) (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩) :
        SSet.{u + 1})}
    {c : K ⟶ (fibre (representationFamily.proj X BG) (nerveEquiv.symm (heckeObject m).points) :
      SSet.{u + 1})} (hv : v ≫ (fibre _ _).ι ≫ pullback.fst _ _ = c ≫ (fibre _ _).ι)
    {a : K ⟶ (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (m + 1))) :
      SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι = v ≫ (fibre _ _).ι ≫ Y.orbit ≫ pullback.fst _ _ ≫ pullback.fst _ _)
    {M : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject (m + 1))) :
      SSet.{u + 1})}
    (hM : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0)
      (SSet.const y₀ ≫ forgetSource hχ S _) M) :
    IsAction χ hχ id (c ≫ fibreMap S hS.choose _) M (a ≫ forgetSource hχ S _) := by
  have hq := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hR := isCoCartesianFibration_representationFamily X BG
  have hfst := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  have hid := identifiesFibre_satakeFamily hχ hS hG hL hA
    (identifiesFibre_forgetColours hG hL hA (heckeObject m).points 0)
  obtain ⟨x, hx⟩ := exists_isPair (satakeFamily_colours_proj hχ hS) hq hR.1 hid c (SSet.const y₀)
  have h := Y.carries_heckeMap (hc := satakeFamily_colours_proj hχ hS) hy hq hR.1 rfl hid hv hx ha
  have hx' : IsColoured χ hχ (c ≫ fibreMap S hS.choose _) (SSet.const y₀ ≫ forgetSource hχ S _)
      (x ≫ forgetSource hχ S _) := by
    refine ⟨?_, hx.2.map rfl hfst⟩
    have e := hx.1.comp_right (fibreMap S hS.choose _)
    rwa [Category.assoc, ← forgetSource_coloursAt hS, ← Category.assoc] at e
  have := hA.1
  obtain ⟨b, hb⟩ := exists_isAction hG hL hA id (c ≫ fibreMap S hS.choose _) M
  exact hb.of_areNaturallyEquivalent hA
    (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
    (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
    ((hb.carries_heckeMap hG hL hA hx' hM).unique hA (h.map rfl hfst))

end SatakeTheory.ModuleFibre

end
