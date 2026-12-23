import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws

/-!
# Crystals at a point of the curve and Hecke actions

Exterior products with a skyscraper crystal at a point of the curve embed the half-twisted crystals
on the stack of bundles into those on its product with the curve.  Hecke actions at the point become
those over the curve.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_skyscraper_action_iso`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  SatakeTheory.CoarseFunctor SSet
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}

/-- **Hecke actions at a point** become those over the curve after the exterior product with the
skyscraper crystal `N`. -/
theorem nonempty_skyscraper_action_iso (hH : HopfAlgebra.IsReductive k H)
    (hb : IsColourValue hS.1 hG b)
    (hz : deRhamMap (withConstant x (squareRootGerbe L)) ≫ Tori.tuplePart (squareRootGerbe L) _ =
      toPoint _ ≫ z) {T₀} (hT₀ : (qcohMonoidal hm
        ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham).IsTensorProduct T₀)
    {N : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    {θ : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj ((hoToColours hm _).obj (hoObj N))}
    (hθ : (pullbackColourMap hm z).IsUniversalArrowTo θ)
    {e : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (he : e ≫ (halfTwistedProd L _).ι = lift (halfTwistedProd L _).ι (SSet.const
      ((underlyingPullback (Tori.tuplePart (squareRootGerbe L) _)).app _ N)) ≫ T₀)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    {a : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha : IsSheafAction hS.1 hG O a) :
    let I := hoHalfTwistedFst L _ ⋙ StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwistedProd L _) e
    Nonempty (hoActionAtPoint b x O ⋙ I ≅ I ⋙ StableHomotopy.map _ _ a) := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨_, _, ⟨i⟩⟩ := full_faithful_skyscraper L hz hT₀ hθ he
  obtain ⟨O₁, h⟩ := exists_sheafClass_eq
    (pullbackClass (spreadProj X BG _) (sheafClass N) * sheafClass O)
  obtain ⟨i₁⟩ := hb.nonempty_iso_action_tensor hH hS.2.1 hT₀ he h ha
  obtain ⟨i₂⟩ := hb.nonempty_iso_tensor_action hH hS.2.1 hT₀ he h ha
    fun e _ hO N => isAction_of_sheafClass_eq_one hG hL hH hS hA e N hO
  have hC := isStableCategory_halfTwisted L
  have hD := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0))
  obtain ⟨i₃⟩ := StableHomotopy.nonempty_iso (hC := hC) (hD := hD)
    (hb.areNaturallyEquivalent_action hL hA ha)
  exact ⟨Functor.isoWhiskerRight (eqToIso (StableHomotopy.map_comp (hD := hD) _ _)) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫ Functor.isoWhiskerRight
      (i₃ ≪≫ eqToIso (StableHomotopy.map_comp (hD := hD) _ a)) _ ≪≫ i₁.symm ≪≫ i₂⟩

end SatakeTheory.MainEquivalence

end
