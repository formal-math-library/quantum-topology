import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.RanColimits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.VacuumSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.KilledColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.OrbitSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.RightAdjoints

/-!
# Sheaves on framed bundles killed by crystals

A compact crystal on a product of de Rham curves that has no maps to constant crystals gives a sheaf
on framed bundles.  There are no maps from this sheaf to the sheaves of half-twisted crystals: they
are acted on by colours, and such a crystal acts by zero.

## Main results

* `SatakeTheory.CoarseFunctor.isZero_ihom_framedColours`: the internal hom vanishes.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  HopfAlgebra DerivedGeometry.Prestack SatakeTheory.Tori SatakeTheory.ModuleFibre
  LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [CommRing G]
  [HopfAlgebra k G] [Algebra.FiniteType k G] [ConnectedSpace (PrimeSpectrum G)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : (Prestack.algebraPoints X).sections) {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k G Λ}
  {Pd : HopfAlgebra.BorelTorus k H (Module.Dual ℤ Λ)} {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj}
  {S : representationFamily X B ⟶ (automorphicFamily k G X : SSet.{u + 1})}
  {L : StackLine (bunStack X (hopfGroup k G))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {t : newColours (representationFamily.proj X B) ⟶ representationFamily X B}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}

/-- There are no maps from the sheaf of a compact crystal without maps to constant ones to the
sheaves of half-twisted crystals. -/
theorem isZero_ihom_framedColours (hG : HopfAlgebra.IsReductive k G)
    (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η) (hS : IsSatakeMap P Pd η S)
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0 A)
    {ht : t ≫ representationFamily.proj X B =
      pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast}
    (ht' : IsTransportOf (representationFamily.proj X B) LabelledOperator.coloursIso.hom
      (pullback.snd _ _) (pullback.fst _ _) t)
    (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X B)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
    {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X B)} (hμ : Y.HasColourSections ht i μ)
    (hdet : IsDetLine L)
    [MonoidalClosed (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x))))]
    {m : ℕ} {K : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))}
    (hK : ∀ V, Subsingleton (K ⟶ (hoPull (toPoint (tuplesDeRham X _))).obj V))
    (hK' : factorsFiniteSums.{u} _ K) (F : HoHalfTwisted L) :
    IsZero ((ihom ((framedColours _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H))) (Labels.{u} m)).obj
        ((hoPull (spreadProj X B (Labels.{u} m))).obj K))).obj
      ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
        hoPull (framedToRan x η)).obj F)) := by
  obtain ⟨hL, hC⟩ := leftFibrations_chains (X := X) hG
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hB := isPerfectArtinStack_localSystems (X := X) hH hη
  have hone {s : ℕ} (e : Fin (0 + 1) → Fin s)
      {O : (QCoh (spreadPrestack X B (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
      (N) := isAction_of_sheafClass_eq_one (hC L χ hχ) hL hG hS hF e N hO
  have hμ' := preservesSmallColimits_of_colourSections hG hH hη hB hS.1 hS.2.1 hi hA Y
    (fun e _ hO N => hone e hO N) ht ht' hμ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ (hC L χ hχ) hL hF hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ (hC L χ hχ) hL hF)
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hC L χ hχ) (L := L) hL hF m
  obtain ⟨T, τ, hT, hτ⟩ := exists_colourIntegral hG hb
  choose R adj using fun C => exists_rightAdjoint_map₂_obj hG hdet (isStableCategory_qcoh _) hT C
  obtain ⟨θ, -⟩ := exists_tupleArrows (isCoCartesianFamily_moduleFamilyProj k) ht ht' hS.2.1 hU hi Y
    hμ hb hτ (fun C => (adj C).some) hG fun n : ℕ => Option (ULift.{u} (Fin (n + 1)))
  exact isZero_ihom_of_crystal hG hS.2.1 hone hb hτ hK hH hη hB hμ' (adj _).some (θ _) hK' F

end SatakeTheory.CoarseFunctor
