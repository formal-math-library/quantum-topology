import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.HomotopyProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SpreadAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.CompactDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.Proofs.RanPresentable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.Proofs.StrataBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.TruncationPieces
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.SchemeCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AdjointableFamilies

/-!
# Sheaves over the Ran space and their truncations to single degrees

Let `B` be the classifying stack of a connected reductive group and let `X` be a smooth proper
curve.  Suppose that the sheaves on `B_{X^n}` carry t-structures whose connective sheaves are
connective on the strata, and that the sheaves on `B_Ran` carry a t-structure whose two halves are
read on the powers of `X`.  A triangulated property closed under countable products and coproducts
then holds for a sheaf on `B_Ran` as soon as it holds for its truncations to single degrees.

## Main results

* `SatakeTheory.CoarseFunctor.prop_of_truncGELE_ranSpread`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.Tori
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack LanglandsTheory.RanTuples

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B))

include hη hH hL

/-- **A property of sheaves over the Ran space** that is triangulated and closed under countable
products and coproducts holds for a sheaf if it holds for its truncations to single degrees. -/
theorem prop_of_truncGELE_ranSpread
    {t : ∀ n : ℕ, TStructure (StableHomotopy
      (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} n))))}
    (ht : ∀ n (Z : qcohHo.obj (op (spreadPrestack X B (Labels.{u} n)))), (t n).le 0 Z →
      ∀ (K : Type u) [Finite K] (f : Labels.{u} n → K), Function.Surjective f → connectiveHo _
        ((sheafPullback (distinctSpreadInclusion X B K ≫ spreadDiagonal X B f)).obj Z))
    (htc : ∀ n, ((t n).ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ)))
    (hts : ∀ n Z, (∀ d, (t n).ge d Z) → IsZero Z)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (ranSpread X B)))}
    (hT : ∀ d M, (T.le d M ↔ ∀ n, (t n).le d ((StableHomotopy.map (isStableCategory_qcoh _)
        (isStableCategory_qcoh _)
          (underlyingPullback (spreadRange X B (Labels.{u} n)))).obj M)) ∧
      (T.ge d M ↔ ∀ n, (t n).ge d ((StableHomotopy.map (isStableCategory_qcoh _)
        (isStableCategory_qcoh _)
          (underlyingPullback (spreadRange X B (Labels.{u} n)))).obj M)))
    (P : ObjectProperty (StableHomotopy (isStableCategory_qcoh (ranSpread X B)))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderLimitsOfShape (Discrete (ULift.{u} ℕ))]
    [P.IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ))]
    {M : StableHomotopy (isStableCategory_qcoh (ranSpread X B))}
    (hM : ∀ n, P ((T.truncGELE n n).obj M)) : P M := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hC := isStableCategory_qcoh (ranSpread X B)
  have hE (n : ℕ) := isStableCategory_qcoh (spreadPrestack X B (Labels.{u} n))
  let i (n : ℕ) := underlyingPullback (spreadRange X B (Labels.{u} n))
  have hi (n : ℕ) : SSet.PreservesSmallColimits.{u} (i n) :=
    preservesSmallColimits_underlyingPullback_field _
  let R (n : ℕ) : StableHomotopy hC ⥤ StableHomotopy (hE n) := StableHomotopy.map hC (hE n) (i n)
  have hadj (n : ℕ) : ∃ L : StableHomotopy (hE n) ⥤ StableHomotopy hC, Nonempty (L ⊣ R n) := by
    have h : IsUniversallyLeftAdjointable (spreadRange X B (Labels.{u} n)) :=
      (SubsetFamily.isAdjointable_tuples X (Labels.{u} n)).of_isPullback
        ((isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp
          (Prestack.Hom.points_proj _) ((functorDeRham k).obj _).property)
        (isPullback_spreadRange_tuples X B (Labels.{u} n)).flip
    obtain ⟨L, ⟨adj⟩⟩ := h.exists_adjunction_underlyingPullback (hE n).quasicategory
      hC.quasicategory
    exact ⟨StableHomotopy.map (hE n) hC L.hom, ⟨adj.homotopyCategoryAdjunction⟩⟩
  choose L adj using hadj
  have adj (n) := (adj n).some
  choose _ _ using fun n => FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u} (hC := hC)
    (hD := hE n) (hi n)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u} (hC := hC) (isCocomplete_qcoh _)
  have hcE (n : ℕ) : HasCoproducts.{u} (StableHomotopy (hE n)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u} (hC := hE n) (isCocomplete_qcoh _)
  have hcR (n : ℕ) : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (R n) :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u} (hC := hC) (hD := hE n)
      (isCocomplete_qcoh _) (hi n)
  have : HasProducts.{u} (StableHomotopy hC) := by
    obtain ⟨_, h⟩ := isPresentable_qcoh_ranSpread X B fun n =>
      have := (hE n).quasicategory
      have : Quasicategory ((spreadSheaves X B).obj (ULift.up ⟨Labels.{u} n⟩)) := this
      ⟨this, isPresentable_spreadSheaves X hη hH (ULift.up ⟨Labels.{u} n⟩)⟩
    exact hasProducts_hoFunctor (C := (QCoh (ranSpread X B) : SSet.{u + 1})) h.hasSmallLimits
  -- maps from the generators are maps to the restrictions
  have hom_eq_zero {n : ℕ} {x : StableHomotopy (hE n)} {Z : StableHomotopy hC}
      (h : ∀ f : x ⟶ (R n).obj Z, f = 0) (f : (L n).obj x ⟶ Z) : f = 0 :=
    ((adj n).homEquiv x Z).injective ((h _).trans (h _).symm)
  refine prop_of_truncGELE.{u} T P
    (G := fun p : Σ n, {x : StableHomotopy (hE n) // factorsFiniteSums.{u} _ x} =>
      (L p.1).obj p.2.1) (fun Z hZ => ?_) (fun ⟨n, x, hx⟩ => ?_)
    (fun p => factorsFiniteSums_obj (adj p.1) p.2.2) (fun ⟨n, x, hx⟩ => ?_) hM
  · have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    have hz (n : ℕ) : IsZero ((R n).obj Z) := by
      obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X (Labels.{u} n)
      refine isZero_of_isCardinalCompact_spread hη hH hL hq fun x hx => ?_
      let p : Σ n, {x : StableHomotopy (hE n) // factorsFiniteSums.{u} _ x} :=
        ⟨n, hoObj x, (StableHomotopy.isCardinalCompact_iff (isCocomplete_qcoh _) x).1 hx⟩
      let e : ((L n).obj p.2.1)⟦(0 : ℤ)⟧ ≅ (L n).obj p.2.1 := (shiftFunctorZero _ ℤ).app _
      have h : Subsingleton ((L n).obj p.2.1 ⟶ Z) :=
        ⟨fun f g => (cancel_epi e.hom).1 ((hZ p 0 _).trans (hZ p 0 _).symm)⟩
      exact ((adj n).homEquiv _ _).symm.subsingleton
    have : T.IsLE Z 0 := ⟨(hT 0 Z).1.2 fun n => ((t n).isLE_of_isZero (hz n) 0).le⟩
    have : T.IsGE Z 1 := ⟨(hT 1 Z).2.2 fun n => ((t n).isGE_of_isZero (hz n) 1).ge⟩
    exact T.isZero Z 0 1
  · obtain ⟨a, ha⟩ := exists_forall_isLE_hom_eq_zero (ht n) hx
    exact ⟨a, fun Z hZ => hom_eq_zero (ha _ ⟨(hT a Z).1.1 hZ.le n⟩)⟩
  · have := htc n
    obtain ⟨a, ha⟩ := exists_forall_isGE_hom_eq_zero.{u} (t n) (hts n) hx
    exact ⟨a, fun Z hZ => hom_eq_zero (ha _ ⟨(hT a Z).2.1 hZ.ge n⟩)⟩

end SatakeTheory.CoarseFunctor

end
