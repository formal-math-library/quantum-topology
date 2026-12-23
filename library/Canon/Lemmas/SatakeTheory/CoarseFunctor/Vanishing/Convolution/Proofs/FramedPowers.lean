import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionRestriction
import Canon.Lemmas.CategoryTheory.Monoidal.UnitCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.PerfectCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.Coordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.IsolatedDetection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.IsolatedSplit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.RestrictedSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.SymExact

/-!
# Symmetric powers of extensions of framed sheaves

Let `x` be a point of a proper curve.  The unit for the convolution of sheaves on the framed
prestack of all finite subsets that contain `x` is supported at `{x}`.  If a map from the unit
splits there, then its products with all sheaves split near the subsets in which `x` is isolated.
So the sheaves with sections detect zero, and the triangles of symmetric powers exist.  Coordinates
of a pushforward split if there are dual functionals on the fibre at `{x}`.

## Main results

* `SatakeTheory.CoarseFunctor.FramedConvolution.isZero_of_hasSection`: detection of zero.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Pretriangulated Opposite
  Simplicial AlgebraicGeometry SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne CategoryTheory.Triangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

namespace FramedConvolution

open FramedFamily

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  isTriangulatedColours hasCoproductsColours Tori.preservesCoproducts_pullbackColourMap
  commShiftToColours isTriangulated_toColours Hom.monoid Hom.commMonoid

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {x : (algebraPoints X).sections} {W E : Prestack k} {e : E ⟶ W}
  {he : leftFibrations (Prestack.Hom.points e)}

variable [IsProper X.hom]

/-- Convolution products with a map that splits near the subsets in which `x` is isolated split
there. -/
theorem isSplitMono_whiskerRight_isolated
    {C C' : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
    (φ : C ⟶ C') [IsSplitMono
      (((framedPullbacks hm e he).map (isolated x).toAll).map ((toColours hm _).map φ))]
    (Y : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))) :
    IsSplitMono
      (((framedPullbacks hm e he).map (isolated x).toAll).map ((toColours hm _).map (φ ▷ Y))) :=
  isSplitMono_map_whiskerRight (F := framedPullbacks hm e he) (U := all x) (toColours hm _)
    ((isStrict_colourPullbacks hm).along (framedSpreads x e he))
    (by rw [Category.comp_id, Category.comp_id]; rfl) (isolatedUnion_toAll x)
    (isUniversalArrowTo_framedPullbacks (isPullback_isolatedUnion x) rfl
      (.toKind ((isAdjointable_all x).union (isAdjointable_all x)) _) rfl) φ Y

include hm in
variable (he) in
/-- A sheaf vanishes if its pullbacks to affine schemes near the subsets in which `x` is isolated
vanish. -/
theorem isZero_of_isolated_spec {K : qcohHo.obj (op ((framedSpreads x e he).obj (all x)))}
    (h : ∀ (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
      (y : Prestack.Spec A ⟶ (framedSpreads x e he).obj (isolated x)),
        IsZero ((sheafPullback (y ≫ (framedSpreads x e he).map (isolated x).toAll)).obj K)) :
    IsZero K := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := exists_triangulated_qcohHo (k := k)
  refine isZero_of_isolated e he ?_
  let M := (sheafPullback ((framedSpreads x e he).map (isolated x).toAll)).obj K
  suffices IsIso (0 : M ⟶ M) by
    rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : M ⟶ M), zero_comp]
  refine Prestack.isIso_of_forall_pullback_spec hm 0 fun R t => ?_
  have hz := h R t
  rw [sheafPullback_comp] at hz
  exact isIso_of_source_target_iso_zero _ hz.isoZero hz.isoZero

variable (hD : HasCompactGenerators.{u}
    (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))))
  {C C' : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
  {φ : 𝟙_ _ ⟶ C} (hφ : IsSplitMono
    (HasPush.unitArrow (framedPullbacks hm e he) (toColours hm _) ≫
      ((framedPullbacks hm e he).map 1).map ((toColours hm _).map φ)))

include hD

include hφ in
/-- **The sheaves with sections** for a map from the unit that splits at `{x}` detect zero. -/
theorem isZero_of_hasSection
    {K : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
    (hK : ∀ Y, HasSection φ Y → ∀ f : K ⟶ Y, f = 0) : IsZero K := by
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh ((framedSpreads x e he).obj (all x))) (isCocomplete_qcoh _)
  let P := framedSpreads x e he
  let j : P.obj (isolated x) ⟶ P.obj (all x) := P.map (isolated x).toAll
  let F (a : Σ A, (Prestack.Spec A ⟶ P.obj (isolated x))) :=
    toColours hm _ ⋙ pullbackColourMap hm (a.2 ≫ j)
  have hF (a) : (F a).IsLeftAdjoint := by
    have := hD.1
    have := locallySmallColours hm (isPerfectArtinStack_spec a.1)
    obtain ⟨_, G, hG, hdet⟩ := hD.2
    exact isLeftAdjoint_of_compact_generators G hG hdet
  have : IsSplitMono (((framedPullbacks hm e he).map (isolated x).toAll).map
      ((toColours hm _).map φ)) :=
    isSplitMono_isolated (HasPush.isUniversalArrowTo_unitArrow (F := framedPullbacks hm e he)) hφ
  refine isZero_of_isSplitMono F (fun K hK => ?_) (fun a Y => ?_) hK
  · exact isZero_of_isolated_spec (hm := hm) he fun A y => .of_full_of_faithful_of_isZero
      (toColours hm _) _ ((hK ⟨A, y⟩).of_iso ((toColoursPull hm _).app K))
  · have : IsSplitMono ((pullbackColourMap hm j).map ((toColours hm _).map (φ ▷ Y))) :=
      isSplitMono_whiskerRight_isolated φ Y
    exact .map_of_iso (pullbackColourMapComp hm a.2 j)
      (inferInstanceAs (IsSplitMono ((pullbackColourMap hm a.2).map _)))

variable [MonoidalClosed
    (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x))))]

end FramedConvolution

end SatakeTheory.CoarseFunctor

end
