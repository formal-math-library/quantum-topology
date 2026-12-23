import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Lemmas.CategoryTheory.Triangulated.CompactEquivalences
import Canon.Lemmas.CategoryTheory.Triangulated.ResolutionTransport
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientProjection
import Canon.Lemmas.DerivedGeometry.SmoothPoints.Equivalence
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.SectionResolutions

/-!
# Resolutions on the zeros of a section

Coherent sheaves on a stack that is equivalent to the zeros of a section of an affine map between
smooth perfect Artin stacks have resolutions and coresolutions by compact sheaves.

## Main results

* `SatakeTheory.exists_tStructure_of_isEquivalence`: equivalent stacks have the same degrees.
* `SatakeTheory.exists_resolutions_of_zeroLocus`: resolutions.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick ZeroObject

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  isTriangulatedColours hasCoproductsColours commShiftToColours isTriangulated_toColours

variable {k : Type u} [Field k] [CharZero k]

section

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {T Y : Prestack k}

/-- **Pullback along an equivalence of stacks** respects degrees. -/
theorem exists_tStructure_of_isEquivalence {v : T ⟶ Y}
    (hv : InfinityCat.IsEquivalence (Hom.points v)) (hT : IsArtinStack T)
    {t : TStructure (StableHomotopy (isStableCategory_qcoh Y))}
    (ht : ∀ M, t.le 0 M ↔ M.as.as ∈ connectiveSheaves Y) :
    ∃ t' : TStructure (ColoursQCoh hm T),
      (∀ F, t'.le 0 ((toColours hm T).obj (hoObj F)) ↔ F ∈ connectiveSheaves T) ∧
      ∀ M n, (t'.le n ((pullbackColourMap hm v).obj ((toColours hm Y).obj M)) ↔ t.le n M) ∧
        (t'.ge n ((pullbackColourMap hm v).obj ((toColours hm Y).obj M)) ↔ t.ge n M) := by
  let p := pullbackColourMap hm v
  have : p.IsEquivalence := isEquivalence_pullbackColourMap hm _ hv
  let E := toColours hm Y ⋙ p
  obtain ⟨t', ht'⟩ := exists_tStructure_of_equivalence t E fun M n => ⟨(E.commShiftIso n).app M⟩
  refine ⟨t', fun F => ?_, ht'⟩
  obtain ⟨s, hs⟩ := exists_tStructure_colours (hm := hm) hT
  obtain ⟨-, hc⟩ := reflectsIsomorphisms_affinePushforward (isAffineMorphism_of_isEquivalence hv)
    p.asEquivalence.toAdjunction
  let M := E.objPreimage ((toColours hm T).obj (hoObj F))
  let i : E.obj M ≅ (toColours hm T).obj (hoObj F) := E.objObjPreimageIso _
  rw [← (t'.le 0).prop_iff_of_iso i, (ht' M 0).1, ht]
  constructor
  · intro h
    refine (hs F).1 ((s.le 0).prop_of_iso ((Tori.hoToColoursSquare hm v).app _ ≪≫ i)
      ((hs ((underlyingPullback v).app _ M.as.as)).2 fun y => ?_))
    exact (congrArg (fun T => ∀ a, ∀ n < (0 : ℤ),
        (T.obj a).toDGModule.HomologyVanishes n) (valueTuple_pullback v _ y)).mpr (h _)
  · intro h
    obtain ⟨F', hF', ⟨j⟩⟩ := hc F h
    exact (ht M).1 ((t.le 0).prop_of_iso ((toColours hm Y).preimageIso (j ≪≫ p.inv.mapIso i.symm ≪≫
      (p.asEquivalence.unitIso.app _).symm)) ((ht (hoObj F')).2 hF'))

end

omit [CharZero k] in
/-- An equivalence of stacks has an inverse. -/
theorem exists_inverse_of_isEquivalence {Y W : Prestack k} {e : Y ⟶ W}
    (he : InfinityCat.IsEquivalence (Hom.points e)) :
    ∃ v : W ⟶ Y, InfinityCat.IsEquivalence (Hom.points v) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations W.property
  obtain ⟨-, g, hg, h₁, h₂⟩ := he.isEquivalenceOver
    (leftFibrations.isCoCartesianFibration Y.property)
    (leftFibrations.isCoCartesianFibration W.property) (Hom.points_proj e)
  exact ⟨ObjectProperty.homMk (Over.homMk g hg), ‹_›, ‹_›, Hom.points e,
    h₂.areNaturallyEquivalent.symm, h₁.areNaturallyEquivalent.symm⟩

/-- **Resolutions on the zeros of a section** of an affine map between smooth perfect stacks. -/
theorem exists_resolutions_of_zeroLocus {Y Z U V : Prestack k} {f : V ⟶ Z} {z : Z ⟶ V} {s : U ⟶ V}
    (h : ∀ W, W = Z ∨ W = U ∨ W = V → IsPerfectArtinStack W ∧ IsSmoothStack W) (hz : z ≫ f = 𝟙 Z)
    (hf : IsAffineMorphism (Hom.points f)) {e : Y ⟶ fibreProduct z s}
    (he : InfinityCat.IsEquivalence (Hom.points e))
    {t : TStructure (StableHomotopy (isStableCategory_qcoh Y))}
    (ht : ∀ M, t.le 0 M ↔ M.as.as ∈ connectiveSheaves Y) :
    ∃ R : ObjectProperty (StableHomotopy (isStableCategory_qcoh Y)),
      (∀ M, (∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (a),
        ((valueTuple Y M.as.as y.1).obj a).toDGModule.IsCoherent) → R M) ∧
      HasResolutions t (fun P => factorsFiniteSums.{u} _ P ∧ t.le 0 P) R ∧
      ∀ M, R M → ∃ b, ∀ n, t.ge n M →
        HasCoresolutions t (fun P => factorsFiniteSums.{u} _ P ∧
          ∀ N, t.le (-1) N → ∀ f : P ⟶ N, f = 0) b M := by
  obtain ⟨hZ, hZs⟩ := h Z (.inl rfl)
  obtain ⟨hU, hUs⟩ := h U (.inr (.inl rfl))
  obtain ⟨hV, hVs⟩ := h V (.inr (.inr rfl))
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨hS, hSs⟩ := isPerfectArtinStack_pathReplacement s hU hUs
  obtain ⟨w, hw⟩ := exists_isEquivalence_strictPullback z s
  let T := strictPullback (pathReplacement.proj s) (pathReplacement.proj z)
    (pathReplacement.leftFibrations_points z)
  have hT : IsPerfectArtinStack T := isPerfectArtinStack_of_equivalence w hw
    (fibreProduct.isPerfectArtinStack hm z s hZ hU hV)
  obtain ⟨v, hv⟩ := exists_inverse_of_isEquivalence (e := e ≫ w) (he.comp hw)
  obtain ⟨t', ht', hE⟩ := exists_tStructure_of_isEquivalence (hm := hm) hv hT.1 ht
  obtain ⟨R, hR, hRc, hres, hcores⟩ := exists_resolutions_of_isPullback (hm := hm) hz hf hZ hZs hV
    hVs hT hS hSs (pathReplacement.leftFibrations_points s) (strictPullback.condition _ _ _).symm
    (strictPullback.isPullback_points _ _ _).flip ht'
  let p := pullbackColourMap hm v
  have : p.IsEquivalence := isEquivalence_pullbackColourMap hm _ hv
  let E := toColours hm Y ⋙ p
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Y)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have hE' := factorsFiniteSums_obj_iff E
  refine ⟨R.inverseImage E, fun M hM => ?_, ?_, fun M hM => ?_⟩
  · let j : (toColours hm T).obj (hoObj ((underlyingPullback v).app _ M.as.as)) ≅ E.obj M :=
      (Tori.hoToColoursSquare hm v).app _
    refine R.prop_of_iso j (hRc _ fun y => ?_)
    exact (congrArg (fun T => ∀ a, (T.obj a).toDGModule.IsCoherent)
      (valueTuple_pullback v M.as.as y.1)).mpr
        (hM ⟨_, range_smoothPoints_dgPointsMap_le v hv _ ⟨y, rfl⟩⟩)
  · have : ObjectProperty.IsClosedUnderIsomorphisms
        fun P => factorsFiniteSums.{u} (ColoursQCoh hm T) P ∧ t'.le 0 P :=
      inferInstanceAs (factorsFiniteSums.{u} _ ⊓ t'.le 0).IsClosedUnderIsomorphisms
    have h := HasResolutions.of_equivalence E (fun M n => (hE M n).1) hres
    refine fun M n hM hn => ?_
    obtain ⟨P, M', f, g, d, ⟨hP, hP'⟩, h⟩ := h hM hn
    exact ⟨P, M', f, g, d, ⟨(hE' P).1 hP, (hE P 0).1.1 hP'⟩, h⟩
  · obtain ⟨b, hb⟩ := hcores _ hM
    refine ⟨b, fun n hn => ?_⟩
    have : ObjectProperty.IsClosedUnderIsomorphisms fun P =>
        factorsFiniteSums.{u} (ColoursQCoh hm T) P ∧ ∀ N, t'.le (-1) N → ∀ f : P ⟶ N, f = 0 :=
      ⟨fun i h => ⟨(factorsFiniteSums.{u} _).prop_of_iso i h.1, fun N hN f =>
        (Preadditive.IsIso.comp_left_eq_zero i.hom f).1 (h.2 N hN _)⟩⟩
    refine (congrArg (HasCoresolutions t · b M) (funext fun P => propext (and_congr (hE' P)
      ⟨fun h N hN f => E.map_injective ((h _ ((hE N _).1.2 hN) _).trans (E.map_zero _ _).symm),
        fun h N hN f => ?_⟩))).mp
        (HasCoresolutions.of_equivalence E (fun M n => (hE M n).2) (hb n ((hE M n).2.2 hn)))
    let j := E.objObjPreimageIso N
    have h₀ := h _ ((hE _ _).1.1 ((t'.le _).prop_of_iso j.symm hN)) (E.preimage (f ≫ j.inv))
    exact (Preadditive.IsIso.comp_right_eq_zero f j.inv).1
      ((E.map_preimage _).symm.trans ((congrArg E.map h₀).trans (E.map_zero _ _)))

end SatakeTheory

end
