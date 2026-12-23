import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.AffineBound
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.AffineSheaves

/-!
# Bounded sheaves on Artin stacks

A sheaf on an Artin stack is bounded if connective sheaves have only zero maps to it after enough
suspensions.  Then its values at smooth points are bounded, so pullback to the affine over a smooth
point followed by pushforward keeps bounded sheaves bounded.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.5.

## Main definitions and results

* `SatakeTheory.boundedSheaves`
* `SatakeTheory.boundedSheaves_pushforward`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne ZeroObject
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.DerivedFoundations (exists_isShift)

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours hasShiftColours hasZeroObjectColours additiveShiftColours
  pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap isTriangulatedColours
  hasCoproductsColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (Y : Prestack k)

/-- The sheaves to which suspensions of high order of connective sheaves have only zero maps. -/
def boundedSheaves : ObjectProperty (ColoursQCoh hm Y) := fun N =>
  ∃ b : ℤ, ∀ n, b < n → ∀ F ∈ connectiveSheaves Y,
    ∀ f : ((hoToColours hm Y).obj (hoObj F))⟦n⟧ ⟶ N, f = 0

instance : (boundedSheaves hm Y).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, 0, fun _ _ _ _ _ => (isZero_zero _).eq_of_tgt _ _⟩
  isStableUnderShiftBy m := ⟨fun N ⟨b, hb⟩ =>
    ⟨b + m, fun n hn F hF => eq_zero_of_shift (hb (n - m) (by lia) F hF)⟩⟩
  ext₂' T hT := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ObjectProperty.le_isoClosure _ _ ⟨max a b, fun n hn F hF f => ?_⟩
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ hT f (hb n (by lia) F hF _)
    exact (congrArg (· ≫ _) (ha n (by lia) F hF g)).trans zero_comp

instance : (boundedSheaves hm Y).IsClosedUnderIsomorphisms where
  of_iso e h := h.imp fun _ hb n hn F hF _ =>
    (cancel_mono e.inv).1 ((hb n hn F hF _).trans zero_comp.symm)

variable {hm Y}

omit [Quasicategory (DGAlgebra k)] in
/-- **The t-structure of an Artin stack** is read at smooth points. -/
theorem isTStructure_smoothPoints (hY : IsArtinStack Y) :
    IsTStructure (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y)
      {F | ∀ w, IsSmoothPoint Y ((dgPoints.point Y).app _ w) → ∀ a, ∀ n : ℤ, 0 < n →
        ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n} := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨P, Q, hPQ, hP⟩ := exists_isTStructure_eq_atlas hT
    (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack Y hY)
  obtain ⟨-, -, ι, -, v, hv⟩ := hY
  obtain ⟨rfl, rfl⟩ := hP ι v hv
  rwa [← connectiveSheaves_eq_atlasConnective hv, atlasCoconnective_eq hT hv] at hPQ

/-- **Bounded sheaves** have bounded values at smooth points. -/
theorem exists_homologyVanishes_of_boundedSheaves (hY : IsArtinStack Y)
    {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : boundedSheaves hm Y ((hoToColours hm Y).obj (hoObj M))) :
    ∃ b : ℤ, ∀ w, IsSmoothPoint Y ((dgPoints.point Y).app _ w) → ∀ n, b < n → ∀ a,
      ((valueTuple Y M w).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨b, hb⟩ := h
  let E := hoToColours hm Y
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  obtain ⟨M', hM', hs⟩ := (DerivedFoundations.mem_coconnectiveUpTo_iff
    (isTStructure_smoothPoints hY) b M).2 fun x ⟨F, hF, hs⟩ => by
      obtain ⟨i⟩ := nonempty_shift_hoToColours_iso (hm := hm) hs
      have : Subsingleton (E.obj (hoObj x) ⟶ E.obj (hoObj M)) := ⟨fun f g =>
        (cancel_epi i.hom).1 ((hb _ (by lia) F hF _).trans (hb _ (by lia) F hF _).symm)⟩
      exact E.map_injective.subsingleton
  exact ⟨b, fun w hw n hn => (homologyVanishes_valueTuple_iff_of_isShift hs w n).2
    fun a => hM' w hw a _ (by lia)⟩

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The affine over a smooth point has a strongly initial dg point over this point. -/
theorem exists_dgPoint_smoothSlice [CharZero k] {y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y) :
    ∃ c : (dgPoints (pointSlice Y y) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c ∧
      IsSmoothPoint Y
        ((dgPoints.point Y).app _ ((dgPointsMap (pointSlice.toBase Y y)).app _ c)) := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have hi : IsStronglyInitial (pointSlice.identityPoint Y y) :=
    HomInitial.isStronglyInitial_identity y
  obtain ⟨c, hc⟩ := exists_isStronglyInitial_dgPoints_of_point hT ⟨_, hi⟩
  have hc' := (isEquivalence_dgPoints_fst hT _).isStronglyInitial_app hc
  obtain ⟨e⟩ := hi.nonempty_edge c.1.1
  exact ⟨c, hc, IsSmoothPoint.of_isInvertibleEdge
    ((congrArg (IsSmoothPoint Y) (pointSlice.toBase_identityPoint Y y)).mpr hy)
    (e.map (Hom.points (pointSlice.toBase Y y))) ((hi.isInvertibleEdge hc' e).map _)⟩

/-- **Pullback to the affine over a smooth point** followed by pushforward keeps bounded sheaves
bounded. -/
theorem boundedSheaves_pushforward (hY : IsArtinStack Y) {y : Y.points _⦋0⦌}
    (hy : IsSmoothPoint Y y) {T : ColoursQCoh hm (pointSlice Y y) ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm (pointSlice.toBase Y y) ⊣ T) {N : ColoursQCoh hm Y}
    (h : boundedSheaves hm Y N) :
    boundedSheaves hm Y (T.obj ((pullbackColourMap hm (pointSlice.toBase Y y)).obj N)) := by
  obtain ⟨c, hc, hcy⟩ := exists_dgPoint_smoothSlice hy
  let E := hoToColours hm Y
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  let L := pullbackColourMap hm (pointSlice.toBase Y y)
  let M : (QCoh Y : SSet.{u + 1}) _⦋0⦌ := (E.objPreimage N).as.as
  let e : E.obj (hoObj M) ≅ N := E.objObjPreimageIso N
  obtain ⟨b, hb⟩ := exists_homologyVanishes_of_boundedSheaves hY
    ((boundedSheaves hm Y).prop_of_iso e.symm h)
  refine ⟨b, fun n hn F hF f => (adj.homEquiv _ _).symm.injective ?_⟩
  have key (g : L.obj ((E.obj (hoObj F))⟦n⟧) ⟶ L.obj N) : g = 0 :=
    hom_eq_zero_of_unit_shift hc (l := n)
      (fun m hm f => (cancel_mono ((L.commShiftIso n).hom.app (E.obj (hoObj F)))).1
        ((eq_zero_of_shift ((forall_unit_shift_hom_pullback_eq_zero_iff hc _).2 fun a =>
          hF _ a _ (by lia)) _).trans zero_comp.symm))
      (fun m hm f => (cancel_mono (L.map e.inv)).1
        (((forall_unit_shift_hom_pullback_eq_zero_iff hc _).2 (hb _ hcy m (by lia)) _).trans
          zero_comp.symm)) g
  exact (key _).trans (key _).symm

end SatakeTheory

end
