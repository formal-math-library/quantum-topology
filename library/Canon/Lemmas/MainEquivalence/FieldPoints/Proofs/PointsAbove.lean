import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoverPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Points over fields above the support of a sheaf

A prestack with a sheaf that is not zero has a point over a field. So let `N` be the direct image of
a sheaf from the spectrum of a point of a prestack with affine diagonal. If the inverse image of `N`
is not zero, a point over a field lies above that point.

## Main results

* `SatakeTheory.MainEquivalence.isZero_hoPull_obj`: base change along affine maps.
* `SatakeTheory.MainEquivalence.exists_fieldPoint_of_not_isZero`: the points.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open Limits SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasZeroObjectColours

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- A prestack with a sheaf that is not zero has a point over a field. -/
theorem exists_fieldPoint_of_sheaf {M : StableHomotopy (isStableCategory_qcoh Z)}
    (hM : ¬ IsZero M) : ∃ x : DiscretePoint Z.proj, IsField x.R := by
  obtain ⟨y, hy⟩ : ∃ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) := by
    by_contra! h
    let : Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
      hoPreadditive (isStableCategory_qcoh Z)
    let (i : Empty) : Preadditive (hoFunctor.obj (underlying (modProj
      ((dgPoints.algebra Z).app _ (i.elim))) : SSet.{u + 1})) := i.elim
    exact hM (isZero_of_isZero_evaluation (κ := Empty) (y := Empty.elim)
      (isEquivalence_toAnimated k) nofun (fun x hx ↦ (h x hx).elim) M nofun)
  obtain ⟨z, hz, -⟩ := exists_edge_discretePoint Z.2 y (𝟙 _)
  exact ⟨⟨z, _, hz⟩, hy⟩

/-- The inverse image of a direct image along an affine map vanishes if that on the fibre product
does. -/
theorem isZero_hoPull_obj {P Q : Prestack k} {p : P ⟶ Y} (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p)) {q : Z ⟶ Y} {a : Q ⟶ P} {p' : Q ⟶ Z} (w : a ≫ p = p' ≫ q)
    (hsq : IsPullback (Hom.points a) (Hom.points p') (Hom.points p) (Hom.points q))
    {G : StableHomotopy (isStableCategory_qcoh P) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    (adj : hoPull p ⊣ G) {M : StableHomotopy (isStableCategory_qcoh P)}
    (hM : IsZero ((hoPull a).obj M)) : IsZero ((hoPull q).obj (G.obj M)) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨e, -, -, he⟩ := exists_baseChangeSquare hm p hp ha q w hsq
  have hp' : leftFibrations (Hom.points p') :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) hsq hp
  have ha' : IsAffineMorphism (Hom.points p') := ha.of_isPullback_over hp Y.property
    (by rw [Hom.points_proj q]; exact Z.property) hsq
  obtain ⟨Γ, adjΓ, -⟩ := exists_affineProjection hm p' hp' ha'
  let tP := toColours hm P
  let tY := toColours hm Y
  let adjP : pullbackColourMap hm p ⊣ tP.inv ⋙ G ⋙ tY :=
    (tY.asEquivalence.symm.toAdjunction.comp (adj.comp tP.asEquivalence.toAdjunction)).ofNatIsoLeft
      (Functor.isoWhiskerLeft tY.inv (toColoursPull hm p) ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight tY.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)
  have hi := he adjP adjΓ (tP.obj M)
  have := adjΓ.isRightAdjoint
  have h₁ : IsZero (Γ.obj ((pullbackColourMap hm a).obj (tP.obj M))) :=
    Γ.map_isZero (((toColours hm Q).map_isZero hM).of_iso ((toColoursPull hm a).symm.app M))
  refine .of_full_of_faithful_of_isZero (toColours hm Z) _ (.of_iso h₁ ?_)
  exact (toColoursPull hm q).app _ ≪≫ (pullbackColourMap hm q).mapIso
    (tY.mapIso (G.mapIso (tP.asEquivalence.unitIso.app M))) ≪≫
      @asIso _ _ _ _ _ hi

/-- A point over a field lies above the support of the inverse image of a direct image. -/
theorem exists_fieldPoint_of_not_isZero (hY : HasAffineDiagonal Y.proj) (q : Z ⟶ Y)
    {z : Y.points _⦋0⦌} {N : StableHomotopy (isStableCategory_qcoh Y)} (hN : pointImages Y z N)
    (h : ¬ IsZero ((hoPull q).obj N)) :
    ∃ (K : CommAlgCat.{u} k) (ζ : Z.points _⦋0⦌), IsField K ∧
      Z.proj.app _ ζ = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ K) ∧ Nonempty (SSet.Edge z ((Hom.points q).app _ ζ)) := by
  obtain ⟨G, adj, M, ⟨i⟩⟩ := hN
  let p := pointSlice.toBase Y z
  have hp := pointSlice.leftFibrations_points Y z
  have ha : IsAffineMorphism (Hom.points p) :=
    isAffineMorphism_forget_points (isEquivalence_toAnimated k) hY z
  have hsq := (strictPullback.isPullback_points q p hp).flip
  obtain ⟨x, hx⟩ := exists_fieldPoint_of_sheaf fun h₀ ↦ h <|
    (isZero_hoPull_obj hp ha (strictPullback.condition q p hp).symm hsq adj h₀).of_iso
      ((hoPull q).mapIso i)
  have hz : IsStronglyInitial (pointSlice.identityPoint Y z) :=
    HomInitial.isStronglyInitial_identity z
  obtain ⟨ε⟩ := hz.nonempty_edge ((Hom.points (strictPullback.snd q p hp)).app _ x.pt)
  let ζ := x.map (Hom.points (strictPullback.fst q p hp)) (Hom.points_proj _)
  exact ⟨ζ.R, ζ.pt, hx, ζ.over, ⟨(ε.map (Hom.points p)).ofEq (pointSlice.toBase_identityPoint Y z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hsq.w _) x.pt)⟩⟩

end SatakeTheory.MainEquivalence

end
