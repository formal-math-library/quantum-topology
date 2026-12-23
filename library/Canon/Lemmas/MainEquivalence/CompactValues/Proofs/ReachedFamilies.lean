import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.AffineDiagonalPoints
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FlatNeighbours
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StructureSheafImages
import Canon.Lemmas.MainEquivalence.CompactValues.ReachedObjects
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointAdjoint

/-!
# Objects reached from a flat neighbour

Let `σ : T ⟶ Y` and `r : V ⟶ Y` be affine families over a perfect stack.  If a point of `Y` is flat
over `r` and has a retraction to `σ`, then `V` is a flat neighbour of `T`: the direct image of the
structure sheaf of `T` is reached if that of `V` is.

## Main results

* `SatakeTheory.MainEquivalence.isAffineMorphism_of_isArtinStack`: maps from affine prestacks.
* `SatakeTheory.MainEquivalence.reachedObjects_of_isFlatMap`: families with a flat neighbour.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  CommDGAlgCat Pretriangulated Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {T V Y : Prestack k} {σ : T ⟶ Y}
  {x : (dgPoints T : SSet.{u + 1}) _⦋0⦌} {A B C : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Maps from affine prestacks to Artin stacks are affine. -/
theorem isAffineMorphism_of_isArtinStack (hV : IsArtinStack V) (f : T ⟶ V)
    (hx : IsStronglyInitial x) : IsAffineMorphism (Hom.points f) :=
  have hT := isEquivalence_toAnimated k
  (LanglandsSpectral.isAffineMorphism_pathReplacement_iff f).1
    (isAffineMorphism_pathReplacement_proj f hT hV.2.1
      ((exists_isStronglyInitial_iff_of_isEquivalence (isEquivalence_dgPoints_fst hT T)).1 ⟨x, hx⟩))

/-- Direct images from affine prestacks exist. -/
theorem exists_rightAdjoint_inverseImage (hY : IsPerfectArtinStack Y) (σ : T ⟶ Y)
    (hx : IsStronglyInitial x) (hxB : (dgPoints.algebra T).app _ x = algebraVertex B) :
    ∃ R, Nonempty (inverseImage σ ⊣ R) := by
  have hσ : (dgPoints.algebra Y).app _ ((dgPointsMap σ).app _ x) = algebraVertex B := by
    rw [← hxB, ← dgPointsMap_algebra σ]
    rfl
  obtain ⟨G, adj, -⟩ := exists_rightAdjoint_pointValue hY hσ
  have : (pointValueFunctor hxB).IsEquivalence := StableHomotopy.isEquivalence_map
    (isEquivalence_pointValue (isCoCartesianFamily_moduleFamilyProj k).1 hxB hx)
  have h : inverseImage σ ⋙ pointValueFunctor hxB = pointValueFunctor hσ :=
    (StableHomotopy.map_comp _ _).symm.trans
      (congrArg _ (underlyingPullback_comp_pointValue _ hxB rfl hσ))
  refine ⟨pointValueFunctor hxB ⋙ G, ⟨((adj.ofNatIsoLeft (eqToIso h.symm)).comp
    (pointValueFunctor hxB).asEquivalence.symm.toAdjunction).ofNatIsoLeft ?_⟩⟩
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (pointValueFunctor hxB).asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _

variable {r : V ⟶ Y} {y : (dgPoints V : SSet.{u + 1}) _⦋0⦌} {φ : A.1 ⟶ C.1} {χ : B.1 ⟶ C.1}
  {c : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {D : Type*} [Category* D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasCoproducts.{u} D] {H : StableHomotopy (isStableCategory_qcoh Y) ⥤ D} [H.CommShift ℤ]
  [H.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) H] {P : D}
  {S : ObjectProperty (StableHomotopy (isStableCategory_qcoh Y))}

/-- **A family with a flat neighbour** is reached if the neighbour is. -/
theorem reachedObjects_of_isFlatMap (hY : IsPerfectArtinStack Y) (hx : IsStronglyInitial x)
    (hxB : (dgPoints.algebra T).app _ x = algebraVertex B) (hy : IsStronglyInitial y)
    (hyA : (dgPoints.algebra V).app _ y = algebraVertex A) (hφ : IsFlatMap φ) {Z}
    (z : extendScalars χ ⋙ Z ≅ 𝟭 _) (i : SSet.Edge ((dgPointsMap r).app _ y) c)
    (j : SSet.Edge ((dgPointsMap σ).app _ x) c)
    (hi : (dgPoints.algebra Y).app _ i.edge = (algebraEdge φ).edge)
    (hj : (dgPoints.algebra Y).app _ j.edge = (algebraEdge χ).edge)
    (hP : factorsFiniteSums.{u} D P) {R} (a : inverseImage r ⊣ R)
    (h : reachedObjects S H P (R.obj (hoObj (structureSheaf V)))) {Q}
    (adj : inverseImage σ ⊣ Q) : reachedObjects S H P (Q.obj (hoObj (structureSheaf T))) := by
  have hr : (dgPoints.algebra Y).app _ ((dgPointsMap r).app _ y) = algebraVertex A := by
    rw [← hyA, ← dgPointsMap_algebra r]
    rfl
  have hs : (dgPoints.algebra Y).app _ ((dgPointsMap σ).app _ x) = algebraVertex B := by
    rw [← hxB, ← dgPointsMap_algebra σ]
    rfl
  obtain ⟨G, adjG, _, _, _⟩ := exists_rightAdjoint_pointValue hY hr
  obtain ⟨G₁, ⟨adjG₁⟩, ⟨b₁⟩⟩ := exists_pointValueFunctor_adjunction hy hr a
  obtain ⟨G₂, ⟨adjG₂⟩, ⟨b₂⟩⟩ := exists_pointValueFunctor_adjunction hx hs adj
  have hG : reachedObjects S H P (G.obj (freeModule A)) :=
    (reachedObjects S H P).prop_of_iso (b₁.symm ≪≫ (adjG₁.rightAdjointUniq adjG).app _) h
  refine (reachedObjects S H P).prop_of_iso b₂ (reachedObjects_of_closure fun m => ?_)
  obtain ⟨κ, _, m, f, rfl⟩ := exists_sum_comp_map_eq_of_edge adjG adjG₂ H hP hφ z i hi j hj m
  exact sum_mem fun l _ => AddSubgroup.subset_closure ⟨_, hG, m l, f l, rfl⟩

end SatakeTheory.MainEquivalence
