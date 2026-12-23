import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentQuasiSmooth
import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorReduction
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.FieldImages
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.LocalSystemsGenerators

/-!
# Points over fields generate the sheaves on local systems

The affines over smooth points of a quasi-smooth stack have noetherian functions and bounded
homology, so direct images from points over fields generate the sheaves on them.  If finitely many
of these affines generate, the points over fields generate the sheaves on the stack.  This is so for
the stack of local systems of a connected reductive group.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `SatakeTheory.localizingClosure_isFieldImage_of_hasSmoothGenerators`: quasi-smooth stacks.
* `SatakeTheory.localizingClosure_isFieldImage_localSystems`: local systems.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory
  LanglandsStatement ClassicalLanglands AlgebraicGeometry

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k]

/-- The slice under a smooth point of a quasi-smooth stack is a bounded affine derived scheme with
noetherian functions. -/
theorem exists_dgPoint_pointSlice {Y : Prestack k} (hY : IsQuasiSmoothStack Y)
    {y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y) :
    ∃ c : (dgPoints (pointSlice Y y) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c ∧
      IsNoetherianRing (algebraOf ((dgPoints.algebra (pointSlice Y y)).app _ c)).1.zeroHomology ∧
      (DGModule.self
        (algebraOf ((dgPoints.algebra (pointSlice Y y)).app _ c)).1.obj).IsCoherent := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have hi : IsStronglyInitial (pointSlice.identityPoint Y y) :=
    HomInitial.isStronglyInitial_identity y
  obtain ⟨c, hc⟩ := exists_isStronglyInitial_dgPoints_of_point hT ⟨_, hi⟩
  have hc' := (isEquivalence_dgPoints_fst hT _).isStronglyInitial_app hc
  obtain ⟨e⟩ := hi.nonempty_edge c.1.1
  let w := (dgPointsMap (pointSlice.toBase Y y)).app _ c
  have hw : IsSmoothPoint Y ((dgPoints.point Y).app _ w) := by
    refine IsSmoothPoint.of_isInvertibleEdge
      ((congrArg (IsSmoothPoint Y) (pointSlice.toBase_identityPoint Y y)).mpr hy)
      (e.map (Hom.points (pointSlice.toBase Y y))) ?_
    exact (hi.isInvertibleEdge hc' e).map _
  have h := noetherian_isCoherent_smoothPoints hY ⟨w, mem_smoothPoints_of_isSmoothPoint hw⟩
  exact ⟨c, hc, h.1, h.2⟩

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Points over fields generate** the sheaves on a quasi-smooth stack with smooth generators. -/
theorem localizingClosure_isFieldImage_of_hasSmoothGenerators {Y : Prestack k}
    (h : HasSmoothGenerators hm Y) (hY : IsQuasiSmoothStack Y)
    (Z : StableHomotopy (isStableCategory_qcoh Y)) :
    (IsFieldImage Y).localizingClosure.{u} Z := fun Q hQ hQ' => by
  have := quasicategory_qcoh Y
  obtain ⟨n, y, hy, S, adj, hS, h⟩ := h
  let L := toColours hm Y
  let : L.CommShift ℤ := (chosenColours hm Y).commShift
  have : L.IsTriangulated := (chosenColours hm Y).isTriangulated
  let a : L ⊣ L.inv := L.asEquivalence.toAdjunction
  let := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have : L.inv.IsTriangulated := a.isTriangulated_rightAdjoint
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh Y)
    (isCocomplete_qcoh Y)
  have hr : Q.IsStableUnderRetracts := isStableUnderRetracts_of_coproducts.{u} Q
  refine Q.prop_of_iso (L.asEquivalence.unitIso.app Z).symm
    (h (Q.inverseImage L.inv) inferInstance ⟨fun r h => Q.prop_of_retract (r.map L.inv) h⟩
      (fun i N => ?_) (L.obj Z))
  obtain ⟨c, hc, hc₁, hc₂⟩ := exists_dgPoint_pointSlice hY (hy i)
  let T := toColours hm (pointSlice Y (y i))
  let : T.CommShift ℤ := (chosenColours hm (pointSlice Y (y i))).commShift
  have : T.IsTriangulated := (chosenColours hm (pointSlice Y (y i))).isTriangulated
  let σ := pointSlice.toBase Y (y i)
  let b : pullbackColourMap hm σ ⊣ S i := adj i
  let := b.rightAdjointCommShift ℤ
  have := b.commShift_of_leftAdjoint ℤ
  have : (S i).IsTriangulated := b.isTriangulated_rightAdjoint
  -- the direct image is exact and preserves coproducts
  let R := T ⋙ S i ⋙ L.inv
  have hR (J : Type u) : PreservesColimitsOfShape (Discrete J) R :=
    have := hS i J
    comp_preservesColimitsOfShape _ _
  let d : hoPull σ ⊣ R := (a.comp (b.comp T.asEquivalence.symm.toAdjunction)).ofNatIsoLeft
    (Functor.isoWhiskerRight (toColoursPull hm σ).symm T.inv ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ T.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)
  refine Q.prop_of_iso (L.inv.mapIso ((S i).mapIso (T.asEquivalence.counitIso.app N)))
    (localizingClosure_isFieldImage hc hc₂ (T.inv.obj N) _ (Q.isLocalizing_inverseImage R) ?_)
  rintro X ⟨K, S', z, τ, T', d', M, hK, hz, hzK, ⟨e⟩⟩
  refine hQ' _ ⟨K, S', z, τ ≫ σ, T' ⋙ R, (d.comp d').ofNatIsoLeft (eqToIso ?_), M, hK, hz, hzK,
    ⟨R.mapIso e⟩⟩
  exact (StableHomotopy.map_comp _ _).symm.trans
    (congrArg (StableHomotopy.map _ _) (Prestack.underlyingPullback_comp τ σ).symm)

omit [Quasicategory (DGAlgebra k)] in
/-- **Points over fields generate** the sheaves on the stack of local systems of a connected
reductive group. -/
theorem localizingClosure_isFieldImage_localSystems [IsAlgClosed k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k (A := H)) {X : Over (AlgebraicGeometry.Spec (.of k))}
    [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η)
    (Z : StableHomotopy (isStableCategory_qcoh (localSystems X BG))) :
    (IsFieldImage (localSystems X BG)).localizingClosure.{u} Z :=
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k H := hG.1
  localizingClosure_isFieldImage_of_hasSmoothGenerators (hasSmoothGenerators_localSystems
    (hm := isCoCartesianFamily_moduleFamilyProj k) hG hη)
    (isQuasiSmoothStack_and_atlas_localSystems X hG BG η hη).1 Z

end SatakeTheory

end
