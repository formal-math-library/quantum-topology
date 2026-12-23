import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.UnitImages
import Canon.Lemmas.MainEquivalence.Kernels.ExchangedAdjoints
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CoverDirectImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TuplesCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Direct images along products and left adjoints of pullback

Let `A` be a prestack with compact units and a perfect cover, such as the de Rham prestack of a
smooth variety.  For maps of prestacks that are base changes of `A`, the right adjoints of pullback
commute with the left adjoints of pullback along maps of the bases.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_rightAdjoint_comp_colourPullback_iso`: right adjoints of
  pullback change base.
* `SatakeTheory.MainEquivalence.nonempty_leftAdjoint_comp_colourPullback_iso`: left adjoints of
  pullback change base.
* `SatakeTheory.MainEquivalence.nonempty_rightAdjoint_comp_iso_of_isPullback`: right adjoints commute
  with left adjoints.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open SatakeTheory.CoarseFunctor SSet MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Right adjoints of pullback change base** along left fibrations with pointwise pushforward. -/
theorem nonempty_rightAdjoint_comp_colourPullback_iso [SSet.Quasicategory (DGAlgebra k)]
    {D W D' W' : Prestack k} {p : W ⟶ D} (hp : SSet.leftFibrations (Hom.points p))
    (hP : HasPointwisePushforward p) {v : D' ⟶ D} {u : W' ⟶ W} {p' : W' ⟶ D'}
    (h : IsPullback (Hom.points u) (Hom.points p') (Hom.points p) (Hom.points v))
    {T : sheafColours W ⥤ sheafColours D} (hT : colourPullback p ⊣ T)
    {S : sheafColours W' ⥤ sheafColours D'} (hS : colourPullback p' ⊣ S) :
    Nonempty (T ⋙ colourPullback v ≅ colourPullback u ⋙ S) := by
  have w : u ≫ p = p' ≫ v := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w.symm
  obtain ⟨θ, -⟩ := exists_rightAdjoint_comp_iso e hS hT fun F N => by
    have h := (isDirectImage_counit hT F).pullImage_of_leftFibration hp hP
      (isPullback_dgPointsMap_of_points h w) w N
    rw [he]
    exact h
  exact ⟨θ⟩

/-- **Left adjoints of pullback change base** along left fibrations. -/
theorem nonempty_leftAdjoint_comp_colourPullback_iso {D W D' W' : Prestack k} {p : W ⟶ D}
    (hp : IsUniversallyLeftAdjointable p) (hl : SSet.leftFibrations (Hom.points p)) {v : D' ⟶ D}
    {u : W' ⟶ W} {p' : W' ⟶ D'}
    (h : IsPullback (Hom.points u) (Hom.points p') (Hom.points p) (Hom.points v))
    {L : sheafColours W ⥤ sheafColours D} (hL : L ⊣ colourPullback p)
    {L' : sheafColours W' ⥤ sheafColours D'} (hL' : L' ⊣ colourPullback p') :
    Nonempty (L ⋙ colourPullback v ≅ colourPullback u ⋙ L') := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have w : u ≫ p = p' ≫ v := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  let η : colourPullback u ⟶ (L ⋙ colourPullback v) ⋙ colourPullback p' :=
    Functor.whiskerRight hL.unit (colourPullback u) ≫ Functor.whiskerLeft L e.hom
  have hη (N : sheafColours W) : (colourPullback p').IsUniversalArrowTo (η.app N) := by
    have h := isUniversalArrowTo_colourPullback_push w (fun ζ hζ =>
      (hp.isLeftAdjointableAt_field (𝟙 D)).isKeptUniversal_of_isPullback hl h w hζ)
        (hL.isUniversalArrowTo_unit N) he
    simpa only [η, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] using h
  obtain ⟨i, -⟩ := Functor.IsUniversalArrowTo.exists_natIso (Iso.refl (colourPullback u)) hη
    (J' := colourPullback u ⋙ L') (η' := Functor.whiskerLeft (colourPullback u) hL'.unit)
      fun N => hL'.isUniversalArrowTo_unit _
  exact ⟨i⟩

/-- **The projection formula** for left adjoints of pullback. -/
theorem nonempty_leftAdjoint_comp_tensorLeft_iso {D W : Prestack k} {p : W ⟶ D}
    (hp : IsUniversallyLeftAdjointable p) {L : sheafColours W ⥤ sheafColours D}
    (hL : L ⊣ colourPullback p) (K : sheafColours D) :
    Nonempty (L ⋙ tensorLeft K ≅ tensorLeft ((colourPullback p).obj K) ⋙ L) := by
  exact CategoryTheory.nonempty_leftAdjoint_comp_tensorLeft_iso hL fun N =>
    isUniversalArrowTo_whiskerLeft hp (hL.isUniversalArrowTo_unit N) K

omit [CharZero k] in
/-- Base changes of a base change of the points of a prestack. -/
theorem isPullback_points_comp {A D W D' W' : Prestack k} {q : W ⟶ D} {b : D' ⟶ D} {e : W' ⟶ W}
    {r : W' ⟶ D'} {a : D' ⟶ A} (h : IsPullback (Hom.points a) (Hom.points b) A.proj D.proj)
    (h' : IsPullback (Hom.points r) (Hom.points e) (Hom.points b) (Hom.points q)) :
    IsPullback (Hom.points (r ≫ a)) (Hom.points e) A.proj W.proj :=
  (h'.paste_horiz h).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp; rfl)
    (by simp) (by simp) (by simp)

variable [SSet.Quasicategory (DGAlgebra k)] {A Y : Prestack k}
  {c : Y ⟶ A} (hc : IsPerfectCover c)
  (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k)) (dgPoints.algebra A))

section

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)]

variable {W W' : Prestack k} {a : W' ⟶ A} {e : W' ⟶ W}
  (h : IsPullback (Hom.points a) (Hom.points e) A.proj W.proj)

include h

/-- The dg points of a product of two prestacks are pairs of dg points over one algebra. -/
theorem isPullback_dgPointsMap_of_proj :
    IsPullback (dgPointsMap a) (dgPointsMap e) (dgPoints.algebra A) (dgPoints.algebra W) := by
  refine IsPullback.of_right ?_ (by rw [dgPointsMap_algebra, dgPointsMap_algebra])
    (isPullback_dgPoints A)
  have hι : dgPointsMap a ≫ (dgPoints A).ι ≫ fst _ _ = ((dgPoints W').ι ≫ fst _ _) ≫
      Hom.points a := by
    rw [dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst, Category.assoc]
  rw [hι, ← (isPullback_dgPoints W).w]
  exact (isPullback_dgPointsMap e).paste_horiz h

end

include hA in
/-- Pullback along base changes of `A` has a right adjoint, and it is pointwise. -/
theorem exists_rightAdjoint_of_isPullback {W W' : Prestack k}
    {a : W' ⟶ A} {e : W' ⟶ W} (h : IsPullback (Hom.points a) (Hom.points e) A.proj W.proj) :
    HasPointwisePushforward e ∧ ∃ S, Nonempty (colourPullback e ⊣ S) := by
  have hl : SSet.leftFibrations (dgPointsMap e) := leftFibrations_dgPointsMap _
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) h A.property)
  have h := hA.of_isPullback (isPullback_dgPointsMap_of_proj h) (leftFibrations_dgPointsAlgebra W)
  rw [Category.comp_id] at h
  obtain ⟨S, adj, -⟩ := exists_projection_of_hasCompactUnits hl h
  exact ⟨(exists_pushforward_of_hasCompactUnits _ hl h).1, S, ⟨adj⟩⟩

include hc hA

/-- Direct images along a product commute with left adjoints of pullback. -/
theorem nonempty_rightAdjoint_comp_iso_prod {D W : Prestack k} {p : W ⟶ D}
    (hp : IsUniversallyLeftAdjointable p) {S : sheafColours (prod A W) ⥤ sheafColours W}
    (hS : colourPullback (prod.snd A W) ⊣ S) {T : sheafColours (prod A D) ⥤ sheafColours D}
    (hT : colourPullback (prod.snd A D) ⊣ T) {L : sheafColours W ⥤ sheafColours D}
    (hL : L ⊣ colourPullback p) {L' : sheafColours (prod A W) ⥤ sheafColours (prod A D)}
    (hL' : L' ⊣ colourPullback (prod.map (𝟙 A) p)) : Nonempty (S ⋙ L ≅ L' ⋙ T) := by
  have w := prod.map_snd (𝟙 A) p
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w.symm
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hl : SSet.leftFibrations (Hom.points (prod.snd A D)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (LanglandsTheory.isPullback_points_prodSnd A D).flip A.property
  have sq := (Tori.isPullback_prodMap_id A p).flip
  obtain ⟨hD, -⟩ := exists_pushforward_prodSnd_of_hasCompactUnits (hm := hm) hA D
  refine nonempty_rightAdjoint_comp_iso e hS hT hL hL' (fun F N => ?_) fun N u h => ?_
  · have h := (isDirectImage_counit hT F).pullImage_of_leftFibration hl hD
      (isPullback_dgPointsMap_of_points sq.flip w) w N
    rw [he]
    exact h
  · refine IsDirectImage.isUniversalArrowTo_of_isPerfectCover hc hA hp
      (hL'.isUniversalArrowTo_unit N) (isDirectImage_counit hS N)
      (isDirectImage_counit hT (L'.obj N)) ?_
    rw [he] at h
    exact h

/-- **Direct images along base changes of `A`** commute with left adjoints of pullback. -/
theorem nonempty_rightAdjoint_comp_iso_of_isPullback {D W D' W' : Prestack k} {q : W ⟶ D}
    (hq : IsUniversallyLeftAdjointable q) {b : D' ⟶ D} {e : W' ⟶ W} {r : W' ⟶ D'} {a : D' ⟶ A}
    (h : IsPullback (Hom.points a) (Hom.points b) A.proj D.proj)
    (h' : IsPullback (Hom.points r) (Hom.points e) (Hom.points b) (Hom.points q))
    {S : sheafColours W' ⥤ sheafColours W} (hS : colourPullback e ⊣ S)
    {T : sheafColours D' ⥤ sheafColours D} (hT : colourPullback b ⊣ T)
    {L : sheafColours W ⥤ sheafColours D} (hL : L ⊣ colourPullback q)
    {L' : sheafColours W' ⥤ sheafColours D'} (hL' : L' ⊣ colourPullback r) :
    Nonempty (S ⋙ L ≅ L' ⋙ T) := by
  have h₁ := isPullback_points_comp h h'
  have := isIso_prodLift_of_isPullback h
  have := isIso_prodLift_of_isPullback h₁
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso (prod.lift a b))
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso (prod.lift (r ≫ a) e))
  have w : prod.lift (r ≫ a) e ≫ prod.map (𝟙 A) q = r ≫ prod.lift a b := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prod.map_fst, prod.lift_fst, ← Category.assoc,
        prod.lift_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, prod.map_snd, prod.lift_snd, ← Category.assoc,
        prod.lift_snd]
      exact (ObjectProperty.hom_ext _ (Over.OverMorphism.ext h'.w)).symm
  obtain ⟨i, -, -⟩ := exists_colourPullback_square w
  exact nonempty_rightAdjoint_comp_iso_of_equivalences
    (eqToIso ((colourPullback_comp rfl).symm.trans
      (congrArg colourPullback (prod.lift_snd (r ≫ a) e))))
    (eqToIso ((colourPullback_comp rfl).symm.trans (congrArg colourPullback (prod.lift_snd a b)))) i
    (fun hS hT hL' => nonempty_rightAdjoint_comp_iso_prod hc hA hq hS hT hL hL') hS hT hL'

end SatakeTheory.MainEquivalence

end
