import Canon.Lemmas.MainEquivalence.Coherent.Proofs.SmoothBound
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ClosedApproximation
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.DualSheaf
import Canon.Lemmas.MainEquivalence.TStructure.StableDegrees

/-!
# Cohomological dimension of smooth stacks

Let `Y` be a smooth perfect Artin stack with an affine scheme as atlas.  Maps out of compact sheaves
of degrees at least zero on the atlas to sheaves of low degrees are zero, with one bound.  So the
duals of the dualisable sheaves of degrees at least zero on `Y` have bounded degrees, and as the
cohomology of `Y` is bounded, all maps out of these sheaves to sheaves of low degrees are zero, with
one bound.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_le_of_exactPairing`: duals.
* `SatakeTheory.MainEquivalence.exists_forall_hom_eq_zero_of_mem_dualisableClasses`: maps.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack MonoidalCategory LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor Triangulated Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Sheaves on an affine scheme without homology in positive degrees are coconnective. -/
theorem ge_zero_of_isStronglyInitial {S : Prestack k} (hS : IsArtinStack S)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh S))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves S)
    {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y.1.1)
    {F : StableHomotopy (isStableCategory_qcoh S)}
    (h : ∀ a, ∀ n : ℤ, 0 < n → ((valueTuple S F.as.as y).obj a).toDGModule.HomologyVanishes n) :
    T.ge 0 F := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations S.property
  have hv : IsSmoothAtlas S fun _ : PUnit.{u + 2} => y.1.1 := by
    refine ⟨fun _ => isSmoothPoint_of_isHomInitial S hy.isHomInitial,
      fun w P => ⟨PUnit.unit, w, Edge.id w, (hy.nonempty_edge w).some, ?_⟩⟩
    rw [show pointMap (animatedAlgebras.piZero k) S.proj (Edge.id w) = 𝟙 _ from
      (congrArg nerve.homEquiv (SSet.Edge.map_id _ _)).trans (nerve.homEquiv_id _)]
    exact ⟨P, rfl⟩
  obtain ⟨P, Q, hPQ, hP⟩ := exists_isTStructure_eq_atlas (isEquivalence_toAnimated k)
    (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack S hS)
  obtain ⟨rfl, rfl⟩ := hP _ _ hv
  rw [← mem_rightOrthogonal_iff hT, connectiveSheaves_eq_atlasConnective hv,
    ← hPQ.coconnective_eq_rightOrthogonal]
  exact fun _ => ⟨y, ⟨Iso.refl _⟩, h⟩

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftLeftColours commShiftRightColours

variable {Y : Prestack k}

section Colours

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Tensor products** of sheaves that are bounded above. -/
theorem le_tensor_add {t : TStructure (ColoursQCoh hm Y)}
    (ht : ∀ M, t.le 0 ((toColours hm Y).obj M) ↔ connectiveHo Y M) {A B : ColoursQCoh hm Y}
    {a b : ℤ} (hA : t.le a A) (hB : t.le b B) : t.le (a + b) (A ⊗ B) := by
  have h := le_tensor ht (t.le_shift a a 0 (by lia) A hA) (t.le_shift b b 0 (by lia) B hB)
  let e : A⟦a⟧ ⊗ B⟦b⟧ ≅ ((A ⊗ B)⟦a⟧)⟦b⟧ := ((tensorLeft (A⟦a⟧)).commShiftIso b).app B ≪≫
    (shiftFunctor _ b).mapIso (((tensorRight B).commShiftIso a).app A)
  rw [← t.shift_le a b (a + b) (by lia), ← t.shift_le b 0 b (by lia)]
  exact (t.le 0).prop_of_iso e h

/-- **The duals of sheaves of degrees at least zero** on a smooth stack have one bound. -/
theorem exists_forall_le_of_exactPairing (hY : IsPerfectArtinStack Y) (z : DiscretePoint Y.proj)
    [Algebra.Smooth k z.R] (hz : IsSmoothAtlas Y fun _ : PUnit.{u + 2} => z.pt)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh Y))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves Y) : ∃ d : ℤ,
    ∀ (K K' : StableHomotopy (isStableCategory_qcoh Y))
      [ExactPairing ((toColours hm Y).obj K) ((toColours hm Y).obj K')], T.ge 0 K → T.le d K' := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  -- the atlas
  let S := pointSlice Y z.pt
  let s : S ⟶ Y := pointSlice.toBase Y z.pt
  have hS : IsPerfectArtinStack S := isPerfectArtinStack_pointSlice Y z.pt
  have hS' := isStableCategory_qcoh S
  let x : DiscretePoint S.proj := DiscretePoint.identity z
  have hx : IsStronglyInitial x.pt := HomInitial.isStronglyInitial_identity z.pt
  have : Algebra.Smooth k x.R := ‹Algebra.Smooth k z.R›
  obtain ⟨y, hy, -⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx x.over
  have hyS : IsStronglyInitial y.1.1 :=
    (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) S).isStronglyInitial_app hy
  obtain ⟨e⟩ := hx.nonempty_edge y.1.1
  have he := (hx.isInvertibleEdge hyS e).map (Hom.points s)
  let w := (dgPointsMap s).app _ y
  have hz' : (Hom.points s).app _ x.pt = z.pt := pointSlice.toBase_identityPoint Y z.pt
  have hw : IsSmoothPoint Y w.1.1 := (show IsSmoothPoint Y ((Hom.points s).app _ x.pt) from
    hz' ▸ hz.1 ⟨⟩).of_isInvertibleEdge _ he
  have hwz : Nonempty (hoObj w.1.1 ≅ hoObj z.pt) := by
    obtain ⟨i⟩ := nonempty_iso_of_isInvertibleEdge _ he
    exact hz' ▸ ⟨i⟩
  obtain ⟨T', hT', -⟩ := exists_tStructure_stableHomotopy hS' (isTStructure_connectiveSheaves hS.1)
  have hT' (E : StableHomotopy hS') : T'.le 0 E ↔ E.as.as ∈ connectiveSheaves S := hT' E.as.as
  obtain ⟨d, hd⟩ := exists_forall_hom_eq_zero_of_isStronglyInitial x hx hT'
  refine ⟨d, fun K K' _ hK => ?_⟩
  let F := pullbackColourMap hm s
  let A := (toColours hm Y).obj K
  let A' := (toColours hm Y).obj K'
  let _ := Functor.Monoidal.mapExactPairing F A A'
  let E := toColours hm S
  let sq : sheafPullback s ⋙ E ≅ toColours hm Y ⋙ F := Tori.hoToColoursSquare hm s
  -- the pullback of `K`
  let N : StableHomotopy hS' := (sheafPullback s).obj K
  have hN : factorsFiniteSums.{u} _ N :=
    (StableHomotopy.isCardinalCompact_iff hS.2.1.2.1 N.as.as).1 ((hS.2.2 _).2
      ((isDualisable_iff_exactPairing (C := qcohMonoidal hm S)).2
        ⟨F.obj A', ⟨exactPairingCongrLeft (show E.obj N ≅ F.obj A from sq.app K)⟩⟩))
  have hN₀ : T'.ge 0 N := ge_zero_of_isStronglyInitial hS.1 hT' hyS fun a n hn =>
    (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
      (valueTuple_pullback s K.as.as y)).mpr
        ((ge_zero_iff_smoothPoints hT hY.1 K).1 hK ⟨w, mem_smoothPoints_of_isSmoothPoint hw⟩ n hn) a
  -- the values of `K'`
  have hv (j : ℤ) (hj : j < -d) (a) :
      ((valueTuple Y K'.as.as w).obj a).toDGModule.HomologyVanishes j := by
    obtain ⟨O, hO⟩ := DerivedFoundations.exists_isShift hS' j (structureSheaf S)
    obtain ⟨O', hO'⟩ := DerivedFoundations.exists_isShift hS' (-j) (structureSheaf S)
    have hO := (hO O).2 ⟨Iso.refl _⟩
    have hO' := (hO' O').2 ⟨Iso.refl _⟩
    obtain ⟨κ⟩ := nonempty_iso_unit_shift (hm := hm) hO
    obtain ⟨κ'⟩ := nonempty_iso_unit_shift (hm := hm) hO'
    have h₁ : Subsingleton ((sheafPullback s).obj (hoObj K.as.as) ⟶ hoObj O') := by
      have hO₁ : T'.le j (hoObj O' : hoFunctor.obj (QCoh S : SSet.{u + 1})) :=
        (mem_connectiveFrom_iff hT').1
          ⟨structureSheaf S, (isLineBundle_structureSheaf S).1, hO'⟩
      have := hd N _ hN hN₀ j hj hO₁
      exact ⟨fun f g => (this f).trans (this g).symm⟩
    have h₂ : Subsingleton (F.obj A ⟶ (𝟙_ (ColoursQCoh hm S))⟦-j⟧) :=
      ((Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans
        ((sq.app K).homCongr κ')).subsingleton_congr.1 h₁
    have h₃ : Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦j⟧ ⟶ F.obj A') := by
      let i : (𝟙_ (ColoursQCoh hm S))⟦j⟧ ⊗ F.obj A ≅ (F.obj A)⟦j⟧ :=
        ((tensorRight (F.obj A)).commShiftIso j).app (𝟙_ _) ≪≫ (shiftFunctor _ j).mapIso (λ_ _)
      exact ((λ_ (F.obj A')).symm.homToEquiv.trans
        (((tensorRightAdjunction (F.obj A) (F.obj A')).homEquiv _ _).symm.trans
          (i.homFromEquiv.trans ((shiftEquiv _ j).toAdjunction.homEquiv _ _)))).subsingleton_congr.2
            h₂
    have h₄ : Subsingleton (hoObj O ⟶ hoObj ((underlyingPullback s).app _ K'.as.as)) :=
      ((Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans
        (κ.homCongr (sq.app K'))).subsingleton_congr.2 h₃
    exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes j)
      (valueTuple_pullback s K'.as.as y)).mp
        ((subsingleton_hom_iff_homologyVanishes hy hO).1 h₄) a
  obtain ⟨M, hM⟩ := DerivedFoundations.exists_isShift (isStableCategory_qcoh Y) d K'.as.as
  have hs := (hM M).2 ⟨Iso.refl _⟩
  refine (mem_connectiveFrom_iff hT).1 ⟨M, ?_, hs.neg (isStableCategory_qcoh Y)⟩
  rw [connectiveSheaves_eq_atlasConnective hz]
  exact fun _ => ⟨w, hwz, fun a n hn =>
    (homologyVanishes_valueTuple_iff_of_isShift hs w n).2 (fun a => hv _ (by lia) a) a⟩

end Colours

/-- **Maps out of dualisable sheaves of degrees at least zero** on a smooth stack with an affine
chart to sheaves of low degrees are zero, with one bound for all of them. -/
theorem exists_forall_hom_eq_zero_of_mem_dualisableClasses (hY : IsPerfectArtinStack Y)
    (z : DiscretePoint Y.proj) [Algebra.Smooth k z.R]
    (hz : IsSmoothAtlas Y fun _ : PUnit.{u + 2} => z.pt)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh Y))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves Y) : ∃ d : ℤ,
    ∀ K Q : StableHomotopy (isStableCategory_qcoh Y), sheafClass K.as.as ∈ dualisableClasses Y →
      T.ge 0 K → ∀ m < -d, T.le m Q → ∀ φ : K ⟶ Q, φ = 0 := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let E := toColours hm Y
  obtain ⟨t, ht⟩ := exists_tStructure_colours hm T
  obtain ⟨d, hd⟩ := exists_forall_le_of_exactPairing (hm := hm) hY z hz hT
  have hO := (isUnitVertex_structureSheaf Y).isUnitObject (isSymmetricMonoidal_qcohProj hm Y)
  obtain ⟨N, hN⟩ := exists_forall_subsingleton_hom_of_sparse
    ((hY.2.2 _).2 (isDualisable_of_isUnitObject (C := qcohMonoidal hm Y) hO))
    (P := fun n => connectiveFrom (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y) n)
    fun y m => ⟨(m + 1).toNat, fun n hn F hF a =>
      mem_connectiveFrom_connectiveSheaves_iff.1 hF y a m (by lia)⟩
  refine ⟨d + N, fun K Q hK hK₀ m hm' hQ φ => ?_⟩
  obtain ⟨o, o', ⟨_⟩, ho⟩ := hK
  obtain ⟨i⟩ : Nonempty (o ≅ E.obj K) := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ho
  let K' := E.objPreimage o'
  have : ExactPairing o (E.obj K') := exactPairingCongrRight (E.objObjPreimageIso o')
  have : ExactPairing (E.obj K) (E.obj K') := exactPairingCongrLeft i.symm
  let M := E.objPreimage (E.obj Q ⊗ E.obj K')
  let v : E.obj M ≅ E.obj Q ⊗ E.obj K' := E.objObjPreimageIso _
  have h : T.le (m + d) M := (ht _ _).1 ((t.le _).prop_of_iso v.symm (le_tensor_add
    (fun M => (ht M 0).trans (hT M)) ((ht _ _).2 hQ) ((ht _ _).2 (hd K K' hK₀))))
  have h₁ := hN M.as.as (DerivedFoundations.connectiveFrom_antitone
    (isTStructure_connectiveSheaves hY.1) (by lia) ((mem_connectiveFrom_iff hT).2 h))
  obtain ⟨u⟩ : Nonempty (E.obj (hoObj (structureSheaf Y)) ≅ 𝟙_ _) := nonempty_objColour_iso_unit hO
  have h₂ : Subsingleton (E.obj K ⟶ E.obj Q) :=
    ((λ_ (E.obj K)).symm.homFromEquiv.trans (((tensorRightAdjunction _ _).homEquiv _ _).trans
      ((u.symm.homCongr v.symm).trans
        (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm))).subsingleton_congr.2 h₁
  exact E.map_injective (Subsingleton.elim _ _)

end SatakeTheory.MainEquivalence

end
