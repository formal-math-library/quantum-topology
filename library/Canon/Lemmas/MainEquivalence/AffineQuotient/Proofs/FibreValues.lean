import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.CouniversalValues
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Existence

/-!
# The values of pushforwards from quotient stacks

Let `f : Z ⟶ BG` be the quotient stack of `Spec R` over the classifying stack of `G`.  The fibre of
`f` over the trivial torsor is `Spec R`.  So the value at the trivial torsor of the pushforward of a
sheaf is the value of the sheaf at the tautological point of `Spec R`.

## Main results

* `MainEquivalence.IsAffineQuotient.exists_fibreSquare`: dg points over the trivial torsors.
* `MainEquivalence.IsAffineQuotient.exists_bijective_valueAlong`: the values of pushforwards.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack MonoidalCategory CartesianMonoidalCategory DerivedGeometry.TrivialTorsors
open InfinityCat.LeftLocalization InfinityCat.mappingFibration SatakeTheory
  SatakeTheory.DerivedFoundations SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

section Lifts

variable {k : Type u} [CommRing k] {Y Y' : Prestack k} {T : SSet.{u + 1}}

/-- Dg points that a homotopy joins to points lift along left fibrations, with the homotopy. -/
theorem exists_dgPoints_over {g : Y' ⟶ Y} (hg : leftFibrations (Hom.points g))
    {l : T ⊗ Δ[1] ⟶ Y.points} {s : T ⟶ (dgPoints Y : SSet.{u + 1})}
    (hl : ι₁ ≫ l = s ≫ dgPoints.point Y) {x : T ⟶ Y'.points}
    (hx : x ≫ Hom.points g = ι₀ ≫ l) :
    ∃ (l' : T ⊗ Δ[1] ⟶ Y'.points) (s' : T ⟶ (dgPoints Y' : SSet.{u + 1})),
      l' ≫ Hom.points g = l ∧ ι₀ ≫ l' = x ∧ ι₁ ≫ l' = s' ≫ dgPoints.point Y' ∧
        s' ≫ dgPointsMap g = s := by
  obtain ⟨l', hl', h₀⟩ := hg.exists_homotopy_lift₀ l x hx
  have sq := isPullback_dgPointsMap g
  have w : (ι₁ ≫ l') ≫ Hom.points g = s ≫ dgPoints.point Y := by rw [Category.assoc, hl', hl]
  exact ⟨l', sq.lift _ _ w, hl', h₀, (sq.lift_fst _ _ w).symm, sq.lift_snd _ _ w⟩

variable [Algebra ℚ k] {D : T ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}

/-- Dg points over lifts of points are lifts of points. -/
theorem isResolvedLift_of_over {g : Y' ⟶ Y} {l : T ⊗ Δ[1] ⟶ Y.points}
    {s : T ⟶ (dgPoints Y : SSet.{u + 1})} (hs : s ≫ dgPoints.algebra Y = D ≫ resolvedPoints k)
    (hl : l ≫ Y.proj = D ▷ Δ[1] ≫ resolutionHomotopy k) {l' : T ⊗ Δ[1] ⟶ Y'.points}
    {s' : T ⟶ (dgPoints Y' : SSet.{u + 1})} (hl' : l' ≫ Hom.points g = l)
    (hs' : s' ≫ dgPointsMap g = s) (h : ι₁ ≫ l' = s' ≫ dgPoints.point Y') :
    IsResolvedLift D (ι₀ ≫ l') s' := by
  refine ⟨?_, l', ?_, rfl, h⟩
  · rw [← hs, ← hs', Category.assoc, dgPointsMap_algebra]
  · rw [← hl, ← hl', Category.assoc, Hom.points_proj]

end Lifts

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R] {BG Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The identity point over the field lies over the trivial torsor. -/
theorem nerveMap_forgetPoint_origin : (nerveMap (Translation.forgetPoint k H)).app (op ⦋0⦌)
    (nerveEquiv.symm (Translation.origin : Translation k H)) = nerveEquiv.symm (origin k H) :=
  ComposableArrows.ext₀ rfl

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The dg point of the identity point over the field lies over that of the trivial torsor. -/
theorem dgPointsMap_app_origin {Y : Prestack k} {p : Y ⟶ BG}
    {τ : nerve (Translation k H) ⟶ (dgPoints Y : SSet.{u + 1})}
    {s : nerve (TrivialTorsors k H) ⟶ (dgPoints BG : SSet.{u + 1})}
    (hτ : τ ≫ dgPointsMap p = nerveMap (Translation.forgetPoint k H) ≫ s) :
    (dgPointsMap p).app (op ⦋0⦌) (τ.app (op ⦋0⦌)
      (nerveEquiv.symm (Translation.origin : Translation k H))) =
        s.app (op ⦋0⦌) (nerveEquiv.symm (origin k H)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌)) (nerveEquiv.symm
    (Translation.origin : Translation k H))).trans
      (congrArg (s.app (op ⦋0⦌)) nerveMap_forgetPoint_origin)

omit [Algebra.FiniteType k H] in
/-- The algebra of this dg point is initial. -/
theorem isStronglyInitial_proj_origin {Y : Prestack k} {p : Y ⟶ BG}
    {τ : nerve (Translation k H) ⟶ (dgPoints Y : SSet.{u + 1})}
    {s : nerve (TrivialTorsors k H) ⟶ (dgPoints BG : SSet.{u + 1})}
    (hs : s ≫ dgPoints.algebra BG = nerveMap (toBase k H) ≫ resolvedPoints k)
    (hτ : τ ≫ dgPointsMap p = nerveMap (Translation.forgetPoint k H) ≫ s) :
    IsStronglyInitial (Y.proj.app (op ⦋0⦌) (τ.app (op ⦋0⦌)
      (nerveEquiv.symm (Translation.origin : Translation k H))).1.1) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have ha : (s.app (op ⦋0⦌) (originVertex k H)).1.2 = algebraVertex (resolvedGround k) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) _).trans
      (resolutionsMap_origin k H)
  let y := τ.app (op ⦋0⦌) (nerveEquiv.symm (Translation.origin : Translation k H))
  have hb : y.1.2 = algebraVertex (resolvedGround k) :=
    (congrArg (fun z : (dgPoints BG : SSet.{u + 1}) _⦋0⦌ => z.1.2)
      (dgPointsMap_app_origin hτ)).trans ha
  have h : Y.proj.app (op ⦋0⦌) y.1.1 =
      (toAnimated k).app (op ⦋0⦌) (algebraVertex (resolvedGround k)) :=
    y.2.trans (congrArg ((toAnimated k).app (op ⦋0⦌)) hb)
  exact h ▸ hT.isStronglyInitial_app isStronglyInitial_resolvedGround

/-- The fibre of the quotient stack over the trivial torsor is `Spec R`, with the tautological point
of `Spec R` as its initial point. -/
theorem IsAffineQuotient.isStronglyInitial_quotientFibreMap (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) {a : (affineAction c).space.Elements} (ha : IsInitial a) :
    IsStronglyInitial ((quotientFibreMap η ζ f.hom h.comp_points).left.app (op ⦋0⦌)
      (ComposableArrows.mk₀ a)) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  obtain ⟨ηc, e, hc, he, he'⟩ := exists_isEquivalenceOver_spec_quotientFibre η ζ f.hom h.comp_points
    hη.2.1 h.isUniversalMapTo h.leftFibrations_points (isStronglyInitial_ofAlgebraFunctor_ground k)
    (fun V hV => isDerivedStack_relativeMaps_of_isEquivalence hT hη.2.1 hV
      (leftFibrations_sliceEnd _))
    (isInitialOver_torsorArrows_of_finiteType hη) ha (Prestack.isDerivedStack_spec hT _)
  have hP := quasicategory_of_leftFibrations (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) f.hom.left
      (sliceEnd (torsorVertex H η)) h.leftFibrations_points)
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_sliceEnd (torsorVertex H η)) hη.1))
  have := quasicategory_of_leftFibrations (Prestack.Spec
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ a.1))).property
  have h₀ := he.isEquivalence.isStronglyInitial_app
    (AffineOpenPoints.isStronglyInitial_identityPoint _)
  obtain ⟨d, hd⟩ := (AreNaturallyEquivalentOver.areNaturallyEquivalent he').exists_edge
    (ComposableArrows.mk₀ a)
  obtain ⟨I⟩ := hd.nonempty_invStruct
  exact @IsStronglyInitial.of_invStruct _ hP _ _ ((congrArg (fun x => IsStronglyInitial
    (e.left.app (op ⦋0⦌) x)) hc).mpr h₀) _ I

/-- The tautological point of `Spec R`. -/
abbrev tautologicalPoint (c : AffineCoaction k H R) : (affineAction c).space.Elements :=
  ⟨CommAlgCat.of k R, 𝟙 (CommAlgCat.of k R)⟩

/-- The trivial torsor over the field maps to the one under the tautological point. -/
def toTautologicalTorsor (c : AffineCoaction k H R) :
    origin k H ⟶ (affineAction c).torsorFunctor.obj
      ((affineAction c).atlasFunctor.obj (tautologicalPoint c)) where
  base := CommAlgCat.ofHom (Algebra.ofId k R)
  elem := 1
  act_map := rfl

/-- The identity point over the field maps to the one under the tautological point. -/
abbrev toTautologicalUnit (c : AffineCoaction k H R) : (Translation.origin : Translation k H) ⟶
    (affineAction c).unitPoint.obj (tautologicalPoint c) :=
  Translation.homOfBase (CommAlgCat.ofHom (Algebra.ofId k R))

omit [CharZero k] [Algebra.FiniteType k H] in
/-- It lies over the map of trivial torsors. -/
theorem nerveMap_toTautologicalUnit : (nerveMap (Translation.forgetPoint k H)).app (op ⦋1⦌)
    (nerve.edgeMk (toTautologicalUnit c)).edge = (nerve.edgeMk (toTautologicalTorsor c)).edge := by
  have h : (Translation.forgetPoint k H).map (toTautologicalUnit c) = toTautologicalTorsor c := by
    refine ActedFunctor.QuotientPoint.Hom.ext rfl ?_
    change (1 : (affineGroupFunctor k H).obj (CommAlgCat.of k R)) *
      ((affineGroupFunctor k H).map (CommAlgCat.ofHom (Algebra.ofId k R)) 1)⁻¹ = 1
    rw [map_one, inv_one, one_mul]
  exact ComposableArrows.ext₁ rfl rfl
    (h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The same for dg points. -/
theorem dgPointsMap_app_toTautologicalUnit {Y : Prestack k} {p : Y ⟶ BG}
    {τ : nerve (Translation k H) ⟶ (dgPoints Y : SSet.{u + 1})}
    {s : nerve (TrivialTorsors k H) ⟶ (dgPoints BG : SSet.{u + 1})}
    (hτ : τ ≫ dgPointsMap p = nerveMap (Translation.forgetPoint k H) ≫ s) :
    (dgPointsMap p).app (op ⦋1⦌) (τ.app (op ⦋1⦌) (nerve.edgeMk (toTautologicalUnit c)).edge) =
      s.app (op ⦋1⦌) (nerve.edgeMk (toTautologicalTorsor c)).edge :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋1⦌)) _).trans
    (congrArg (s.app (op ⦋1⦌)) nerveMap_toTautologicalUnit)

/-- Dg points of the quotient stack over the trivial torsors, with the fibre over the trivial torsor
over the field: its initial point is over the tautological point of `Spec R`. -/
theorem IsAffineQuotient.exists_fibreSquare (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) {s : nerve (TrivialTorsors k H) ⟶ (dgPoints BG : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) :
    ∃ σ : nerve (affineAction c).QuotientPoint ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (ActedFunctor.QuotientPoint.forget _)) ζ.left σ ∧
      σ ≫ dgPointsMap f = nerveMap (affineAction c).torsorFunctor ≫ s ∧
      ∃ (X' Y' : Prestack k) (a : X' ⟶ Z) (f' : X' ⟶ Y') (p : Y' ⟶ BG)
        (x : (dgPoints X' : SSet.{u + 1}) _⦋0⦌) (y : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌)
        (E : SSet.Edge y ((dgPointsMap f').app (op ⦋0⦌) x)), leftFibrations (dgPointsMap p) ∧
        IsPullback (dgPointsMap a) (dgPointsMap f') (dgPointsMap f) (dgPointsMap p) ∧
        a ≫ f = f' ≫ p ∧ IsStronglyInitial x ∧ IsStronglyInitial y ∧
        (dgPointsMap a).app (op ⦋0⦌) x = σ.app (op ⦋0⦌)
          (nerveEquiv.symm ((affineAction c).atlasFunctor.obj (tautologicalPoint c))) ∧
        (dgPointsMap p).app (op ⦋0⦌) y = s.app (op ⦋0⦌) (nerveEquiv.symm (origin k H)) ∧
        (dgPointsMap p).app (op ⦋1⦌) E.edge =
          s.app (op ⦋1⦌) (nerve.edgeMk (toTautologicalTorsor c)).edge := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  let A := affineAction c
  obtain ⟨hsa, l, hl, h₀, h₁⟩ := hs
  -- the slice under the trivial torsor
  let v := torsorVertex H η
  let Y' : Prestack k := ⟨Over.mk (sliceEnd v ≫ BG.proj), MorphismProperty.comp_mem
    leftHornInclusions.{u + 1}.rlp _ _ (leftFibrations_sliceEnd v) BG.2⟩
  let p : Y' ⟶ BG := ObjectProperty.homMk (Over.homMk (sliceEnd v) rfl)
  have hp : leftFibrations (Hom.points p) := leftFibrations_sliceEnd v
  -- lifts of the dg points
  obtain ⟨lZ, σ, hlZ, hlZ₀, hlZ₁, hσ⟩ := exists_dgPoints_over h.leftFibrations_points
    (l := nerveMap A.torsorFunctor ▷ Δ[1] ≫ l) (s := nerveMap A.torsorFunctor ≫ s)
    (by rw [ι₁_comp_assoc, h₁, Category.assoc]) (x := ζ.left)
    (by rw [ι₀_comp_assoc, h₀]; exact h.comp_points)
  obtain ⟨lY, τ, hlY, hlY₀, hlY₁, hτ⟩ := exists_dgPoints_over hp
    (l := nerveMap (Translation.forgetPoint k H) ▷ Δ[1] ≫ l)
    (s := nerveMap (Translation.forgetPoint k H) ≫ s)
    (by rw [ι₁_comp_assoc, h₁, Category.assoc]) (x := torsorSlice H η)
    (by rw [ι₀_comp_assoc, h₀]; exact torsorSlice_sliceEnd H η)
  have hlZp : lZ ≫ Z.proj = nerveMap (ActedFunctor.QuotientPoint.forget A) ▷ Δ[1] ≫
      resolutionHomotopy k := by
    rw [← Hom.points_proj f, ← Category.assoc, hlZ, Category.assoc, hl]
    rfl
  have hlZ' := isResolvedLift_of_over (D := nerveMap (ActedFunctor.QuotientPoint.forget A))
    (s := nerveMap A.torsorFunctor ≫ s) (by rw [Category.assoc, hsa]; rfl)
    (by rw [Category.assoc, hl]; rfl) hlZ hσ hlZ₁
  refine ⟨σ, hlZ₀ ▸ hlZ', hσ, ?_⟩
  -- the fibre over the trivial torsor
  let a := strictPullback.fst f p hp
  let f' := strictPullback.snd f p hp
  have hsq : IsPullback (dgPointsMap a) (dgPointsMap f') (dgPointsMap f) (dgPointsMap p) :=
    strictPullback.isPullback_dgPointsMap f p hp
  have hsq' : IsPullback (Hom.points a) (Hom.points f') (Hom.points f) (Hom.points p) :=
    strictPullback.isPullback_points f p hp
  have hT' : nerveMap A.atlasFunctor ≫ nerveMap A.torsorFunctor =
      nerveMap A.unitPoint ≫ nerveMap (Translation.forgetPoint k H) :=
    congrArg nerveMap atlasFunctor_torsorFunctor
  let σ' := hsq.lift (nerveMap A.atlasFunctor ≫ σ) (nerveMap A.unitPoint ≫ τ)
    (by rw [Category.assoc, hσ, Category.assoc, hτ, ← Category.assoc, hT', Category.assoc])
  let l' := hsq'.lift (nerveMap A.atlasFunctor ▷ Δ[1] ≫ lZ) (nerveMap A.unitPoint ▷ Δ[1] ≫ lY)
    (by
      rw [Category.assoc, hlZ, Category.assoc, hlY, ← Category.assoc, ← Category.assoc,
        ← comp_whiskerRight, ← comp_whiskerRight, hT'])
  have hl' : ι₀ ≫ l' = (quotientFibreMap η ζ f.hom h.comp_points).left := by
    refine hsq'.hom_ext ?_ ?_
    · rw [Category.assoc, hsq'.lift_fst, ι₀_comp_assoc, hlZ₀]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, hsq'.lift_snd, ι₀_comp_assoc, hlY₀]
      exact (pullback.lift_snd _ _ _).symm
  have hl₁ : ι₁ ≫ l' = σ' ≫ dgPoints.point (strictPullback f p hp) := by
    refine hsq'.hom_ext ?_ ?_
    · rw [Category.assoc, hsq'.lift_fst, ι₁_comp_assoc, hlZ₁, Category.assoc, ← dgPointsMap_point]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dgPoints.point Z)
        (hsq.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _))
    · rw [Category.assoc, hsq'.lift_snd, ι₁_comp_assoc, hlY₁, Category.assoc, ← dgPointsMap_point]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dgPoints.point Y')
        (hsq.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _))
  have ha : IsInitial (tautologicalPoint c) :=
    Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op (CommAlgCat.of k R)))
  let x := σ'.app (op ⦋0⦌) (ComposableArrows.mk₀ (tautologicalPoint c))
  have hx : IsStronglyInitial x := by
    refine isStronglyInitial_dgPoint_of_point hT _ ?_
    have hr := isResolvedLift_of_over (g := a)
      (D := nerveMap A.atlasFunctor ≫ nerveMap (ActedFunctor.QuotientPoint.forget A))
      (l := nerveMap A.atlasFunctor ▷ Δ[1] ≫ lZ) (s := nerveMap A.atlasFunctor ≫ σ)
      (by rw [Category.assoc, hlZ'.1, Category.assoc])
      (by rw [Category.assoc, hlZp, comp_whiskerRight, Category.assoc]) (hsq'.lift_fst _ _ _)
      (hsq.lift_fst _ _ _) hl₁
    obtain ⟨d, hd⟩ := hr.areNaturallyEquivalent.exists_edge
      (ComposableArrows.mk₀ (tautologicalPoint c))
    obtain ⟨I⟩ := hd.nonempty_invStruct
    have := pointSlice.quasicategory_base (strictPullback f p hp)
    exact IsStronglyInitial.of_invStruct ((congrArg (fun F => IsStronglyInitial
      (F.app (op ⦋0⦌) (ComposableArrows.mk₀ (tautologicalPoint c)))) hl').mpr
        (h.isStronglyInitial_quotientFibreMap hη ha)) I
  -- the trivial torsor over the field
  let y := τ.app (op ⦋0⦌) (nerveEquiv.symm (Translation.origin : Translation k H))
  have hy₀ := dgPointsMap_app_origin hτ
  have hy : IsStronglyInitial y := by
    refine isStronglyInitial_dgPoint_of_point hT _ ((leftFibrations.isStronglyInitial_app_iff_of_rlp
      (rlp_slice_torsorVertex H η hη.1 (isStronglyInitial_ofAlgebraFunctor_ground k)) _).1 ?_)
    exact isStronglyInitial_proj_origin hsa hτ
  have hx₁ : (nerveMap A.unitPoint).app (op ⦋0⦌) (ComposableArrows.mk₀ (tautologicalPoint c)) =
      nerveEquiv.symm (A.unitPoint.obj (tautologicalPoint c)) := ComposableArrows.ext₀ rfl
  have hx₂ : (nerveMap A.atlasFunctor).app (op ⦋0⦌) (ComposableArrows.mk₀ (tautologicalPoint c)) =
      nerveEquiv.symm (A.atlasFunctor.obj (tautologicalPoint c)) := ComposableArrows.ext₀ rfl
  have hσ₁ : σ' ≫ dgPointsMap a = nerveMap A.atlasFunctor ≫ σ := hsq.lift_fst _ _ _
  have hσ₂ : σ' ≫ dgPointsMap f' = nerveMap A.unitPoint ≫ τ := hsq.lift_snd _ _ _
  have hf'x : (dgPointsMap f').app (op ⦋0⦌) x = τ.app (op ⦋0⦌)
      (nerveEquiv.symm (A.unitPoint.obj (tautologicalPoint c))) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hσ₂ (op ⦋0⦌))
      (ComposableArrows.mk₀ (tautologicalPoint c))).trans (congrArg (τ.app (op ⦋0⦌)) hx₁)
  have hax : (dgPointsMap a).app (op ⦋0⦌) x = σ.app (op ⦋0⦌)
      (nerveEquiv.symm (A.atlasFunctor.obj (tautologicalPoint c))) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hσ₁ (op ⦋0⦌))
      (ComposableArrows.mk₀ (tautologicalPoint c))).trans (congrArg (σ.app (op ⦋0⦌)) hx₂)
  let E : SSet.Edge y ((dgPointsMap f').app (op ⦋0⦌) x) :=
    ((nerve.edgeMk (toTautologicalUnit c)).map τ).ofEq rfl hf'x.symm
  refine ⟨strictPullback f p hp, Y', a, f', p, x, y, E, leftFibrations_dgPointsMap p hp, hsq,
    strictPullback.condition f p hp, hx, hy, hax, hy₀, ?_⟩
  exact dgPointsMap_app_toTautologicalUnit hτ

/-- The pushforward of the quotient stack is pointwise. -/
theorem IsAffineQuotient.hasPointwisePushforward (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) : HasPointwisePushforward f := by
  have hT := isEquivalence_toAnimated (k := k)
  obtain ⟨-, -, -, h, -⟩ := exists_affinePushforward f
    (leftFibrations_dgPointsMap f h.leftFibrations_points)
    (isAffineMorphism_dgPointsMap f h.leftFibrations_points hT (h.isAffineMorphism hη))
    (isStableCategory_qcoh BG).quasicategory (isStableCategory_qcoh Z).quasicategory
  exact h

/-- **The values of pushforwards from the quotient stack at the trivial torsor** are the values at
the tautological point of `Spec R`. -/
theorem IsAffineQuotient.exists_bijective_valueAlong (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) {s : nerve (TrivialTorsors k H) ⟶ (dgPoints BG : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) :
    ∃ (σ : nerve (affineAction c).QuotientPoint ⟶ (dgPoints Z : SSet.{u + 1}))
      (hσ : σ ≫ dgPointsMap f = nerveMap (affineAction c).torsorFunctor ≫ s),
      IsResolvedLift (nerveMap (ActedFunctor.QuotientPoint.forget _)) ζ.left σ ∧
      ∀ {N : StableHomotopy (isStableCategory_qcoh BG)}
        {W : StableHomotopy (isStableCategory_qcoh Z)} (θ : (hoPull f).obj N ⟶ W),
        (∀ M, Function.Bijective fun φ : M ⟶ N => (hoPull f).map φ ≫ θ) →
        Function.Bijective (valueAlong θ hσ (p := (affineAction c).atlasFunctor.obj
          (tautologicalPoint c)) (toTautologicalTorsor c)) := by
  obtain ⟨σ, hσ', hσ, X', Y', a, f', p, x, y, E, hp, hsq, w, hx, hy, hax, hpy, hE⟩ :=
    h.exists_fibreSquare hη hs
  exact ⟨σ, hσ, hσ', fun θ hθ => bijective_nerveValuesOver w E hσ _ hpy hax hE θ
    (h.hasPointwisePushforward hη) hp hsq hθ hy hx⟩

end MainEquivalence

end
