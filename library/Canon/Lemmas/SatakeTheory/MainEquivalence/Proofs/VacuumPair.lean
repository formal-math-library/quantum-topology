/-
The vacuum coefficient as the coefficient of a pair without zeros.
-/
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.Dimension
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionCharacter
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterUnique
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.PairCoefficients
import Canon.Lemmas.SatakeTheory.HiggsCovectors.RootDifferentials
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.CoefficientMaps

/-!
# The vacuum object is that of a pair without zeros

Two coefficients of half-twisted crystals for the same pair are zero in the same degrees: the
characters of the pair agree, the bundles with fixed torus bundle have one dimension, and square
roots of a line there are isomorphic. The root character is that of isomorphisms of the lines
of the simple roots with the canonical bundle, so the coefficient that a vacuum object corepresents
is the coefficient of a pair without zeros.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_coefficient_equiv`: coefficients of translates.
* `LanglandsStatement.CharacterPair.IsCoefficient.noMaps_iff`: coefficients of one pair.
* `SatakeTheory.MainEquivalence.IsVacuumObject.exists_isCoefficient`: the pair of a vacuum object.
* `SatakeTheory.MainEquivalence.exists_isRegularAt`: its coefficients and the maps from the object.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Simplicial
  ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat SSet DerivedGeometry.ClassicalPrestack
  LanglandsStatement SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence Triangulated
open DerivedGeometry.Prestack (QCoh structureSheaf underlyingPullback isStableCategory_qcoh)

/-- **Maps to the affine line are determined by their values.** -/
theorem LanglandsStatement.eq_of_lineValue_eq {k : Type u} [Field k] {Y : ClassicalPrestack k}
    {χ χ' : Y.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
    (h : ∀ y, lineValue χ y = lineValue χ' y) : χ = χ' := by
  have key {R : CommAlgCat.{u} k} {z : (affineLine k).obj} (w : (affineLine k).p.obj z = R) :
      z = affineLine.point k R ((eqToHom w).hom (affineLine.coord k z)) := by
    subst w
    rfl
  have hobj (y : Y.obj) : χ.obj y = χ'.obj y :=
    (key (χ.w_obj y)).trans ((congrArg _ (h y)).trans (key (χ'.w_obj y)).symm)
  obtain ⟨F, hF⟩ := χ
  obtain ⟨F', hF'⟩ := χ'
  obtain rfl : F = F' := CategoryTheory.Functor.ext hobj fun y y' m =>
    CategoryOfElements.ext _ _ _ ((Functor.congr_hom hF m).trans (Eq.symm (by
      change (affineLine k).p.map (eqToHom (hobj y) ≫ F'.map m ≫ eqToHom (hobj y').symm) = _
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
        show (affineLine k).p.map (F'.map m) = _ from Functor.congr_hom hF' m]
      simp)))
  rfl

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H Λ : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

include hH

/-- **Coefficients of translates**: the maps from the unit to the cohomology of a translate of a
crystal, twisted by an exponential crystal, are those to the translate of the cohomology, also if
this is read along an equivalent functor. -/
theorem SatakeTheory.CoarseFunctor.nonempty_coefficient_equiv {P : BorelTorus k H Λ}
    {F : SchemeTorsor P.torusGroup X} {Y : ClassicalPrestack k} {L : StackLine Y}
    {f f' : (bunUnipotentStack P X F).deRham ⟶ (squareRootGerbe L).deRham}
    (hf : AreNaturallyEquivalent (underlyingPullback f) (underlyingPullback f'))
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    (ψ : (bunUnipotentStack P X F).deRham ⟶ (affineLine k).deRham) {m : ℤ}
    {c c' : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
    (hc : IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback f)
      ((underlyingPullback ψ).app _ e) m c)
    (hc' : IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback f')
      ((underlyingPullback ψ).app _ e) m c') (M : HoHalfTwisted L) (n : ℤ) :
    Nonempty ((unitObject (Prestack.point k) ⟶ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) c).obj (M⟦n⟧)) ≃
      (unitObject (Prestack.point k) ⟶ ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) c').obj M)⟦n⟧)) := by
  obtain ⟨hN, hpath⟩ := bunUnipotent_points_small_contractible hH P X F
  obtain ⟨x, hx⟩ := he.1.exists_isTensorWith_pullback ψ
  obtain ⟨w, y, hw, hy, h⟩ := exists_untwist_hom_equiv hN hpath hx hc
  obtain ⟨w', y', hw', hy', h'⟩ := exists_untwist_hom_equiv hN hpath hx hc'
  have hS := fun W : Prestack k => isStableCategory_qcoh W
  have := fun W : Prestack k => (hS W).quasicategory
  let R := fun g : (bunUnipotentStack P X F).deRham ⟶ (squareRootGerbe L).deRham =>
    StableHomotopy.map (isStableCategory_halfTwisted L) (hS _)
      ((halfTwisted L).ι ≫ underlyingPullback g)
  let C := StableHomotopy.map (isStableCategory_halfTwisted L) (hS (Prestack.point k))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := hS _)
    (F := (halfTwisted L).ι ≫ underlyingPullback f')
    (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_halfTwisted_ι L)
      (Prestack.preservesSmallColimits_underlyingPullback_field _))
  have hV (W : Prestack k) (V : StableHomotopy (hS W)) (n : ℤ) :
      InfinityCat.IsShift (QCoh W : SSet.{u + 1}) n V.as.as (V⟦n⟧).as.as :=
    let _ := suspensionHasShift (hS W)
    (isShift_iff (suspensionShiftIso (hS _)) (hS _) n _ _).2 ⟨Iso.refl _⟩
  have hV₀ (W : Prestack k) (V : StableHomotopy (hS W)) :
      InfinityCat.IsShift (QCoh W : SSet.{u + 1}) 0 V.as.as V.as.as :=
    let _ := suspensionHasShift (hS W)
    (isShift_iff (suspensionShiftIso (hS _)) (hS _) 0 _ _).2 ⟨(shiftFunctorZero _ ℤ).app _⟩
  obtain ⟨σ⟩ := h (a := (M⟦n⟧).as.as) (hV₀ _ ((R f).obj (M⟦n⟧))) (hV₀ _ ((C c).obj (M⟦n⟧)))
  obtain ⟨τ⟩ := h' (a := M.as.as) (hV _ ((R f').obj M) n) (hV _ ((C c').obj M) n)
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L) (hD := hS _)
    (hf.comp_left (halfTwisted L).ι)
  have hxy := (he.1.untwisted_pullback (𝟙 _) ψ hx hw hy).1
  have hxy' := (he.1.untwisted_pullback (𝟙 _) ψ hx hw' hy').1
  rw [Prestack.underlyingPullback_id] at hxy hxy'
  have j : Nonempty (hoObj y ≅ hoObj y') := by
    let _ := suspensionHasShift (hS (bunUnipotentStack P X F).deRham)
    obtain ⟨j⟩ := (isShift_iff (suspensionShiftIso (hS _)) (hS _) (-m) _ _).1 hxy
    obtain ⟨j'⟩ := (isShift_iff (suspensionShiftIso (hS _)) (hS _) (-m) _ _).1 hxy'
    exact ⟨j.symm ≪≫ j'⟩
  exact ⟨σ.symm.trans ((j.some.homCongr
    (i.app (M⟦n⟧) ≪≫ ((R f').commShiftIso n).app M)).trans τ)⟩

variable {P : Pinning k H Λ} {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Two coefficients of one pair are zero in the same degrees.** -/
theorem LanglandsStatement.CharacterPair.IsCoefficient.noMaps_iff {w : CharacterPair P X}
    {U₀ U₁ : X.left.Opens} {t : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}
    (ht : IsCechTrace U₀ U₁ t) {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialCrystal e)
    {c c' : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
    (hc : w.IsCoefficient t e c) (hc' : w.IsCoefficient t e c') (M : HoHalfTwisted L) (n : ℤ) :
    NoMaps (unitObject (Prestack.point k)) ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) c).obj M) n ↔
      NoMaps (unitObject (Prestack.point k)) ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) c').obj M) n := by
  obtain ⟨χ, d, V, hV, i, hχ, hd, hc⟩ := hc
  obtain ⟨χ', d', V', hV', i', hχ', hd', hc'⟩ := hc'
  obtain rfl := eq_of_lineValue_eq (Y := bunUnipotentStack P.toBorelTorus X w.torsor)
    (hχ.lineValue_eq hH ht hχ')
  obtain ⟨_, _, a₀, ha₀, -⟩ :=
    BunUnipotentPoint.exists_atlasPoint_curve hH P.toBorelTorus X w.torsor
  obtain rfl : d = d' := by
    let a : BorelTorus.BunFixedTorus P.toBorelTorus X w.torsor :=
      ⟨⟨_, a₀.borel.torsor⟩, a₀.toFixed, a₀.fixed⟩
    have : Nonempty (BorelTorus.BunFixedTorus.toBase.obj a).left := by
      change Nonempty (PrimeSpectrum a₀.borel.algebra)
      rw [ha₀]
      infer_instance
    exact hd.unique hd' a
  obtain ⟨j, hj, hj'⟩ := exists_rootSection_iso hH i i'
  let α : rootSection (bunUnipotentToBunGroup P.toBorelTorus X w.torsor) i ⟶
      rootSection (bunUnipotentToBunGroup P.toBorelTorus X w.torsor) i' :=
    { app z := (j z).hom
      naturality _ _ g := hj' g
      isHomLift' z := IsHomLift.of_fac' _ _ _ rfl rfl <|
        (congrArg (bunStack X (hopfGroup k H)).p.map (hj z)).trans <|
          (CategoryTheory.Functor.map_id _ _).trans <| by
            rw [Category.id_comp]
            exact (eqToHom_trans (C := CommAlgCat.{u} k) rfl rfl).symm }
  have hα := LanglandsTheory.areNaturallyEquivalent_underlyingPullback_deRhamMap α
  obtain ⟨σ⟩ := nonempty_coefficient_equiv hH (areNaturallyEquivalent_refl _) he _ hc hc M n
  obtain ⟨τ⟩ := nonempty_coefficient_equiv hH hα he _ hc hc' M n
  rw [NoMaps, NoMaps, ← subsingleton_iff_forall_eq, ← subsingleton_iff_forall_eq]
  exact (σ.symm.trans τ).subsingleton_congr

/-- **The pair of a vacuum object** has no zeros, and the object corepresents its coefficient. -/
theorem SatakeTheory.MainEquivalence.IsVacuumObject.exists_isCoefficient {θ : X.left.Modules}
    {y : HoHalfTwisted L} (hy : IsVacuumObject P θ y) :
    ∃ (w₀ : CharacterPair P X) (U₀ U₁ : X.left.Opens)
      (r : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k)
      (e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
      (c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)), (∀ x, w₀.IsRegularAt x) ∧
        IsCechTrace U₀ U₁ r ∧ IsExponentialCrystal e ∧ w₀.IsCoefficient r e c ∧
          Nonempty (coyoneda.obj (.op y) ≅ StableHomotopy.map (isStableCategory_halfTwisted L)
            (isStableCategory_qcoh (Prestack.point k)) c ⋙
              coyoneda.obj (.op (unitObject (Prestack.point k)))) := by
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  obtain ⟨F, ψ, e, d, V, hV, i, c, -, hψ, he, hd, hc, σ⟩ := hy
  obtain ⟨f, U₀, U₁, r, hr, hf⟩ := (isRootCharacter_iff hH).1 hψ.isRootCharacter
  refine ⟨⟨F, fun α => (f α).hom⟩, U₀, U₁, r, e, c, fun x α => ?_, hr, he,
    ⟨ψ, d, V, hV, i, hf, hd, hc⟩, σ⟩
  obtain ⟨U, hx, s, hs⟩ := SplitTorus.exists_local_sections F x
  exact ⟨U, hx, SplitTorus.sectionFrame F hs α.1,
    (SplitTorus.isTrivializingSection_sectionFrame F hs α.1).map_iso (f α)⟩

/-- **The vacuum object is that of a pair without zeros**: it has maps to a crystal exactly in the
degrees in which the crystal has a coefficient for this pair. -/
theorem SatakeTheory.MainEquivalence.exists_isRegularAt {θ : X.left.Modules}
    {y : HoHalfTwisted L} (hy : IsVacuumObject P θ y) :
    ∃ (w₀ : CharacterPair P X) (U₀ U₁ : X.left.Opens)
      (r : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k)
      (e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌), (∀ x, w₀.IsRegularAt x) ∧
        IsCechTrace U₀ U₁ r ∧ IsExponentialCrystal e ∧
          ∀ M n, w₀.HasCoefficient r e M n ↔ ¬ NoMaps y M n := by
  obtain ⟨w₀, U₀, U₁, r, e, c, hw₀, hr, he, hw, ⟨σ⟩⟩ := hy.exists_isCoefficient hH
  obtain ⟨_, _, _, _, _, _, _, hc⟩ := id hw
  have key (M : HoHalfTwisted L) (n : ℤ) : NoMaps y M n ↔
      NoMaps (unitObject (Prestack.point k)) ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) c).obj M) n := by
    obtain ⟨τ⟩ := nonempty_coefficient_equiv hH (areNaturallyEquivalent_refl _) he _ hc hc M n
    rw [NoMaps, NoMaps, ← subsingleton_iff_forall_eq, ← subsingleton_iff_forall_eq]
    exact ((σ.app (M⟦n⟧)).toEquiv.trans τ).subsingleton_congr
  exact ⟨w₀, U₀, U₁, r, e, hw₀, hr, he, fun M n => ⟨fun h h' => h c hw ((key M n).1 h'),
    fun h c' hc' h' => h ((key M n).2 ((hc'.noMaps_iff hH hr he hw M n).1 h'))⟩⟩

end
