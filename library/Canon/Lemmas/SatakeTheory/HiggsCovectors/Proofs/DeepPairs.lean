import Canon.Lemmas.CategoryTheory.Triangulated.DetectedRetracts
import Canon.Lemmas.LanglandsStatement.Whittaker.DeepAtlas
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasCorepresenting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.GerbeShriekBound
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.PairCoefficients
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.ChartFiniteness
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.CoefficientMaps

/-!
# Coefficients of deep pairs are corepresented in high degrees

If the lines of the positive roots of a pair have no sections, the bundles with its torus bundle are
an affine space, whose map to the stack of bundles is affine. So the coefficient of the pair is
corepresented by a crystal in degrees at least the dimension of the stack of bundles.

## Main results

* `SatakeTheory.MainEquivalence.exists_isGE_of_hasUnitValues`: half-twisted shriek images.
* `LanglandsStatement.CharacterPair.exists_isGE_of_isDeep`: the coefficient of a deep pair.
* `LanglandsStatement.CharacterPair.isGE_of_hasCoefficient_iff`: objects that see the coefficient
  are in these degrees.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Pretriangulated ClassicalLanglands HopfAlgebra
  DerivedGeometry InfinityCat SSet LanglandsStatement SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (QCoh structureSheaf isStableCategory_qcoh underlyingPullback)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open CategoryTheory.Triangulated (NoMaps)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open Opposite (op)
open scoped ZeroObject

namespace CategoryTheory.Triangulated

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Preadditive A] [Preadditive C]
  [HasShift A ℤ] [HasShift B ℤ] [HasShift C ℤ]

/-- Maps from a translate. -/
theorem noMaps_shift_iff [∀ n : ℤ, (shiftFunctor A n).Additive] (y M : A) (n j : ℤ) :
    NoMaps (y⟦-n⟧) M j ↔ NoMaps y M (j + n) := by
  rw [NoMaps, NoMaps, ← subsingleton_iff_forall_eq, ← subsingleton_iff_forall_eq]
  exact (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor A (-n))).homEquiv.trans
    ((Iso.refl _).homCongr
      ((shiftFunctorAdd' A (j + n) (-n) j (by lia)).app M).symm)).subsingleton_congr).symm

/-- Maps from a summand of the value of a left adjoint. -/
theorem noMaps_iff_of_isUniversalArrowTo {J : A ⥤ B} [J.Full] [J.Faithful] [J.CommShift ℤ]
    {F : B ⥤ C} [F.CommShift ℤ] {x : C} {b : B} {η : x ⟶ F.obj b} (hη : F.IsUniversalArrowTo η)
    {a : A} (r : Retract (J.obj a) b) (hr : ∀ (M : A) (g : b ⟶ J.obj M), r.r ≫ r.i ≫ g = g)
    (M : A) (j : ℤ) : NoMaps a M j ↔ NoMaps x (F.obj (J.obj M)) j := by
  rw [NoMaps, NoMaps, ← subsingleton_iff_forall_eq, ← subsingleton_iff_forall_eq]
  refine (Functor.FullyFaithful.ofFullyFaithful J).homEquiv.subsingleton_congr.trans (Iff.trans ?_
    ((Equiv.ofBijective _ (hη (J.obj (M⟦j⟧)))).trans
      ((Iso.refl _).homCongr (((J ⋙ F).commShiftIso j).app M))).subsingleton_congr)
  refine ⟨fun _ => ⟨fun u v => ?_⟩, fun _ => ⟨fun u v => ?_⟩⟩
  · rw [← hr _ u, ← hr _ v, Subsingleton.elim (r.i ≫ u) (r.i ≫ v)]
  · rw [← Category.id_comp u, ← Category.id_comp v, ← r.retract, Category.assoc, Category.assoc,
      Subsingleton.elim (r.r ≫ u) (r.r ≫ v)]

end CategoryTheory.Triangulated

/-- Polynomial rings are smooth, and the rank of their differentials is the number of variables. -/
theorem SatakeTheory.MainEquivalence.smooth_and_rankAtStalk_le {k : Type u} [Field k] {n : ℕ}
    {R : CommAlgCat.{u} k} (h : R = CommAlgCat.of k (MvPolynomial (Fin n) k)) :
    Algebra.Smooth k R ∧ ∀ p, Module.rankAtStalk (R := R) Ω[R⁄k] p ≤ n := by
  subst h
  let b := KaehlerDifferential.mvPolynomialBasis k (Fin n)
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  refine ⟨⟨inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial (Fin n) k)),
    inferInstanceAs (Algebra.FinitePresentation k (MvPolynomial (Fin n) k))⟩, fun p => ?_⟩
  change Module.rankAtStalk (R := MvPolynomial (Fin n) k) Ω[MvPolynomial (Fin n) k⁄k] p ≤ n
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Module.finrank_eq_card_basis b,
    Fintype.card_fin, Nat.cast_id]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {t : Triangulated.TStructure (HoHalfTwisted L)}
  {δ : ℤ}

namespace SatakeTheory.MainEquivalence

/-- **Half-twisted shriek images** of compact crystals with unit values are compact and bounded
below. -/
theorem exists_isGE_of_hasUnitValues (hH : IsReductive k H) (ht : IsChartTStructure t)
    (hδ : (Bun.toBase (C := X) (G := hopfGroup k H)).IsSmoothOfDimension δ) {R : CommAlgCat.{u} k}
    [Algebra.Smooth k R] {n : ℕ} (hr : ∀ p, Module.rankAtStalk (R := R) Ω[R⁄k] p ≤ n)
    {Y : Over (Spec (.of k))} (i : (algSpec (CommRingCat.of k)).obj (op R) ≅ Y)
    (h : (schemePointsPrestack Y).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    {M : (QCoh (schemeDeRham Y) : SSet.{u + 1}) _⦋0⦌} (hM : HasUnitValues M)
    (hM' : SSet.IsCardinalCompact.{u} Cardinal.aleph0 M) :
    ∃ y : HoHalfTwisted L, factorsFiniteSums.{u} _ y ∧ t.IsGE y (δ - n) ∧
      ∀ (N : HoHalfTwisted L) (j : ℤ), NoMaps y N j ↔
        NoMaps (C := StableHomotopy (isStableCategory_qcoh (schemeDeRham Y))) (hoObj M)
          ((StableHomotopy.map _ _ (underlyingPullback (deRhamMap h))).obj ((onGerbe L).obj N))
            j := by
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  obtain ⟨I, a, hsm, hlift, ha⟩ := exists_smooth_gerbeCharts hH X L
  obtain ⟨B, η, hη⟩ := exists_isUniversalArrow_deRhamMap_of_charts (squareRootGerbe L) a ha hsm
    (fun i b hb => by
      have := hsm i
      obtain ⟨c, m, n', huniv, hn, hc⟩ :=
        exists_smooth_coproduct_squareRootGerbe_bunStack L (hlift i) b
      exact ⟨c, m, n', hc, hn, huniv⟩) i.hom h hM
  have hB := hη.isCardinalCompact (Prestack.preservesFilteredColimits_underlyingPullback_field _)
    hM'
  obtain ⟨G, ρ, hG, hρ⟩ := exists_halfTwisted_summand L B
  let hQ := isStableCategory_qcoh (squareRootGerbe L).deRham
  let hY := isStableCategory_qcoh (schemeDeRham Y)
  let F : StableHomotopy hQ ⥤ StableHomotopy hY :=
    StableHomotopy.map hQ hY (underlyingPullback (deRhamMap h))
  obtain ⟨_, -⟩ : ∃ _ : F.CommShift ℤ, F.IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨_, -⟩ : ∃ _ : (onGerbe L).CommShift ℤ, (onGerbe L).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1} (preservesSmallColimits_halfTwisted_ι L)
  obtain ⟨_, _⟩ : (onGerbe L).Full ∧ (onGerbe L).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  let B' : StableHomotopy hQ := hoObj B
  let M' : StableHomotopy hY := hoObj M
  let η' : M' ⟶ F.obj B' := SSet.Truncated.HomotopyCategory.homMk η.toTruncated
  have hη' : F.IsUniversalArrowTo η' := fun W => hη.bijective_homMk W.as.as
  let A : HoHalfTwisted L := hoObj ⟨G, hG⟩
  refine ⟨A, ?_, ⟨(ht _ _).2.2 fun z _ hz m hm => ?_⟩, Triangulated.noMaps_iff_of_isUniversalArrowTo
    (J := onGerbe L) hη' (a := A) ρ fun N g => (hρ _ N.as.as.2).2 g⟩
  · exact (StableHomotopy.isCardinalCompact_iff (isCocomplete_halfTwisted L) _).1
      ((isClosedUnderSmallColimits_halfTwisted L).isCardinalCompact
        (Prestack.isCocomplete_qcoh (squareRootGerbe L).deRham) ⟨G, hG⟩
        (isCardinalCompact_of_retract ρ hB))
  · let r : Retract ((onGerbe L).obj A) B' := ρ
    exact (Joint.isZero_chartCohomology_of_isUniversalArrow hH hδ hr i h hM hη
      (by lia) z hz).of_mono (r.map (Joint.chartCohomology z m)).i

end SatakeTheory.MainEquivalence

namespace LanglandsStatement.CharacterPair

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {w : CharacterPair P X} {U₀ U₁ : X.left.Opens}
  {r : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}
  {e : (QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}

/-- **The coefficient of a deep pair is corepresented** by a crystal in degrees at least the
dimension of the stack of bundles. -/
theorem exists_isGE_of_isDeep (hH : IsReductive k H) (he : IsExponentialCrystal e)
    (ht : IsChartTStructure t)
    (hδ : (Bun.toBase (C := X) (G := hopfGroup k H)).IsSmoothOfDimension δ) (hw : w.IsDeep)
    (hc : w.IsCoefficient r e coeff) :
    ∃ y : HoHalfTwisted L, factorsFiniteSums.{u} _ y ∧ t.IsGE y δ ∧
      ∀ (M : HoHalfTwisted L) (j : ℤ), NoMaps y M j ↔
        NoMaps (C := StableHomotopy (isStableCategory_qcoh (Prestack.point k)))
          (hoObj (structureSheaf _))
          ((StableHomotopy.map (isStableCategory_halfTwisted L) _ coeff).obj M) j := by
  have := quasicategory_dgAlgebra k
  obtain ⟨χ, d, V, hV, i, -, hd, hc⟩ := hc
  obtain ⟨n, a₀, rfl, ha₀, ⟨hinit⟩⟩ := BunUnipotentPoint.exists_isInitial hH hw hd
  let N := bunUnipotentStack P.toBorelTorus X w.torsor
  let f := rootSection (bunUnipotentToBunGroup P.toBorelTorus X w.torsor) i
  let ε : N.p.obj a₀ ≅ CommAlgCat.of k (MvPolynomial (Fin n) k) := eqToIso ha₀
  obtain ⟨x, hx, h⟩ := exists_forall_eq_zero_iff hH (deRhamMap f) he (deRhamMap χ) hc (N := 0) ε
    fun a => ⟨a, 𝟙 a, hinit.to a, Fin.elim0,
      fun S j v => ⟨j, ⟨Category.id_comp _, fun t => t.elim0⟩,
        fun t ht => (Category.id_comp _).symm.trans ht.1⟩,
      fun f₁ f₀ => ⟨f₁, ⟨Category.id_comp _, hinit.hom_ext _ _⟩,
        fun t ht => (Category.id_comp _).symm.trans ht.1⟩⟩
  obtain ⟨hN, hpath⟩ := bunUnipotent_points_small_contractible hH P.toBorelTorus X w.torsor
  obtain ⟨v, y, hv, hy, -⟩ := exists_untwist_hom_equiv hN hpath hx hc
  let Y := ClassicalPrestack.pointSpec (X := N) a₀
  let g := ClassicalPrestack.pointFunctor N (𝟙 Y)
  obtain ⟨-, hdual, -, hval⟩ := he.1.untwisted_pullback (deRhamMap g) (deRhamMap χ) hx hv hy
  obtain ⟨hs, hr⟩ : Algebra.Smooth k (N.p.obj a₀) ∧
      ∀ p, Module.rankAtStalk (R := N.p.obj a₀) Ω[N.p.obj a₀⁄k] p ≤ n :=
    smooth_and_rankAtStalk_le ha₀
  have : LocallyOfFiniteType Y.hom := locallyOfFiniteType_algSpec (N.p.obj a₀)
  have : IsSeparated Y.hom := isSeparated_algSpec (N.p.obj a₀)
  obtain ⟨A, hA, hA', hj⟩ := exists_isGE_of_hasUnitValues hH ht hδ hr (Iso.refl Y)
    (BasedFunctor.comp g f) hval (isCardinalCompact_of_isDualisable_schemeDeRham (X := Y)
      ((algSpec (CommRingCat.of k)).map ε.hom.op) (isEquivalence_toAnimated k) hdual)
  have : Limits.HasCoproducts.{u} (HoHalfTwisted L) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  exact ⟨A⟦-(n : ℤ)⟧, (factorsFiniteSums.{u} _).le_shift _ _ hA,
    t.isGE_shift A (δ - n) (-n) δ (by lia),
    fun M j => (Triangulated.noMaps_shift_iff _ _ _ _).trans ((hj M _).trans (h M j).symm)⟩

/-- **An object that sees the coefficient of a deep pair** is in degrees at least the dimension of
the stack of bundles. -/
theorem isGE_of_hasCoefficient_iff (hH : IsReductive k H) (he : IsExponentialCrystal e)
    (ht : IsChartTStructure t)
    (hδ : (Bun.toBase (C := X) (G := hopfGroup k H)).IsSmoothOfDimension δ) (hw : w.IsDeep)
    {y : HoHalfTwisted L} (hy : factorsFiniteSums.{u} _ y)
    (h : ∀ (M : HoHalfTwisted L) n, w.HasCoefficient r e M n ↔ ¬ NoMaps y M n) :
    t.IsGE y δ := by
  have := quasicategory_dgAlgebra k
  obtain ⟨coeff, hc⟩ : ∃ coeff, w.IsCoefficient r e coeff := by
    by_contra hn
    exact (h 0 0).1 (fun coeff hc => (hn ⟨coeff, hc⟩).elim) fun _ =>
      ((shiftFunctor _ (0 : ℤ)).map_isZero (Limits.isZero_zero _)).eq_of_tgt _ _
  obtain ⟨y₁, hy₁, hδ₁, h₁⟩ := exists_isGE_of_isDeep hH he ht hδ hw hc
  obtain ⟨_, hp⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hH X L).1
  have : LocallySmall.{u} (HoHalfTwisted L) := locallySmall_hoFunctor hp.2.1
  have : Limits.HasCoproducts.{u} (HoHalfTwisted L) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  have : (t.ge δ).IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ => (t.isGE₂ T hT δ ⟨h₁⟩ ⟨h₃⟩).ge
  have : (t.ge δ).IsStableUnderRetracts := ⟨fun {M N} ρ hN =>
    ((t.isGE_iff_orthogonal (δ - 1) δ (by lia) M).2 fun Z f hZ => by
      rw [← Category.comp_id f, ← ρ.retract, ← Category.assoc,
        (t.isGE_iff_orthogonal (δ - 1) δ (by lia) N).1 ⟨hN⟩ Z (f ≫ ρ.i) hZ,
        Limits.zero_comp]).ge⟩
  refine ⟨Triangulated.CompactThick.prop_of_forall_eq_zero.{u} (t.ge δ) (fun J M hM => ?_) hy hy₁
    (fun M hM => ?_) hδ₁.ge⟩
  · have : Limits.PreservesColimitsOfShape (Discrete J) (onGerbe L) :=
      FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_halfTwisted L)
        (preservesSmallColimits_halfTwisted_ι L) J
    exact (ht δ _).2.2 fun z _ hz m hm => (Limits.isColimitOfPreserves
      (onGerbe L ⋙ Joint.chartCohomology z m) (Limits.coproductIsCoproduct M)).isZero_pt
        (Functor.isZero _ fun j => (ht δ _).2.1 (hM j.as) z hz m hm)
  · have key (z : HoHalfTwisted L) : (∀ f : z ⟶ M, f = 0) ↔ NoMaps z M 0 := by
      rw [NoMaps, ← subsingleton_iff_forall_eq, ← subsingleton_iff_forall_eq]
      exact ((Iso.refl z).homCongr ((shiftFunctorZero _ ℤ).app M).symm).subsingleton_congr
    rw [key, h₁] at hM
    rw [key]
    exact not_not.1 fun hn => (h M 0).2 hn coeff hc hM

end LanglandsStatement.CharacterPair

end
