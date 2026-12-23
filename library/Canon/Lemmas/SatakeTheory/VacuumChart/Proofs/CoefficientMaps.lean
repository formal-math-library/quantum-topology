import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasDualisable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasFreeInvariance
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CoefficientCorepresented
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Restriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral

/-!
# Coefficients and maps on an atlas

Twisted cohomology is right adjoint to tensoring the untwisted sheaf with complexes, and on an
atlas this sheaf is a translate of the inverse of the twist. So the cohomology of a half-twisted
crystal on the bundles with fixed torus bundle, twisted by an exponential crystal, is computed on an
affine space over which this stack is contractible: by the maps from the inverse exponential crystal
to the translates of the crystal.

## Main results

* `SatakeTheory.CoarseFunctor.exists_untwist_adjunction`: twisted cohomology as a right adjoint.
* `SatakeTheory.CoarseFunctor.exists_untwist_hom_equiv`: maps out of the untwisted sheaf.
* `SatakeTheory.CoarseFunctor.isHomotopyEquivalence_pointRestriction`: restriction to an atlas.
* `SatakeTheory.CoarseFunctor.exists_forall_eq_zero_iff`: coefficients and maps on an atlas.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsStatement Simplicial SSet BunUnipotent InfinityCat
open DerivedGeometry.Prestack (QCoh structureSheaf underlyingPullback isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)

namespace SatakeTheory.CoarseFunctor

/-- **Maps from the values of a left adjoint** to a translate of an object are maps to the translate
of the value of the right adjoint. -/
theorem nonempty_hom_equiv_of_isShift {C D : SSet.QCat.{u}} {Ψ : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction Ψ G) (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj)
    {d d' : D.obj _⦋0⦌} {x x' : C.obj _⦋0⦌} {n : ℤ} (hd : IsShift D.obj n d d')
    (i : hoObj (G.hom.app _ d) ≅ hoObj x) (hx : IsShift C.obj n x x') (c : C.obj _⦋0⦌) :
    Nonempty ((hoObj (Ψ.hom.app _ c) ⟶ hoObj d') ≃ (hoObj c ⟶ hoObj x')) := by
  have := hC.quasicategory
  have := hD.quasicategory
  obtain ⟨hG, hG₀⟩ := adj.preservesPushouts_and_zero_of_stable hC hD
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hD) _)
  let := suspensionHasShift hC
  let := hoPreadditive hC
  obtain ⟨i'⟩ := (isShift_iff (suspensionShiftIso hC) hC n _ _).1
    (hd.map fun _ _ => isSuspension_map hG hG₀)
  obtain ⟨j⟩ := (isShift_iff (suspensionShiftIso hC) hC n _ _).1 hx
  exact ⟨(adj.homotopyCategoryAdjunction.homEquiv (hoObj c) (hoObj d')).trans
    ((Iso.refl _).homCongr (i'.symm ≪≫ (shiftFunctor (hoFunctor.obj C.obj) n).mapIso i ≪≫ j))⟩

variable {k : Type u} [Field k] [CharZero k]

section Untwist

variable {N : ClassicalPrestack k}
  (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))
  (hpath : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌),
    N.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
      IsContractible (Eventual.conePoints N.pointsProjection
        (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y))
  {Y : SSet.{u + 1}} {Q : Y ⟶ QCoh N.deRham} {x x' : (QCoh N.deRham : SSet.{u + 1}) _⦋0⦌} {m : ℤ}
  (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ QCoh N.deRham)
    (SSet.const (structureSheaf N.deRham)))
  {c : Y ⟶ QCoh (Prestack.point k)} (hc : IsTwistedCohomology Q x m c)

include hN hpath hx hc

/-- **Twisted cohomology is a right adjoint** of a functor that takes the unit to the untwisted
sheaf. -/
theorem exists_untwist_adjunction :
    ∃ (w : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (y : (QCoh N.deRham : SSet.{u + 1}) _⦋0⦌),
      IsShift (QCoh (Prestack.point k) : SSet.{u + 1}) (-m) (structureSheaf (Prestack.point k)) w ∧
        IsTensorWith x' (SSet.const ((underlyingPullback (Prestack.toPoint N.deRham)).app _ w) :
          Δ[0] ⟶ QCoh N.deRham) (SSet.const y) ∧
        ∃ (Ψ : (⟨QCoh (Prestack.point k), (isStableCategory_qcoh _).quasicategory⟩ :
            SSet.QCat.{u + 1}) ⟶ ⟨QCoh N.deRham, (isStableCategory_qcoh _).quasicategory⟩)
          (G : _ ⟶ _) (_ : InfinityCat.Adjunction Ψ G),
          Nonempty (hoObj (Ψ.hom.app _ (structureSheaf (Prestack.point k))) ≅ hoObj y) ∧
            AreNaturallyEquivalent c (Q ≫ G.hom) := by
  have := quasicategory_dgAlgebra k
  have hS := isStableCategory_qcoh N.deRham
  have hP := isStableCategory_qcoh (Prestack.point k)
  have := hS.quasicategory
  have := hP.quasicategory
  obtain ⟨w, y, Ψ, hw, hy, hT, hR⟩ := hc.exists_untwist_deRham_field hN hpath hx
  have hM := N.isPresentablySymmetricMonoidal_qcoh_deRham hN hpath
    (isCoCartesianFamily_moduleFamilyProj k)
  obtain ⟨_, hpM⟩ := hM.1
  let C : SSet.QCat.{u + 1} := ⟨(QCoh (Prestack.point k) : SSet.{u + 1}), hP.quasicategory⟩
  let D : SSet.QCat.{u + 1} := ⟨(QCoh N.deRham : SSet.{u + 1}), hS.quasicategory⟩
  let F : C ⟶ D := ObjectProperty.homMk Ψ
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects F fun d =>
    exists_isStronglyFinal_overObjects (Prestack.isPresentable_qcoh_point inferInstance)
      (hasSmallFillers_of_locallySmall hpM.2.1) Ψ
      ((preservesSmallColimits_iff _).1 (preservesSmallColimits_of_isTensorWith_pullback hM hT)) d
  obtain ⟨e, he⟩ := exists_invertibleEdge_of_isTensorWith hT
  have : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class e).1 he
  let j := asIso (Truncated.HomotopyCategory.homMk e.toTruncated)
  exact ⟨w, y, hw, hy, F, G, adj, ⟨j⟩, (isRightAdjointOn_iff adj Q c).1 hR⟩

/-- **Twisted cohomology is maps from the untwisted sheaf**, in all degrees. -/
theorem exists_untwist_hom_equiv :
    ∃ (w : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (y : (QCoh N.deRham : SSet.{u + 1}) _⦋0⦌),
      IsShift (QCoh (Prestack.point k) : SSet.{u + 1}) (-m) (structureSheaf (Prestack.point k)) w ∧
        IsTensorWith x' (SSet.const ((underlyingPullback (Prestack.toPoint N.deRham)).app _ w) :
          Δ[0] ⟶ QCoh N.deRham) (SSet.const y) ∧
        ∀ {a : Y _⦋0⦌} {n : ℤ} {z : (QCoh N.deRham : SSet.{u + 1}) _⦋0⦌}
          {z' : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌},
          IsShift (QCoh N.deRham : SSet.{u + 1}) n (Q.app _ a) z →
            IsShift (QCoh (Prestack.point k) : SSet.{u + 1}) n (c.app _ a) z' →
              Nonempty ((hoObj y ⟶ hoObj z) ≃
                (hoObj (structureSheaf (Prestack.point k)) ⟶ hoObj z')) := by
  obtain ⟨w, y, hw, hy, Ψ, G, adj, ⟨j⟩, hG⟩ := exists_untwist_adjunction hN hpath hx hc
  have hS := isStableCategory_qcoh N.deRham
  have hP := isStableCategory_qcoh (Prestack.point k)
  have := hS.quasicategory
  have := hP.quasicategory
  refine ⟨w, y, hw, hy, fun {a n z z'} hz hz' => ?_⟩
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hG a
  obtain ⟨σ⟩ := nonempty_hom_equiv_of_isShift adj hP hS hz i.symm hz'
    (structureSheaf (Prestack.point k))
  exact ⟨(j.homCongr (Iso.refl (hoObj z))).symm.trans σ⟩

end Untwist

variable [IsAlgClosed k] {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : IsReductive k H) {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.torusGroup X} {Y : ClassicalPrestack k}
  {L : StackLine Y} (f : (bunUnipotentStack P X F).deRham ⟶ (squareRootGerbe L).deRham)
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  (ψ : (bunUnipotentStack P X F).deRham ⟶ (affineLine k).deRham) {m : ℤ}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback f)
    ((underlyingPullback ψ).app _ e) m coeff)
  {N n : ℕ} {a₀ : BunUnipotentPoint P X F}
  (i : (bunUnipotentStack P X F).p.obj a₀ ≅ CommAlgCat.of k (MvPolynomial (Fin n) k))
  (ha₀ : ∀ a : BunUnipotentPoint P X F, ∃ (b : BunUnipotentPoint P X F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b)
    (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
      ∀ {y : BunUnipotentPoint P X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
        ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom] in
include i ha₀ in
/-- **Restriction to an atlas is bijective on maps out of the structure sheaf.** -/
theorem isHomotopyEquivalence_pointRestriction
    (G : (QCoh (bunUnipotentStack P X F).deRham : SSet.{u + 1}) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap
      (pointRestriction (bunUnipotentStack P X F) a₀) (structureSheaf _) G) := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints (bunUnipotentStack P X F).deRham
  let R : ObjectProperty (bunUnipotentStack P X F).obj := fun a =>
    ∃ m, Nonempty ((bunUnipotentStack P X F).p.obj a ≅ CommAlgCat.of k (MvPolynomial (Fin m) k))
  let Q : MorphismProperty (bunUnipotentStack P X F).obj := fun a b m =>
    ∃ x : Fin N → (bunUnipotentStack P X F).p.obj b,
      IsFreeExtension ((bunUnipotentStack P X F).p.map m) x
  refine isHomotopyEquivalence_underlyingPullback_pointFunctor (bunUnipotentStack P X F) _
    (isCoCartesianFibration_moduleFamilyProj k) R ⟨n, ⟨i⟩⟩ Q (fun a ⟨m, ⟨σ⟩⟩ => ?_) (fun y => ?_)
    (fun {a b} m ⟨m', ⟨σ⟩⟩ ⟨x, hx⟩ => ?_) G
  · obtain ⟨b, m₁, m₀, x, hx, hu⟩ := ha₀ a
    exact ⟨b, m₁, m₀, ⟨_, (hx.exists_iso_mvPolynomial_append σ).nonempty⟩, ⟨x, hx⟩,
      fun f₁ f₀ => hu f₁ f₀⟩
  · obtain ⟨b, m₁, m₀, x, hx, -⟩ := ha₀ (((classicalPoints (bunUnipotentStack P X F)).app _ y :
        ComposableArrows (bunUnipotentStack P X F).obj 0).obj 0)
    exact nonempty_hom_of_freePairs _ m₁ m₀ hx
  · exact isHomotopyEquivalence_underlyingPullback_of_isFreeExtension σ _ x hx

include hG he hcoeff i ha₀

/-- **Coefficients and maps on an atlas, degree by degree**: the coefficient of a crystal on the
bundles with fixed torus bundle has no cohomology in a degree if and only if the inverse exponential
crystal on an atlas has no maps to the crystal in this degree. -/
theorem exists_forall_eq_zero_iff :
    ∃ x : (QCoh (bunUnipotentStack P X F).deRham : SSet.{u + 1}) _⦋0⦌,
      IsTensorWith x (SSet.const ((underlyingPullback ψ).app _ e) :
        Δ[0] ⟶ QCoh (bunUnipotentStack P X F).deRham)
          (SSet.const (structureSheaf (bunUnipotentStack P X F).deRham)) ∧
      ∀ (M : HoHalfTwisted L) (j : ℤ),
        (∀ φ : unitObject (Prestack.point k) ⟶
          ((StableHomotopy.map (isStableCategory_halfTwisted L)
            (isStableCategory_qcoh (Prestack.point k)) coeff).obj M)⟦j⟧, φ = 0) ↔
        ∀ φ : (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
            (pointRestriction (bunUnipotentStack P X F) a₀)).obj (hoObj x) ⟶
          ((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
            (pointRestriction (bunUnipotentStack P X F) a₀)).obj
              ((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
                (underlyingPullback f)).obj ((StableHomotopy.map (isStableCategory_halfTwisted L)
                  (isStableCategory_qcoh _) (halfTwisted L).ι).obj M)))⟦j + m⟧, φ = 0 := by
  obtain ⟨hN, hpath⟩ := bunUnipotent_points_small_contractible hG P X F
  obtain ⟨x, hx⟩ := he.1.exists_isTensorWith_pullback ψ
  obtain ⟨w, y, hw, hy, h⟩ := exists_untwist_hom_equiv hN hpath hx hcoeff
  have hS := fun W : Prestack k => isStableCategory_qcoh W
  have := fun W : Prestack k => (hS W).quasicategory
  refine ⟨x, hx, fun M j => ?_⟩
  let r := pointRestriction (bunUnipotentStack P X F) a₀
  let R := StableHomotopy.map (hS _) (hS _) r
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hS _) (hD := hS _) (F := r)
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  let V : StableHomotopy (hS (bunUnipotentStack P X F).deRham) :=
    hoObj ((underlyingPullback f).app _ M.as.as.1)
  have hV (W : Prestack k) (V : StableHomotopy (hS W)) (n : ℤ) :
      IsShift (QCoh W : SSet.{u + 1}) n V.as.as (V⟦n⟧).as.as :=
    let _ := suspensionHasShift (hS W)
    (isShift_iff (suspensionShiftIso (hS _)) (hS _) n _ _).2 ⟨Iso.refl _⟩
  let a : (R.obj (hoObj x))⟦-m⟧ ≅ R.obj (hoObj y) :=
    let _ := suspensionHasShift (hS (schemeDeRham (pointSpec (X := bunUnipotentStack P X F) a₀)))
    ((isShift_iff (suspensionShiftIso (hS _)) (hS _) (-m) _ _).1
      (he.1.untwisted_pullback _ ψ hx hw hy).1).some
  let b : ((R.obj V)⟦j + m⟧)⟦-m⟧ ≅ R.obj (V⟦j⟧) :=
    ((shiftFunctorAdd' _ (j + m) (-m) j (by omega)).app _).symm ≪≫
      ((R.commShiftIso j).app V).symm
  obtain ⟨σ⟩ := h (a := M.as.as) (hV _ V j) (hV _ ((StableHomotopy.map
    (isStableCategory_halfTwisted L) (isStableCategory_qcoh (Prestack.point k)) coeff).obj M) j)
  let ρ := Equiv.ofBijective _ (MappingClass.bijective_map_of_isHomotopyEquivalence r
    (Prestack.isHomotopyEquivalence_mapSpaceMap_of_isDualisable _
      (isHomotopyEquivalence_pointRestriction i ha₀) (isDualisable_untwist hx hw hy)
        (V⟦j⟧).as.as))
  rw [← subsingleton_iff_forall_eq, ← subsingleton_iff_forall_eq]
  exact (((σ.symm.trans ρ).trans (a.homCongr b).symm).trans
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (-m))).homEquiv.symm).subsingleton_congr

end SatakeTheory.CoarseFunctor

end
