import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.MainEquivalence.Atlas.Proofs.AtlasCohomology
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearCrystals
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.TensorTwist
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CorepresentingEdge
import Canon.Lemmas.SatakeTheory.Existence.Strata.DiscreteObjects

/-!
# Twisted cohomology on a free atlas

The cohomology of crystals on a prestack, twisted by the exponential of a function, is computed on a
free atlas: it is the direct image to the point of the value at the atlas, twisted by the function.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_linearEquiv_of_isTwistedCohomology`: maps to the twisted
  cohomology.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_linearEquiv_coefficient`: the coefficient along an
  atlas.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat LanglandsStatement
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh isCocomplete_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]

/-- Shifts in an infinity-category of functors are shifts of the values. -/
theorem isShift_app_of_isShift_ihom {D A : SSet.{u + 1}} (hA : IsStableCategory A)
    (hA' : SSet.IsCocomplete.{u} A) {F G : D ⟶ A} {n : ℤ}
    (h : IsShift ((ihom D).obj A) n (homVertexEquiv _ _ F) (homVertexEquiv _ _ G)) (z : D _⦋0⦌) :
    IsShift A n (F.app _ z) (G.app _ z) := by
  have := hA.quasicategory
  have hz : PreservesSmallColimits.{u} (SSet.evalAt A z) := (preservesSmallColimits_iff _).2
    fun _ hL _ _ hh => hh.evalAt (fun _ => hasColimitsOfShape_of_isCocomplete hA' hL _) z
  have := h.map (F := SSet.evalAt A z) fun _ _ => isSuspension_map
    ((preservesSmallColimits_iff _).1 hz _ fun _ => inferInstance) fun _ =>
      isZeroVertex_app_of_preservesSmallColimits hz hA.exists_zero
  exact (congrArg₂ (IsShift A n) (evalAt_app_diagramVertex F z)
    (evalAt_app_diagramVertex G z)).mp this

/-- Maps to twisted cohomology are maps from inverse images to the twisted sheaf. -/
theorem exists_linearEquiv_of_isTwistedCohomology {X : Prestack k} {D : SSet.{u + 1}}
    [Quasicategory D] {Q : D ⟶ QCoh X} {x : (QCoh X : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    {c : D ⟶ QCoh (Prestack.point k)} (hc : IsTwistedCohomology Q x n c) :
    ∃ T : D ⟶ QCoh X, IsTensorWith x Q T ∧ ∀ v (z : D _⦋0⦌),
      Nonempty ((v ⟶ (StableHomotopy.mk (isStableCategory_qcoh _) (c.app _ z))⟦-n⟧) ≃ₗ[k]
        ((hoPull (Prestack.toPoint X)).obj v ⟶ .mk (isStableCategory_qcoh X) (T.app _ z))) := by
  have hS := isStableCategory_qcoh (Prestack.point k)
  have := hS.quasicategory
  have := (isStableCategory_qcoh X).quasicategory
  obtain ⟨T, c₀, hT, hR, hs⟩ := isTwistedCohomology_iff.1 hc
  obtain ⟨ε, hε⟩ := exists_bijective_of_isRightAdjointOn hR
  refine ⟨T, hT, fun v z => ?_⟩
  let := suspensionHasShift hS
  obtain ⟨i⟩ := (isShift_iff (suspensionShiftIso hS) hS _ _ _).1
    ((isShift_app_of_isShift_ihom hS (isCocomplete_qcoh _) hs z).neg hS)
  let i' : (StableHomotopy.mk hS (c.app _ z))⟦-n⟧ ≅ .mk hS (c₀.app _ z) := i
  let ε' : (hoPull (Prestack.toPoint X)).obj (.mk hS (c₀.app _ z)) ⟶
    .mk (isStableCategory_qcoh X) (T.app _ z) := ε.app (hoObj z)
  exact ⟨(Linear.homCongr k (Iso.refl v) i').trans (LinearEquiv.ofBijective
    ((Linear.rightComp k _ ε').comp ((hoPull (Prestack.toPoint X)).mapLinearMap k))
      (hε v (hoObj z)))⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {a₀ : X.obj} [Algebra.Smooth k (X.p.obj a₀)]
  (ha : MainEquivalence.IsFreeAtlas X.p a₀)

include ha in
/-- **Twisted cohomology on a free atlas** is the coefficient along the atlas. -/
theorem nonempty_linearEquiv_coefficient {D : SSet.{u + 1}} (hD : IsStableCategory D)
    {Q : D ⟶ QCoh X.deRham} (hQ : SSet.PreservesSmallColimits.{u} Q)
    {χ : X.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialCrystal e) {n : ℤ} {c : D ⟶ QCoh (Prestack.point k)}
    (hc : IsTwistedCohomology Q ((underlyingPullback (deRhamMap χ)).app _ e) n c)
    (N : StableHomotopy hD) (m : ℤ) :
    Nonempty ((unitObject (Prestack.point k) ⟶
      ((StableHomotopy.map hD (isStableCategory_qcoh _) c).obj (N⟦m⟧))⟦-n⟧) ≃ₗ[k]
        (DerivedCategory.freeObject (differentialOperators k k) ⟶
          ((coefficient a₀ (Algebra.ofId k (X.p.obj a₀)) (lineValue χ a₀)).obj
            ((StableHomotopy.map hD (isStableCategory_qcoh X.deRham) Q).obj N))⟦m⟧)) := by
  have := hD.quasicategory
  let N' : StableHomotopy hD := N⟦m⟧
  obtain ⟨z, hz⟩ := StableHomotopy.mk_surjective N'
  obtain ⟨S, hS, hv⟩ := exists_linearEquiv_of_isTwistedCohomology hc
  obtain ⟨v⟩ := hv (unitObject (Prestack.point k)) z
  obtain ⟨t⟩ := hS.nonempty_chartComplex_iso he χ a₀ z
  let T := S.app _ z
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map (hC := hD)
    (hD := isStableCategory_qcoh X.deRham) hQ
  let M : StableHomotopy (isStableCategory_qcoh X.deRham) := (StableHomotopy.map hD _ Q).obj N
  let q : (StableHomotopy.map hD (isStableCategory_qcoh X.deRham) Q).obj (N⟦m⟧) ≅ M⟦m⟧ :=
    ((StableHomotopy.map hD (isStableCategory_qcoh X.deRham) Q).commShiftIso m).app N
  obtain ⟨s⟩ := nonempty_chartComplex_shift_iso a₀ M m
  obtain ⟨o⟩ := nonempty_chartComplex_structureSheaf_iso a₀
  let ψ : X.p.obj a₀ := lineValue χ a₀
  let f := Algebra.ofId k (X.p.obj a₀)
  let K := (exponentialTwist (k := k) ψ).obj ((chartComplex a₀).obj M)
  let t' : (chartComplex a₀).obj (.mk _ T) ≅ K⟦m⟧ := t ≪≫ (exponentialTwist ψ).mapIso
    ((chartComplex a₀).mapIso (eqToIso (congrArg (StableHomotopy.map hD _ Q).obj hz) ≪≫ q) ≪≫ s) ≪≫
      ((exponentialTwist ψ).commShiftIso m).app _
  let e₁ := LinearEquiv.ofBijective ((chartComplex a₀).mapLinearMap k)
    (bijective_chartComplex_map ha (.mk _ T))
  let e₂ : ((derivedPullback f).obj (DerivedCategory.freeObject _) ⟶ K⟦m⟧) ≃ₗ[k]
      (DerivedCategory.freeObject _ ⟶ (directImage f).obj (K⟦m⟧)) := LinearEquiv.ofBijective
    ((Linear.leftComp k _ ((directImageAdjunction f).unit.app _)).comp
      ((directImage f).mapLinearMap k)) ((directImageAdjunction f).homEquiv _ _).bijective
  let e₀ := Linear.homCongr k (eqToIso (hoPull_obj_unitObject (Prestack.toPoint X.deRham)))
    (Iso.refl (StableHomotopy.mk (isStableCategory_qcoh X.deRham) T))
  let e₃ := Linear.homCongr k (Iso.refl (DerivedCategory.freeObject (differentialOperators k k)))
    (((directImage f).commShiftIso m).app K)
  let e₄ := Linear.homCongr k (Iso.refl (unitObject (Prestack.point k)))
    ((shiftFunctor (StableHomotopy (isStableCategory_qcoh (Prestack.point k))) (-n)).mapIso
      (eqToIso (congrArg (StableHomotopy.map hD _ c).obj hz.symm)))
  exact ⟨e₄.trans (v.trans (e₀.trans (e₁.trans ((Linear.homCongr k o t').trans (e₂.trans e₃)))))⟩

end SatakeTheory.CoarseFunctor.Joint

end
