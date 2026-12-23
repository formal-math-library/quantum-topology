import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.SmoothPoints.Equivalence
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.LocalAlongTransformation

/-!
# Lifts of points over ordinary algebras to dg points

A diagram of points of a prestack over ordinary algebras lifts to dg points over the resolutions
of the algebras, along one fixed comparison of algebras with their resolutions. The lift is unique
up to equivalence, natural in the prestack, and determines the diagram.

## Main definitions

* `SatakeTheory.IsResolvedLift D x s`: the dg points `s` lift the points `x` over the algebras `D`.

## Main results

* `SatakeTheory.exists_isResolvedLift`: lifts exist.
* `SatakeTheory.IsResolvedLift.areNaturallyEquivalentOver_iff`: diagrams are equivalent exactly when
  their lifts are.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory

section Homotopy

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- A natural equivalence from ordinary algebras to their resolutions, as animated algebras. -/
theorem exists_resolutionHomotopy :
    ∃ Φ : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k,
      ι₀ ≫ Φ = animatedAlgebras.ofAlgebraFunctor k ∧ ι₁ ≫ Φ = resolvedPoints k ≫ toAnimated k ∧
        IsInvertibleTransformation Φ :=
  have := animatedAlgebras.quasicategory k
  (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm

/-- One natural equivalence from ordinary algebras to their resolutions, as animated algebras. -/
def resolutionHomotopy :
    (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k :=
  (exists_resolutionHomotopy k).choose

theorem ι₀_resolutionHomotopy :
    ι₀ ≫ resolutionHomotopy k = animatedAlgebras.ofAlgebraFunctor k :=
  (exists_resolutionHomotopy k).choose_spec.1

theorem ι₁_resolutionHomotopy :
    ι₁ ≫ resolutionHomotopy k = resolvedPoints k ≫ toAnimated k :=
  (exists_resolutionHomotopy k).choose_spec.2.1

theorem isInvertibleTransformation_resolutionHomotopy :
    IsInvertibleTransformation (resolutionHomotopy k) :=
  (exists_resolutionHomotopy k).choose_spec.2.2

end Homotopy

variable {k : Type u} [CommRing k] [Algebra ℚ k] {T T' : SSet.{u + 1}}
  {D : T ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})} {Z Z' : Prestack k}

/-- Dg points `s` *lift* the points `x` over the ordinary algebras `D` if they are over the
resolutions of the algebras and their points are joined to `x` over the comparison of the algebras
with the resolutions. -/
def IsResolvedLift (D : T ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) (x : T ⟶ Z.points)
    (s : T ⟶ (dgPoints Z : SSet.{u + 1})) : Prop :=
  s ≫ dgPoints.algebra Z = D ≫ resolvedPoints k ∧
    ∃ l : T ⊗ Δ[1] ⟶ Z.points, l ≫ Z.proj = D ▷ Δ[1] ≫ resolutionHomotopy k ∧
      ι₀ ≫ l = x ∧ ι₁ ≫ l = s ≫ dgPoints.point Z

/-- **Points over ordinary algebras lift to dg points.** -/
theorem exists_isResolvedLift {x : T ⟶ Z.points}
    (hx : x ≫ Z.proj = D ≫ animatedAlgebras.ofAlgebraFunctor k) :
    ∃ s, IsResolvedLift D x s := by
  let u₀ : ((⊥ : T.Subcomplex) : SSet.{u + 1}) ⊗ Δ[1] ⟶ Z.points :=
    { app := fun d => ↾fun x => (x.1.2 : False).elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => (x.1.2 : False).elim }
  obtain ⟨l, hl, -, hl₀⟩ := leftFibrations.exists_homotopy_lift Z.2 (⊥ : T.Subcomplex).ι
    (D ▷ Δ[1] ≫ resolutionHomotopy k) u₀ x
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => (x.1.2 : False).elim))
    (by rw [hx, ι₀_comp_assoc, ι₀_resolutionHomotopy])
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => (x.2 : False).elim))
  have sq := isPullback_dgPoints Z
  have hw : (ι₁ ≫ l) ≫ Z.proj = (D ≫ resolvedPoints k) ≫ toAnimated k := by
    rw [Category.assoc, hl, ι₁_comp_assoc, ι₁_resolutionHomotopy, Category.assoc]
  exact ⟨sq.lift _ _ hw, sq.lift_snd _ _ _, l, hl, hl₀, (sq.lift_fst _ _ _).symm⟩

namespace IsResolvedLift

variable {x x' : T ⟶ Z.points} {s s' : T ⟶ (dgPoints Z : SSet.{u + 1})}

/-- Lifts restrict. -/
theorem comp_left (h : IsResolvedLift D x s) (j : T' ⟶ T) :
    IsResolvedLift (j ≫ D) (j ≫ x) (j ≫ s) := by
  obtain ⟨hs, l, hl, h₀, h₁⟩ := h
  refine ⟨by rw [Category.assoc, hs, Category.assoc], j ▷ Δ[1] ≫ l, ?_, ?_, ?_⟩
  · rw [Category.assoc, hl, comp_whiskerRight, Category.assoc]
  · rw [ι₀_comp_assoc, h₀]
  · rw [ι₁_comp_assoc, h₁, Category.assoc]

/-- Lifts are natural in the prestack. -/
theorem comp_right (h : IsResolvedLift D x s) (f : Z ⟶ Z') :
    IsResolvedLift D (x ≫ Hom.points f) (s ≫ dgPointsMap f) := by
  obtain ⟨hs, l, hl, h₀, h₁⟩ := h
  refine ⟨by rw [Category.assoc, dgPointsMap_algebra, hs], l ≫ Hom.points f, ?_, ?_, ?_⟩
  · rw [Category.assoc, Hom.points_proj, hl]
  · rw [← Category.assoc, h₀]
  · rw [← Category.assoc, h₁]
    exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (dgPointsMap_point f)).symm.trans
      (Category.assoc _ _ _).symm)

/-- The points of a lift are equivalent to the lifted points. -/
theorem areNaturallyEquivalent (h : IsResolvedLift D x s) :
    AreNaturallyEquivalent x (s ≫ dgPoints.point Z) := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Z.proj := Z.2.innerFibration
  obtain ⟨-, l, hl, h₀, h₁⟩ := h
  refine ⟨l, h₀, h₁, fun z => ?_⟩
  have e : Z.proj.app _ (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ l)) =
      SSet.yonedaEquiv (lift (SSet.const (D.app _ z)) (𝟙 Δ[1]) ≫ resolutionHomotopy k) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hl, ← Category.assoc, lift_whiskerRight,
      SSet.const_comp]
  obtain ⟨I⟩ := Z.2.isInvertibleEdge_of_map
    (e := SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ l))
    ((isInvertibleTransformation_resolutionHomotopy k (D.app _ z)).nonempty_invStruct.map
      fun I => I.ofEq e.symm)
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **Diagrams of points are equivalent exactly when their lifts are.** -/
theorem areNaturallyEquivalentOver_iff (h : IsResolvedLift D x s) (h' : IsResolvedLift D x' s') :
    AreNaturallyEquivalentOver Z.proj x x' ↔
      AreNaturallyEquivalentOver (dgPoints.algebra Z) s s' := by
  have := animatedAlgebras.quasicategory k
  have hZ := leftFibrations.isCoCartesianFibration Z.2
  have sq := isPullback_dgPoints Z
  obtain ⟨hs, l, hl, h₀, h₁⟩ := h
  obtain ⟨hs', l', hl', h₀', h₁'⟩ := h'
  subst h₀ h₀'
  let K := D ▷ Δ[1] ≫ resolutionHomotopy k
  let L : Over.mk K ⟶ Z.obj := Over.homMk l hl
  let L' : Over.mk K ⟶ Z.obj := Over.homMk l' hl'
  have hK : IsInvertibleTransformation K := fun z =>
    isInvertibleEdge_of_edge_eq (congrArg SSet.yonedaEquiv (by
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]))
      (isInvertibleTransformation_resolutionHomotopy k (D.app _ z))
  have key : AreNaturallyEquivalentOver Z.proj (s ≫ dgPoints.point Z) (s' ≫ dgPoints.point Z) ↔
      AreNaturallyEquivalentOver (dgPoints.algebra Z) s s' :=
    have : InnerFibration Z.proj := Z.2.innerFibration
    ⟨areNaturallyEquivalentOver_of_isPullback sq hZ (hs.trans hs'.symm),
      fun e => e.comp_of_comm _ _ sq.w⟩
  rw [← key, ← h₁, ← h₁']
  constructor
  · intro e
    exact CatTransfer.areNaturallyEquivalentOver_comp_left ι₁
      ((isLocalAlong_of_leftAnodyne (Over.homMk ι₀ rfl : Over.mk (ι₀ ≫ K) ⟶ Over.mk K)
        (leftAnodyne_ι₀ T) Z.2).areNaturallyEquivalentOver Z.2 (f := L) (f' := L') e)
  · intro e
    exact CatTransfer.areNaturallyEquivalentOver_comp_left ι₀
      ((isLocalAlong_ι₁_of_isInvertibleTransformation Z.2 K hK rfl
        ).areNaturallyEquivalentOver Z.2 (f := L) (f' := L') e)

end IsResolvedLift

end SatakeTheory

end
