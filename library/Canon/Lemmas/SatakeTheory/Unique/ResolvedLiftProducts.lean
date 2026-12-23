import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCoverProduct
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SatakeTheory.Unique.ResolvedLifts

/-!
# Lifts of points to dg points: extension, initial points, products

Diagrams of points of a prestack over ordinary algebras lift to dg points over the resolutions of
the algebras.  A lift of part of a diagram extends to the diagram, lifts of initial points are
initial, and lifts of the two components of points of a product are the components of a lift.

## Main results

* `SatakeTheory.exists_isResolvedLift_extending`
* `SatakeTheory.IsResolvedLift.isStronglyInitial`
* `SatakeTheory.IsResolvedLift.exists_prod`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack Limits

namespace SatakeTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k] {T T' : SSet.{u + 1}}
  {D : T ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})} {Z Z' : Prestack k}

/-- **Points over ordinary algebras lift to dg points**, extending a lift of some of them. -/
theorem exists_isResolvedLift_extending (i : T' ⟶ T) [Mono i] {x : T ⟶ Z.points}
    (hx : x ≫ Z.proj = D ≫ animatedAlgebras.ofAlgebraFunctor k)
    {s₀ : T' ⟶ (dgPoints Z : SSet.{u + 1})} (h₀ : IsResolvedLift (i ≫ D) (i ≫ x) s₀) :
    ∃ s, IsResolvedLift D x s ∧ i ≫ s = s₀ := by
  obtain ⟨hs₀, l₀, hl₀, h₀₀, h₀₁⟩ := h₀
  obtain ⟨l, hl, hil, hlx⟩ := leftFibrations.exists_homotopy_lift Z.2 i
    (D ▷ Δ[1] ≫ resolutionHomotopy k) l₀ x (by rw [hl₀, comp_whiskerRight, Category.assoc])
    (by rw [hx, ι₀_comp_assoc, ι₀_resolutionHomotopy]) h₀₀.symm
  have sq := isPullback_dgPoints Z
  have hw : (ι₁ ≫ l) ≫ Z.proj = (D ≫ resolvedPoints k) ≫ toAnimated k := by
    rw [Category.assoc, hl, ι₁_comp_assoc, ι₁_resolutionHomotopy, Category.assoc]
  refine ⟨sq.lift _ _ hw, ⟨sq.lift_snd _ _ _, l, hl, hlx, (sq.lift_fst _ _ _).symm⟩,
    sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sq.lift_fst, ← h₀₁, ← hil, ι₁_comp_assoc]
  · rw [Category.assoc, sq.lift_snd, hs₀, Category.assoc]

/-- The lift of an initial point is initial. -/
theorem IsResolvedLift.isStronglyInitial (hT : InfinityCat.IsEquivalence (toAnimated k))
    {x : T ⟶ Z.points} {s : T ⟶ (dgPoints Z : SSet.{u + 1})} (h : IsResolvedLift D x s)
    {v : T _⦋0⦌} (hv : IsStronglyInitial (x.app _ v)) : IsStronglyInitial (s.app _ v) := by
  have := animatedAlgebras.quasicategory k
  have hZ := isEquivalence_dgPoints_fst hT Z
  have : Quasicategory Z.points := hZ.2.1
  obtain ⟨e, he⟩ := h.areNaturallyEquivalent.exists_edge v
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact hZ.isStronglyInitial_of_app (hv.of_invStruct I)

/-- Lifts of the two components lift points of a product. -/
theorem IsResolvedLift.exists_prod {x : T ⟶ Z.points} {x' : T ⟶ Z'.points}
    {s : T ⟶ (dgPoints Z : SSet.{u + 1})} {s' : T ⟶ (dgPoints Z' : SSet.{u + 1})}
    (h : IsResolvedLift D x s) (h' : IsResolvedLift D x' s') (hx : x ≫ Z.proj = x' ≫ Z'.proj) :
    ∃ p : T ⟶ (dgPoints (prod Z Z') : SSet.{u + 1}), p ≫ dgPointsMap (prod.fst Z Z') = s ∧
      p ≫ dgPointsMap (prod.snd Z Z') = s' ∧
        IsResolvedLift (Z := prod Z Z') D (pullback.lift x x' hx) p := by
  obtain ⟨hs, l, hl, h₀, h₁⟩ := h
  obtain ⟨hs', l', hl', h₀', h₁'⟩ := h'
  have sq := isPullback_dgPointsMap_prod Z Z'
  let p := sq.lift s' s (hs'.trans hs.symm)
  have hp : p ≫ dgPointsMap (prod.fst Z Z') = s := sq.lift_snd _ _ _
  have hp' : p ≫ dgPointsMap (prod.snd Z Z') = s' := sq.lift_fst _ _ _
  refine ⟨p, hp, hp', ?_, pullback.lift l l' (hl.trans hl'.symm), ?_, ?_, ?_⟩
  · rw [← dgPointsMap_algebra (prod.fst Z Z'), ← Category.assoc, hp, hs]
  · exact (pullback.lift_snd_assoc _ _ _ _).trans hl'
  · refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (h₀.trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (h₀'.trans (pullback.lift_snd _ _ _).symm))
  · have e : ∀ {W : Prestack k} (f : prod Z Z' ⟶ W), (p ≫ dgPointsMap f) ≫ dgPoints.point W =
        (p ≫ dgPoints.point (prod Z Z')) ≫ Hom.points f := fun f =>
      (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (dgPointsMap_point f)).trans
        (Category.assoc _ _ _).symm)
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (h₁.trans ((congrArg (· ≫ dgPoints.point Z) hp.symm).trans (e (prod.fst Z Z')))))
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (h₁'.trans ((congrArg (· ≫ dgPoints.point Z') hp'.symm).trans (e (prod.snd Z Z')))))

end SatakeTheory
