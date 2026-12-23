import Canon.Lemmas.MainEquivalence.Truncation.Proofs.VanishingOn
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.PointwiseBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.SmoothUnits
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MiddlePush

/-!
# Inverse image along smooth maps keeps orthogonality

Let `U` be a class of points of a prestack in groupoids that is closed under maps. If a crystal on
the affine scheme of a point `b` has no maps to the crystals that vanish on `U`, then neither has
its inverse image along a smooth map of points `b ⟶ c`: pushforward along this map changes base, so
it takes the crystals that vanish on `U` to such crystals.

## Main results

* `SatakeTheory.MainEquivalence.leftOrthogonal_vanishingOn_pointPullback`.
-/

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Frame SatakeTheory.CoarseFunctor.Vanishing

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {b c : X.obj} {g : b ⟶ c}

/-- The pushout of the algebras of two points under a third is that of a point under both. -/
theorem exists_isPushout_point {y : X.obj} (g : b ⟶ c) (f : b ⟶ y) :
    ∃ (d : X.obj) (i : c ⟶ d) (j : y ⟶ d), g ≫ i = f ≫ j ∧
      IsPushout (X.p.map g) (X.p.map f) (X.p.map i) (X.p.map j) := by
  obtain ⟨d, i, e, he⟩ := X.exists_lift_iso c (pushout.inl (X.p.map g) (X.p.map f))
  obtain ⟨j, hj, hfj⟩ := X.exists_factor f (g ≫ i) (pushout.inr (X.p.map g) (X.p.map f) ≫ e.hom)
    (by rw [Functor.map_comp, he, ← Category.assoc, ← Category.assoc, pushout.condition])
  refine ⟨d, i, j, hfj.symm, ?_⟩
  rw [he, hj]
  exact (IsPushout.of_hasPushout _ _).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp)
    (by simp) (by simp) (by simp)

variable [CharZero k]

/-- Pushforward of crystals along smooth maps of points is pointwise. -/
theorem hasPointwisePushforward_pointMap (hg : smoothPointMaps X g) :
    HasPointwisePushforward (pointMap g) := by
  have := quasicategory_dgAlgebra k
  exact (exists_pushforward_of_hasCompactUnits (pointMap g)
    (leftFibrations_dgPointsMap _ (leftFibrations_points_functorDeRham _))
    (hasCompactUnits_of_smooth (X.p.map g) hg)).1

/-- **Inverse image along smooth maps of points keeps the crystals without maps to those that vanish
on a class of points**, if the class is closed under maps. -/
theorem leftOrthogonal_vanishingOn_pointPullback {U : ObjectProperty X.obj}
    (hU : ∀ {a b : X.obj}, (a ⟶ b) → U a → U b) (hg : smoothPointMaps X g)
    {A : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b)))}
    (hA : (vanishingOn U b).leftOrthogonal A) :
    (vanishingOn U c).leftOrthogonal ((pointPullback g).obj A) := fun Z φ hZ => by
  have := quasicategory_dgAlgebra k
  -- the pushforward of `Z`, and its base change along a map of points
  have key {y : X.obj} (f : b ⟶ y) : ∃ (M : StableHomotopy (isStableCategory_qcoh
      (schemeDeRham (pointSpec b)))) (ε : (pointPullback g).obj M ⟶ Z),
      (∀ N, Function.Bijective fun φ : N ⟶ M => (pointPullback g).map φ ≫ ε) ∧
        (smoothPointMaps X f → U y → IsZero ((pointPullback f).obj M)) := by
    obtain ⟨d, i, j, w, hP⟩ := exists_isPushout_point g f
    have w' : pointMap i ≫ pointMap g = pointMap j ≫ pointMap f := by
      rw [← pointMap_comp, ← pointMap_comp, w]
    obtain ⟨M, ε, hε, hM⟩ := exists_couniversal_of_leftFibration
      (leftFibrations_points_functorDeRham _) (hasPointwisePushforward_pointMap hg)
      (isPullback_dgPointsMap_of_points (isPullback_functorDeRham (isPullback_schemePoints hP)) w')
      w' Z
    have h0 (hf : smoothPointMaps X f) (hy : U y) : IsZero ((pointPullback i).obj Z) :=
      hZ d i (smooth_of_isPushout hP hf) (hU j hy)
    exact ⟨M, ε, hε, fun hf hy => (IsZero.iff_id_eq_zero _).2 ((hM _).1 ((h0 hf hy).eq_of_tgt _ _))⟩
  obtain ⟨M, ε, hε, -⟩ := key (𝟙 b)
  have hM : vanishingOn U b M := fun y f hf hy => by
    obtain ⟨M', ε', hε', h'⟩ := key f
    obtain ⟨s, hs⟩ := (hε' M).2 ε
    obtain ⟨t, ht⟩ := (hε M').2 ε'
    dsimp only at hs ht
    refine (h' hf hy).of_iso ((pointPullback f).mapIso ⟨s, t, (hε M).1 ?_, (hε' M').1 ?_⟩)
    · simp [ht, hs]
    · simp [ht, hs]
  obtain ⟨s, rfl⟩ := (hε A).2 φ
  obtain ⟨t, ht⟩ := (hε A).2 0
  rw [← ht]
  exact congrArg (fun φ : A ⟶ M => (pointPullback g).map φ ≫ ε) ((hA s hM).trans (hA t hM).symm)

end SatakeTheory.MainEquivalence
