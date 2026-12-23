/-
Loops of positive endomorphisms of `ℝ × ℂ`: turning on either side.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.TubeExtension
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.Turn
import Canon.Lemmas.Topology.CircleDegree

/-!
# Loops of positive endomorphisms

The positive endomorphisms of `ℝ × ℂ` form a path-connected monoid, a copy of the positive frames.
Turning a loop of them by a map of the circle of odd degree changes nullity, on either side.

## Main results

* `Manifold3.KKT.nullhomotopic_mul_turnMap_iff`: turning on the right.
* `Manifold3.KKT.nullhomotopic_turn_mul_turn_iff`: turning on both sides.
-/

open Set Metric Module Function
open scoped Real Manifold ContDiff


noncomputable section

namespace Manifold3.KKT

open Manifold.ClosedBall

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ


/-- The positive endomorphisms of `ℝ × ℂ`. -/
def posEndo : Submonoid (V₃ →L[ℝ] V₃) where
  carrier := {A | 0 < A.det}
  one_mem' := by
    show 0 < LinearMap.det (1 : V₃ →L[ℝ] V₃).toLinearMap
    simp
  mul_mem' {A B} hA hB := by
    show 0 < LinearMap.det (A.toLinearMap ∘ₗ B.toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos hA hB

/-- Membership is positivity of the determinant. -/
theorem mem_posEndo {A : V₃ →L[ℝ] V₃} : A ∈ posEndo ↔ 0 < A.det := Iff.rfl

/-- The positive endomorphisms are the positive frames. -/
def endoFrameHomeomorph : posEndo ≃ₜ PositiveFrames 3 where
  toFun A := ⟨coefficientFrames A, (coefficientFrames_mem_iff _).2 A.2⟩
  invFun f := ⟨coefficientFrames.symm f, mem_posEndo.2 ((coefficientFrames_mem_iff _).1
    ((coefficientFrames.apply_symm_apply (f : Fin 3 → E₃)).symm ▸ f.2))⟩
  left_inv A := Subtype.ext (coefficientFrames.symm_apply_apply _)
  right_inv f := Subtype.ext (coefficientFrames.apply_symm_apply _)
  continuous_toFun :=
    (coefficientFrames.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (coefficientFrames.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The turn by a point of the circle, as a positive endomorphism. -/
def turnEndo (z : Circle) : posEndo :=
  ⟨axisTurn z, by rw [mem_posEndo, det_axisTurn, Circle.norm_coe]; norm_num⟩

/-- A map of the circle as a loop of turns. -/
def turnMap (u : C(Circle, Circle)) : C(Circle, posEndo) :=
  ⟨fun z => turnEndo (u z), ((contDiff_axisTurn (n := 0)).continuous.comp
    (continuous_subtype_val.comp u.continuous)).subtype_mk _⟩

/-- Turns multiply. -/
theorem turnMap_mul (u v : C(Circle, Circle)) : turnMap (u * v) = turnMap u * turnMap v :=
  ContinuousMap.ext fun z => Subtype.ext (axisTurn_mul _ _)

/-- The constant turn by one is trivial. -/
theorem turnMap_one : turnMap 1 = 1 :=
  ContinuousMap.ext fun _ => Subtype.ext axisTurn_one

/-- Products of homotopic loops are homotopic. -/
theorem homotopic_mul {A A' B B' : C(Circle, posEndo)} (hA : A.Homotopic A')
    (hB : B.Homotopic B') : (A * B).Homotopic (A' * B') := by
  obtain ⟨H⟩ := hA
  obtain ⟨K⟩ := hB
  exact ⟨{
    toFun := fun p => H p * K p
    continuous_toFun := H.continuous.mul K.continuous
    map_zero_left := fun z => by simp
    map_one_left := fun z => by simp }⟩

/-- The trivial loop is a left unit. -/
theorem loop_one_mul (A : C(Circle, posEndo)) : 1 * A = A :=
  ContinuousMap.ext fun z => one_mul (A z)

/-- The trivial loop is a right unit. -/
theorem loop_mul_one (A : C(Circle, posEndo)) : A * 1 = A :=
  ContinuousMap.ext fun z => mul_one (A z)

/-- The product of loops is associative. -/
theorem loop_mul_assoc (A B C : C(Circle, posEndo)) : A * B * C = A * (B * C) :=
  ContinuousMap.ext fun z => mul_assoc (A z) (B z) (C z)

/-- The positive frames are path connected. -/
theorem pathConnectedSpace_positiveFrames : PathConnectedSpace (PositiveFrames 3) := by
  have := Quaternion.simplyConnectedSpace_unitSphere
  obtain ⟨p⟩ := (inferInstance : Nonempty (Metric.sphere (0 : Quaternion ℝ) 1))
  let f : C(Metric.sphere (0 : Quaternion ℝ) 1, PositiveFrames 3) :=
    PositiveFrames.ofImPairs.comp
      ⟨Quaternion.adPairCover, Quaternion.isCoveringMap_adPairCover.continuous⟩
  have hj : ∀ w, Joined w (f p) := fun w => by
    obtain ⟨H⟩ := PositiveFrames.homotopic_ofImPairs_toImPairs (ContinuousMap.const Circle w)
    obtain ⟨q, hq⟩ := Quaternion.exists_adPair_eq (PositiveFrames.toImPairs w).2
    have h1 : Joined w (PositiveFrames.ofImPairs (PositiveFrames.toImPairs w)) :=
      ⟨(H.evalAt 1).cast rfl rfl⟩
    have h2 : f q = PositiveFrames.ofImPairs (PositiveFrames.toImPairs w) :=
      congrArg PositiveFrames.ofImPairs (Subtype.ext hq)
    exact h1.trans (h2 ▸ ⟨(PathConnectedSpace.somePath q p).map f.continuous⟩)
  exact ⟨⟨f p⟩, fun a b => (hj a).trans (hj b).symm⟩

/-- The positive endomorphisms are path connected. -/
theorem pathConnectedSpace_posEndo : PathConnectedSpace posEndo :=
  haveI := pathConnectedSpace_positiveFrames
  endoFrameHomeomorph.symm.surjective.pathConnectedSpace endoFrameHomeomorph.symm.continuous

/-- A null-homotopic loop is homotopic to the trivial one. -/
theorem homotopic_one_of_nullhomotopic {A : C(Circle, posEndo)} (h : A.Nullhomotopic) :
    A.Homotopic 1 := by
  haveI := pathConnectedSpace_posEndo
  obtain ⟨c, hc⟩ := h
  let γ := PathConnectedSpace.somePath c 1
  exact hc.trans ⟨{
    toFun := fun p => γ p.1
    continuous_toFun := γ.continuous.comp continuous_fst
    map_zero_left := fun _ => γ.source
    map_one_left := fun _ => γ.target }⟩

/-- A loop homotopic to a null-homotopic one is null-homotopic. -/
theorem nullhomotopic_congr {A B : C(Circle, posEndo)} (h : A.Homotopic B) :
    A.Nullhomotopic ↔ B.Nullhomotopic :=
  ⟨fun ⟨c, hc⟩ => ⟨c, h.symm.trans hc⟩, fun ⟨c, hc⟩ => ⟨c, h.trans hc⟩⟩

/-- The loop of frames of a loop of endomorphisms. -/
def frameLoop (A : C(Circle, posEndo)) : C(Circle, PositiveFrames 3) :=
  (⟨endoFrameHomeomorph, endoFrameHomeomorph.continuous⟩ : C(posEndo, PositiveFrames 3)).comp A

/-- Nullity of a loop is nullity of its loop of frames. -/
theorem nullhomotopic_frameLoop_iff (A : C(Circle, posEndo)) :
    (frameLoop A).Nullhomotopic ↔ A.Nullhomotopic := by
  refine ⟨fun h => ?_, fun h => h.comp_right _⟩
  have := h.comp_right (⟨endoFrameHomeomorph.symm, endoFrameHomeomorph.symm.continuous⟩ :
    C(PositiveFrames 3, posEndo))
  rwa [show (⟨endoFrameHomeomorph.symm, endoFrameHomeomorph.symm.continuous⟩ :
    C(PositiveFrames 3, posEndo)).comp (frameLoop A) = A from
      ContinuousMap.ext fun z => endoFrameHomeomorph.symm_apply_apply _] at this

/-- **Turning on the right**: nullity changes exactly when the degree is odd. -/
theorem nullhomotopic_mul_turnMap_iff (A : C(Circle, posEndo)) (u : C(Circle, Circle)) :
    (A * turnMap u).Nullhomotopic ↔ (A.Nullhomotopic ↔ Even (Circle.degree u)) := by
  rw [← nullhomotopic_frameLoop_iff, ← nullhomotopic_frameLoop_iff A,
    show frameLoop (A * turnMap u) = PositiveFrames.turnLoop (frameLoop A) u from
      ContinuousMap.ext fun z => Subtype.ext (coefficientFrames_comp_axisTurn _ _)]
  exact PositiveFrames.nullhomotopic_turnLoop_iff _ u

/-- A loop of turns is null exactly when the degree is even. -/
theorem nullhomotopic_turnMap_iff (u : C(Circle, Circle)) :
    (turnMap u).Nullhomotopic ↔ Even (Circle.degree u) := by
  have h1 : (1 : C(Circle, posEndo)).Nullhomotopic := ⟨1, ContinuousMap.Homotopic.refl _⟩
  have h2 := nullhomotopic_mul_turnMap_iff 1 u
  rw [loop_one_mul] at h2
  simpa only [h1, true_iff] using h2

/-- The degree of a product of maps of the circle. -/
theorem degree_mul_eq (u v : C(Circle, Circle)) :
    Circle.degree (u * v) = Circle.degree u + Circle.degree v := by
  have := Circle.degree_zpow_mul_zpow u v 1 1
  simp only [zpow_one, one_mul] at this
  exact this

/-- A loop is homotopic to the trivial one or to a simple turn. -/
theorem homotopic_one_or_turn (A : C(Circle, posEndo)) (hA : ¬ A.Nullhomotopic) :
    A.Homotopic (turnMap (ContinuousMap.id Circle)) := by
  have h : (A * turnMap ((ContinuousMap.id Circle)⁻¹)).Nullhomotopic := by
    rw [nullhomotopic_mul_turnMap_iff]
    have : Circle.degree ((ContinuousMap.id Circle)⁻¹) = -1 := by
      have h2 := degree_mul_eq (ContinuousMap.id Circle) ((ContinuousMap.id Circle)⁻¹)
      rw [mul_inv_cancel, Circle.degree_id,
        show (1 : C(Circle, Circle)) = ContinuousMap.const Circle 1 from rfl,
        Circle.degree_const] at h2
      omega
    simp [hA, this]
  have h2 := homotopic_mul (homotopic_one_of_nullhomotopic h)
    (ContinuousMap.Homotopic.refl (turnMap (ContinuousMap.id Circle)))
  rwa [loop_mul_assoc, ← turnMap_mul, inv_mul_cancel, turnMap_one, loop_mul_one, loop_one_mul] at h2

/-- **Turning on both sides.** -/
theorem nullhomotopic_turn_mul_turn_iff (A : C(Circle, posEndo)) (u v : C(Circle, Circle)) :
    (turnMap u * A * turnMap v).Nullhomotopic ↔
      (A.Nullhomotopic ↔ Even (Circle.degree u + Circle.degree v)) := by
  by_cases hA : A.Nullhomotopic
  · have hh := homotopic_mul (homotopic_mul (ContinuousMap.Homotopic.refl (turnMap u))
      (homotopic_one_of_nullhomotopic hA)) (ContinuousMap.Homotopic.refl (turnMap v))
    rw [nullhomotopic_congr hh, loop_mul_one, ← turnMap_mul, nullhomotopic_turnMap_iff, degree_mul_eq]
    simp [hA]
  · have hh := homotopic_mul (homotopic_mul (ContinuousMap.Homotopic.refl (turnMap u))
      (homotopic_one_or_turn A hA)) (ContinuousMap.Homotopic.refl (turnMap v))
    rw [nullhomotopic_congr hh, ← turnMap_mul, ← turnMap_mul, nullhomotopic_turnMap_iff,
      degree_mul_eq, degree_mul_eq, Circle.degree_id]
    simp only [hA, Int.even_add, Int.not_even_one, false_iff, iff_false]
    tauto

end Manifold3.KKT

end
