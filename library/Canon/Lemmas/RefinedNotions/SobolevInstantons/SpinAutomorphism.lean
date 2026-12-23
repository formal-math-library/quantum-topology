/-
Automorphisms of a bifold bundle that extend to a lift.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible

/-!
# Automorphisms of determinant one

An automorphism of a bifold bundle extends to a lift of the bundle if there are continuous unit
quaternions over its rotations which the changes of frames of the lift carry into each other.

## Main results

* `RefinedNotions.isCompatible_self_iff`: the quaternions.
* `RefinedNotions.isCompatible_mul_star`: quotients of automorphisms.
-/

open scoped Quaternion
open Set InstantonWeb
open FarTopology.Excision.ParallelFrame (lifts_mul unit_mul_star)

namespace RefinedNotions

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S R T : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {L : SpinLift P R} {τ τ' : FrameZeroForm A}

/-- An automorphism extends to a lift if there are quaternions over its rotations that the lift
carries into each other. -/
theorem isCompatible_self_iff : L.IsCompatible L T τ ↔
    ∃ v : A.Index × Set (Coord n) → Coord n → ℍ[ℝ],
      (∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ T → LiftsRotation (v p x) (τ p.1 x)) ∧
      (∀ p ∈ L.pieces, ∀ q ∈ L.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
        A.chart p.1 x ∈ T → v q y * L.lift p q x y = L.lift p q x y * v p x) ∧
      ∀ p ∈ L.pieces, ContinuousOn (v p) {x ∈ p.2 | A.chart p.1 x ∈ T} := by
  constructor
  · rintro ⟨u, h1, h2, h3⟩
    refine ⟨fun p x => u p p x x, fun p hp x hx hm => ?_, fun p hp q hq x hx y hy e hm =>
      h2 p hp q hq p hp q hq x hx y hy x hx y hy e rfl e hm, fun p hp => ?_⟩
    · have h := h1 p hp p hp x hx x hx rfl hm
      rwa [P.transition_self _ _ ((L.isOpen_piece p hp).2 x hx).1, one_mul] at h
    · have h (x) (hx : x ∈ p.2) : x ∈ A.domain p.1 := ((L.isOpen_piece p hp).2 x hx).1.1
      exact (h3 p hp p hp p.2 id ⟨(L.isOpen_piece p hp).1, h, h, contDiffOn_id,
        fun _ _ => rfl⟩).mono fun x hx => ⟨⟨hx.1, hx.1⟩, hx⟩
  · rintro ⟨v, h1, h2, h3⟩
    refine ⟨fun p q x y => L.lift p q x y * v p x, fun p hp q hq x hx y hy e hm =>
      lifts_mul (L.liftsRotation p hp q hq x hx y hy e) (h1 p hp x hx hm),
      fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e1 e2 e3 hm => ?_,
      fun p hp q hq U ψ hl => ?_⟩
    · rw [mul_assoc, h2 p hp p' hp' x hx x' hx' e1 hm, ← mul_assoc, ← mul_assoc,
        L.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e1 (e1.symm.trans e3),
        L.lift_comp p hp q hq q' hq' x hx y hy y' hy' e2 (e2.symm.trans e3)]
    · exact ((L.continuousOn_lift p hp q hq U ψ hl).mono fun x hx => ⟨hx.1, hx.2.1⟩).mul
        ((h3 p hp).mono fun x hx => ⟨hx.1.2, hx.2.2⟩)

/-- Quotients of automorphisms that extend to a lift extend to it. -/
theorem isCompatible_mul_star (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x))
    (h : L.IsCompatible L T τ) (h' : L.IsCompatible L T τ') :
    L.IsCompatible L T fun i x => τ' i x * star (τ i x) := by
  obtain ⟨v, h1, h2, h3⟩ := isCompatible_self_iff.1 h
  obtain ⟨v', h1', h2', h3'⟩ := isCompatible_self_iff.1 h'
  refine isCompatible_self_iff.2 ⟨fun p x => v' p x * star (v p x), fun p hp x hx hm =>
    lifts_mul (h1' p hp x hx hm) (GaugeAnalysis.BifoldConnection.liftsRotation_star
      (hτ _ _ ((L.isOpen_piece p hp).2 x hx).1.1) (h1 p hp x hx hm)),
    fun p hp q hq x hx y hy e hm => ?_, fun p hp => (h3' p hp).mul (h3 p hp).star⟩
  have h4 := (unit_mul_star (h1 p hp x hx hm).1).1
  have h5 := (unit_mul_star (h1 q hq y hy (e ▸ hm)).1).2
  have h6 : star (v q y) * L.lift p q x y = L.lift p q x y * star (v p x) := by
    calc star (v q y) * L.lift p q x y
        = star (v q y) * (L.lift p q x y * v p x) * star (v p x) := by
          rw [mul_assoc, mul_assoc (L.lift p q x y), h4, mul_one]
      _ = L.lift p q x y * star (v p x) := by
          rw [← h2 p hp q hq x hx y hy e hm, ← mul_assoc, h5, one_mul]
  rw [mul_assoc, h6, ← mul_assoc, h2' p hp q hq x hx y hy e hm, mul_assoc]

end RefinedNotions
