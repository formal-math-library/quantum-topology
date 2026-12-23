/-
Framings of a tangle with a prescribed vector at the end points, and the quarter turn that
carries the framings with the end vector `(1, 0, 0)` to the framed tangles of
`Canon.Tangle.Framed`, whose end vector is `(0, -1, 0)`.
-/
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.Box
import Canon.Lemmas.Tangle.CircleFraming
import Canon.Lemmas.Reidemeister.Smooth.DividedDifference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The vector of a framing at the end points

A framed tangle of this library (`FramedTangleB`) carries the vector `(0, -1, 0)` at its end
points: there the ribbon is perpendicular to the plane of the diagram. Other authors let the
ribbon lie in that plane at the end points, so that the framing vector there is `(1, 0, 0)`.
This file relates the two conventions.

* `TangleB.IsFraming T e ν μ`: the fields `ν`, along the arcs, and `μ`, along the closed
  components, are a framing of the tangle `T` with the vector `e` at the end points. For
  `e = (0, -1, 0)` these are the framed tangles on `T` (`FramedTangleB.isFraming`,
  `TangleB.IsFraming.framedTangle`).
* `TangleB.Curve.turn φ`: the rotation of space about the vertical axis by the angle `φ`; the
  rotation by `-π/2` carries `(1, 0, 0)` to `(0, -1, 0)`.
* `TangleB.IsTurnProfile T ν μ Θ`: the angle `Θ`, a smooth function of the height, may be used
  to turn the field `(ν, μ)` along `T`: wherever it does not vanish the field is flatter than
  the velocity of the tangle, so that no rotation about the vertical axis makes it tangent.
* `FramedTangleB.IsQuarterTurnOf G T ν μ`: the framed tangle `G` is the tangle `T` with the
  field `(ν, μ)` turned by a profile that is `-π/2` on the bottom and on the top face.

## Main results

* `TangleB.IsFraming.exists_isQuarterTurnOf`: a framing with the end vector `(1, 0, 0)` of a
  tangle that meets the faces transversally has a quarter turn.
* `FramedTangleB.IsQuarterTurnOf.fixedEndIsotopic`: two quarter turns of the same framing are
  fixed-end isotopic: the profiles form a convex set.
* `FramedTangleB.exists_isQuarterTurnOf`: every framed tangle that meets the faces
  transversally is a quarter turn of a framing with the end vector `(1, 0, 0)`.
* `FramedTangleB.IsQuarterTurnOf.fixedEndIsotopic_of_family`,
  `FramedTangleB.IsQuarterTurnOf.freeEndIsotopic_of_family`: the quarter turns of the two ends
  of a smooth family of framings with the end vector `(1, 0, 0)` are isotopic.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

namespace Curve

/-! ### Rotations about the vertical axis -/

/-- The rotation of space about the vertical axis by the angle `φ`, counterclockwise as seen
from above. -/
noncomputable def turn (φ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos φ * v.1 - Real.sin φ * v.2.1, Real.sin φ * v.1 + Real.cos φ * v.2.1, v.2.2)

/-- The rotation by the angle zero is the identity. -/
theorem turn_zero (v : ℝ × ℝ × ℝ) : turn 0 v = v := by
  simp [turn]

/-- Rotations about the vertical axis compose by adding the angles. -/
theorem turn_turn (φ ψ : ℝ) (v : ℝ × ℝ × ℝ) : turn φ (turn ψ v) = turn (φ + ψ) v := by
  simp only [turn, Real.cos_add, Real.sin_add]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring

/-- A rotation about the vertical axis does not change the height of a vector. -/
theorem turn_snd_snd (φ : ℝ) (v : ℝ × ℝ × ℝ) : (turn φ v).2.2 = v.2.2 :=
  rfl

/-- A rotation about the vertical axis does not change the length of the horizontal part of a
vector. -/
theorem turn_fst_sq_add (φ : ℝ) (v : ℝ × ℝ × ℝ) :
    (turn φ v).1 ^ 2 + (turn φ v).2.1 ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 := by
  have h := Real.sin_sq_add_cos_sq φ
  have e : (turn φ v).1 ^ 2 + (turn φ v).2.1 ^ 2 =
      (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (v.1 ^ 2 + v.2.1 ^ 2) := by
    simp only [turn]
    ring
  rw [e, h, one_mul]

/-- The clockwise quarter turn carries the vector `(1, 0, 0)` to the vector `(0, -1, 0)`. -/
theorem turn_neg_pi_div_two : turn (-(Real.pi / 2)) (1, 0, 0) = (0, -1, 0) := by
  simp [turn]

/-- The counterclockwise quarter turn carries the vector `(0, -1, 0)` to the vector
`(1, 0, 0)`. -/
theorem turn_pi_div_two : turn (Real.pi / 2) (0, -1, 0) = (1, 0, 0) := by
  simp [turn]

/-- The horizontal vector of angle `φ`, measured from the blackboard vector `(0, -1, 0)`, is
the rotation of the blackboard vector by `φ`. -/
theorem turn_blackboard (φ : ℝ) : turn φ (0, -1, 0) = (Real.sin φ, -Real.cos φ, 0) := by
  simp [turn]

/-- A vector field turned about the vertical axis by a smooth angle is smooth. -/
theorem contDiff_turn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : E → ℝ}
    {u : E → ℝ × ℝ × ℝ} (hθ : ContDiff ℝ ∞ θ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun x => turn (θ x) (u x) := by
  have h1 : ContDiff ℝ ∞ fun x => (u x).1 := contDiff_fst.comp hu
  have h2 : ContDiff ℝ ∞ fun x => (u x).2.1 := contDiff_fst.comp (contDiff_snd.comp hu)
  have h3 : ContDiff ℝ ∞ fun x => (u x).2.2 := contDiff_snd.comp (contDiff_snd.comp hu)
  have hc : ContDiff ℝ ∞ fun x => Real.cos (θ x) := Real.contDiff_cos.comp hθ
  have hs : ContDiff ℝ ∞ fun x => Real.sin (θ x) := Real.contDiff_sin.comp hθ
  exact ((hc.mul h1).sub (hs.mul h2)).prodMk (((hs.mul h1).add (hc.mul h2)).prodMk h3)

/-- `IsFlatter u v`: the vector `u` is flatter than the vector `v`, that is, it makes a smaller
angle with the horizontal plane. Then `v` is not horizontal and `u` is not vertical. -/
def IsFlatter (u v : ℝ × ℝ × ℝ) : Prop :=
  u.2.2 ^ 2 * (v.1 ^ 2 + v.2.1 ^ 2) < v.2.2 ^ 2 * (u.1 ^ 2 + u.2.1 ^ 2)

/-- No rotation about the vertical axis carries a vector to a multiple of a vector than which
it is flatter. -/
theorem IsFlatter.turn_ne_smul {u v : ℝ × ℝ × ℝ} (h : IsFlatter u v) (φ r : ℝ) :
    turn φ u ≠ r • v := by
  intro he
  have e1 : (turn φ u).1 = r * v.1 := congrArg Prod.fst he
  have e2 : (turn φ u).2.1 = r * v.2.1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
  have e3 : u.2.2 = r * v.2.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
  have e4 := turn_fst_sq_add φ u
  rw [e1, e2] at e4
  unfold IsFlatter at h
  rw [e3, ← e4] at h
  exact h.ne (by ring)

/-- A vector that is flatter than another one is not a multiple of it. -/
theorem IsFlatter.ne_smul {u v : ℝ × ℝ × ℝ} (h : IsFlatter u v) (r : ℝ) : u ≠ r • v := by
  have := h.turn_ne_smul 0 r
  rwa [turn_zero] at this

/-- Being flatter than a given vector is not affected by a rotation about the vertical axis. -/
theorem isFlatter_turn_iff {φ : ℝ} {u v : ℝ × ℝ × ℝ} : IsFlatter (turn φ u) v ↔ IsFlatter u v := by
  unfold IsFlatter
  rw [turn_fst_sq_add, turn_snd_snd]

/-- The vector `(1, 0, 0)` is flatter than every vector that is not horizontal. -/
theorem isFlatter_of_snd_snd_ne_zero {v : ℝ × ℝ × ℝ} (hv : v.2.2 ≠ 0) :
    IsFlatter (1, 0, 0) v := by
  unfold IsFlatter
  have := sq_pos_of_ne_zero hv
  simpa using this

/-- The blackboard vector `(0, -1, 0)` is flatter than every vector that is not horizontal. -/
theorem isFlatter_blackboard_of_snd_snd_ne_zero {v : ℝ × ℝ × ℝ} (hv : v.2.2 ≠ 0) :
    IsFlatter (0, -1, 0) v := by
  unfold IsFlatter
  have := sq_pos_of_ne_zero hv
  simpa using this

end Curve

/-! ### Framings with a prescribed end vector -/

/-- `T.IsFraming e ν μ`: the vector fields `ν i`, along the arcs, and `μ j`, along the closed
components, are a framing of the tangle `T` with the vector `e` at the end points: they are
smooth and nowhere tangent to the tangle, the fields along the closed components have the
period `1`, and the fields along the arcs have the value `e` at both end points. -/
def IsFraming (T : TangleB a c) (e : ℝ × ℝ × ℝ) (ν : Fin a → ℝ → ℝ × ℝ × ℝ)
    (μ : Fin c → ℝ → ℝ × ℝ × ℝ) : Prop :=
  (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ν i t ≠ r • deriv (T.arc i) t) ∧
  (∀ i, ν i 0 = e) ∧ (∀ i, ν i 1 = e) ∧ (∀ i, ContDiff ℝ ∞ (ν i)) ∧
  (∀ j t, ∀ r : ℝ, μ j t ≠ r • deriv (T.circle j) t) ∧
  (∀ j, Function.Periodic (μ j) 1) ∧ ∀ j, ContDiff ℝ ∞ (μ j)

/-- The framed tangle made of a tangle and a framing of it with the end vector
`(0, -1, 0)`. -/
noncomputable def IsFraming.framedTangle {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (h : T.IsFraming (0, -1, 0) ν μ) : FramedTangleB a c :=
  { T with
    arcFrame := ν
    circleFrame := μ
    arcFrame_not_tangent := h.1
    arcFrame_zero := h.2.1
    arcFrame_one := h.2.2.1
    arcFrame_contDiff := h.2.2.2.1
    circleFrame_not_tangent := h.2.2.2.2.1
    circleFrame_periodic := h.2.2.2.2.2.1
    circleFrame_contDiff := h.2.2.2.2.2.2 }

/-- The arcs of the tangle meet the bottom and the top face of the box transversally: at the
end points the velocity is not horizontal. -/
def HasTransversalEnds (T : TangleB a c) : Prop :=
  ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0

/-! ### Turning a field along a tangle -/

/-- The field `ν` along the arcs of the tangle `T`, turned about the vertical axis by the
angle `Θ` of the height. -/
noncomputable def turnArc (T : TangleB a c) (Θ : ℝ → ℝ) (ν : Fin a → ℝ → ℝ × ℝ × ℝ) (i : Fin a)
    (t : ℝ) : ℝ × ℝ × ℝ :=
  Curve.turn (Θ (T.arc i t).2.2) (ν i t)

/-- The field `μ` along the closed components of the tangle `T`, turned about the vertical
axis by the angle `Θ` of the height. -/
noncomputable def turnCircle (T : TangleB a c) (Θ : ℝ → ℝ) (μ : Fin c → ℝ → ℝ × ℝ × ℝ)
    (j : Fin c) (t : ℝ) : ℝ × ℝ × ℝ :=
  Curve.turn (Θ (T.circle j t).2.2) (μ j t)

/-- `T.IsTurnProfile ν μ Θ`: the angle `Θ`, a smooth function of the height, may be used to
turn the field `(ν, μ)` along the tangle `T` about the vertical axis: at every point of the
tangle at whose height `Θ` does not vanish, the vector of the field is flatter than the
velocity of the tangle. -/
def IsTurnProfile (T : TangleB a c) (ν : Fin a → ℝ → ℝ × ℝ × ℝ) (μ : Fin c → ℝ → ℝ × ℝ × ℝ)
    (Θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ Θ ∧
  (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Θ (T.arc i t).2.2 ≠ 0 →
    Curve.IsFlatter (ν i t) (deriv (T.arc i) t)) ∧
  ∀ j t, Θ (T.circle j t).2.2 ≠ 0 → Curve.IsFlatter (μ j t) (deriv (T.circle j) t)

/-- The zero angle is a turn profile of every field. -/
theorem isTurnProfile_zero (T : TangleB a c) (ν : Fin a → ℝ → ℝ × ℝ × ℝ)
    (μ : Fin c → ℝ → ℝ × ℝ × ℝ) : T.IsTurnProfile ν μ fun _ => 0 :=
  ⟨contDiff_const, fun _ _ _ h => absurd rfl h, fun _ _ h => absurd rfl h⟩

/-- The turn profiles of a field form a convex set. -/
theorem IsTurnProfile.segment {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} {Θ Θ' : ℝ → ℝ} (h : T.IsTurnProfile ν μ Θ)
    (h' : T.IsTurnProfile ν μ Θ') (s : ℝ) :
    T.IsTurnProfile ν μ fun z => Θ z + s * (Θ' z - Θ z) := by
  have key : ∀ z, Θ z + s * (Θ' z - Θ z) ≠ 0 → Θ z ≠ 0 ∨ Θ' z ≠ 0 := by
    intro z hz
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at hz
    simp at hz
  refine ⟨h.1.add (contDiff_const.mul (h'.1.sub h.1)), fun i t ht hz => ?_, fun j t hz => ?_⟩
  · rcases key _ hz with h0 | h0
    · exact h.2.1 i t ht h0
    · exact h'.2.1 i t ht h0
  · rcases key _ hz with h0 | h0
    · exact h.2.2 j t h0
    · exact h'.2.2 j t h0

/-- A field turned by a turn profile stays a framing: if the profile has the value `θ₀` on the
bottom and on the top face, the end vector is turned by `θ₀`. -/
theorem IsFraming.turn {T : TangleB a c} {e : ℝ × ℝ × ℝ} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (h : T.IsFraming e ν μ) {Θ : ℝ → ℝ}
    (hΘ : T.IsTurnProfile ν μ Θ) {θ₀ : ℝ} (h0 : Θ 0 = θ₀) (h1 : Θ T.height = θ₀) :
    T.IsFraming (Curve.turn θ₀ e) (T.turnArc Θ ν) (T.turnCircle Θ μ) := by
  have hend : ∀ {p : ℝ × ℝ × ℝ}, p ∈ TangleB.endLines T.width T.height → Θ p.2.2 = θ₀ := by
    intro p hp
    rcases hp.2.2.2 with hz | hz
    · rw [hz, h0]
    · rw [hz, h1]
  refine ⟨fun i t ht r => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun j t r => ?_,
    fun j t => ?_, fun j => ?_⟩
  · by_cases hz : Θ (T.arc i t).2.2 = 0
    · simp only [turnArc, hz, Curve.turn_zero]
      exact h.1 i t ht r
    · exact (hΘ.2.1 i t ht hz).turn_ne_smul _ r
  · simp only [turnArc, hend (T.arc_zero_mem i), h.2.1 i]
  · simp only [turnArc, hend (T.arc_one_mem i), h.2.2.1 i]
  · exact Curve.contDiff_turn
      (hΘ.1.comp (contDiff_snd.comp (contDiff_snd.comp (T.arc_contDiff i)))) (h.2.2.2.1 i)
  · by_cases hz : Θ (T.circle j t).2.2 = 0
    · simp only [turnCircle, hz, Curve.turn_zero]
      exact h.2.2.2.2.1 j t r
    · exact (hΘ.2.2 j t hz).turn_ne_smul _ r
  · simp only [turnCircle, T.circle_periodic j t, h.2.2.2.2.2.1 j t]
  · exact Curve.contDiff_turn
      (hΘ.1.comp (contDiff_snd.comp (contDiff_snd.comp (T.circle_contDiff j))))
      (h.2.2.2.2.2.2 j)

/-! ### The existence of turn profiles -/

/-- A continuous function that is positive on a compact set has a positive lower bound on
it. -/
theorem exists_pos_forall_le_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {d : X → ℝ} (hd : ContinuousOn d K) (hpos : ∀ p ∈ K, 0 < d p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, δ ≤ d p := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun p hp => absurd hp (notMem_empty p)⟩
  · obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hd
    exact ⟨d p₀, hpos p₀ hp₀, fun p hp => isMinOn_iff.1 hmin p hp⟩

/-- Finitely many positive numbers and one more have a common positive lower bound. -/
theorem exists_pos_le_forall_le {ι κ : Type*} [Finite ι] [Finite κ] {h : ℝ} (hh : 0 < h)
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) {ε : κ → ℝ} (hε : ∀ j, 0 < ε j) :
    ∃ η : ℝ, 0 < η ∧ η ≤ h ∧ (∀ i, η ≤ δ i) ∧ ∀ j, η ≤ ε j := by
  have e1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, η ≤ δ i := eventually_all.2 fun i =>
    mem_of_superset (Ioc_mem_nhdsGT (hδ i)) fun η hη => hη.2
  have e2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, η ≤ ε j := eventually_all.2 fun j =>
    mem_of_superset (Ioc_mem_nhdsGT (hε j)) fun η hη => hη.2
  have e3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ h :=
    mem_of_superset (Ioc_mem_nhdsGT hh) fun η hη => hη.2
  obtain ⟨η, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((e1.and e2).and e3).and self_mem_nhdsWithin).exists
  exact ⟨η, h4, h3, h1, h2⟩

/-- The angle that is `θ₀` below the height `0` and above the height `h`, and that vanishes
between the heights `δ` and `h - δ`. -/
noncomputable def Curve.endProfile (θ₀ δ h : ℝ) (z : ℝ) : ℝ :=
  θ₀ * (1 - Real.smoothTransition (z / δ)) + θ₀ * (1 - Real.smoothTransition ((h - z) / δ))

/-- The end profile is smooth. -/
theorem Curve.endProfile_contDiff (θ₀ δ h : ℝ) : ContDiff ℝ ∞ (Curve.endProfile θ₀ δ h) :=
  (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)))).add
    (contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))))

/-- The end profile has the value `θ₀` up to the height `0`. -/
theorem Curve.endProfile_of_nonpos (θ₀ : ℝ) {δ h : ℝ} (hδ : 0 < δ) (hδh : δ ≤ h) {z : ℝ}
    (hz : z ≤ 0) : Curve.endProfile θ₀ δ h z = θ₀ := by
  have e1 : Real.smoothTransition (z / δ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hz hδ.le)
  have e2 : Real.smoothTransition ((h - z) / δ) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  simp [Curve.endProfile, e1, e2]

/-- The end profile has the value `θ₀` from the height `h` on. -/
theorem Curve.endProfile_of_le (θ₀ : ℝ) {δ h : ℝ} (hδ : 0 < δ) (hδh : δ ≤ h) {z : ℝ}
    (hz : h ≤ z) : Curve.endProfile θ₀ δ h z = θ₀ := by
  have e1 : Real.smoothTransition (z / δ) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  have e2 : Real.smoothTransition ((h - z) / δ) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  simp [Curve.endProfile, e1, e2]

/-- The end profile vanishes between the heights `δ` and `h - δ`. -/
theorem Curve.lt_or_lt_of_endProfile_ne_zero {θ₀ δ h z : ℝ} (hδ : 0 < δ)
    (hz : Curve.endProfile θ₀ δ h z ≠ 0) : z < δ ∨ h - δ < z := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have e1 : Real.smoothTransition (z / δ) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hcon.1)
  have e2 : Real.smoothTransition ((h - z) / δ) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  exact hz (by simp [Curve.endProfile, e1, e2])

/-- The amount by which the vector `u` is flatter than the vector `v`: it is positive exactly
when `u` is flatter than `v`. -/
def Curve.flatness (u v : ℝ × ℝ × ℝ) : ℝ :=
  v.2.2 ^ 2 * (u.1 ^ 2 + u.2.1 ^ 2) - u.2.2 ^ 2 * (v.1 ^ 2 + v.2.1 ^ 2)

/-- A vector is flatter than another one exactly when the flatness is positive. -/
theorem Curve.flatness_pos_iff {u v : ℝ × ℝ × ℝ} :
    0 < Curve.flatness u v ↔ Curve.IsFlatter u v :=
  sub_pos

/-- The flatness of two continuous vector fields is continuous. -/
theorem Curve.continuous_flatness {X : Type*} [TopologicalSpace X] {u v : X → ℝ × ℝ × ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun x => Curve.flatness (u x) (v x) := by
  have u1 : Continuous fun x => (u x).1 := continuous_fst.comp hu
  have u2 : Continuous fun x => (u x).2.1 := continuous_fst.comp (continuous_snd.comp hu)
  have u3 : Continuous fun x => (u x).2.2 := continuous_snd.comp (continuous_snd.comp hu)
  have v1 : Continuous fun x => (v x).1 := continuous_fst.comp hv
  have v2 : Continuous fun x => (v x).2.1 := continuous_fst.comp (continuous_snd.comp hv)
  have v3 : Continuous fun x => (v x).2.2 := continuous_snd.comp (continuous_snd.comp hv)
  exact ((v3.pow 2).mul ((u1.pow 2).add (u2.pow 2))).sub
    ((u3.pow 2).mul ((v1.pow 2).add (v2.pow 2)))

/-- **Turn profiles exist, uniformly along a family.** Let `(ν s, μ s)` be continuous fields
along the members `F s` of a smooth family of tangles, depending continuously on `s`, of period
`1` along the closed components, which at the end points of the arcs are flatter than the
velocity, for the parameters `s` from `0` to `1`. Then for every angle `θ₀` there is one angle
that is a turn profile of all these fields and has the value `θ₀` up to the height `0` and from
the height of the box on. -/
theorem exists_isTurnProfile_family {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    {ν : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ} {μ : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ}
    (hν : ∀ i, Continuous fun p : ℝ × ℝ => ν p.1 i p.2)
    (hμ : ∀ j, Continuous fun p : ℝ × ℝ => μ p.1 j p.2)
    (hμp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, Function.Periodic (μ s j) 1)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, Curve.IsFlatter (ν s i 0) (deriv ((F s).arc i) 0))
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, Curve.IsFlatter (ν s i 1) (deriv ((F s).arc i) 1))
    (θ₀ : ℝ) :
    ∃ Θ : ℝ → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, (F s).IsTurnProfile (ν s) (μ s) Θ) ∧
      (∀ z ≤ 0, Θ z = θ₀) ∧ ∀ z, (F 0).height ≤ z → Θ z = θ₀ := by
  have hh : ∀ s, (F s).height = (F 0).height := fun s => hF.height_eq s 0
  -- the arcs
  have harc : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ((F s).arc i t).2.2 < δ ∨ (F 0).height - δ < ((F s).arc i t).2.2 →
        Curve.IsFlatter (ν s i t) (deriv ((F s).arc i) t) := by
    intro i
    have hz : Continuous fun p : ℝ × ℝ => ((F p.1).arc i p.2).2.2 :=
      continuous_snd.comp (continuous_snd.comp (hF.contDiff_arc i).continuous)
    have hcont : Continuous fun p : ℝ × ℝ =>
        Curve.flatness (ν p.1 i p.2) (deriv ((F p.1).arc i) p.2) :=
      Curve.continuous_flatness (hν i) (Reidemeister.Smooth.contDiff_deriv_snd
        (c := fun s => (F s).arc i) (hF.contDiff_arc i)).continuous
    have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        {p : ℝ × ℝ | Curve.flatness (ν p.1 i p.2) (deriv ((F p.1).arc i) p.2) ≤ 0}) :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hcont continuous_const)
    obtain ⟨δ, hδ, hle⟩ := exists_pos_forall_le_of_isCompact hK
      (d := fun p : ℝ × ℝ =>
        min ((F p.1).arc i p.2).2.2 ((F 0).height - ((F p.1).arc i p.2).2.2))
      (hz.min (continuous_const.sub hz)).continuousOn (by
        intro p hp
        have ht0 : p.2 ≠ 0 := by
          intro h
          have h2 : Curve.flatness (ν p.1 i p.2) (deriv ((F p.1).arc i) p.2) ≤ 0 := hp.2
          rw [h] at h2
          exact absurd (Curve.flatness_pos_iff.2 (h0 p.1 hp.1.1 i)) (not_lt.2 h2)
        have ht1 : p.2 ≠ 1 := by
          intro h
          have h2 : Curve.flatness (ν p.1 i p.2) (deriv ((F p.1).arc i) p.2) ≤ 0 := hp.2
          rw [h] at h2
          exact absurd (Curve.flatness_pos_iff.2 (h1 p.1 hp.1.1 i)) (not_lt.2 h2)
        have hmem := (F p.1).arc_mem_openBox i p.2
          ⟨lt_of_le_of_ne hp.1.2.1 (Ne.symm ht0), lt_of_le_of_ne hp.1.2.2 ht1⟩
        rw [hh p.1] at hmem
        exact lt_min hmem.2.2.2.2.1 (sub_pos.2 hmem.2.2.2.2.2))
    refine ⟨δ, hδ, fun s hs t ht hzt => Curve.flatness_pos_iff.1 ?_⟩
    by_contra hneg
    have hm := hle (s, t) ⟨⟨hs, ht⟩, not_lt.1 hneg⟩
    rcases hzt with hzt | hzt
    · exact absurd (lt_of_le_of_lt (hm.trans (min_le_left _ _)) hzt) (lt_irrefl _)
    · have := hm.trans (min_le_right _ _)
      linarith
  -- the closed components
  have hcirc : ∀ j, ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      ((F s).circle j t).2.2 < δ ∨ (F 0).height - δ < ((F s).circle j t).2.2 →
        Curve.IsFlatter (μ s j t) (deriv ((F s).circle j) t) := by
    intro j
    have hz : Continuous fun p : ℝ × ℝ => ((F p.1).circle j p.2).2.2 :=
      continuous_snd.comp (continuous_snd.comp (hF.contDiff_circle j).continuous)
    have hcont : Continuous fun p : ℝ × ℝ =>
        Curve.flatness (μ p.1 j p.2) (deriv ((F p.1).circle j) p.2) :=
      Curve.continuous_flatness (hμ j) (Reidemeister.Smooth.contDiff_deriv_snd
        (c := fun s => (F s).circle j) (hF.contDiff_circle j)).continuous
    have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        {p : ℝ × ℝ | Curve.flatness (μ p.1 j p.2) (deriv ((F p.1).circle j) p.2) ≤ 0}) :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hcont continuous_const)
    obtain ⟨δ, hδ, hle⟩ := exists_pos_forall_le_of_isCompact hK
      (d := fun p : ℝ × ℝ =>
        min ((F p.1).circle j p.2).2.2 ((F 0).height - ((F p.1).circle j p.2).2.2))
      (hz.min (continuous_const.sub hz)).continuousOn (by
        intro p _
        have hmem := (F p.1).circle_mem_openBox j p.2
        rw [hh p.1] at hmem
        exact lt_min hmem.2.2.2.2.1 (sub_pos.2 hmem.2.2.2.2.2))
    refine ⟨δ, hδ, fun s hs t hzt => ?_⟩
    have hper : Function.Periodic
        (fun t => ((F s).circle j t, μ s j t, deriv ((F s).circle j) t)) 1 := fun t =>
      Prod.ext ((F s).circle_periodic j t)
        (Prod.ext (hμp s hs j t) ((F s).deriv_circle_periodic j t))
    obtain ⟨t', ht', e⟩ := hper.exists_mem_Ico₀ one_pos t
    have e1 : (F s).circle j t = (F s).circle j t' := congrArg Prod.fst e
    have e2 : μ s j t = μ s j t' := congrArg (fun p => p.2.1) e
    have e3 : deriv ((F s).circle j) t = deriv ((F s).circle j) t' :=
      congrArg (fun p => p.2.2) e
    rw [e1] at hzt
    rw [e2, e3]
    refine Curve.flatness_pos_iff.1 ?_
    by_contra hneg
    have hm := hle (s, t') ⟨⟨hs, ht'.1, ht'.2.le⟩, not_lt.1 hneg⟩
    rcases hzt with hzt | hzt
    · exact absurd (lt_of_le_of_lt (hm.trans (min_le_left _ _)) hzt) (lt_irrefl _)
    · have := hm.trans (min_le_right _ _)
      linarith
  choose δa hδa hA using harc
  choose δc hδc hC using hcirc
  obtain ⟨δ, hδ, hδh, hδA, hδC⟩ := exists_pos_le_forall_le (F 0).height_pos hδa hδc
  have hlt : ∀ {z η : ℝ}, δ ≤ η → z < δ ∨ (F 0).height - δ < z →
      z < η ∨ (F 0).height - η < z := by
    intro z η hη hz
    rcases hz with hz | hz
    · exact Or.inl (lt_of_lt_of_le hz hη)
    · exact Or.inr (by linarith)
  refine ⟨Curve.endProfile θ₀ δ (F 0).height, fun s hs =>
    ⟨Curve.endProfile_contDiff θ₀ δ (F 0).height, fun i t ht hz => ?_, fun j t hz => ?_⟩,
    fun z hz => Curve.endProfile_of_nonpos θ₀ hδ hδh hz,
    fun z hz => Curve.endProfile_of_le θ₀ hδ hδh hz⟩
  · exact hA i s hs t ht (hlt (hδA i) (Curve.lt_or_lt_of_endProfile_ne_zero hδ hz))
  · exact hC j s hs t (hlt (hδC j) (Curve.lt_or_lt_of_endProfile_ne_zero hδ hz))

/-- **Turn profiles exist.** Let `(ν, μ)` be a continuous field along a tangle, of period `1`
along the closed components, which at the end points of the arcs is flatter than the velocity.
Then for every angle `θ₀` the field has a turn profile that has the value `θ₀` up to the height
`0` and from the height of the box on. -/
theorem exists_isTurnProfile (T : TangleB a c) {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (hν : ∀ i, Continuous (ν i)) (hμ : ∀ j, Continuous (μ j))
    (hμp : ∀ j, Function.Periodic (μ j) 1)
    (h0 : ∀ i, Curve.IsFlatter (ν i 0) (deriv (T.arc i) 0))
    (h1 : ∀ i, Curve.IsFlatter (ν i 1) (deriv (T.arc i) 1)) (θ₀ : ℝ) :
    ∃ Θ : ℝ → ℝ, T.IsTurnProfile ν μ Θ ∧ (∀ z ≤ 0, Θ z = θ₀) ∧ ∀ z, T.height ≤ z → Θ z = θ₀ := by
  obtain ⟨Θ, hΘ, h0', h1'⟩ := exists_isTurnProfile_family (isSmoothFamily_const T)
    (ν := fun _ => ν) (μ := fun _ => μ) (fun i => (hν i).comp continuous_snd)
    (fun j => (hμ j).comp continuous_snd) (fun _ _ => hμp) (fun _ _ => h0) (fun _ _ => h1) θ₀
  exact ⟨Θ, hΘ 0 ⟨le_rfl, zero_le_one⟩, h0', h1'⟩

end TangleB

namespace FramedTangleB

open TangleB

variable {a c : ℕ}

/-! ### Quarter turns -/

/-- A framed tangle is a tangle with a framing whose end vector is `(0, -1, 0)`. -/
theorem isFraming (G : FramedTangleB a c) :
    G.toTangleB.IsFraming (0, -1, 0) G.arcFrame G.circleFrame :=
  ⟨G.arcFrame_not_tangent, G.arcFrame_zero, G.arcFrame_one, G.arcFrame_contDiff,
    G.circleFrame_not_tangent, G.circleFrame_periodic, G.circleFrame_contDiff⟩

/-- `G.IsQuarterTurnOf T ν μ`: the framed tangle `G` is the tangle `T` with the field
`(ν, μ)` turned by a quarter turn at the end points. The framing vectors of `G` are those of
the field, turned about the vertical axis by an angle that depends on the height only: it is
`-π/2` on the bottom and on the top face, where it carries the vector `(1, 0, 0)` to the vector
`(0, -1, 0)`, and it is a turn profile of the field, so that it vanishes at the heights at
which the field is not flatter than the velocity of the tangle. -/
def IsQuarterTurnOf (G : FramedTangleB a c) (T : TangleB a c) (ν : Fin a → ℝ → ℝ × ℝ × ℝ)
    (μ : Fin c → ℝ → ℝ × ℝ × ℝ) : Prop :=
  G.toTangleB = T ∧ ∃ Θ : ℝ → ℝ, T.IsTurnProfile ν μ Θ ∧ Θ 0 = -(Real.pi / 2) ∧
    Θ T.height = -(Real.pi / 2) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G.arcFrame i t = T.turnArc Θ ν i t) ∧
    ∀ j t, G.circleFrame j t = T.turnCircle Θ μ j t

end FramedTangleB

namespace TangleB

variable {a c : ℕ}

/-- The framed tangle obtained from a framing with the end vector `(1, 0, 0)` by turning it
with a turn profile that is `-π/2` on the bottom and on the top face. -/
noncomputable def IsFraming.quarterTurn {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (h : T.IsFraming (1, 0, 0) ν μ) {Θ : ℝ → ℝ}
    (hΘ : T.IsTurnProfile ν μ Θ) (h0 : Θ 0 = -(Real.pi / 2))
    (h1 : Θ T.height = -(Real.pi / 2)) : FramedTangleB a c :=
  IsFraming.framedTangle (ν := T.turnArc Θ ν) (μ := T.turnCircle Θ μ)
    (Curve.turn_neg_pi_div_two ▸ h.turn hΘ h0 h1)

/-- The framed tangle obtained by a quarter turn is a quarter turn. -/
theorem IsFraming.isQuarterTurnOf_quarterTurn {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (h : T.IsFraming (1, 0, 0) ν μ) {Θ : ℝ → ℝ}
    (hΘ : T.IsTurnProfile ν μ Θ) (h0 : Θ 0 = -(Real.pi / 2))
    (h1 : Θ T.height = -(Real.pi / 2)) : (h.quarterTurn hΘ h0 h1).IsQuarterTurnOf T ν μ :=
  ⟨rfl, Θ, hΘ, h0, h1, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- **Quarter turns exist.** A framing with the end vector `(1, 0, 0)` of a tangle that meets
the faces of the box transversally has a quarter turn: a framed tangle, with the end vector
`(0, -1, 0)`, on the same tangle. -/
theorem IsFraming.exists_isQuarterTurnOf {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (h : T.IsFraming (1, 0, 0) ν μ) (ht : T.HasTransversalEnds) :
    ∃ G : FramedTangleB a c, G.IsQuarterTurnOf T ν μ := by
  obtain ⟨Θ, hΘ, h0, h1⟩ := T.exists_isTurnProfile (fun i => (h.2.2.2.1 i).continuous)
    (fun j => (h.2.2.2.2.2.2 j).continuous) h.2.2.2.2.2.1
    (fun i => by rw [h.2.1 i]; exact Curve.isFlatter_of_snd_snd_ne_zero (ht i).1)
    (fun i => by rw [h.2.2.1 i]; exact Curve.isFlatter_of_snd_snd_ne_zero (ht i).2)
    (-(Real.pi / 2))
  exact ⟨h.quarterTurn hΘ (h0 0 le_rfl) (h1 _ le_rfl),
    h.isQuarterTurnOf_quarterTurn hΘ (h0 0 le_rfl) (h1 _ le_rfl)⟩

end TangleB

namespace FramedTangleB

open TangleB

variable {a c : ℕ}

/-- **Quarter turns are unique up to isotopy.** Two quarter turns of the same framing with the
end vector `(1, 0, 0)` are fixed-end isotopic, through quarter turns of that framing: the turn
profiles of a field form a convex set. -/
theorem IsQuarterTurnOf.fixedEndIsotopic {G G' : FramedTangleB a c} {T : TangleB a c}
    {ν : Fin a → ℝ → ℝ × ℝ × ℝ} {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (hf : T.IsFraming (1, 0, 0) ν μ)
    (h : G.IsQuarterTurnOf T ν μ) (h' : G'.IsQuarterTurnOf T ν μ) : G.FixedEndIsotopic G' := by
  obtain ⟨rfl, Θ, hΘ, h0, h1, hA, hC⟩ := h
  obtain ⟨e, Θ', hΘ', h0', h1', hA', hC'⟩ := h'
  have hseg0 : ∀ s : ℝ, Θ 0 + s * (Θ' 0 - Θ 0) = -(Real.pi / 2) := fun s => by
    rw [h0, h0']
    ring
  have hseg1 : ∀ s : ℝ, Θ G.height + s * (Θ' G.height - Θ G.height) = -(Real.pi / 2) :=
    fun s => by
      rw [h1, h1']
      ring
  let F : ℝ → FramedTangleB a c := fun s =>
    hf.quarterTurn (hΘ.segment hΘ' (Real.smoothTransition s)) (hseg0 _) (hseg1 _)
  have hρ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨F, ⟨TangleB.isSmoothFamily_const G.toTangleB, fun i => ?_, fun j => ?_⟩,
    TangleB.hasFixedEnds_const G.toTangleB, ?_, ?_⟩
  · have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => (G.arc i p.2).2.2 :=
      contDiff_snd.comp (contDiff_snd.comp ((G.arc_contDiff i).comp contDiff_snd))
    exact Curve.contDiff_turn ((hΘ.1.comp hz).add ((hρ.comp contDiff_fst).mul
      ((hΘ'.1.comp hz).sub (hΘ.1.comp hz)))) ((hf.2.2.2.1 i).comp contDiff_snd)
  · have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => (G.circle j p.2).2.2 :=
      contDiff_snd.comp (contDiff_snd.comp ((G.circle_contDiff j).comp contDiff_snd))
    exact Curve.contDiff_turn ((hΘ.1.comp hz).add ((hρ.comp contDiff_fst).mul
      ((hΘ'.1.comp hz).sub (hΘ.1.comp hz)))) ((hf.2.2.2.2.2.2 j).comp contDiff_snd)
  · refine isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl) (fun i t ht => ?_)
      (fun j t => ?_)
    · rw [hA i t ht]
      show Curve.turn _ _ = Curve.turn _ _
      simp only [Real.smoothTransition.zero, zero_mul, add_zero]
    · rw [hC j t]
      show Curve.turn _ _ = Curve.turn _ _
      simp only [Real.smoothTransition.zero, zero_mul, add_zero]
  · refine isReparam_of_eqOn (congrArg TangleB.width e.symm) (congrArg TangleB.height e.symm)
      (fun i t _ => congrArg (fun S : TangleB a c => S.arc i t) e)
      (fun j t => congrArg (fun S : TangleB a c => S.circle j t) e) (fun i t ht => ?_)
      (fun j t => ?_)
    · rw [hA' i t ht]
      show Curve.turn _ _ = Curve.turn _ _
      simp only [Real.smoothTransition.one, one_mul, add_sub_cancel]
    · rw [hC' j t]
      show Curve.turn _ _ = Curve.turn _ _
      simp only [Real.smoothTransition.one, one_mul, add_sub_cancel]

/-- **Every framed tangle is a quarter turn.** A framed tangle that meets the faces of the box
transversally is a quarter turn of a framing of its tangle with the end vector `(1, 0, 0)`. -/
theorem exists_isQuarterTurnOf (G : FramedTangleB a c) (ht : G.toTangleB.HasTransversalEnds) :
    ∃ (ν : Fin a → ℝ → ℝ × ℝ × ℝ) (μ : Fin c → ℝ → ℝ × ℝ × ℝ),
      G.toTangleB.IsFraming (1, 0, 0) ν μ ∧ G.IsQuarterTurnOf G.toTangleB ν μ := by
  obtain ⟨Θ, hΘ, h0, h1⟩ := G.toTangleB.exists_isTurnProfile
    (fun i => (G.arcFrame_contDiff i).continuous) (fun j => (G.circleFrame_contDiff j).continuous)
    G.circleFrame_periodic
    (fun i => by
      rw [G.arcFrame_zero i]
      exact Curve.isFlatter_blackboard_of_snd_snd_ne_zero (ht i).1)
    (fun i => by
      rw [G.arcFrame_one i]
      exact Curve.isFlatter_blackboard_of_snd_snd_ne_zero (ht i).2)
    (Real.pi / 2)
  have hfr := G.isFraming.turn hΘ (h0 0 le_rfl) (h1 _ le_rfl)
  rw [Curve.turn_pi_div_two] at hfr
  refine ⟨_, _, hfr, rfl, fun z => -Θ z, ⟨hΘ.1.neg, fun i t ht hz => ?_, fun j t hz => ?_⟩, ?_, ?_,
    fun i t _ => ?_, fun j t => ?_⟩
  · exact Curve.isFlatter_turn_iff.2 (hΘ.2.1 i t ht fun h => hz (by simp only [h, neg_zero]))
  · exact Curve.isFlatter_turn_iff.2 (hΘ.2.2 j t fun h => hz (by simp only [h, neg_zero]))
  · simp only [h0 0 le_rfl]
  · simp only [h1 _ le_rfl]
  · simp only [turnArc, Curve.turn_turn, neg_add_cancel, Curve.turn_zero]
  · simp only [turnCircle, Curve.turn_turn, neg_add_cancel, Curve.turn_zero]

/-! ### Quarter turns along a family -/

/-- **Quarter turns along a family.** Let `(ν s, μ s)` be framings with the end vector
`(1, 0, 0)` of the members `F s` of a smooth family of tangles, jointly smooth in `s` and in the
parameter of the curves, and let the members meet the faces of the box transversally, for the
parameters `s` from `0` to `1`. Then there is a smooth family of framed tangles whose member at
`s` is a quarter turn of the framing at the parameter `ρ s`, where `ρ` is the smooth transition
function, which is `0` up to `0` and `1` from `1` on. -/
theorem exists_isQuarterTurnOf_family {F : ℝ → TangleB a c} (hF : TangleB.IsSmoothFamily F)
    {ν : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ} {μ : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ}
    (hν : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ν p.1 i p.2)
    (hμ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => μ p.1 j p.2)
    (hfr : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsFraming (1, 0, 0) (ν s) (μ s))
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, (F s).HasTransversalEnds) :
    ∃ H : ℝ → FramedTangleB a c, IsSmoothFamily H ∧
      (∀ s, (H s).toTangleB = F (Real.smoothTransition s)) ∧
      ∀ s, (H s).IsQuarterTurnOf (F (Real.smoothTransition s)) (ν (Real.smoothTransition s))
        (μ (Real.smoothTransition s)) := by
  obtain ⟨Θ, hΘ, h0, h1⟩ := TangleB.exists_isTurnProfile_family hF
    (fun i => (hν i).continuous) (fun j => (hμ j).continuous)
    (fun s hs => (hfr s hs).2.2.2.2.2.1)
    (fun s hs i => by
      rw [(hfr s hs).2.1 i]
      exact Curve.isFlatter_of_snd_snd_ne_zero (ht s hs i).1)
    (fun s hs i => by
      rw [(hfr s hs).2.2.1 i]
      exact Curve.isFlatter_of_snd_snd_ne_zero (ht s hs i).2)
    (-(Real.pi / 2))
  have hmem : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hρ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hΘ1 : ∀ s, Θ (F (Real.smoothTransition s)).height = -(Real.pi / 2) := fun s =>
    h1 _ (hF.height_eq 0 _).le
  refine ⟨fun s => (hfr _ (hmem s)).quarterTurn (hΘ _ (hmem s)) (h0 0 le_rfl) (hΘ1 s),
    ⟨hF.comp hρ, fun i => ?_, fun j => ?_⟩, fun s => rfl,
    fun s => (hfr _ (hmem s)).isQuarterTurnOf_quarterTurn (hΘ _ (hmem s)) (h0 0 le_rfl) (hΘ1 s)⟩
  · have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
      (hρ.comp contDiff_fst).prodMk contDiff_snd
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((F (Real.smoothTransition p.1)).arc i p.2).2.2 :=
      contDiff_snd.comp (contDiff_snd.comp ((hF.contDiff_arc i).comp hq))
    exact Curve.contDiff_turn ((hΘ 0 ⟨le_rfl, zero_le_one⟩).1.comp hz) ((hν i).comp hq)
  · have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
      (hρ.comp contDiff_fst).prodMk contDiff_snd
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        ((F (Real.smoothTransition p.1)).circle j p.2).2.2 :=
      contDiff_snd.comp (contDiff_snd.comp ((hF.contDiff_circle j).comp hq))
    exact Curve.contDiff_turn ((hΘ 0 ⟨le_rfl, zero_le_one⟩).1.comp hz) ((hμ j).comp hq)

/-- **Quarter turns respect isotopy with fixed end points.** The quarter turns of the framings
at the two ends of a smooth family of framings with the end vector `(1, 0, 0)`, along a smooth
family of tangles with fixed end points that meet the faces of the box transversally, are
fixed-end isotopic. -/
theorem IsQuarterTurnOf.fixedEndIsotopic_of_family {F : ℝ → TangleB a c}
    (hF : TangleB.IsSmoothFamily F) (hE : TangleB.HasFixedEnds F)
    {ν : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ} {μ : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ}
    (hν : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ν p.1 i p.2)
    (hμ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => μ p.1 j p.2)
    (hfr : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsFraming (1, 0, 0) (ν s) (μ s))
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, (F s).HasTransversalEnds) {G₀ G₁ : FramedTangleB a c}
    (h₀ : G₀.IsQuarterTurnOf (F 0) (ν 0) (μ 0)) (h₁ : G₁.IsQuarterTurnOf (F 1) (ν 1) (μ 1)) :
    G₀.FixedEndIsotopic G₁ := by
  obtain ⟨H, hH, hHT, hHq⟩ := exists_isQuarterTurnOf_family hF hν hμ hfr ht
  have q0 := hHq 0
  have q1 := hHq 1
  rw [Real.smoothTransition.zero] at q0
  rw [Real.smoothTransition.one] at q1
  have hmid : (H 0).FixedEndIsotopic (H 1) := by
    refine ⟨H, hH, ?_, IsReparam.refl _, IsReparam.refl _⟩
    have e : (fun s => (H s).toTangleB) = fun s => F (Real.smoothTransition s) := funext hHT
    rw [e]
    exact hE.comp _
  exact ((h₀.fixedEndIsotopic (hfr 0 ⟨le_rfl, zero_le_one⟩) q0).trans hmid).trans
    (q1.fixedEndIsotopic (hfr 1 ⟨zero_le_one, le_rfl⟩) h₁)

/-- **Quarter turns respect isotopy.** The quarter turns of the framings at the two ends of a
smooth family of framings with the end vector `(1, 0, 0)`, along a smooth family of tangles
that meet the faces of the box transversally, are isotopic with free ends. -/
theorem IsQuarterTurnOf.freeEndIsotopic_of_family {F : ℝ → TangleB a c}
    (hF : TangleB.IsSmoothFamily F) {ν : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ} (hν : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ν p.1 i p.2)
    (hμ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => μ p.1 j p.2)
    (hfr : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsFraming (1, 0, 0) (ν s) (μ s))
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, (F s).HasTransversalEnds) {G₀ G₁ : FramedTangleB a c}
    (h₀ : G₀.IsQuarterTurnOf (F 0) (ν 0) (μ 0)) (h₁ : G₁.IsQuarterTurnOf (F 1) (ν 1) (μ 1)) :
    G₀.FreeEndIsotopic G₁ := by
  obtain ⟨H, hH, -, hHq⟩ := exists_isQuarterTurnOf_family hF hν hμ hfr ht
  have q0 := hHq 0
  have q1 := hHq 1
  rw [Real.smoothTransition.zero] at q0
  rw [Real.smoothTransition.one] at q1
  have hmid : (H 0).FreeEndIsotopic (H 1) :=
    ⟨H 0, IsRescaling.refl _, H, hH, IsReparam.refl _, IsReparam.refl _⟩
  exact (((h₀.fixedEndIsotopic (hfr 0 ⟨le_rfl, zero_le_one⟩) q0).isotopic.freeEndIsotopic).trans
    hmid).trans (q1.fixedEndIsotopic (hfr 1 ⟨zero_le_one, le_rfl⟩) h₁).isotopic.freeEndIsotopic

end FramedTangleB
