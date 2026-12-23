/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.WallEquiv
import Canon.Lemmas.Skein.Wall.ThinBand
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Vocabulary of the twist through the wall

Two germs of tangles with the same cores which are vertical at the wall differ, near a wall
point, by full turns of the transversal about the core.  The statements which move such turns
through the wall share the small vocabulary of this file.

## Main definitions

* `Skein.KRel.axisRot θ`: the rotation of `ℝ³` by the angle `θ` about the first axis, which
  takes the vertical vector to `(0, sin θ, cos θ)`.
* `Skein.KRel.IsExactAtWall W c a τ`: at every wall parameter of the cores, the transversal of
  the germ `(c, a)` is a vertical segment run through upwards, for the transversal parameters
  of absolute value at most `τ`.
* `Skein.KRel.EqOffArc c c' a a' k₀ s₁ s₂`: the germs coincide at all parameters which are not
  points of the arc `[s₁, s₂]` of the component `k₀`.
* `Skein.KRel.ThinWallEquiv o W c c' a a'`: the stated tangles of the thin bands of the two
  germs, of every small width and with any states, are equivalent under the moves of the wall
  presentation.

## Main results

* `Skein.KRel.contDiff_axisRot`, `Skein.KRel.axisRot_eq_zero_iff`,
  `Skein.KRel.axisRot_neg_sin_cos`: the rotation is smooth in the angle and the vector, it is
  injective, and the rotation by `-φ` turns `(0, sin φ, cos φ)` back to the vertical.
* `Skein.KRel.ThinWallEquiv.refl`, `Skein.KRel.ThinWallEquiv.symm`,
  `Skein.KRel.ThinWallEquiv.trans`: the relation is reflexive and symmetric, and transitive
  through a germ of a tangle.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- The rotation of `ℝ³` by the angle `θ` about the first axis; it takes the vertical vector
`(0, 0, 1)` to `(0, sin θ, cos θ)`. -/
def axisRot (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, Real.cos θ * q 1 + Real.sin θ * q 2, -Real.sin θ * q 1 + Real.cos θ * q 2]

@[simp]
theorem axisRot_apply_zero (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : axisRot θ q 0 = q 0 :=
  rfl

@[simp]
theorem axisRot_apply_one (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    axisRot θ q 1 = Real.cos θ * q 1 + Real.sin θ * q 2 :=
  rfl

@[simp]
theorem axisRot_apply_two (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    axisRot θ q 2 = -Real.sin θ * q 1 + Real.cos θ * q 2 :=
  rfl

/-- The rotation by the angle `0` is the identity. -/
@[simp]
theorem axisRot_zero (q : EuclideanSpace ℝ (Fin 3)) : axisRot 0 q = q := by
  ext i
  fin_cases i <;> simp [axisRot]

/-- Rotations about the first axis compose by adding the angles. -/
theorem axisRot_add (θ θ' : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    axisRot (θ + θ') q = axisRot θ (axisRot θ' q) := by
  ext i
  fin_cases i
  · simp [axisRot]
  · simp [axisRot, Real.cos_add, Real.sin_add]
    ring
  · simp [axisRot, Real.cos_add, Real.sin_add]
    ring

/-- A rotation by a multiple of the full turn is the identity. -/
theorem axisRot_int_mul_two_pi (k : ℤ) (q : EuclideanSpace ℝ (Fin 3)) :
    axisRot (k * (2 * Real.pi)) q = q := by
  have hs : Real.sin (k * (2 * Real.pi)) = 0 := by
    have := Real.sin_int_mul_pi (k * 2)
    rwa [Int.cast_mul, Int.cast_ofNat, mul_assoc] at this
  have hc : Real.cos (k * (2 * Real.pi)) = 1 := Real.cos_int_mul_two_pi k
  ext i
  fin_cases i <;> simp [axisRot, hs, hc]

/-- The image of the vertical vector under the rotation by the angle `θ`. -/
theorem axisRot_single_two (θ : ℝ) :
    axisRot θ (EuclideanSpace.single 2 1) = !₂[0, Real.sin θ, Real.cos θ] := by
  ext i
  fin_cases i <;> simp [axisRot]

/-- The rotation about the first axis is additive in the vector. -/
theorem axisRot_add_right (θ : ℝ) (q q' : EuclideanSpace ℝ (Fin 3)) :
    axisRot θ (q + q') = axisRot θ q + axisRot θ q' := by
  ext i
  fin_cases i
  · simp [axisRot]
  · simp [axisRot]
    ring
  · simp [axisRot]
    ring

/-- The rotation about the first axis commutes with scalar multiplication. -/
theorem axisRot_smul (θ r : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    axisRot θ (r • q) = r • axisRot θ q := by
  ext i
  fin_cases i
  · simp [axisRot]
  · simp [axisRot]
    ring
  · simp [axisRot]
    ring

/-- The rotation by the opposite angle is the inverse rotation. -/
theorem axisRot_neg_axisRot (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    axisRot (-θ) (axisRot θ q) = q := by
  rw [← axisRot_add, neg_add_cancel, axisRot_zero]

/-- A rotated vector vanishes only if the vector does. -/
theorem axisRot_eq_zero_iff {θ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} : axisRot θ q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have := axisRot_neg_axisRot θ q
    rw [h] at this
    rw [← this]
    ext i
    fin_cases i <;> simp [axisRot]
  · rintro rfl
    ext i
    fin_cases i <;> simp [axisRot]

/-- The vector `r (0, sin φ, cos φ)` is turned back to the vertical by the rotation by `-φ`. -/
theorem axisRot_neg_sin_cos (φ r : ℝ) :
    axisRot (-φ) !₂[0, r * Real.sin φ, r * Real.cos φ] = r • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i
  · simp [axisRot]
  · simp [axisRot]
    ring
  · simp [axisRot]
    have := Real.sin_sq_add_cos_sq φ
    linear_combination r * this

/-- The rotation about the first axis is smooth in the angle and the vector. -/
theorem contDiff_axisRot :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => axisRot p.1 p.2 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.cos p.1 :=
    Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.sin p.1 :=
    Real.contDiff_sin.comp contDiff_fst
  have hq : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
    (contDiff_euclidean.1 contDiff_snd) i
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hq 0
  · exact (hc.mul (hq 1)).add (hs.mul (hq 2))
  · exact (hs.neg.mul (hq 1)).add (hc.mul (hq 2))

/-- A vector depending smoothly on a parameter, turned by an angle depending smoothly on it. -/
theorem _root_.ContDiff.axisRot {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}
    {g : V → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => axisRot (f x) (g x) :=
  contDiff_axisRot.comp (hf.prodMk hg)

/-- A vector depending continuously on a parameter of a set, turned by an angle depending
continuously on it. -/
theorem _root_.ContinuousOn.axisRot {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ}
    {g : Y → EuclideanSpace ℝ (Fin 3)} {s : Set Y} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => axisRot (f x) (g x)) s :=
  contDiff_axisRot.continuous.comp_continuousOn (hf.prodMk hg)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}

/-- The germ `(c, a)` is *exactly vertical at the wall* up to the width `τ`: at every parameter
of a core whose point lies over `W`, the transversal `t ↦ c k (s, t)`, `|t| ≤ τ`, is a vertical
segment over the core point, run through upwards. -/
def IsExactAtWall (W : Set S) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (τ : ℝ) : Prop :=
  ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
    (∀ t, |t| ≤ τ → (Sum.elim c a k (s, t)).1 = (core c a k s).1) ∧
    StrictMonoOn (fun t => (Sum.elim c a k (s, t)).2) (Icc (-τ) τ)

/-- The germs `(c, a)` and `(c', a')` coincide at every parameter which is not a point of the
arc `[s₁, s₂]` of the component `k₀`. -/
def EqOffArc (c c' : Fin n → ℝ × ℝ → S × ℝ) (a a' : Fin m → ℝ × ℝ → S × ℝ)
    (k₀ : Fin n ⊕ Fin m) (s₁ s₂ : ℝ) : Prop :=
  ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (¬∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s') →
    ∀ t, Sum.elim c a k (s, t) = Sum.elim c' a' k (s, t)

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Coincidence off an arc is reflexive. -/
theorem EqOffArc.refl (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (k₀ : Fin n ⊕ Fin m) (s₁ s₂ : ℝ) : EqOffArc c c a a k₀ s₁ s₂ :=
  fun _ _ _ _ _ => rfl

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Coincidence off an arc is symmetric. -/
theorem EqOffArc.symm {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    {k₀ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ} (h : EqOffArc c c' a a' k₀ s₁ s₂) :
    EqOffArc c' c a' a k₀ s₁ s₂ :=
  fun k s hs hn t => (h k s hs hn t).symm

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Coincidence off an arc is transitive. -/
theorem EqOffArc.trans {c c' c'' : Fin n → ℝ × ℝ → S × ℝ} {a a' a'' : Fin m → ℝ × ℝ → S × ℝ}
    {k₀ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ} (h : EqOffArc c c' a a' k₀ s₁ s₂)
    (h' : EqOffArc c' c'' a' a'' k₀ s₁ s₂) : EqOffArc c c'' a a'' k₀ s₁ s₂ :=
  fun k s hs hn t => (h k s hs hn t).trans (h' k s hs hn t)

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Germs which coincide off an arc coincide off every larger arc. -/
theorem EqOffArc.mono {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    {k₀ : Fin n ⊕ Fin m} {s₁ s₂ s₁' s₂' : ℝ} (h : EqOffArc c c' a a' k₀ s₁ s₂)
    (h₁ : s₁' ≤ s₁) (h₂ : s₂ ≤ s₂') : EqOffArc c c' a a' k₀ s₁' s₂' :=
  fun k s hs hn t => h k s hs (fun ⟨s', hs', hp⟩ => hn ⟨s', Icc_subset_Icc h₁ h₂ hs', hp⟩) t

variable [IsManifold I ∞ S]

/-- The stated tangles swept out by the thin bands of the germs `(c, a)` and `(c', a')`, of
every small width and with the same states at the ends, are equivalent under the moves of the
wall presentation. -/
def ThinWallEquiv [FiniteDimensional ℝ E] (o : Manifold.Orientation I S) (W : Set S)
    (c c' : Fin n → ℝ × ℝ → S × ℝ) (a a' : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ →
    ∀ (σ : Fin m → Bool → ℤˣ) (T T' : StatedSurfaceTangle I S),
      T.1 = (bandSystemSet (thinBand w c) (thinBand w a), bandEnds (thinBand w a) σ) →
      T'.1 = (bandSystemSet (thinBand w c') (thinBand w a'), bandEnds (thinBand w a') σ) →
      WallEquiv o W T T'

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {W : Set S}
  {c c' c'' : Fin n → ℝ × ℝ → S × ℝ}
  {a a' a'' : Fin m → ℝ × ℝ → S × ℝ}

/-- The relation is reflexive. -/
theorem ThinWallEquiv.refl (o : Manifold.Orientation I S) (W : Set S)
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) : ThinWallEquiv o W c c a a :=
  ⟨1, one_pos, fun w _ _ σ T T' hT hT' => by
    have : T = T' := Subtype.ext (hT.trans hT'.symm)
    rw [this]
    exact WallEquiv.refl o W T'⟩

/-- The relation is symmetric. -/
theorem ThinWallEquiv.symm (h : ThinWallEquiv o W c c' a a') : ThinWallEquiv o W c' c a' a := by
  obtain ⟨w₀, hw₀, h⟩ := h
  exact ⟨w₀, hw₀, fun w hw hww σ T T' hT hT' => (h w hw hww σ T' T hT' hT).symm⟩

/-- The relation is transitive through a germ of a tangle: its thin bands of small widths are
tangles. -/
theorem ThinWallEquiv.trans [T2Space S] (h : ThinWallEquiv o W c c' a a')
    (hg : IsTangleGerm I (I.boundary S) c' a') (h' : ThinWallEquiv o W c' c'' a' a'') :
    ThinWallEquiv o W c c'' a a'' := by
  obtain ⟨w₀, hw₀, h⟩ := h
  obtain ⟨w₁, hw₁, h'⟩ := h'
  obtain ⟨ε, hε, hT⟩ := hg.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  have hT := hT 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨min (min w₀ w₁) ε, lt_min (lt_min hw₀ hw₁) hε, fun w hw hww σ T T' hT₀ hT₁ => ?_⟩
  have hw0 : w ≤ w₀ := hww.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw1 : w ≤ w₁ := hww.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwε : w ≤ ε := hww.trans (min_le_right _ _)
  exact (h w hw hw0 σ T (StatedTangle.ofParam (hT w hw hwε) σ) hT₀ rfl).trans
    (h' w hw hw1 σ _ T' rfl hT₁)

end Skein.KRel
