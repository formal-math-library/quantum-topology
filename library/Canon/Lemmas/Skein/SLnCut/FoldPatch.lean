/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.Turning

/-!
# Patches of a strand at a fold, in coordinates

Let a strand with the coordinates `γ`, framing `φ`, touch the level `x = 0` at the time `0` at
the point `z`.  A patch at the level `x = -v` is a framed embedded strand which differs from it
only for `|s| < R` in the set `B` and crosses the level transversally at different heights, near
the height of `z`.  A step is a segment of patches.

## Main definitions

* `Skein.SLnCut.IsFoldCurve`, `Skein.SLnCut.HasFoldCrossings`, `Skein.SLnCut.IsFoldPatch`.
* `Skein.SLnCut.FoldStep`: a segment of patches.
* `Skein.SLnCut.flipCoords`: the reflection or half turn of the plane with the sign `σ`.

## Main results

* `Skein.SLnCut.injOn_of_inner`: a criterion for embedded patches.
* `Skein.SLnCut.eqvGen_foldStep_flip`: steps are moved by half turns of the plane.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut

/-- A level and the position and framing of a strand, in coordinates. -/
abbrev FoldData : Type :=
  ℝ × (ℝ → Coords) × (ℝ → Coords)

variable {γ φ Γ Φ : ℝ → Coords} {ρ R v d : ℝ} {B : Set Coords} {z : Coords}

/-- The framed curve `Γ`, `Φ` is embedded, agrees with `γ`, `φ` for `R ≤ |s| < ρ` and is in `B`
for `|s| < R`. -/
structure IsFoldCurve (γ φ : ℝ → Coords) (ρ R : ℝ) (B : Set Coords) (Γ Φ : ℝ → Coords) : Prop where
  /-- It is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ Γ (Ioo (-ρ) ρ)
  /-- The framing is continuous. -/
  continuousOn : ContinuousOn Φ (Ioo (-ρ) ρ)
  /-- The framing is not along the velocity. -/
  indep : ∀ s ∈ Ioo (-ρ) ρ, LinearIndependent ℝ ![deriv Γ s, Φ s]
  /-- Outside it is the strand. -/
  eq_of_le : ∀ s ∈ Ioo (-ρ) ρ, R ≤ |s| → Γ s = γ s ∧ Φ s = φ s
  /-- Inside it is in the set. -/
  mem : ∀ s, |s| < R → Γ s ∈ B
  /-- It is injective. -/
  injOn : InjOn Γ (Ioo (-ρ) ρ)

/-- The crossings of `Γ` with the level `x = -v` are transversal, at heights less than `d` away
from that of `z`, and different ones have different heights. -/
structure HasFoldCrossings (ρ v : ℝ) (z : Coords) (d : ℝ) (Γ : ℝ → Coords) : Prop where
  /-- The crossings are transversal. -/
  transverse : ∀ s ∈ Ioo (-ρ) ρ, Γ s 0 + v = 0 → deriv Γ s 0 ≠ 0
  /-- Their heights are near that of `z`. -/
  near : ∀ s ∈ Ioo (-ρ) ρ, Γ s 0 + v = 0 → |Γ s 2 - z 2| < d
  /-- Their heights are different. -/
  heights : ∀ s ∈ Ioo (-ρ) ρ, ∀ s' ∈ Ioo (-ρ) ρ, Γ s 0 + v = 0 → Γ s' 0 + v = 0 →
    Γ s 2 = Γ s' 2 → s = s'

/-- A patch at a level. -/
structure IsFoldPatch (γ φ : ℝ → Coords) (ρ R : ℝ) (B : Set Coords) (z : Coords) (d : ℝ)
    (x : FoldData) : Prop where
  /-- The strand. -/
  curve : IsFoldCurve γ φ ρ R B x.2.1 x.2.2
  /-- The crossings. -/
  crossings : HasFoldCrossings ρ x.1 z d x.2.1
  /-- The level is less than `d` away from that of `z`. -/
  level : |x.1| < d

/-- All points of the segment from `x` to `y` are patches. -/
def FoldStep (γ φ : ℝ → Coords) (ρ R : ℝ) (B : Set Coords) (z : Coords) (d : ℝ)
    (x y : FoldData) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, IsFoldPatch γ φ ρ R B z d ((1 - τ) • x + τ • y)

/-- The first point of a segment of patches is a patch. -/
theorem FoldStep.left {x y : FoldData} (h : FoldStep γ φ ρ R B z d x y) :
    IsFoldPatch γ φ ρ R B z d x := by
  simpa using h 0 (left_mem_Icc.2 zero_le_one)

/-- The last point of a segment of patches is a patch. -/
theorem FoldStep.right {x y : FoldData} (h : FoldStep γ φ ρ R B z d x y) :
    IsFoldPatch γ φ ρ R B z d y := by
  simpa using h 1 (right_mem_Icc.2 zero_le_one)

/-- Changed times `|s| < r` map apart from the outside if the curve is injective on `|s| < r'`
and the first coordinate separates them from `r' ≤ |s|`. -/
theorem injOn_of_inner {Γ' : ℝ → Coords} {r r' : ℝ} (hr : r ≤ r')
    (heq : ∀ s ∈ Ioo (-ρ) ρ, r ≤ |s| → Γ s = Γ' s) (h' : InjOn Γ' (Ioo (-ρ) ρ))
    (hin : InjOn Γ (Ioo (-ρ) ρ ∩ {s | |s| < r'}))
    (hsep : ∀ s ∈ Ioo (-ρ) ρ, ∀ t ∈ Ioo (-ρ) ρ, |s| < r → r' ≤ |t| → Γ t 0 < Γ s 0) :
    InjOn Γ (Ioo (-ρ) ρ) := by
  intro s hs t ht hst
  have key : ∀ s ∈ Ioo (-ρ) ρ, ∀ t ∈ Ioo (-ρ) ρ, Γ s = Γ t → |s| < r → s = t := by
    intro s hs t ht hst hsr
    by_cases htr : |t| < r'
    · exact hin ⟨hs, hsr.trans_le hr⟩ ⟨ht, htr⟩ hst
    · exact absurd (congrArg (fun v : Coords => v 0) hst) (hsep s hs t ht hsr (not_lt.1 htr)).ne'
  by_cases hsr : |s| < r
  · exact key s hs t ht hst hsr
  by_cases htr : |t| < r
  · exact (key t ht s hs hst.symm htr).symm
  refine h' hs ht ?_
  rw [← heq s hs (not_lt.1 hsr), ← heq t ht (not_lt.1 htr)]
  exact hst

/-- A vector with a component off the axis of `x` is independent of it. -/
theorem linearIndependent_single_zero {v : Coords} (hv : v 1 ≠ 0 ∨ v 2 ≠ 0) :
    LinearIndependent ℝ ![v, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have h1 : a * v 1 = 0 := by simpa using congrArg (fun w : Coords => w 1) h
  have h2 : a * v 2 = 0 := by simpa using congrArg (fun w : Coords => w 2) h
  have ha : a = 0 := hv.elim (fun h => (mul_eq_zero.1 h1).resolve_right h)
    fun h => (mul_eq_zero.1 h2).resolve_right h
  subst ha
  exact ⟨rfl, by simpa using congrArg (fun w : Coords => w 0) h⟩

/-- A vector with `y`-component is independent of the vectors `(a, 0, c) ≠ 0`. -/
theorem linearIndependent_of_one_ne_zero {v w : Coords} (hv : v 1 ≠ 0) (hw : w ≠ 0)
    (hw1 : w 1 = 0) : LinearIndependent ℝ ![v, w] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have h1 : a * v 1 = 0 := by simpa [hw1] using congrArg (fun u : Coords => u 1) h
  obtain rfl := (mul_eq_zero.1 h1).resolve_right hv
  rw [zero_smul, zero_add] at h
  exact ⟨rfl, (smul_eq_zero.1 h).resolve_right hw⟩

/-- A combination of numbers less than `d` away from `c` is less than `d` away. -/
theorem abs_combination_sub_lt {a b c τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (ha : |a - c| < d)
    (hb : |b - c| < d) : |(1 - τ) * a + τ * b - c| < d := by
  have h := (convex_ball c d) (x := a) (by simpa [Real.dist_eq] using ha) (y := b)
    (by simpa [Real.dist_eq] using hb) (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  simpa [Real.dist_eq] using h

/-- The map `(x, y, h) ↦ (σ x, σ y, h)`. -/
def flipCoords (σ : ℝ) : Coords →L[ℝ] Coords :=
  ContinuousLinearMap.id ℝ Coords +
    ((σ - 1) • (EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    ((σ - 1) • (EuclideanSpace.proj (1 : Fin 3) : Coords →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

/-- The flip multiplies the two plane coordinates by `σ`. -/
theorem flipCoords_apply (σ : ℝ) (p : Coords) :
    flipCoords σ p = !₂[σ * p 0, σ * p 1, p 2] := by
  ext i
  fin_cases i <;> simp [flipCoords] <;> ring

variable {σ : ℝ}

/-- For `σ * σ = 1` the flip is an involution. -/
theorem flipCoords_flipCoords (hσ : σ * σ = 1) (p : Coords) :
    flipCoords σ (flipCoords σ p) = p := by
  ext i
  fin_cases i <;> simp [flipCoords_apply, ← mul_assoc, hσ]

/-- A flipped patch is a patch of the flipped strand. -/
theorem IsFoldPatch.flip (hσ : σ * σ = 1) {x : FoldData} (h : IsFoldPatch γ φ ρ R B z d x) :
    IsFoldPatch (flipCoords σ ∘ γ) (flipCoords σ ∘ φ) ρ R (flipCoords σ ⁻¹' B)
      (flipCoords σ z) d (σ * x.1, flipCoords σ ∘ x.2.1, flipCoords σ ∘ x.2.2) := by
  obtain ⟨hc, hx, hlev⟩ := h
  have hinj : Function.Injective (flipCoords σ) :=
    Function.LeftInverse.injective (flipCoords_flipCoords hσ)
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul (hσ.trans_ne one_ne_zero)
  have hder : ∀ s ∈ Ioo (-ρ) ρ,
      deriv (flipCoords σ ∘ x.2.1) s = flipCoords σ (deriv x.2.1 s) := fun s hs =>
    ((flipCoords σ).hasFDerivAt.comp_hasDerivAt s
      (((hc.contDiffOn.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds hs)).hasDerivAt)).deriv
  have hzero : ∀ p : Coords, flipCoords σ p 0 + σ * x.1 = 0 ↔ p 0 + x.1 = 0 := fun p => by
    rw [flipCoords_apply]
    simp [← mul_add, hσ0]
  have htwo : ∀ p : Coords, flipCoords σ p 2 = p 2 := fun p => by simp [flipCoords_apply]
  refine ⟨⟨(flipCoords σ).contDiff.comp_contDiffOn hc.contDiffOn,
    (flipCoords σ).continuous.comp_continuousOn hc.continuousOn, fun s hs => ?_, fun s hs h => ?_,
    fun s h => ?_, hinj.comp_injOn hc.injOn⟩, ⟨fun s hs h => ?_, fun s hs h => ?_,
    fun s hs s' hs' h h' he => hx.heights s hs s' hs' ((hzero _).1 h) ((hzero _).1 h') ?_⟩, ?_⟩
  · rw [hder s hs]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    refine LinearIndependent.pair_iff.1 (hc.indep s hs) a b (hinj ?_)
    simpa using hab
  · obtain ⟨h1, h2⟩ := hc.eq_of_le s hs h
    exact ⟨congrArg (flipCoords σ) h1, congrArg (flipCoords σ) h2⟩
  · show flipCoords σ (flipCoords σ _) ∈ B
    rw [flipCoords_flipCoords hσ]
    exact hc.mem s h
  · rw [hder s hs, flipCoords_apply]
    simpa [hσ0] using hx.transverse s hs ((hzero _).1 h)
  · simpa [htwo] using hx.near s hs ((hzero _).1 h)
  · simpa [htwo] using he
  · rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simpa using hlev

/-- Steps are moved by half turns of the plane. -/
theorem eqvGen_foldStep_flip (hσ : σ * σ = 1) {x y : FoldData}
    (h : Relation.EqvGen (FoldStep γ φ ρ R B z d) x y) :
    Relation.EqvGen (FoldStep (flipCoords σ ∘ γ) (flipCoords σ ∘ φ) ρ R (flipCoords σ ⁻¹' B)
      (flipCoords σ z) d)
      (σ * x.1, flipCoords σ ∘ x.2.1, flipCoords σ ∘ x.2.2)
      (σ * y.1, flipCoords σ ∘ y.2.1, flipCoords σ ∘ y.2.2) := by
  induction h with
  | rel a b hab =>
    refine .rel _ _ fun τ hτ => ?_
    have h := (hab τ hτ).flip hσ
    convert h using 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
      ring
    · funext s
      simp
    · funext s
      simp
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

end Skein.SLnCut
