/-
A surface with one boundary edge, a loop of the boundary at one boundary puncture.
-/
import Canon.Lemmas.Skein.HalfPlaneOpens
import Canon.Lemmas.Skein.HalfPlaneJacobian
import Canon.Lemmas.Skein.HalfDiscSide
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.VerticalArcLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A puncture with one boundary edge on both sides

The half-plane without its interior point `(1/4, 0)` is an annulus with one point of a boundary
circle removed, the point at infinity: it has one boundary edge, the whole boundary line, both of
whose ends arrive at that puncture.  The map `x ↦ 1 / (arctan x₀ + i arctan x₁)` is an
orientation-preserving chart at it.  The image of the standard curve separates the puncture from
the missing interior point, so it does not cut off a half-disc.

This file does not use the notion of corner chart: `OneEdge.chart_spec` states its five clauses.

## Main definitions and statements

* `Skein.OneEdge.surface`, `Skein.OneEdge.chart`: the surface and the chart at its puncture.
* `Skein.OneEdge.chart_spec`: the clauses of a corner chart.
* `Skein.OneEdge.connectedComponentIn_boundary_eq`: there is one boundary edge.
* `Skein.OneEdge.risingArc`, `Skein.OneEdge.fallingArc`: the two ribbons over the image of the
  standard curve, the first rising and the second falling along it, with their bands and ends.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace Skein.OneEdge

open Skein.PuncturedHalfPlane Skein.HalfPlaneOpens

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The half-plane without the interior point `(1/4, 0)`. -/
def surface : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{pt (1 / 4) 0 (by norm_num)}ᶜ, isOpen_compl_singleton⟩

/-- The point `(0, 0)` of the surface. -/
def base : surface :=
  ⟨bd 0, fun h => by
    have := congrArg (fun x : EuclideanHalfSpace 2 => x.val 0) (mem_singleton_iff.1 h)
    simp [bd] at this⟩

/-- The squared distance from the origin. -/
def normSq (z : EuclideanSpace ℝ (Fin 2)) : ℝ := z 0 ^ 2 + z 1 ^ 2

/-- The pair of the arcus tangents of the two coordinates. -/
def atan₂ (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.arctan (z 0), Real.arctan (z 1)]

/-- The plane map `z ↦ 1 / (arctan z₀ + i arctan z₁)`, in real coordinates. -/
def loopPlane (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.arctan (z 0) / normSq (atan₂ z), -Real.arctan (z 1) / normSq (atan₂ z)]

/-- The map `x ↦ 1 / (arctan x₀ + i arctan x₁)` of the half-plane. -/
def loopMap (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨loopPlane x.1, by
    change 0 ≤ Real.arctan (x.1 0) / normSq (atan₂ x.1)
    exact div_nonneg (Real.arctan_nonneg.2 x.2) (by unfold normSq; positivity)⟩

/-- The chart at the puncture at infinity. -/
def chart (x : EuclideanHalfSpace 2) : surface :=
  toOpens surface base (loopMap x)

/-- The square of the distance from the origin of a pair of arcus tangents is smaller than `8`. -/
theorem normSq_atan₂_lt (z : EuclideanSpace ℝ (Fin 2)) : normSq (atan₂ z) < 8 := by
  have key : ∀ s : ℝ, Real.arctan s ^ 2 < 4 := fun s => by
    have h1 := Real.neg_pi_div_two_lt_arctan s
    have h2 := Real.arctan_lt_pi_div_two s
    have h3 := Real.pi_le_four
    nlinarith
  simp only [normSq, atan₂, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [key (z 0), key (z 1)]

/-- The pair of arcus tangents of a point other than the origin is not zero. -/
theorem normSq_atan₂_pos {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    0 < normSq (atan₂ z) := by
  have h : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! h
    refine hz ?_
    ext i
    fin_cases i <;> simp [h.1, h.2]
  simp only [normSq, atan₂, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases h with h | h
  · have : Real.arctan (z 0) ≠ 0 := fun e => h (Real.arctan_eq_zero_iff.1 e)
    positivity
  · have : Real.arctan (z 1) ≠ 0 := fun e => h (Real.arctan_eq_zero_iff.1 e)
    positivity

/-- A point of the half-plane other than the origin is not the origin of the plane. -/
theorem val_ne {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : x.1 ≠ 0 := fun h => hx (Subtype.ext h)

/-- The first coordinate of the image. -/
theorem loopMap_val_zero (x : EuclideanHalfSpace 2) :
    (loopMap x).val 0 = Real.arctan (x.val 0) / normSq (atan₂ x.1) := rfl

/-- The second coordinate of the image. -/
theorem loopMap_val_one (x : EuclideanHalfSpace 2) :
    (loopMap x).val 1 = -Real.arctan (x.val 1) / normSq (atan₂ x.1) := rfl

/-- The squared distance of the image from the origin is the inverse of that of the arcus
tangents. -/
theorem normSq_loopMap {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    normSq (loopMap x).1 = (normSq (atan₂ x.1))⁻¹ := by
  have h := normSq_atan₂_pos (val_ne hx)
  simp only [normSq, atan₂, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [normSq, loopMap_val_zero, loopMap_val_one]
  simp only [normSq, atan₂, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

/-- The image stays outside the disc of squared radius `1/8`. -/
theorem one_div_eight_lt_normSq_loopMap {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    1 / 8 < normSq (loopMap x).1 := by
  rw [normSq_loopMap hx, one_div]
  exact inv_strictAnti₀ (normSq_atan₂_pos (val_ne hx)) (normSq_atan₂_lt _)

/-- The image avoids the missing point. -/
theorem loopMap_mem_surface {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : loopMap x ∈ surface := by
  intro h
  have h8 := one_div_eight_lt_normSq_loopMap hx
  rw [mem_singleton_iff.1 h] at h8
  simp only [normSq, pt_val_zero, pt_val_one] at h8
  norm_num at h8

/-- Away from the origin the chart is the map `loopMap`. -/
theorem coe_chart {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    (chart x : EuclideanHalfSpace 2) = loopMap x :=
  coe_toOpens (loopMap_mem_surface hx)

/-- A left inverse of the map, continuous on the whole plane. -/
def backPlane (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z 0 / max (normSq z) (1 / 8), -z 1 / max (normSq z) (1 / 8)]

/-- The left inverse is continuous. -/
theorem continuous_backPlane : Continuous backPlane := by
  have h : ∀ i : Fin 2, Continuous fun z : EuclideanSpace ℝ (Fin 2) => z i := fun i =>
    (EuclideanSpace.proj i).continuous
  have hm : Continuous fun z : EuclideanSpace ℝ (Fin 2) => max (normSq z) (1 / 8) :=
    ((((h 0).pow 2).add ((h 1).pow 2))).max continuous_const
  have hm0 : ∀ z : EuclideanSpace ℝ (Fin 2), max (normSq z) (1 / 8) ≠ 0 := fun z =>
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (h 0).div hm hm0
  · exact (h 1).neg.div hm hm0

/-- The left inverse recovers the arcus tangents. -/
theorem backPlane_loopMap {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    backPlane (loopMap x).1 = atan₂ x.1 := by
  have h := normSq_atan₂_pos (val_ne hx)
  have hm : max (normSq (loopMap x).1) (1 / 8) = (normSq (atan₂ x.1))⁻¹ := by
    rw [max_eq_left (one_div_eight_lt_normSq_loopMap hx).le, normSq_loopMap hx]
  ext i
  fin_cases i
  · change (loopMap x).val 0 / max (normSq (loopMap x).1) (1 / 8) = Real.arctan (x.1 0)
    rw [hm, loopMap_val_zero]
    field_simp
  · change -(loopMap x).val 1 / max (normSq (loopMap x).1) (1 / 8) = Real.arctan (x.1 1)
    rw [hm, loopMap_val_one]
    field_simp

/-- The pair of arcus tangents is an injective continuous function. -/
theorem continuous_atan₂ : Continuous atan₂ := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_arctan.comp (EuclideanSpace.proj (0 : Fin 2)).continuous
  · exact Real.continuous_arctan.comp (EuclideanSpace.proj (1 : Fin 2)).continuous

/-- The pair of arcus tangents determines the point. -/
theorem injective_atan₂ : Function.Injective atan₂ := by
  intro z w h
  ext i
  fin_cases i
  · exact Real.arctan_injective (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h)
  · exact Real.arctan_injective (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)

/-- Away from the origin the plane map is smooth. -/
theorem contDiffAt_loopPlane {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ loopPlane z := by
  have h : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => Real.arctan (v i)) z :=
    fun i => (Real.contDiff_arctan.comp
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).contDiffAt
  have hN : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => normSq (atan₂ v)) z :=
    ((h 0).pow 2).add ((h 1).pow 2)
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact (h 0).div hN (normSq_atan₂_pos hz).ne'
  · exact (h 1).neg.div hN (normSq_atan₂_pos hz).ne'

/-- Away from the origin the map is smooth. -/
theorem contMDiffOn_loopMap : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ loopMap {0}ᶜ := by
  have he : OpenPartialHomeomorph.refl (EuclideanHalfSpace 2) ∈
      IsManifold.maximalAtlas (𝓡∂ 2) ∞ (EuclideanHalfSpace 2) := by
    have := IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) (H := EuclideanHalfSpace 2)
      (M := EuclideanHalfSpace 2) (x := 0)
    rwa [chartAt_self_eq] at this
  have hmodel : ∀ y ∈ range (𝓡∂ 2), (𝓡∂ 2) (loopMap ((𝓡∂ 2).symm y)) = loopPlane y := by
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    rfl
  rw [contMDiffOn_iff_of_mem_maximalAtlas' he he (by simp) (by simp [MapsTo])]
  rintro y ⟨x, hx, rfl⟩
  refine (contDiffAt_loopPlane (val_ne hx)).contDiffWithinAt.congr (fun z hz => ?_) ?_
  · obtain ⟨w, -, rfl⟩ := hz
    exact hmodel _ (mem_range_self w)
  · exact hmodel _ (mem_range_self x)

/-- Away from the origin the map preserves the orientation. -/
theorem preservesAt_loopMap {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    halfPlaneOrientation.PreservesAt halfPlaneOrientation loopMap x := by
  have hp : ∀ i : Fin 2, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => Real.arctan (v i))
      ((1 / (1 + x.1 i ^ 2)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x.1 :=
    fun i => by
      have h : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => v i)
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x.1 := by
        exact ContinuousLinearMap.hasFDerivAt
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      exact HasDerivAt.comp_hasFDerivAt x.1 (Real.hasDerivAt_arctan (x.1 i)) h
  set a := Real.arctan (x.1 0) with ha
  set b := Real.arctan (x.1 1) with hb
  have hNpos : 0 < a * a + b * b := by
    have := normSq_atan₂_pos (val_ne hx)
    simp only [normSq, atan₂, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    nlinarith
  have hN := ((hp 0).mul (hp 0)).add ((hp 1).mul (hp 1))
  have hi := HasDerivAt.comp_hasFDerivAt x.1 (hasDerivAt_inv hNpos.ne') hN
  have h0 := (hp 0).mul hi
  have h1 := (hp 1).neg.mul hi
  have e : ∀ v, (loopPlane v) 0 = Real.arctan (v 0) *
      (Real.arctan (v 0) * Real.arctan (v 0) + Real.arctan (v 1) * Real.arctan (v 1))⁻¹ ∧
    (loopPlane v) 1 = -Real.arctan (v 1) *
      (Real.arctan (v 0) * Real.arctan (v 0) + Real.arctan (v 1) * Real.arctan (v 1))⁻¹ := by
    intro v
    simp only [loopPlane, normSq, atan₂, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_eq_mul_inv, pow_two, and_self]
  refine (preservesAt_halfPlane_of_hasFDerivAt (G := loopMap) (Q := loopPlane) (fun _ => rfl) x
    (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => (e v).1))
    (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => (e v).2)) ?_).2
  have hp0 : (0 : ℝ) < 1 + x.1 0 ^ 2 := by positivity
  have hp1 : (0 : ℝ) < 1 + x.1 1 ^ 2 := by positivity
  have key : 0 < (1 / (1 + x.1 0 ^ 2)) * (1 / (1 + x.1 1 ^ 2)) / (a * a + b * b) ^ 2 := by
    positivity
  refine lt_of_lt_of_eq key ?_
  simp [← ha, ← hb]
  generalize (1 + x.1 0 ^ 2)⁻¹ = p
  generalize (1 + x.1 1 ^ 2)⁻¹ = q
  have hNM := mul_inv_cancel₀ hNpos.ne'
  rw [div_eq_mul_inv, ← inv_pow]
  generalize (a * a + b * b)⁻¹ = M at hNM ⊢
  linear_combination (-2 * p * q * M ^ 2) * hNM

/-! ### The image of the standard curve -/

/-- A ray from the origin meets the image of the standard curve at most once. -/
theorem eq_one_of_loopMap_eq_smul {x x' : EuclideanHalfSpace 2}
    (hx : 4 * x.1 0 = 1 - x.1 1 ^ 2) (hx' : 4 * x'.1 0 = 1 - x'.1 1 ^ 2) {s : ℝ} (hs : 0 < s)
    (h : (loopMap x').1 = s • (loopMap x).1) : s = 1 := by
  -- it suffices to exclude that the arcus tangents grow
  suffices key : ∀ (u u' : EuclideanHalfSpace 2) (k : ℝ), 4 * u.1 0 = 1 - u.1 1 ^ 2 →
      4 * u'.1 0 = 1 - u'.1 1 ^ 2 → 1 < k → atan₂ u'.1 ≠ k • atan₂ u.1 by
    have hne : ∀ u : EuclideanHalfSpace 2, 4 * u.1 0 = 1 - u.1 1 ^ 2 → u ≠ 0 := by
      rintro _ hu rfl
      have e : ∀ i : Fin 2, (0 : EuclideanHalfSpace 2).1 i = 0 := fun i => rfl
      rw [e, e] at hu
      norm_num at hu
    have hn := normSq_atan₂_pos (val_ne (hne x hx))
    have hn' := normSq_atan₂_pos (val_ne (hne x' hx'))
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    have hN : (normSq (atan₂ x'.1))⁻¹ = s ^ 2 * (normSq (atan₂ x.1))⁻¹ := by
      rw [← normSq_loopMap (hne x hx), ← normSq_loopMap (hne x' hx')]
      simp only [normSq, PiLp.smul_apply, smul_eq_mul] at h0 h1 ⊢
      rw [h0, h1]
      ring
    have hA : atan₂ x'.1 = s⁻¹ • atan₂ x.1 := by
      simp only [PiLp.smul_apply, smul_eq_mul] at h0 h1
      rw [loopMap_val_zero, loopMap_val_zero, div_eq_mul_inv, div_eq_mul_inv, hN] at h0
      rw [loopMap_val_one, loopMap_val_one, div_eq_mul_inv, div_eq_mul_inv, hN] at h1
      ext i
      fin_cases i
      · simp only [atan₂, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
        field_simp at h0 ⊢
        simp at h0 ⊢
        linarith
      · simp only [atan₂, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
        field_simp at h1 ⊢
        simp at h1 ⊢
        linarith
    rcases lt_trichotomy s 1 with hs1 | hs1 | hs1
    · exact absurd hA (key x x' s⁻¹ hx hx' (one_lt_inv_iff₀.2 ⟨hs, hs1⟩))
    · exact hs1
    · refine absurd ?_ (key x' x s hx' hx hs1)
      rw [hA, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  intro u u' k hu hu' hk h
  have h0 : Real.arctan (u'.1 0) = k * Real.arctan (u.1 0) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : Real.arctan (u'.1 1) = k * Real.arctan (u.1 1) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have ha : 0 ≤ Real.arctan (u.1 0) := Real.arctan_nonneg.2 u.2
  have g0 : u.1 0 ≤ u'.1 0 := by
    rw [← Real.arctan_strictMono.le_iff_le, h0]
    nlinarith
  rcases lt_trichotomy (u.1 1) 0 with hb | hb | hb
  · have hb' : Real.arctan (u.1 1) < 0 := Real.arctan_lt_zero.2 hb
    have g1 : u'.1 1 < u.1 1 := by
      rw [← Real.arctan_strictMono.lt_iff_lt, h1]
      nlinarith
    nlinarith
  · rw [hb, Real.arctan_zero, mul_zero, Real.arctan_eq_zero_iff] at h1
    rw [hb] at hu
    rw [h1] at hu'
    have : Real.arctan (u.1 0) = k * Real.arctan (u.1 0) := by
      rw [← h0]
      congr 1
      linarith
    have h2 : 0 < Real.arctan (u.1 0) := Real.arctan_pos.2 (by linarith)
    nlinarith
  · have hb' : 0 < Real.arctan (u.1 1) := Real.arctan_pos.2 hb
    have g1 : u.1 1 < u'.1 1 := by
      rw [← Real.arctan_strictMono.lt_iff_lt, h1]
      nlinarith
    nlinarith

/-- **The image of the standard curve cuts off no half-disc.**  An embedded half-disc with the
same curve would contain either a whole ray or the missing point `(1/4, 0)`. -/
theorem image_cornerCurve_ne {ψ' : EuclideanHalfSpace 2 → surface} (hc : Continuous ψ')
    (hi : InjOn ψ' standardHalfDisc) (hb : ∀ x, ψ' x ∈ (𝓡∂ 2).boundary surface ↔ x.1 0 = 0) :
    ψ' '' {x | 4 * x.1 0 = 1 - x.1 1 ^ 2} ≠ chart '' {x | 4 * x.1 0 = 1 - x.1 1 ^ 2} := by
  intro he
  set A : Set (EuclideanHalfSpace 2) := loopMap '' {x | 4 * x.1 0 = 1 - x.1 1 ^ 2} with hA
  have hAeq : (fun x => (ψ' x : EuclideanHalfSpace 2)) '' {x | 4 * x.1 0 = 1 - x.1 1 ^ 2} = A := by
    rw [← image_image (fun y : surface => (y : EuclideanHalfSpace 2)) ψ', he, image_image, hA]
    refine image_congr fun x hx => coe_chart ?_
    rintro rfl
    have e : ∀ i : Fin 2, (0 : EuclideanHalfSpace 2).1 i = 0 := fun i => rfl
    simp only [mem_ofPred_eq, e] at hx
    norm_num at hx
  -- the region under the standard curve and its open part
  set R : Set (EuclideanHalfSpace 2) := {x | 4 * x.1 0 ≤ 1 - x.1 1 ^ 2} with hR
  set O : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ 4 * z 0 < 1 - z 1 ^ 2} with hO
  have hc0 : ∀ i : Fin 2, Continuous fun z : EuclideanSpace ℝ (Fin 2) => z i := fun i =>
    (EuclideanSpace.proj i).continuous
  have hRD : R ⊆ standardHalfDisc := by
    intro x hx k
    have h0 : 0 ≤ x.1 0 := x.2
    have hx' : 4 * x.1 0 ≤ 1 - x.1 1 ^ 2 := hx
    fin_cases k
    · change |x.1 0| ≤ 3
      rw [abs_le]
      constructor <;> nlinarith
    · change |x.1 1| ≤ 3
      rw [abs_le]
      constructor <;> nlinarith
  have hRK : IsCompact R := by
    have hD : IsCompact {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ 4 * z 0 ≤ 1 - z 1 ^ 2} := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le continuous_const (hc0 0)).inter
          (isClosed_le (continuous_const.mul (hc0 0)) (continuous_const.sub ((hc0 1).pow 2)))) ?_
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2, fun z hz => ?_⟩
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left
        zero_le_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hz.1, hz.2]
    have e : R = Subtype.val ⁻¹' {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧
        4 * z 0 ≤ 1 - z 1 ^ 2} := by
      ext x
      exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
    rw [e]
    exact (Topology.IsClosedEmbedding.subtypeVal
      (isClosed_le continuous_const (hc0 0))).isCompact_preimage hD
  have hOo : IsOpen O :=
    (isOpen_lt continuous_const (hc0 0)).inter
      (isOpen_lt (continuous_const.mul (hc0 0)) (continuous_const.sub ((hc0 1).pow 2)))
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2 :=
    fun z => pt (max (z 0) 0) (z 1) (le_max_right _ _) with hg
  have hgc : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (hc0 0).max continuous_const
    · exact hc0 1
  have hg0 : ∀ z ∈ O, (g z).1 0 = z 0 ∧ (g z).1 1 = z 1 := fun z hz =>
    ⟨by rw [hg, pt_val_zero, max_eq_left hz.1.le], by rw [hg, pt_val_one]⟩
  have hgO : ∀ z ∈ O, g z ∈ R := fun z hz => by
    change 4 * (g z).1 0 ≤ 1 - (g z).1 1 ^ 2
    rw [(hg0 z hz).1, (hg0 z hz).2]
    exact hz.2.le
  obtain ⟨hopen, -⟩ := HalfDiscSide.isOpen_image_and_subset_interior (X := surface)
    (γ := ψ' ∘ g) finrank_euclideanSpace_fin hOo (hc.comp hgc).continuousOn fun z hz w hw e => by
      have h := hi (hRD (hgO z hz)) (hRD (hgO w hw)) e
      ext i
      fin_cases i
      · exact (hg0 z hz).1.symm.trans ((congrArg (fun y : EuclideanHalfSpace 2 => y.1 0) h).trans
          (hg0 w hw).1)
      · exact (hg0 z hz).2.symm.trans ((congrArg (fun y : EuclideanHalfSpace 2 => y.1 1) h).trans
          (hg0 w hw).2)
  set N : Set (EuclideanHalfSpace 2) := Subtype.val '' ((ψ' ∘ g) '' O) with hN
  have hNo : IsOpen N := surface.isOpen.isOpenMap_subtype_val _ hopen
  set K : Set (EuclideanHalfSpace 2) := (fun x => (ψ' x : EuclideanHalfSpace 2)) '' R with hK
  have hKc : IsCompact K := hRK.image (continuous_subtype_val.comp hc)
  have hNK : N ⊆ K := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨g z, hgO z hz, rfl⟩
  have hKP : ∀ y ∈ K, 0 < y.1 0 → y ∉ A → y ∈ N := by
    rintro _ ⟨x, hx, rfl⟩ hpos hnA
    have hx0 : 0 < x.1 0 := by
      refine lt_of_le_of_ne x.2 fun e => hpos.ne' ?_
      exact (mem_boundary_opens_iff _).1 ((hb x).2 e.symm)
    have hx1 : 4 * x.1 0 < 1 - x.1 1 ^ 2 :=
      lt_of_le_of_ne hx fun e => hnA (hAeq ▸ mem_image_of_mem _ e)
    have e : g x.1 = x := ext_val (hg0 x.1 ⟨hx0, hx1⟩).1 (hg0 x.1 ⟨hx0, hx1⟩).2
    exact ⟨ψ' x, ⟨x.1, ⟨hx0, hx1⟩, congrArg ψ' e⟩, rfl⟩
  have hNP : ∀ y ∈ N, 0 < y.1 0 ∧ y ∉ A := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨lt_of_le_of_ne (ψ' (g z) : EuclideanHalfSpace 2).2 fun e => ?_, fun hy => ?_⟩
    · exact hz.1.ne' ((hg0 z hz).1.symm.trans ((hb (g z)).1 ((mem_boundary_opens_iff _).2 e.symm)))
    · rw [← hAeq] at hy
      obtain ⟨x, hx, hxe⟩ := hy
      have e := hi (hRD (le_of_eq hx)) (hRD (hgO z hz)) (Subtype.ext hxe)
      subst e
      have hz' := hz.2
      rw [← (hg0 z hz).1, ← (hg0 z hz).2] at hz'
      exact hz'.ne hx
  -- a connected set away from the curve that meets the half-disc lies in it
  have hsub : ∀ C : Set (EuclideanHalfSpace 2), IsPreconnected C →
      (∀ y ∈ C, 0 < y.1 0 ∧ y ∉ A) → (C ∩ N).Nonempty → C ⊆ N := fun C hC hCP hne =>
    hC.subset_left_of_subset_union hNo hKc.isClosed.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (hNK hy))
      (fun y hy => by
        by_cases h : y ∈ K
        · exact Or.inl (hKP y h (hCP y hy).1 (hCP y hy).2)
        · exact Or.inr h) hne
  have hz₀ : !₂[(1 / 8 : ℝ), 0] ∈ O := by
    simp [hO]
    norm_num
  have hy : (ψ' (g !₂[(1 / 8 : ℝ), 0]) : EuclideanHalfSpace 2) ∈ N :=
    ⟨_, ⟨_, hz₀, rfl⟩, rfl⟩
  generalize (ψ' (g !₂[(1 / 8 : ℝ), 0]) : EuclideanHalfSpace 2) = y at hy
  obtain ⟨hy0, hyA⟩ := hNP y hy
  set ray : ℝ → EuclideanHalfSpace 2 := fun t =>
    pt (|t| * y.1 0) (|t| * y.1 1) (mul_nonneg (abs_nonneg t) hy0.le) with hray
  have hrayc : Continuous ray := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> exact continuous_abs.mul continuous_const
  have hrayv : ∀ t : ℝ, 0 < t → (ray t).1 = t • y.1 := fun t ht => by
    ext i
    fin_cases i <;> simp [hray, abs_of_pos ht]
  have hray1 : ray 1 = y := Subtype.ext (by rw [hrayv 1 one_pos, one_smul])
  have hraypos : ∀ t : ℝ, 0 < t → 0 < (ray t).1 0 := fun t ht => by
    rw [hrayv t ht, PiLp.smul_apply, smul_eq_mul]
    positivity
  by_cases hout : ∀ t : ℝ, 1 ≤ t → ray t ∉ A
  · -- a whole ray would lie in a compact set
    have hCN := hsub (ray '' Ici 1) (isPreconnected_Ici.image _ hrayc.continuousOn)
      (by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨hraypos t (lt_of_lt_of_le one_pos ht), hout t ht⟩)
      ⟨y, ⟨1, mem_Ici.2 le_rfl, hray1⟩, hy⟩
    obtain ⟨M, hM⟩ := hKc.bddAbove_image
      ((hc0 0).comp continuous_subtype_val).continuousOn
    have ht : 1 ≤ max 1 ((|M| + 1) / y.1 0) := le_max_left _ _
    have h := hM ⟨_, hNK (hCN ⟨_, ht, rfl⟩), rfl⟩
    rw [Function.comp_apply, hrayv _ (lt_of_lt_of_le one_pos ht), PiLp.smul_apply,
      smul_eq_mul] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 ((|M| + 1) / y.1 0)) hy0.le
    rw [div_mul_cancel₀ _ hy0.ne'] at h2
    linarith [le_abs_self M]
  · -- otherwise the missing point would be in the half-disc
    push Not at hout
    obtain ⟨t₁, ht₁, x₁, hx₁, hxt₁⟩ := hout
    set n : ℝ := normSq y.1 with hn
    have hn0 : 0 ≤ n := by rw [hn, normSq]; positivity
    set ε : ℝ := min 1 (1 / (4 * (n + 1))) with hε
    have hε0 : 0 < ε := lt_min one_pos (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεn : ε ^ 2 * n < 1 / 8 := by
      have h4 : ε * (4 * (n + 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (min_le_right 1 (1 / (4 * (n + 1))))
          (by positivity : (0 : ℝ) ≤ 4 * (n + 1))
        rwa [div_mul_cancel₀ _ (by positivity : (4 * (n + 1) : ℝ) ≠ 0)] at this
      nlinarith
    have hinner := hsub (ray '' Icc ε 1) (isPreconnected_Icc.image _ hrayc.continuousOn)
      (by
        rintro _ ⟨t, ht, rfl⟩
        have ht0 : 0 < t := lt_of_lt_of_le hε0 ht.1
        refine ⟨hraypos t ht0, fun hmem => ?_⟩
        obtain ⟨x, hx, hxt⟩ := hmem
        have hs : (loopMap x₁).1 = (t₁ / t) • (loopMap x).1 := by
          rw [hxt₁, hxt, hrayv t₁ (lt_of_lt_of_le one_pos ht₁), hrayv t ht0, smul_smul,
            div_mul_cancel₀ _ ht0.ne']
        have h1 := eq_one_of_loopMap_eq_smul hx hx₁ (by positivity) hs
        rw [div_eq_one_iff_eq ht0.ne'] at h1
        have e : t = 1 := le_antisymm ht.2 (h1 ▸ ht₁)
        exact hyA ⟨x, hx, hxt.trans (e.symm ▸ hray1)⟩)
      ⟨y, ⟨1, ⟨hε1, le_rfl⟩, hray1⟩, hy⟩
    set seg : ℝ → EuclideanHalfSpace 2 := fun t =>
      pt |(1 - t) * (ε * y.1 0) + t * (1 / 4)| ((1 - t) * (ε * y.1 1)) (abs_nonneg _) with hseg
    have hsegc : Continuous seg := by
      refine Continuous.subtype_mk ?_ _
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).abs
      · exact (continuous_const.sub continuous_id).mul continuous_const
    have hseg0 : seg 0 = ray ε :=
      ext_val (by simp [hseg, hray, abs_of_pos hε0, abs_of_pos hy0])
        (by simp [hseg, hray, abs_of_pos hε0])
    have hsegN := hsub (seg '' Icc 0 1) (isPreconnected_Icc.image _ hsegc.continuousOn)
      (by
        rintro _ ⟨t, ht, rfl⟩
        have hp : 0 < (1 - t) * (ε * y.1 0) + t * (1 / 4) := by
          rcases eq_or_lt_of_le ht.1 with e | e
          · subst e
            norm_num
            positivity
          · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (mul_nonneg hε0.le hy0.le)]
        refine ⟨by rw [hseg, pt_val_zero, abs_of_pos hp]; exact hp, fun hmem => ?_⟩
        obtain ⟨x, hx, hxt⟩ := hmem
        have hxne : x ≠ 0 := by
          rintro rfl
          have e : ∀ i : Fin 2, (0 : EuclideanHalfSpace 2).1 i = 0 := fun i => rfl
          simp only [mem_ofPred_eq, e] at hx
          norm_num at hx
        have h8 := one_div_eight_lt_normSq_loopMap hxne
        rw [hxt] at h8
        simp only [normSq, hseg, pt_val_zero, pt_val_one, sq_abs] at h8
        have hnn : (ε * y.1 0) ^ 2 + (ε * y.1 1) ^ 2 < 1 / 8 := by
          rw [hn, normSq] at hεn
          nlinarith
        generalize ε * y.1 0 = a at hp h8 hnn
        generalize ε * y.1 1 = b at h8 hnn
        have e : ((1 - t) * a + t * (1 / 4)) ^ 2 + ((1 - t) * b) ^ 2 =
            (1 - t) * (a ^ 2 + b ^ 2) + t / 16 - t * (1 - t) * ((a - 1 / 4) ^ 2 + b ^ 2) := by
          ring
        have e1 : (1 - t) * (a ^ 2 + b ^ 2) ≤ (1 - t) * (1 / 8) :=
          mul_le_mul_of_nonneg_left hnn.le (sub_nonneg.2 ht.2)
        have e2 : 0 ≤ t * (1 - t) * ((a - 1 / 4) ^ 2 + b ^ 2) :=
          mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
            (add_nonneg (sq_nonneg _) (sq_nonneg _))
        linarith [ht.1])
      ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, hseg0⟩, hinner ⟨ε, ⟨le_rfl, hε1⟩, rfl⟩⟩
    obtain ⟨q, -, hq⟩ := hsegN ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    refine q.2 (mem_singleton_iff.2 (hq.trans (ext_val ?_ ?_)))
    · simp [hseg]
    · simp [hseg]

/-- **The chart at the puncture at infinity.**  The map is smooth and preserves the orientation
away from the origin, is a closed embedding on the punctured standard half-disc, sends boundary
to boundary, and the image of the standard curve cuts off no half-disc. -/
theorem chart_spec :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ chart {0}ᶜ ∧
      (∀ x ≠ 0, halfPlaneOrientation.PreservesAt (halfPlaneOrientation.restrictOpens surface)
        chart x) ∧
      Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict chart) ∧
      (∀ x ≠ 0, (chart x ∈ (𝓡∂ 2).boundary surface ↔ x.1 0 = 0)) ∧
      ¬∃ ψ' : EuclideanHalfSpace 2 → surface,
        IsOrientedHalfDisc (halfPlaneOrientation.restrictOpens surface) ψ' ∧
          ψ' '' {x | 4 * x.1 0 = 1 - x.1 1 ^ 2} = chart '' {x | 4 * x.1 0 = 1 - x.1 1 ^ 2} := by
  refine ⟨contMDiffOn_toOpens.comp contMDiffOn_loopMap fun x hx => loopMap_mem_surface hx,
    fun x hx => ?_, ?_, fun x hx => ?_, fun ⟨ψ', hψ', he⟩ =>
      image_cornerCurve_ne hψ'.1.continuous hψ'.2.2.1 hψ'.2.2.2 he⟩
  · have hmem := loopMap_mem_surface hx
    exact Manifold.Orientation.PreservesAt.comp (preservesAt_toOpens halfPlaneOrientation hmem)
      (preservesAt_loopMap hx)
      (((contMDiffOn_toOpens _ hmem).contMDiffAt (surface.isOpen.mem_nhds hmem)).mdifferentiableAt
        (by simp))
      (((contMDiffOn_loopMap _ hx).contMDiffAt
        (isOpen_compl_singleton.mem_nhds hx)).mdifferentiableAt (by simp))
  · have hD : IsCompact standardHalfDisc := by
      have hK : IsCompact {z : EuclideanSpace ℝ (Fin 2) | ∀ k, |z k| ≤ 3} := by
        refine Metric.isCompact_of_isClosed_isBounded ?_
          ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨5, fun z hz => ?_⟩)
        · simp only [ofPred_forall]
          exact isClosed_iInter fun k =>
            isClosed_le (continuous_abs.comp (EuclideanSpace.proj k).continuous) continuous_const
        · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
            Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 5)]
          simp only [Real.norm_eq_abs]
          nlinarith [hz 0, hz 1, abs_nonneg (z 0), abs_nonneg (z 1)]
      exact (Topology.IsClosedEmbedding.subtypeVal
        (isClosed_le continuous_const
          (EuclideanSpace.proj (0 : Fin 2)).continuous)).isCompact_preimage hK
    have : CompactSpace standardHalfDisc := isCompact_iff_compactSpace.1 hD
    have hA : Continuous fun x : EuclideanHalfSpace 2 => atan₂ x.1 :=
      continuous_atan₂.comp continuous_subtype_val
    have hgD : Topology.IsEmbedding
        (standardHalfDisc.domRestrict fun x : EuclideanHalfSpace 2 => atan₂ x.1) :=
      ((hA.comp continuous_subtype_val).isClosedEmbedding fun a b h =>
          Subtype.ext (Subtype.ext (injective_atan₂ h))).isEmbedding
    have hk : Continuous fun y : surface => backPlane (y : EuclideanHalfSpace 2).1 :=
      continuous_backPlane.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hkg : (fun y : surface => backPlane (y : EuclideanHalfSpace 2).1) ∘
        (standardHalfDisc \ {0}).domRestrict chart =
          standardHalfDisc.domRestrict (fun x : EuclideanHalfSpace 2 => atan₂ x.1) ∘
            Set.inclusion sdiff_subset := by
      funext x
      change backPlane (chart x.1 : EuclideanHalfSpace 2).1 = atan₂ x.1.1
      rw [coe_chart x.2.2, backPlane_loopMap x.2.2]
    refine ⟨Topology.IsEmbedding.of_comp ?_ hk (hkg ▸ hgD.comp
      (Topology.IsEmbedding.inclusion sdiff_subset)), ?_⟩
    · refine continuous_induced_rng.2 ?_
      have e : (Subtype.val : surface → EuclideanHalfSpace 2) ∘
          (standardHalfDisc \ {0}).domRestrict chart = fun x => loopMap x.1 :=
        funext fun x => coe_chart x.2.2
      rw [e]
      exact contMDiffOn_loopMap.continuousOn.comp_continuous continuous_subtype_val
        fun x => x.2.2
    · set G : Set (EuclideanSpace ℝ (Fin 2)) :=
        (fun x : EuclideanHalfSpace 2 => atan₂ x.1) '' standardHalfDisc with hG
      have hr : range ((standardHalfDisc \ {0}).domRestrict chart) =
          (fun y : surface => (y : EuclideanHalfSpace 2).1) ⁻¹'
            ({z | 1 / 8 ≤ normSq z} ∩ backPlane ⁻¹' G) := by
        ext w
        constructor
        · rintro ⟨x, rfl⟩
          refine ⟨?_, ⟨x.1, x.2.1, ?_⟩⟩
          · change 1 / 8 ≤ normSq (chart x.1 : EuclideanHalfSpace 2).1
            rw [coe_chart x.2.2]
            exact (one_div_eight_lt_normSq_loopMap x.2.2).le
          · change atan₂ x.1.1 = backPlane (chart x.1 : EuclideanHalfSpace 2).1
            rw [coe_chart x.2.2, backPlane_loopMap x.2.2]
        · rintro ⟨hw, x, hx, hxw⟩
          change atan₂ x.1 = backPlane (w : EuclideanHalfSpace 2).1 at hxw
          change 1 / 8 ≤ normSq (w : EuclideanHalfSpace 2).1 at hw
          have hpos : 0 < normSq (w : EuclideanHalfSpace 2).1 := lt_of_lt_of_le (by norm_num) hw
          have ha : ∀ i, atan₂ x.1 i = backPlane (w : EuclideanHalfSpace 2).1 i := fun i => by
            rw [hxw]
          have hm := max_eq_left hw
          have ha0 := ha 0
          have ha1 := ha 1
          simp only [backPlane, atan₂, hm, PiLp.toLp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one] at ha0 ha1
          have hne : x ≠ 0 := by
            rintro rfl
            have e : ∀ i : Fin 2, (0 : EuclideanHalfSpace 2).1 i = 0 := fun i => rfl
            rw [e, Real.arctan_zero, eq_comm, div_eq_zero_iff] at ha0
            rw [e, Real.arctan_zero, eq_comm, div_eq_zero_iff, neg_eq_zero] at ha1
            have e0 := ha0.resolve_right hpos.ne'
            have e1 := ha1.resolve_right hpos.ne'
            rw [normSq, e0, e1] at hpos
            norm_num at hpos
          refine ⟨⟨x, hx, hne⟩, Subtype.ext ((coe_chart hne).trans (ext_val ?_ ?_))⟩
          · rw [loopMap_val_zero, normSq, atan₂]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [ha0, ha1]
            rw [normSq] at hpos ⊢
            field_simp
          · rw [loopMap_val_one, normSq, atan₂]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [ha0, ha1]
            rw [normSq] at hpos ⊢
            field_simp
      rw [hr]
      refine IsClosed.preimage (continuous_subtype_val.comp continuous_subtype_val) ?_
      refine (isClosed_le continuous_const ?_).inter ((hD.image hA).isClosed.preimage
        continuous_backPlane)
      exact ((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2).add
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.pow 2)
  · rw [mem_boundary_opens_iff, coe_chart hx, loopMap_val_zero, div_eq_zero_iff,
      Real.arctan_eq_zero_iff]
    exact ⟨fun h => h.resolve_right (normSq_atan₂_pos (val_ne hx)).ne', Or.inl⟩

/-- **There is one boundary edge**: all boundary points lie in one component of the boundary. -/
theorem connectedComponentIn_boundary_eq {x y : surface} (hx : x ∈ (𝓡∂ 2).boundary surface)
    (hy : y ∈ (𝓡∂ 2).boundary surface) :
    connectedComponentIn ((𝓡∂ 2).boundary surface) x =
      connectedComponentIn ((𝓡∂ 2).boundary surface) y := by
  have hne : ∀ s : ℝ, bd s ∈ surface := fun s h => by
    have := congrArg (fun z : EuclideanHalfSpace 2 => z.val 0) (mem_singleton_iff.1 h)
    simp [bd] at this
  have e : (𝓡∂ 2).boundary surface = range fun s => (⟨bd s, hne s⟩ : surface) := by
    ext z
    rw [mem_boundary_opens_iff]
    constructor
    · intro hz
      exact ⟨(z : EuclideanHalfSpace 2).val 1, Subtype.ext (ext_val (by simp [bd, hz])
        (by simp [bd]))⟩
    · rintro ⟨s, rfl⟩
      simp [bd]
  have hpre : IsPreconnected ((𝓡∂ 2).boundary surface) := by
    rw [e]
    exact isPreconnected_range (continuous_bd.subtype_mk _)
  exact connectedComponentIn_eq (hpre.subset_connectedComponentIn hx subset_rfl hy)

/-! ### The two ribbons -/

/-- The vertical band over the image of the standard curve with a height function whose values at
the two ends are more than `1/2` apart is a boundary tangle. -/
theorem isTangleParam_chart {η : ℝ → ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1))
    (hht : 2 * (1 / 4) < |η 0 - η 1|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary surface) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => chart (arch (fun t => 2 * t - 1) t)) η (1 / 4)) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := chart_spec
  have ha := VerticalArcTangle.contMDiffOn_curve isTangleParam_returnArc
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      (chart (arch (fun t => 2 * t - 1) t) ∈ (𝓡∂ 2).boundary surface ↔ t = 0 ∨ t = 1) := by
    intro t ht
    rw [h4 _ (arch_ne_zero t), ← Manifold.mem_boundary_euclideanHalfSpace_iff]
    exact arch_mem_boundary_iff _ ht
  have hinj : InjOn (fun t => chart (arch (fun t => 2 * t - 1) t)) (Icc 0 1) := by
    intro t ht t' ht' e
    have e2 := congrArg (fun w : surface => backPlane (w : EuclideanHalfSpace 2).1) e
    simp only [coe_chart (arch_ne_zero _), backPlane_loopMap (arch_ne_zero _)] at e2
    have e3 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) (injective_atan₂ e2)
    simp only [arch_val_one] at e3
    linarith
  refine isTangleParam_verticalArc _ (h1.comp ha fun t _ => arch_ne_zero t) (fun t ht hz => ?_)
    hη (by norm_num) hinj hbd
    ((hbd 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((hbd 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)) (fun _ => hht)
  have hne := arch_ne_zero t
  have hdψ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) chart (arch (fun t => 2 * t - 1) t) :=
    ((h1 _ hne).contMDiffAt (isOpen_compl_zero.mem_nhds hne)).mdifferentiableAt (by simp)
  have hda : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch (fun t => 2 * t - 1)) (Icc 0 1) t :=
    (ha t ht).mdifferentiableWithinAt (by simp)
  have hcomp := mfderiv_comp_mfderivWithin t hdψ hda
    ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
  obtain ⟨B, hB, -⟩ := h2 _ hne
  refine VerticalArcTangle.mfderivWithin_curve_ne_zero isTangleParam_returnArc ht ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have h5 : mfderiv (𝓡∂ 2) (𝓡∂ 2) chart (arch (fun t => 2 * t - 1) t)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch (fun t => 2 * t - 1)) (Icc 0 1) t v) = 0 :=
    congrArg (fun L => L v) (hcomp.symm.trans hz)
  rw [← hB] at h5
  exact B.injective (h5.trans (map_zero B).symm)

variable {L : Type*}

/-- The ribbon over the image of the standard curve whose height rises from `0` at the image of
`(0, -1)` to `1` at the image of `(0, 1)`. -/
def risingArc (μ ν : L) : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary surface) L :=
  arcTangle (isTangleParam_chart (η := fun t => t) contDiffOn_id (by norm_num)) μ ν

/-- The ribbon over the image of the standard curve whose height falls from `1` at the image of
`(0, -1)` to `0` at the image of `(0, 1)`. -/
def fallingArc (μ ν : L) : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary surface) L :=
  arcTangle (isTangleParam_chart (η := fun t => 1 + (0 - 1) * t) (by fun_prop) (by norm_num)) μ ν

/-- The bands of the rising ribbon. -/
theorem risingArc_bands (μ ν : L) :
    (risingArc μ ν).1.1 = Prod.map chart id ''
      {p | 4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧ |p.2 - (1 + p.1.1 1) / 2| ≤ 1 / 4} := by
  have e : verticalBand (fun t => chart (arch (fun t => 2 * t - 1) t)) (fun t => t) (1 / 4) =
      Prod.map (fun y : puncturedHalfPlane => chart (y : EuclideanHalfSpace 2)) (id : ℝ → ℝ) ∘
        verticalBand curve (fun t => t) (1 / 4) := rfl
  rw [risingArc, arcTangle_bands, e, image_comp, ← arcTangle_bands isTangleParam_cornerArc μ ν]
  change _ '' (cornerTangle μ ν).1.1 = _
  rw [cornerTangle_bands, image_image]
  refine image_congr fun p hp => Prod.ext ?_ rfl
  refine congrArg chart (coe_incl ?_)
  rintro h
  have e0 : ∀ i : Fin 2, (0 : EuclideanHalfSpace 2).1 i = 0 := fun i => rfl
  have := hp.1
  rw [h, e0, e0] at this
  norm_num at this

/-- The ends of the rising ribbon. -/
theorem risingArc_ends (μ ν : L) :
    (risingArc μ ν).1.2 = addEnds (fun _ => ∅)
      (Prod.map chart id '' {p | p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2| ≤ 1 / 4})
      (Prod.map chart id '' {p | p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2 - 1| ≤ 1 / 4}) μ ν := by
  funext l
  have h1 : (risingArc μ ν).1.2 l =
      Prod.map (fun y : puncturedHalfPlane => chart (y : EuclideanHalfSpace 2)) (id : ℝ → ℝ) ''
        (cornerTangle μ ν).1.2 l :=
    TangleStack.bandEnds_comp
      (Prod.map (fun y : puncturedHalfPlane => chart (y : EuclideanHalfSpace 2)) (id : ℝ → ℝ))
      (fun _ : Fin 1 => verticalBand curve (fun t => t) (1 / 4))
      (fun _ b => bif b then ν else μ) l
  rw [h1, cornerTangle_ends, image_addEnds]
  have hcongr : ∀ A : Set (EuclideanHalfSpace 2 × ℝ), (∀ p ∈ A, p.1 ≠ 0) →
      Prod.map (fun y : puncturedHalfPlane => chart (y : EuclideanHalfSpace 2)) (id : ℝ → ℝ) ''
        (Prod.map incl id '' A) = Prod.map chart id '' A := by
    intro A hA
    rw [image_image]
    exact image_congr fun p hp => Prod.ext (congrArg chart (coe_incl (hA p hp))) rfl
  rw [hcongr _ fun p hp => ne_zero_of_val (Or.inr (by rw [hp.2.1]; norm_num)),
    hcongr _ fun p hp => ne_zero_of_val (Or.inr (by rw [hp.2.1]; norm_num))]
  simp only [image_empty]

/-- The bands of the falling ribbon. -/
theorem fallingArc_bands (μ ν : L) :
    (fallingArc μ ν).1.1 = Prod.map chart id '' returnArc := by
  have e : verticalBand (fun t => chart (arch (fun t => 2 * t - 1) t))
      (fun t => 1 + (0 - 1) * t) (1 / 4) = Prod.map chart (id : ℝ → ℝ) ∘
        verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4) := rfl
  rw [fallingArc, arcTangle_bands, e, image_comp, ← arcTangle_bands isTangleParam_returnArc μ ν]
  exact congrArg _ (returnTangle_bands μ ν)

/-- The ends of the falling ribbon. -/
theorem fallingArc_ends (μ ν : L) :
    (fallingArc μ ν).1.2 = addEnds (fun _ => ∅) (Prod.map chart id '' upperEnd)
      (Prod.map chart id '' lowerEnd) μ ν := by
  funext l
  have h1 : (fallingArc μ ν).1.2 l = Prod.map chart (id : ℝ → ℝ) '' (returnTangle μ ν).1.2 l :=
    TangleStack.bandEnds_comp (Prod.map chart (id : ℝ → ℝ))
      (fun _ : Fin 1 => verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t)
        (1 / 4)) (fun _ b => bif b then ν else μ) l
  rw [h1]
  ext q
  simp only [addEnds, mem_union, mem_ofPred_eq, mem_empty_iff_false, false_or, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (mem_returnTangle_ends μ ν l p).1 hp with ⟨hu, hl⟩ | ⟨hu, hl⟩
    · exact Or.inl ⟨⟨p, hu, rfl⟩, hl⟩
    · exact Or.inr ⟨⟨p, hu, rfl⟩, hl⟩
  · rintro (⟨⟨p, hu, rfl⟩, hl⟩ | ⟨⟨p, hu, rfl⟩, hl⟩)
    · exact ⟨p, (mem_returnTangle_ends μ ν l p).2 (Or.inl ⟨hu, hl⟩), rfl⟩
    · exact ⟨p, (mem_returnTangle_ends μ ν l p).2 (Or.inr ⟨hu, hl⟩), rfl⟩

end Skein.OneEdge
