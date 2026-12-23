/-
A parametrisation, by the whole plane, of the strip of the adapted coordinates around a side of
the ideal triangle.
-/
import Canon.Lemmas.Surface.IdealRealization.Triangle
import Canon.Lemmas.Manifold.LeftInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Homeomorph.Defs

/-!
# The strip around a side, parametrised by the plane

In the coordinates adapted to a side of the ideal triangle (`Surface.sideCoord`: the height
`v 0` above the side, then minus the position `v 1` along it) the side is the open segment
`v 0 = 0`, `-1 < v 1 < 0`.  To compare two surfaces along an edge it is convenient to have the
side as a whole line.  This file parametrises the strip `-1 < v 1 < 0` by the plane `ℝ × ℝ`,
the point `(s, t)` going to the point of height `t` and of position `-1 / (1 + exp s)`.

## Main definitions

* `Surface.stripInv`, `Surface.stripMap`: the parametrisation of the strip by the plane, and its
  inverse.
* `Surface.stripRegion`: the points of the plane sent into `Surface.edgeRegion`.
* `Surface.stripCollar`: a thinner neighbourhood of the line `t = 0`.
* `Surface.IsCollarCorrection`: the homeomorphisms of the plane supported in the part of the
  collar above the line.
-/

open scoped ContDiff Topology Manifold
open Set

noncomputable section

namespace Surface

/-- The parametrisation of the strip `-1 < v 1 < 0` of the plane of adapted coordinates by the
plane `ℝ × ℝ`: the point `(s, t)` goes to the point of height `t` and position
`-1 / (1 + exp s)`. -/
def stripInv (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p.2, -1 / (1 + Real.exp p.1)]

/-- The inverse of the parametrisation `Surface.stripInv` of the strip. -/
def stripMap (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (Real.log (-(1 + v 1) / v 1), v 0)

/-- The height of the point of the strip with the parameters `(s, t)` is `t`. -/
@[simp] theorem stripInv_zero (p : ℝ × ℝ) : stripInv p 0 = p.2 := by
  simp [stripInv]

/-- The position of the point of the strip with the parameters `(s, t)` is `-1 / (1 + exp s)`. -/
@[simp] theorem stripInv_one (p : ℝ × ℝ) : stripInv p 1 = -1 / (1 + Real.exp p.1) := by
  simp [stripInv]

/-- The parametrisation takes its values in the strip. -/
theorem stripInv_one_mem (p : ℝ × ℝ) : -1 < stripInv p 1 ∧ stripInv p 1 < 0 := by
  have h := Real.exp_pos p.1
  rw [stripInv_one]
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

/-- `Surface.stripMap` is a left inverse of `Surface.stripInv`. -/
@[simp] theorem stripMap_stripInv (p : ℝ × ℝ) : stripMap (stripInv p) = p := by
  have h := Real.exp_pos p.1
  have h1 : -(1 + -1 / (1 + Real.exp p.1)) / (-1 / (1 + Real.exp p.1)) = Real.exp p.1 := by
    field_simp
    ring
  refine Prod.ext ?_ ?_
  · simp only [stripMap, stripInv_one]
    rw [h1, Real.log_exp]
  · simp [stripMap]

/-- `Surface.stripInv` is a left inverse of `Surface.stripMap` on the strip. -/
theorem stripInv_stripMap {v : EuclideanSpace ℝ (Fin 2)} (h1 : -1 < v 1) (h2 : v 1 < 0) :
    stripInv (stripMap v) = v := by
  have hpos : 0 < -(1 + v 1) / v 1 := div_pos_of_neg_of_neg (by linarith) h2
  ext i
  fin_cases i
  · simp [stripMap]
  · simp only [stripMap, Fin.mk_one, stripInv_one]
    rw [Real.exp_log hpos]
    have h3 : v 1 ≠ 0 := h2.ne
    field_simp
    ring

/-- The parametrisation of the strip is smooth. -/
theorem contDiff_stripInv : ContDiff ℝ ∞ stripInv := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simpa using (contDiff_snd : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2)
  · simp only [Fin.mk_one, stripInv_one]
    exact contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp contDiff_fst))
      fun p => (by linarith [Real.exp_pos p.1] : (1 : ℝ) + Real.exp p.1 ≠ 0)

/-- The inverse of the parametrisation of the strip is smooth on the strip. -/
theorem contDiffOn_stripMap :
    ContDiffOn ℝ ∞ stripMap {v : EuclideanSpace ℝ (Fin 2) | -1 < v 1 ∧ v 1 < 0} := by
  have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
    contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
    contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))
  refine ContDiffOn.prodMk ?_ h0.contDiffOn
  refine ContDiffOn.log ?_ fun v hv => (div_pos_of_neg_of_neg (by linarith [hv.1]) hv.2).ne'
  exact ((contDiff_const.add h1).neg.contDiffOn).div h1.contDiffOn fun v hv => hv.2.ne

/-- The strip is open. -/
theorem isOpen_strip : IsOpen {v : EuclideanSpace ℝ (Fin 2) | -1 < v 1 ∧ v 1 < 0} := by
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 := by fun_prop
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

/-- The derivative of the parametrisation of the strip is bijective. -/
theorem bijective_fderiv_stripInv (p : ℝ × ℝ) : Function.Bijective (fderiv ℝ stripInv p) := by
  have h := Manifold.bijective_mfderiv_of_leftInverse (I := 𝓘(ℝ, ℝ × ℝ))
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (f := stripInv) (g := stripMap)
    (contDiff_stripInv.differentiable (by simp) p).mdifferentiableAt
    (((contDiffOn_stripMap _ (stripInv_one_mem p)).contDiffAt
      (isOpen_strip.mem_nhds (stripInv_one_mem p))).differentiableAt (by simp)).mdifferentiableAt
    (Filter.Eventually.of_forall stripMap_stripInv) (by simp)
  rwa [mfderiv_eq_fderiv] at h

/-- The half-turn `Surface.edgeFlip` is smooth. -/
theorem contDiff_edgeFlip : ContDiff ℝ ∞ edgeFlip := by
  rw [contDiff_piLp]
  intro i
  have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
    contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
    contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))
  fin_cases i
  · simpa using h0.neg
  · simpa using h1.neg.sub contDiff_const

/-- The derivative of the parametrisation of the strip followed by the half-turn is
bijective. -/
theorem bijective_fderiv_edgeFlip_stripInv (p : ℝ × ℝ) :
    Function.Bijective (fderiv ℝ (fun p' => edgeFlip (stripInv p')) p) := by
  have h1 : DifferentiableAt ℝ stripMap (edgeFlip (edgeFlip (stripInv p))) := by
    rw [edgeFlip_edgeFlip]
    exact ((contDiffOn_stripMap _ (stripInv_one_mem p)).contDiffAt
      (isOpen_strip.mem_nhds (stripInv_one_mem p))).differentiableAt (by simp)
  have h := Manifold.bijective_mfderiv_of_leftInverse (I := 𝓘(ℝ, ℝ × ℝ))
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (f := fun p' => edgeFlip (stripInv p'))
    (g := fun v => stripMap (edgeFlip v))
    ((contDiff_edgeFlip.comp contDiff_stripInv).differentiable (by simp) p).mdifferentiableAt
    (h1.comp _ (contDiff_edgeFlip.differentiable (by simp) _)).mdifferentiableAt
    (Filter.Eventually.of_forall fun p' => by simp) (by simp)
  rwa [mfderiv_eq_fderiv] at h

/-- The points of `Surface.edgeRegion` lie in the strip. -/
theorem edgeRegion_subset_strip {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ edgeRegion) :
    -1 < v 1 ∧ v 1 < 0 := by
  obtain ⟨a, b, c, d⟩ := hv
  constructor <;> linarith

/-- The points of the plane that the parametrisation of the strip sends into
`Surface.edgeRegion`: an open neighbourhood of the line `t = 0`. -/
def stripRegion : Set (ℝ × ℝ) :=
  stripInv ⁻¹' edgeRegion

/-- The region `Surface.stripRegion` is open. -/
theorem isOpen_stripRegion : IsOpen stripRegion :=
  isOpen_edgeRegion.preimage contDiff_stripInv.continuous

/-- A thin neighbourhood of the line `t = 0` in the plane: the height is less than a quarter of
the distances, along the side, to the two ends of the side. -/
def stripCollar : Set (ℝ × ℝ) :=
  {p | 4 * |p.2| < -stripInv p 1 ∧ 4 * |p.2| < 1 + stripInv p 1}

/-- The collar `Surface.stripCollar` is open. -/
theorem isOpen_stripCollar : IsOpen stripCollar := by
  have h1 : Continuous fun p : ℝ × ℝ => stripInv p 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp contDiff_stripInv.continuous
  have h2 : Continuous fun p : ℝ × ℝ => 4 * |p.2| := continuous_const.mul continuous_snd.abs
  exact (isOpen_lt h2 h1.neg).inter (isOpen_lt h2 (continuous_const.add h1))

/-- The collar contains the line `t = 0`. -/
theorem mk_zero_mem_stripCollar (s : ℝ) : (s, (0 : ℝ)) ∈ stripCollar := by
  have h := stripInv_one_mem (s, 0)
  constructor <;> simp only [abs_zero, mul_zero] <;> linarith [h.1, h.2]

/-- The collar lies in `Surface.stripRegion`. -/
theorem stripCollar_subset_stripRegion : stripCollar ⊆ stripRegion := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have h3 := abs_nonneg p.2
  have h4 := le_abs_self p.2
  have h5 := neg_abs_le p.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [stripInv_zero] <;> linarith

/-- The region `Surface.stripRegion` contains the line `t = 0`. -/
theorem mk_zero_mem_stripRegion (s : ℝ) : (s, (0 : ℝ)) ∈ stripRegion :=
  stripCollar_subset_stripRegion (mk_zero_mem_stripCollar s)

/-- A homeomorphism of the plane is a *collar correction* when it preserves the region
`Surface.stripRegion` and the closed upper half-plane, and fixes every point outside the collar
`Surface.stripCollar` of the line `t = 0` and every point on or below that line. -/
structure IsCollarCorrection (J : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  /-- The region `Surface.stripRegion` is preserved. -/
  mem_stripRegion_iff : ∀ p, J p ∈ stripRegion ↔ p ∈ stripRegion
  /-- The closed upper half-plane is preserved. -/
  snd_nonneg_iff : ∀ p, 0 ≤ (J p).2 ↔ 0 ≤ p.2
  /-- The points outside the collar, or on or below the line, are fixed. -/
  eq_self : ∀ p, p ∉ stripCollar ∨ p.2 ≤ 0 → J p = p

/-- The identity is a collar correction. -/
theorem IsCollarCorrection.refl : IsCollarCorrection (Homeomorph.refl (ℝ × ℝ)) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩

/-- A collar correction preserves the closed upper half of `Surface.stripRegion`. -/
theorem IsCollarCorrection.mem_upper_iff {J : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (h : IsCollarCorrection J)
    (p : ℝ × ℝ) : J p ∈ stripRegion ∩ {p : ℝ × ℝ | 0 ≤ p.2} ↔
      p ∈ stripRegion ∩ {p : ℝ × ℝ | 0 ≤ p.2} :=
  and_congr (h.mem_stripRegion_iff p) (h.snd_nonneg_iff p)

end Surface
