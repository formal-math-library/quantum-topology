/-
Arches of the plane: smooth paths of the plane and their velocity within a set of parameters.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Arches of the plane

Paths of the plane with which curves in a surface with marked points are tested. The velocity
of a path within a set of parameters is its derivative, and the arch
`t ↦ (a + σ t, h t (1 - t))` runs from the point `(a, 0)` of the first axis to the point
`(a + σ, 0)` and meets the axis nowhere in between when `h ≠ 0`.

## Main results

* `Skein.PlanePath.mfderivWithin_ne_zero`: a map which agrees on a set of parameters with a
  path of non-zero velocity has a non-zero derivative within the set.
* `Skein.PlanePath.arch`: the arch, and `Skein.PlanePath.clampedArch`: the arch continued by
  its end points outside the interval `[0, 1]`.
* `Skein.PlanePath.not_isCompact_range_arch`: an arch which is not continued is not compact.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.PlanePath

/-- The plane has dimension two. -/
theorem finrank_plane : Module.finrank ℝ (ℝ × ℝ) = 2 := by
  simp

/-- The plane has dimension two, as a fact for instance search. -/
theorem fact_finrank_plane : Fact (Module.finrank ℝ (ℝ × ℝ) = 2) :=
  ⟨finrank_plane⟩

/-- A map which agrees with a smooth path on a set of parameters is smooth on the set. -/
theorem contMDiffOn_of_eqOn {γ f : ℝ → ℝ × ℝ} {s : Set ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hf : EqOn f γ s) : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f s := by
  rw [contMDiffOn_iff_contDiffOn]
  exact hγ.contDiffOn.congr hf

/-- The velocity within a set of parameters of a map which agrees on the set with a path: it
is the derivative of the path. -/
theorem mfderivWithin_apply_one {γ f : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hf : EqOn f γ s) (ht : t ∈ s)
    (hs : UniqueDiffWithinAt ℝ s t) :
    mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) f s t (1 : ℝ) = deriv γ t := by
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_congr hf (hf ht), hγ.fderivWithin hs]
  rfl

/-- A map which agrees on a set of parameters with a path of non-zero velocity has a non-zero
derivative within the set. -/
theorem mfderivWithin_ne_zero {γ f : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hf : EqOn f γ s) (ht : t ∈ s)
    (hs : UniqueDiffWithinAt ℝ s t) (hd : deriv γ t ≠ 0) :
    mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) f s t ≠ 0 := fun h =>
  hd (by rw [← mfderivWithin_apply_one hγ hf ht hs, h]; rfl)

/-- The **arch** from the point `(a, 0)` of the first axis to the point `(a + σ, 0)`, of height
`h / 4`: the path `t ↦ (a + σ t, h t (1 - t))`. -/
noncomputable def arch (a σ h t : ℝ) : ℝ × ℝ := (a + σ * t, h * (t * (1 - t)))

/-- The arches whose first end point moves at a constant speed form a smooth family. -/
theorem contDiff_arch_family (a k σ h : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => arch (a + k * p.1) σ h p.2 :=
  ((contDiff_const.add (contDiff_const.mul contDiff_fst)).add
    (contDiff_const.mul contDiff_snd)).prodMk
    (contDiff_const.mul (contDiff_snd.mul (contDiff_const.sub contDiff_snd)))

/-- An arch is a smooth path. -/
theorem contDiff_arch (a σ h : ℝ) : ContDiff ℝ ∞ (arch a σ h) :=
  ((contDiff_const.add (contDiff_const.mul contDiff_id))).prodMk
    (contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id)))

/-- The velocity of an arch. -/
theorem deriv_arch (a σ h t : ℝ) : deriv (arch a σ h) t = (σ, h * (1 - 2 * t)) := by
  have h1 : HasDerivAt (fun u : ℝ => a + σ * u) σ t := by
    simpa using HasDerivAt.const_add a (HasDerivAt.const_mul σ (hasDerivAt_id t))
  have h2 : HasDerivAt (fun u : ℝ => h * (u * (1 - u))) (h * (1 - 2 * t)) t := by
    have e : HasDerivAt (fun u : ℝ => h * (u * (1 - u))) (h * (1 * (1 - t) + t * -1)) t :=
      HasDerivAt.const_mul h
        (HasDerivAt.mul (hasDerivAt_id' t) (HasDerivAt.const_sub 1 (hasDerivAt_id' t)))
    rw [show h * (1 - 2 * t) = h * (1 * (1 - t) + t * -1) by ring]
    exact e
  exact (HasDerivAt.prodMk h1 h2).deriv

/-- An arch between two different points has non-zero velocity. -/
theorem deriv_arch_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (a h t : ℝ) : deriv (arch a σ h) t ≠ 0 := by
  rw [deriv_arch]
  exact fun e => hσ (congrArg Prod.fst e)

/-- An arch starts on the first axis. -/
theorem arch_zero (a σ h : ℝ) : arch a σ h 0 = (a, 0) := by
  simp [arch]

/-- An arch ends on the first axis. -/
theorem arch_one (a σ h : ℝ) : arch a σ h 1 = (a + σ, 0) := by
  simp [arch]

/-- The height of an arch over the first axis. -/
theorem arch_snd (a σ h t : ℝ) : (arch a σ h t).2 = h * (t * (1 - t)) :=
  rfl

/-- An arch of non-zero height does not meet the first axis between its end points. -/
theorem arch_snd_ne_zero {h t : ℝ} (hh : h ≠ 0) (ht : t ∈ Ioo (0 : ℝ) 1) (a σ : ℝ) :
    (arch a σ h t).2 ≠ 0 :=
  mul_ne_zero hh (mul_ne_zero ht.1.ne' (sub_pos.2 ht.2).ne')

/-- An arch between two different points, not continued by its end points, is not a compact
subset of the plane: it is a whole parabola or a whole line. -/
theorem not_isCompact_range_arch {σ : ℝ} (hσ : σ ≠ 0) (a h : ℝ) :
    ¬ IsCompact (range (arch a σ h)) := fun hc => by
  have h1 : Prod.fst '' range (arch a σ h) = univ := by
    refine eq_univ_of_forall fun y => ⟨arch a σ h ((y - a) / σ), mem_range_self _, ?_⟩
    simp only [arch]
    field_simp
    ring
  exact noncompact_univ ℝ (h1 ▸ hc.image continuous_fst)

/-- The arch continued by its end points: constant before `0` and after `1`. -/
noncomputable def clampedArch (a σ h t : ℝ) : ℝ × ℝ := arch a σ h (projIcc 0 1 zero_le_one t)

/-- On the interval `[0, 1]` the continued arch is the arch. -/
theorem eqOn_clampedArch (a σ h : ℝ) : EqOn (clampedArch a σ h) (arch a σ h) (Icc 0 1) :=
  fun t ht => by rw [clampedArch, projIcc_of_mem _ ht]

/-- The continued arch takes at every parameter its value at the nearest point of `[0, 1]`. -/
theorem clampedArch_projIcc (a σ h t : ℝ) :
    clampedArch a σ h t = clampedArch a σ h (projIcc 0 1 zero_le_one t) := by
  rw [clampedArch, clampedArch, projIcc_of_mem _ (projIcc 0 1 zero_le_one t).2]

/-- The continued arch starts on the first axis. -/
theorem clampedArch_zero (a σ h : ℝ) : clampedArch a σ h 0 = (a, 0) := by
  rw [eqOn_clampedArch a σ h (left_mem_Icc.2 zero_le_one), arch_zero]

/-- The continued arch ends on the first axis. -/
theorem clampedArch_one (a σ h : ℝ) : clampedArch a σ h 1 = (a + σ, 0) := by
  rw [eqOn_clampedArch a σ h (right_mem_Icc.2 zero_le_one), arch_one]

/-- The continued arch run backwards is the continued arch from the other end point. -/
theorem clampedArch_one_sub (a σ h t : ℝ) :
    clampedArch a σ h (1 - t) = clampedArch (a + σ) (-σ) h t := by
  have e : (projIcc (0 : ℝ) 1 zero_le_one (1 - t) : ℝ) = 1 - projIcc (0 : ℝ) 1 zero_le_one t := by
    simp only [coe_projIcc, max_def, min_def]
    split_ifs <;> linarith
  rw [clampedArch, clampedArch, e]
  simp only [arch, Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

/-- The continued arch is smooth on the interval `[0, 1]`. -/
theorem contMDiffOn_clampedArch (a σ h : ℝ) :
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (clampedArch a σ h) (Icc 0 1) :=
  contMDiffOn_of_eqOn (contDiff_arch a σ h) (eqOn_clampedArch a σ h)

/-- The continued arch between two different points has non-zero velocity on `[0, 1]`. -/
theorem mfderivWithin_clampedArch_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (a h : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (clampedArch a σ h) (Icc 0 1) t ≠ 0 :=
  mfderivWithin_ne_zero ((contDiff_arch a σ h).differentiable (by simp) t)
    (eqOn_clampedArch a σ h) ht (uniqueDiffOn_Icc zero_lt_one t ht) (deriv_arch_ne_zero hσ a h t)

/-- The continued arches whose first end point moves at a constant speed form a family which
is smooth on the square `[0, 1] × [0, 1]` of times and parameters. -/
theorem contMDiffOn_clampedArch_family (a k σ h : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ => clampedArch (a + k * (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ)) σ h p.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  rw [contMDiffOn_iff_contDiffOn]
  refine (contDiff_arch_family a k σ h).contDiffOn.congr ?_
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  simp only [clampedArch]
  rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht]

end Skein.PlanePath
