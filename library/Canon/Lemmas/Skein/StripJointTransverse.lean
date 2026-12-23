/-
Parallel arcs across the strip against all its vertical lines at once.
-/
import Canon.Lemmas.Skein.BigonArcs
import Canon.Lemmas.Skein.JointTransverse

/-!
# Parallel arcs and the vertical lines of the strip

The strip `[0, 1] × ℝ` contains the vertical lines `{a} × ℝ`, `0 < a < 1`
(`Skein.Bigon.vLine a`; the middle line is the one with `a = 1 / 2`).  Parallel arcs across the
strip at constant heights cross every one of them, and one parametrisation of the arcs is
vertically transverse to all these lines at once
(`Skein.Bigon.isJointlyVerticallyTransverse_vLine_levelTangle`): over each line the arcs have
different heights, while one arc has the same height over all the lines.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

namespace Bigon

variable {n : ℕ}

/-- The vertical line `{a} × ℝ` of the strip. -/
def vLine (a : ℝ) : Set (Icc (0 : ℝ) 1 × ℝ) := {w | (w.1 : ℝ) = a}

/-- The middle line of the strip is its vertical line at `1 / 2`. -/
theorem vLine_one_half : vLine (1 / 2) = midLine := rfl

/-- A curve of the strip whose first coordinate has a nonzero derivative at the time `t` crosses
the vertical line `{a} × ℝ` transversally at that time, if it meets it there. -/
theorem isTransverseAtB_vLine {γ : ℝ → Icc (0 : ℝ) 1 × ℝ} {t d : ℝ} (a : ℝ) (hd : d ≠ 0)
    (h : HasDerivAt (fun t' => ((γ t').1 : ℝ)) d t) :
    IsTransverseAtB ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (vLine a) γ t := by
  refine ⟨univ, Filter.univ_mem, fun z => (z.1 : ℝ) - a, ?_, ?_, d, hd, h.sub_const a⟩
  · have h1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_fst
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x - a) :=
      (contDiff_id.sub contDiff_const).contMDiff
    exact (h2.comp h1).contMDiffOn
  · ext z
    simp [vLine, sub_eq_zero]

/-- A straight path across the strip crosses every vertical line inside the strip
transversally. -/
theorem isTransverseAt_vLine_path (y : ℝ) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hmem : path y t ∈ vLine a) :
    IsTransverseAtB ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (vLine a) (path y) t := by
  have hta : t = a := by rw [← path_fst_coe y ht]; exact hmem
  refine ⟨univ, Filter.univ_mem, fun z => (z.1 : ℝ) - a, ?_, ?_, 1, one_ne_zero, ?_⟩
  · have h1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_fst
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x - a) :=
      (contDiff_id.sub contDiff_const).contMDiff
    exact (h2.comp h1).contMDiffOn
  · ext z
    simp [vLine, sub_eq_zero]
  · have h3 : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const _
    refine h3.congr_of_eventuallyEq ?_
    have hIoo : Ioo (0 : ℝ) 1 ∈ nhds t :=
      Ioo_mem_nhds (by rw [hta]; exact ha.1) (by rw [hta]; exact ha.2)
    filter_upwards [hIoo] with s hs
    show ((path y s).1 : ℝ) - a = s - a
    rw [path_fst_coe y ⟨hs.1.le, hs.2.le⟩]

/-- **Many cuts at once.**  Parallel arcs across the strip at constant heights, at distance at
least `1` from each other, are vertically transverse to all the vertical lines inside the strip
at once. -/
theorem isJointlyVerticallyTransverse_vLine_levelTangle {y h : Fin n → ℝ}
    (hy : Function.Injective y) (hh : ∀ i j, i ≠ j → 1 ≤ |h i - h j|)
    (σ : Fin n → Bool → ℤˣ) :
    (levelTangle y h h hy hh hh σ).IsJointlyVerticallyTransverse
      fun a : Ioo (0 : ℝ) 1 => vLine a := by
  refine ⟨0, n, fun i => i.elim0, levelBand y h h, σ, isTangleParam_levelBand hy hh hh _, rfl,
    fun a => ⟨fun i => i.elim0, ?_, ?_⟩⟩
  · intro j p hp hmem
    refine ⟨fun s _ => rfl, ?_, isTransverseAt_vLine_path (y j) a.2 hp.1 hmem⟩
    intro s _ s' _ hss
    show h j + (h j - h j) * p.1 + 1 / 4 * s < h j + (h j - h j) * p.1 + 1 / 4 * s'
    linarith
  · intro p hp q hq hpc hqc hpq
    obtain ⟨i, hi, hi'⟩ := (mem_bandSystemSet_levelBand _ _ _ _ p).1 hp
    obtain ⟨j, hj, hj'⟩ := (mem_bandSystemSet_levelBand _ _ _ _ q).1 hq
    have hpx : (p.1.1 : ℝ) = a := hpc
    have hqx : (q.1.1 : ℝ) = a := hqc
    have hij : i = j := by
      by_contra hne
      have h1 := hh i j hne
      rw [sub_self, zero_mul, add_zero] at hi' hj'
      rw [← hpq] at hj'
      have h2 := abs_le.1 hi'
      have h3 := abs_le.1 hj'
      have h4 : |h i - h j| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      linarith
    subst hij
    exact Prod.ext (Prod.ext (Subtype.ext (hpx.trans hqx.symm)) (hi.trans hj.symm)) hpq

end Bigon

end Skein
