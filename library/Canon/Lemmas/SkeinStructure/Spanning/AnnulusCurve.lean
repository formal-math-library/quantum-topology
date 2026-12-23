/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.ClosedBraid
import Canon.Lemmas.Skein.Fibred.CoreFamily

/-!
# Closed curves in the thickened annulus by coordinates

A closed curve of `(Circle × ℝ) × ℝ` is written through three functions: the number of turns
around the core, the coordinate across the annulus and the height.  Smooth families of such
functions give families of cores as soon as the velocities do not vanish and points with one
place across the annulus and one height differ in the number of turns by no integer.

## Main definitions and results

* `SkeinStructure.Spanning.annulusCurve x y h`: the curve.
* `SkeinStructure.Spanning.isCoreSystem_annulusCurve`,
  `SkeinStructure.Spanning.isCoreFamily_annulusCurve`: core systems and families of cores.
-/

open Set Function Real
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Skein Skein.Fibred

/-- The curve of the thickened annulus with `x` turns around the core, at the place `y` across
the annulus and at the height `h`. -/
def annulusCurve (x y h : ℝ → ℝ) (_ : Fin 1) (s : ℝ) : (Circle × ℝ) × ℝ :=
  ((Circle.exp (2 * π * x s), y s), h s)

/-- The curve with smooth coordinates is smooth, jointly in a parameter. -/
theorem contMDiff_annulusCurve {x y h : ℝ → ℝ → ℝ} (hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => x q.1 q.2)
    (hy : ContDiff ℝ ∞ fun q : ℝ × ℝ => y q.1 q.2) (hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 q.2)
    (i : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ => annulusCurve (x q.1) (y q.1) (h q.1) i q.2 :=
  ((contMDiff_circleExp.comp (contDiff_const.mul hx).contMDiff).prodMk hy.contMDiff).prodMk
    hh.contMDiff

/-- A curve given by smooth coordinates whose velocity vanishes nowhere, closed, and with no two
points in one place, is a core system. -/
theorem isCoreSystem_annulusCurve {x y h : ℝ → ℝ} {k : ℤ} (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hh : ContDiff ℝ ∞ h) (hxk : ∀ s, x (s + 1) = x s + k)
    (hyp : Periodic y 1) (hhp : Periodic h 1)
    (hv : ∀ s, deriv y s = 0 → deriv h s = 0 → deriv x s ≠ 0)
    (hinj : ∀ s s', y s = y s' → h s = h s' → (∃ n : ℤ, x s' = x s + n) →
      ∃ m : ℤ, s' = s + m) :
    IsCoreSystem (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (annulusCurve x y h) := by
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (annulusCurve x y h i) := fun _ =>
    ((contMDiff_circleExp.comp (contDiff_const.mul hx).contMDiff).prodMk hy.contMDiff).prodMk
      hh.contMDiff
  refine ⟨hc, fun i s => ?_, fun i s => ?_, fun i j s s' he => ⟨Subsingleton.elim i j, ?_⟩,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩
  · refine Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨k, ?_⟩) (hyp s)) (hhp s)
    rw [hxk]
    ring
  · let flat : (Circle × ℝ) × ℝ → ℂ × ℝ × ℝ := fun p => ((p.1.1 : ℂ), p.1.2, p.2)
    have hflat : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ × ℝ) ∞ flat :=
      (Homfly.ClosedBraidBand.contMDiff_circleCoe.comp
        (contMDiff_fst.comp contMDiff_fst)).prodMk_space
        ((contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd)
    have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasDerivAt f (deriv f s) s := fun hf =>
      ((hf.differentiable (by simp)) s).hasDerivAt
    have he : HasDerivAt (flat ∘ annulusCurve x y h i)
        ((((2 * π * deriv x s : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * π * x s : ℝ) : ℂ) * Complex.I), deriv y s, deriv h s) s := by
      have hexp : HasDerivAt (fun u => Complex.exp (((2 * π * x u : ℝ) : ℂ) * Complex.I))
          ((((2 * π * deriv x s : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * π * x s : ℝ) : ℂ) * Complex.I)) s := by
        simpa only [mul_comm] using
          (((hd hx).const_mul (2 * π)).ofReal_comp.mul_const Complex.I).cexp
      have he : flat ∘ annulusCurve x y h i =
          fun u => (Complex.exp (((2 * π * x u : ℝ) : ℂ) * Complex.I), y u, h u) := by
        funext u
        simp [flat, annulusCurve, Circle.coe_exp]
      rw [he]
      exact hexp.prodMk ((hd hy).prodMk (hd hh))
    have hcomp := mfderiv_comp s (hflat.mdifferentiableAt (by simp))
      ((hc i).mdifferentiableAt (x := s) (by simp))
    refine Injective.of_comp (f := mfderiv _ 𝓘(ℝ, ℂ × ℝ × ℝ) flat (annulusCurve x y h i s)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hcomp, mfderiv_eq_fderiv]
    show Injective (fderiv ℝ (flat ∘ annulusCurve x y h i) s)
    rw [he.hasFDerivAt.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun c hc0 => ?_
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_zero] at hc0
    refine hc0.resolve_right fun h0 => ?_
    obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ :=
      ⟨congrArg Prod.fst h0, congrArg (fun p => p.2.1) h0, congrArg (fun p => p.2.2) h0⟩
    refine hv s h2 h3 ?_
    simpa [pi_ne_zero, Complex.exp_ne_zero, Complex.I_ne_zero] using h1
  · simp only [annulusCurve, Prod.mk.injEq] at he
    obtain ⟨⟨hxe, hye⟩, hhe⟩ := he
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hxe
    refine hinj s s' hye hhe ⟨-n, ?_⟩
    push_cast
    nlinarith [pi_pos]

/-- Smooth families of coordinates give families of cores. -/
theorem isCoreFamily_annulusCurve {x y h : ℝ → ℝ → ℝ} {k : ℤ}
    (hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => x q.1 q.2)
    (hy : ContDiff ℝ ∞ fun q : ℝ × ℝ => y q.1 q.2)
    (hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 q.2)
    (hxk : ∀ u s, x u (s + 1) = x u s + k) (hyp : ∀ u, Periodic (y u) 1)
    (hhp : ∀ u, Periodic (h u) 1)
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (y u) s = 0 → deriv (h u) s = 0 → deriv (x u) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', y u s = y u s' → h u s = h u s' →
      (∃ n : ℤ, x u s' = x u s + n) → ∃ m : ℤ, s' = s + m) :
    IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun u => annulusCurve (x u) (y u) (h u) :=
  ⟨fun i => contMDiff_annulusCurve hx hy hh i, fun u hu =>
    isCoreSystem_annulusCurve (hx.comp (contDiff_const.prodMk contDiff_id))
      (hy.comp (contDiff_const.prodMk contDiff_id)) (hh.comp (contDiff_const.prodMk contDiff_id))
      (hxk u) (hyp u) (hhp u) (hv u hu) (hinj u hu)⟩

end SkeinStructure.Spanning
