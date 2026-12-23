/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.PathVelocity

/-!
# Bands between two intervals of the boundary plane of a half-space

Two bands in the thickened closed half-plane `EuclideanHalfSpace 2 × ℝ`: the flat half annulus,
which leaves the boundary plane at a right angle, and a band which touches the boundary plane in its
ends.

## Main definitions and results

* `Skein.HalfPlaneBand.boundaryInterval`, `Skein.HalfPlaneBand.halfSpacePoints`: horizontal
  intervals of the boundary plane, and two of them on one line.
* `Skein.HalfPlaneBand.halfAnnulusBand`: the flat half annulus between the two intervals;
  `Skein.HalfPlaneBand.mfderivWithin_halfAnnulusBand_ne`: no velocity which points into it is the
  velocity of a path in the boundary plane.
* `Skein.HalfPlaneBand.false_of_codirected_ends`: the ends of a flat immersed rectangle do not run
  along the boundary line in the same direction.
* `Skein.HalfPlaneBand.tangentBand`: the band which touches the boundary plane.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.HalfPlaneBand

/-- The interval of the boundary of the thickened closed half-plane `{x ≥ 0} × ℝ` on the line
`x = 0` at height `h`, centred at `y = c` and run through with velocity `d`: from `y = c - d`
to `y = c + d`. -/
def boundaryInterval (h c d t : ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (pt 0 (c + d * t), h)

/-- Two intervals of the boundary plane of the thickened closed half-plane: around `y = -7 / 8` and
`y = 7 / 8` on the line `x = 0` at height `0`, the second run through towards increasing `y` and the
first towards increasing `y` for `e = 1`, towards decreasing `y` for `e = -1`. -/
def halfSpacePoints (e : ℝ) : Fin 2 → ℝ → EuclideanHalfSpace 2 × ℝ :=
  fun i => boundaryInterval 0 ((![-7 / 8, 7 / 8] : Fin 2 → ℝ) i) ((![e / 4, 1 / 4] : Fin 2 → ℝ) i)

/-- The flat half annulus in the thickened closed half-plane: the points at height `0` over the
points of the half-plane `x ≥ 0` whose distance from the origin lies between `5 / 8` and
`9 / 8`. -/
def halfAnnulusBand : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  arcBand 1 fun _ => 0

theorem isBandSystem_halfAnnulusBand :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      fun _ : Fin 1 => halfAnnulusBand :=
  isBandSystem_arcBand one_pos contDiffOn_const

/-- The ends of the flat half annulus are the two intervals, the first one run through
backwards. -/
theorem halfAnnulusBand_ends (t : ℝ) : halfAnnulusBand (0, t) = halfSpacePoints 1 0 (-t) ∧
    halfAnnulusBand (1, t) = halfSpacePoints 1 1 t := by
  constructor <;> refine Prod.ext ?_ rfl
  · rw [halfAnnulusBand, arcBand_zero_fst]
    simp only [halfSpacePoints, Matrix.cons_val_zero, boundaryInterval, rho]
    congr 1
    ring
  · rw [halfAnnulusBand, arcBand_one_fst]
    simp only [halfSpacePoints, Matrix.cons_val_one, Matrix.cons_val_fin_one, boundaryInterval, rho]
    congr 1
    ring

/-- A smooth path in the boundary plane does not set out with a velocity which points into the flat
half annulus. -/
theorem mfderivWithin_halfAnnulusBand_ne {q q' : ℝ × ℝ} (hq : q ∈ bandRect)
    (hend : q.1 = 0 ∨ q.1 = 1) (hne : q'.1 ≠ q.1) {p : ℝ → EuclideanHalfSpace 2 × ℝ}
    (hp : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ p (Icc 0 1))
    (hpb : ∀ u ∈ Icc (0 : ℝ) 1, ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsBoundaryPoint (p u))
    (hpq : p 0 = halfAnnulusBand q) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p (Icc 0 1) 0 (1 : ℝ) ≠
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) halfAnnulusBand (Icc 0 1 ×ˢ Icc (-1) 1) q
        (q' - q) := by
  have hρ := (rho_pos hq.2.1).ne'
  obtain ⟨s, t⟩ := q
  refine mfderivWithin_ne (contDiff_arcX 1) (contDiff_arcY 1) contDiff_const
    (fun p hp => arcX_nonneg zero_le_one hp.1 hp.2.1) hq (fun t _ => ?_) ?_
    ((hasDerivAt_sin_pi 1 s).mul_const (rho t)) hp hpb hpq hne
  · rcases hend with h | h <;> simp only at h <;> subst h <;> simp [arcX]
  · rcases hend with h | h <;> simp only at h <;> subst h <;> simp [hρ, Real.pi_ne_zero]

/-- **The ends of a flat immersed rectangle run along the boundary line in opposite directions.** -/
theorem false_of_codirected_ends {a : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ a bandRect)
    (hinj : ∀ p ∈ bandRect, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) a bandRect p))
    (hflat : ∀ p ∈ bandRect, (a p).2 = 0) {y0 y1 d : ℝ} (hd : d ≠ 0)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, a (0, t) = boundaryInterval 0 y0 d t)
    (h1 : ∀ t ∈ Icc (-1 : ℝ) 1, a (1, t) = boundaryInterval 0 y1 d t) : False := by
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) 1 (fun p => (a p).1) bandRect :=
    (contMDiff_fst.comp_contMDiffOn ha).of_le (by simp)
  obtain ⟨p, hp, hni⟩ := exists_not_injective_mfderivWithin_of_codirected_ends hf hd
    (y0 := y0) (y1 := y1)
    (fun p hp e => by
      obtain ⟨s, t⟩ := p
      obtain rfl : s = 0 := e
      exact congrArg Prod.fst (h0 t hp.2))
    (fun p hp e => by
      obtain ⟨s, t⟩ := p
      obtain rfl : s = 1 := e
      exact congrArg Prod.fst (h1 t hp.2))
  refine hni fun v w hvw => hinj p hp ?_
  have hd1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => (a p).1) bandRect p
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => (a p).1) bandRect p) :=
    ((hf p hp).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hd2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p => (a p).2) bandRect p
      (0 : ℝ × ℝ →L[ℝ] ℝ) :=
    (hasMFDerivWithinAt_const (c := (0 : ℝ)) (s := bandRect) (x := p)
      (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hflat) (hflat p hp)
  show mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun q => ((a q).1, (a q).2))
    bandRect p v = mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
    (fun q => ((a q).1, (a q).2)) bandRect p w
  rw [(hd1.prodMk hd2).mfderivWithin (uniqueMDiffOn_bandRect p hp)]
  exact Prod.ext hvw rfl

/-- The distance from the boundary plane of `Skein.HalfPlaneBand.tangentBand`. -/
def tangentX (p : ℝ × ℝ) : ℝ := (p.1 * (1 - p.1)) ^ 2

/-- A band which leaves the boundary plane of the thickened half-plane tangentially, upwards, and
comes back to it tangentially. -/
def tangentBand : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  band tangentX (fun p => 1 / 4 * p.2) Prod.fst

/-- The two ends of `Skein.HalfPlaneBand.tangentBand`: intervals of the boundary plane at the
heights `0` and `1`. -/
def tangentPoints : Fin 2 → ℝ → EuclideanHalfSpace 2 × ℝ :=
  fun i => boundaryInterval ((![0, 1] : Fin 2 → ℝ) i) 0 ((![-1 / 4, 1 / 4] : Fin 2 → ℝ) i)

theorem isBandSystem_tangentBand :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      fun _ : Fin 1 => tangentBand := by
  have cX : ContDiff ℝ ∞ tangentX := by unfold tangentX; fun_prop
  have cY : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 / 4 * p.2 := by fun_prop
  have h0 : ∀ p ∈ bandRect, 0 ≤ tangentX p := fun p _ => sq_nonneg _
  refine isBandSystem_single (contMDiffOn_band cX.contDiffOn cY.contDiffOn contDiffOn_fst h0)
    (fun p hp => ?_) (fun p hp q hq h => ?_) (fun p hp => ?_)
  · refine injective_mfderivWithin_band hp (uniqueMDiffOn_bandRect p hp)
      (cX.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
      (hasFDerivAt_snd.const_mul (1 / 4)).hasFDerivWithinAt hasFDerivAt_fst.hasFDerivWithinAt h0
      fun v _ h2 h3 => Prod.ext h3 (by simpa using h2)
  · obtain ⟨-, h2, h3⟩ := (band_eq_iff (h0 p hp) (h0 q hq)).1 h
    exact Prod.ext h3 (by linarith)
  · rw [tangentBand, band_mem_boundary_iff, tangentX, sq_nonpos_iff, mul_eq_zero, sub_eq_zero,
      eq_comm (a := (1 : ℝ))]

theorem tangentBand_ends (t : ℝ) : tangentBand (0, t) = tangentPoints 0 (-t) ∧
    tangentBand (1, t) = tangentPoints 1 t := by
  constructor <;> simp [tangentBand, tangentPoints, boundaryInterval, band, tangentX, neg_div]

end Skein.HalfPlaneBand
