/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.SlabBand

/-!
# Paths in the boundary and the velocities of bands

A smooth path along which a function is constant does not set out with the velocity of a rectangle
in a direction in which this function has a nonzero derivative along the rectangle.

## Main results

* `Skein.mfderivWithin_ne_of_const`: the criterion.
* `Skein.SlabBand.mfderivWithin_slabBand_ne`: the bands across the slab `|x| ≤ 4` of `ℝ³` and the
  paths in the frontier of a region inside the slab.
* `Skein.HalfPlaneBand.mfderivWithin_ne`: bands over the half-plane `x ≥ 0` and the paths over its
  boundary line.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Skein

/-- **The velocity of a path on which a function is constant.** -/
theorem mfderivWithin_ne_of_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] {X : W → ℝ} {p : ℝ → W} {a : ℝ × ℝ → W} {R : Set (ℝ × ℝ)} {q v : ℝ × ℝ}
    (hX : MDifferentiableAt I 𝓘(ℝ, ℝ) X (a q)) (hp : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ p (Icc 0 1))
    (hp0 : p 0 = a q) (hpX : ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ), X (p u) = X (p 0))
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I a R q) {D : ℝ × ℝ →L[ℝ] ℝ}
    (hD : HasFDerivWithinAt (fun x => X (a x)) D R q) (hR : UniqueDiffWithinAt ℝ R q)
    (hv : D v ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) I p (Icc 0 1) 0 (1 : ℝ) ≠ mfderivWithin 𝓘(ℝ, ℝ × ℝ) I a R q v := by
  intro h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hXp : MDifferentiableAt I 𝓘(ℝ, ℝ) X (p 0) := hp0 ▸ hX
  let T : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) X (a q)
  let T' : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) X (p 0)
  let P : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) I p (Icc 0 1) 0
  let A : ℝ × ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ × ℝ) I a R q
  have hT : T' = T := by
    have : ∀ y, y = a q → (mfderiv I 𝓘(ℝ, ℝ) X y : E →L[ℝ] ℝ) = T := by
      rintro _ rfl
      rfl
    exact this _ hp0
  have h1 : HasFDerivWithinAt (fun u => X (p u)) (T'.comp P) (Icc 0 1) 0 :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hXp.hasMFDerivAt.comp_hasMFDerivWithinAt 0
      ((hp 0 h0).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
  have h2 : T'.comp P = 0 := (uniqueDiffOn_Icc_zero_one 0 h0).eq h1
    ((hasFDerivWithinAt_const (X (p 0)) 0 _).congr_of_eventuallyEq hpX rfl)
  have h3 : HasFDerivWithinAt (fun x => X (a x)) (T.comp A) R q :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (hX.hasMFDerivAt.comp_hasMFDerivWithinAt q ha.hasMFDerivWithinAt)
  have h4 : D v = T (A v) := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (hR.eq hD h3)
  have h5 : T' (P 1) = 0 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h2
  have h6 : P 1 = A v := h
  rw [h4, ← h6, ← hT, h5] at hv
  exact hv rfl

namespace SlabBand

/-- Let the region `N` lie in the slab `|x| ≤ 4` and contain the points of the slab which are close
to the planes `x = ±4` and at height between `-1` and `1`.  A smooth path in the frontier of `N`
does not set out with a velocity which points into the band around the graph of a smooth function.
-/
theorem mfderivWithin_slabBand_ne {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : N ⊆ slab)
    (hNs : ∀ x : EuclideanSpace ℝ (Fin 3), 3 < |x 0| → |x 0| < 4 → |x 2| < 1 → x ∈ N) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {q q' : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hend : q.1 = 0 ∨ q.1 = 1) (hne : q'.1 ≠ q.1) {p : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ p (Icc 0 1))
    (hpN : ∀ u ∈ Icc (0 : ℝ) 1, p u ∈ frontier N) (hpq : p 0 = slabBand f q) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p (Icc 0 1) 0 (1 : ℝ) ≠
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (slabBand f)
        (Icc 0 1 ×ˢ Icc (-1) 1) q (q' - q) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hq4 : |slabBand f q 0| = 4 := by
    rw [slabBand_apply_zero]
    rcases hend with h | h <;> rw [h] <;> norm_num
  -- near its beginning the path lies in the two planes
  have h4 : ∀ᶠ u in 𝓝[Icc 0 1] (0 : ℝ), |p u 0| = 4 := by
    have hc : ContinuousWithinAt p (Icc 0 1) 0 := hp.continuousOn 0 h0
    have h3 : (3 : ℝ) < |p 0 0| := by rw [hpq, hq4]; norm_num
    have h2 : |p 0 2| < 1 := by rw [hpq, slabBand_apply_two]; norm_num
    filter_upwards [((continuous_apply 0).abs.continuousAt.comp_continuousWithinAt
      hc).eventually_const_lt h3, ((continuous_apply 2).abs.continuousAt.comp_continuousWithinAt
      hc).eventually_lt_const h2, self_mem_nhdsWithin] with u h3 h2 hu
    have hu' := hpN u hu
    refine le_antisymm ?_ (not_lt.1 fun h => ?_)
    · have hcl : IsClosed slab := isClosed_le (continuous_apply 0).abs continuous_const
      exact closure_minimal hN hcl hu'.1
    · refine notMem_frontier_of_isOpen (U := {x : EuclideanSpace ℝ (Fin 3) | 3 < |x 0| ∧ |x 0| < 4 ∧
        |x 2| < 1}) ?_ (fun x hx => hNs x hx.1 hx.2.1 hx.2.2) ⟨h3, h, h2⟩ hu'
      exact (isOpen_lt continuous_const (continuous_apply 0).abs).inter
        ((isOpen_lt (continuous_apply 0).abs continuous_const).inter
          (isOpen_lt (continuous_apply 2).abs continuous_const))
  have hsq : ∀ x : ℝ, |x| = 4 → x ^ 2 = 16 := fun x hx => by
    rw [← sq_abs, hx]
    norm_num
  have hX : Differentiable ℝ fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable.pow 2
  have hfst : HasFDerivAt (fun x : ℝ × ℝ => 8 * x.1 - 4)
      ((8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul (8 : ℝ)).sub_const 4
  refine mfderivWithin_ne_of_const (hX _).mdifferentiableAt hp hpq
    (h4.mono fun u hu => (hsq _ hu).trans (hsq _ (by rw [hpq, hq4])).symm)
    ((contDiff_slabBand hf).contMDiff.mdifferentiable (by simp) q).mdifferentiableWithinAt
    ((hfst.pow 2).hasFDerivWithinAt.congr (fun x _ => by rw [slabBand_apply_zero])
      (by rw [slabBand_apply_zero])) (uniqueMDiffOn_rect q hq).uniqueDiffWithinAt ?_
  have hne' : 8 * q.1 - 4 ≠ 0 := by rcases hend with h | h <;> rw [h] <;> norm_num
  simpa using ⟨hne', sub_ne_zero.2 hne⟩

end SlabBand

namespace HalfPlaneBand

/-- Let the first coordinate function of a band over the half-plane `x ≥ 0` vanish on the ends of
the band, with a nonzero derivative along the band there.  Then a smooth path over the boundary line
does not set out with a velocity which points into the band. -/
theorem mfderivWithin_ne {x y z : ℝ × ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hz : ContDiff ℝ ∞ z) (h0 : ∀ p ∈ bandRect, 0 ≤ x p) {q q' : ℝ × ℝ} (hq : q ∈ bandRect)
    (hend : ∀ t ∈ Icc (-1 : ℝ) 1, x (q.1, t) = 0) {c : ℝ} (hc : c ≠ 0)
    (hd : HasDerivAt (fun u => x (u, q.2)) c q.1) {p : ℝ → EuclideanHalfSpace 2 × ℝ}
    (hp : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ p (Icc 0 1))
    (hpb : ∀ u ∈ Icc (0 : ℝ) 1, ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsBoundaryPoint (p u))
    (hpq : p 0 = band x y z q) (hne : q'.1 ≠ q.1) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p (Icc 0 1) 0 (1 : ℝ) ≠
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (band x y z) (Icc 0 1 ×ˢ Icc (-1) 1) q
        (q' - q) := by
  have hpx : ∀ u ∈ Icc (0 : ℝ) 1, (p u).1.val 0 = 0 := fun u hu => by
    have h1 : p u ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := hpb u hu
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h1
    have h2 : (𝓡∂ 2).IsBoundaryPoint (p u).1 := h1.1
    rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply,
      frontier_range_modelWithCornersEuclideanHalfSpace] at h2
    exact h2.symm
  have hval : ∀ r ∈ bandRect, (band x y z r).1.val 0 = x r := fun r hr => by
    rw [band, pt_val_zero, max_eq_left (h0 r hr)]
  have hX : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun r : EuclideanHalfSpace 2 × ℝ => r.1.val 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff.comp
      ((𝓡∂ 2).contMDiff.comp contMDiff_fst)
  obtain ⟨D, hD⟩ : ∃ D, HasFDerivAt x D q := ⟨_, (hx.differentiable (by simp) q).hasFDerivAt⟩
  refine mfderivWithin_ne_of_const (hX.mdifferentiableAt (by simp)) hp hpq
    (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu =>
      (hpx u hu).trans (hpx 0 ⟨le_rfl, zero_le_one⟩).symm)
    ((contMDiffOn_band hx.contDiffOn hy.contDiffOn hz.contDiffOn h0 q hq).mdifferentiableWithinAt
      (by simp))
    (hD.hasFDerivWithinAt.congr hval (hval q hq)) (uniqueMDiffOn_bandRect q hq).uniqueDiffWithinAt
        ?_
  have h1 : D (1, 0) = c := by
    have h : HasDerivAt (fun u : ℝ => ((u, q.2) : ℝ × ℝ)) (1, 0) q.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact (hD.comp_hasDerivAt q.1 h).unique hd
  have h2 : D (0, 1) = 0 := by
    have h : HasDerivAt (fun t : ℝ => ((q.1, t) : ℝ × ℝ)) (0, 1) q.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact (uniqueDiffOn_Icc (by norm_num) q.2 hq.2).eq_deriv _
        (hD.comp_hasDerivAt q.2 h).hasDerivWithinAt
      ((hasDerivWithinAt_const q.2 _ (0 : ℝ)).congr hend (hend _ hq.2))
  have h3 : D (q' - q) = (q'.1 - q.1) * c := by
    have h : q' - q = (q'.1 - q.1) • ((1, 0) : ℝ × ℝ) + (q'.2 - q.2) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [h, map_add, map_smul, map_smul, h1, h2]
    simp
  rw [h3]
  exact mul_ne_zero (sub_ne_zero.2 hne) hc

end HalfPlaneBand

end Skein
