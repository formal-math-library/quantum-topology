/-
The boundary term of the integral of a partial derivative over a half-space.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# The boundary term on a half-space

`Manifold.setIntegral_halfSpace_fderiv_single_zero`: for a continuously differentiable function of
compact support on the closed half-space `{z | 0 ≤ z 0}` of `ℝ^(d+1)`, the integral over the open
half-space of the derivative in the normal direction is minus the integral of the function over
the wall.
-/

open Module MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Manifold

/-- The inclusion of `ℝ^d` in `ℝ^(d+1)` as the wall `{z | z 0 = 0}`, inserting a coordinate `0` in
front. -/
def wallInclusion (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (Fin.cons 0 fun i => y i)
      map_add' := fun a b => PiLp.ext fun i => by cases i using Fin.cases <;> simp
      map_smul' := fun c a => PiLp.ext fun i => by cases i using Fin.cases <;> simp }

@[simp]
theorem wallInclusion_apply_zero {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    wallInclusion d y 0 = 0 := rfl

@[simp]
theorem wallInclusion_apply_succ {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    wallInclusion d y i.succ = y i := rfl

/-- The wall inclusion takes the `i`-th coordinate vector to the `(i+1)`-st one. -/
theorem wallInclusion_single {d : ℕ} (i : Fin d) :
    wallInclusion d (EuclideanSpace.single i 1) = EuclideanSpace.single i.succ 1 :=
  PiLp.ext fun j => by cases j using Fin.cases <;> simp [Fin.succ_ne_zero, eq_comm (a := (0 : Fin (d + 1)))]

/-- The split of `ℝ^(d+1)` into the coordinate `0` and the wall. -/
def normalWallEquiv (d : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)))

/-- The split of `ℝ^(d+1)` puts `(t, y)` at height `t` over the point of the wall at `y`. -/
theorem normalWallEquiv_apply {d : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    normalWallEquiv d p = p.1 • EuclideanSpace.single (0 : Fin (d + 1)) 1 + wallInclusion d p.2 :=
  PiLp.ext fun i => by
    have h : normalWallEquiv d p i = (Fin.cons p.1 fun j => p.2 j : Fin (d + 1) → ℝ) i := by
      cases i using Fin.cases <;> rfl
    rw [h]
    cases i using Fin.cases <;> simp [Fin.succ_ne_zero]

/-- The split of `ℝ^(d+1)` preserves the volume. -/
theorem measurePreserving_normalWallEquiv (d : ℕ) :
    MeasurePreserving (normalWallEquiv d)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) volume :=
  (PiLp.volume_preserving_toLp (Fin (d + 1))).comp
    (((volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm _).comp
      ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin d))))

/-- **The boundary term.**  The integral over the open half-space of the normal derivative of a
continuously differentiable function of compact support on the closed half-space is minus the
integral of the function over the wall. -/
theorem setIntegral_halfSpace_fderiv_single_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : EuclideanSpace ℝ (Fin (d + 1)) → F}
    (hf : ContDiffOn ℝ 1 f {z | 0 ≤ z 0}) {C : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hC : IsCompact C) (h0 : ∀ z, 0 ≤ z 0 → z ∉ C → f z = 0) :
    ∫ z in {z : EuclideanSpace ℝ (Fin (d + 1)) | 0 < z 0},
      fderiv ℝ f z (EuclideanSpace.single 0 1) = -∫ y, f (wallInclusion d y) := by
  set e : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  set Hs : Set (EuclideanSpace ℝ (Fin (d + 1))) := {z | 0 ≤ z 0}
  set O : Set (EuclideanSpace ℝ (Fin (d + 1))) := {z | 0 < z 0}
  set π : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hO : IsOpen O := isOpen_lt continuous_const π.continuous
  have hHc : IsClosed Hs := isClosed_le continuous_const π.continuous
  have hOH : O ⊆ Hs := fun z hz => show (0 : ℝ) ≤ z 0 from le_of_lt hz
  have hnhds : ∀ z ∈ O, Hs ∈ 𝓝 z := fun z hz => mem_of_superset (hO.mem_nhds hz) hOH
  have hHu : UniqueDiffOn ℝ Hs := by
    refine uniqueDiffOn_convex ((convex_Ici (0 : ℝ)).linear_preimage π.toLinearMap) ⟨e, ?_⟩
    exact (hO.subset_interior_iff.2 hOH) (by simp [O, e])
  -- the normal derivative is integrable
  have hcd : ContinuousOn (fun z => fderivWithin ℝ f Hs z e) Hs :=
    (hf.continuousOn_fderivWithin hHu le_rfl).clm_apply continuousOn_const
  have hd0 : ∀ z ∈ Hs, z ∉ C → fderivWithin ℝ f Hs z e = 0 := fun z hz hzC => by
    have hev : f =ᶠ[𝓝[Hs] z] fun _ => (0 : F) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hC.isClosed.isOpen_compl.mem_nhds hzC)] with y hy hyC
      exact h0 y hy hyC
    rw [hev.fderivWithin_eq (h0 z hz hzC), fderivWithin_const_apply]
    rfl
  have hint : IntegrableOn (fun z => fderiv ℝ f z e) O volume := by
    have h2 : IntegrableOn (fun z => fderivWithin ℝ f Hs z e) Hs volume :=
      IntegrableOn.of_forall_sdiff_eq_zero
        ((hcd.mono inter_subset_right).integrableOn_compact (hC.inter_right hHc))
        hHc.measurableSet fun z hz => hd0 z hz.1 fun h => hz.2 ⟨h, hz.1⟩
    exact (h2.mono_set hOH).congr_fun
      (fun z hz => by simp only [fderivWithin_of_mem_nhds (hnhds z hz)]) hO.measurableSet
  -- the integral over each normal line
  have hline : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ t in Ioi (0 : ℝ), fderiv ℝ f (t • e + wallInclusion d y) e = -f (wallInclusion d y) := by
    intro y
    set c : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun t => t • e + wallInclusion d y
    have hc0 : ∀ t, c t 0 = t := fun t => by simp [c, e]
    have hcC : Continuous c := by fun_prop
    have hmaps : MapsTo c (Ici 0) Hs := fun t ht => show (0 : ℝ) ≤ c t 0 by rw [hc0]; exact ht
    obtain ⟨R, hR⟩ := (hC.image π.continuous).isBounded.subset_closedBall 0
    have hout : ∀ t, R < t → c t ∉ C := fun t ht hmem => by
      have h : dist (π (c t)) 0 ≤ R := hR ⟨_, hmem, rfl⟩
      rw [show π (c t) = t from hc0 t, dist_zero_right, Real.norm_eq_abs] at h
      exact (le_abs_self t).not_gt (h.trans_lt ht)
    have hder : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s => f (c s)) (fderiv ℝ f (c t) e) t := by
      intro t ht
      have hct : c t ∈ O := show (0 : ℝ) < c t 0 by rw [hc0]; exact ht
      have h1 : HasDerivAt c e t := by
        simpa [c] using ((hasDerivAt_id t).smul_const e).add_const (wallInclusion d y)
      exact ((hf.contDiffAt (hnhds _ hct)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h1
    have hline_int : IntegrableOn (fun t => fderiv ℝ f (c t) e) (Ioi 0) volume := by
      have h1 : IntegrableOn (fun t => fderivWithin ℝ f Hs (c t) e) (Ici 0) volume :=
        IntegrableOn.of_forall_sdiff_eq_zero
          (ContinuousOn.integrableOn_Icc (a := 0) (b := max R 0)
            ((hcd.comp hcC.continuousOn hmaps).mono Icc_subset_Ici_self))
          measurableSet_Ici fun t ht => by
            refine hd0 _ (hmaps ht.1) (hout t ?_)
            by_contra h
            exact ht.2 ⟨ht.1, le_max_of_le_left (not_lt.1 h)⟩
      exact (h1.mono_set Ioi_subset_Ici_self).congr_fun (fun t ht => by
        simp only [fderivWithin_of_mem_nhds (hnhds (c t) (show (0 : ℝ) < c t 0 by rw [hc0]; exact ht))])
        measurableSet_Ioi
    have hlim : Tendsto (fun t => f (c t)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max R 0)] with t ht
      exact (h0 _ (hmaps ((le_max_right R 0).trans ht.le))
        (hout t ((le_max_left R 0).trans_lt ht))).symm
    have hcont : ContinuousWithinAt (fun t => f (c t)) (Ici 0) 0 :=
      (hf.continuousOn.comp hcC.continuousOn hmaps) 0 self_mem_Ici
    rw [show (fun t => fderiv ℝ f (t • e + wallInclusion d y) e) = fun t => fderiv ℝ f (c t) e from rfl,
      integral_Ioi_of_hasDerivAt_of_tendsto hcont hder hline_int hlim, zero_sub]
    simp [c]
  -- Fubini
  have hpre : normalWallEquiv d ⁻¹' O = Ioi (0 : ℝ) ×ˢ univ := by
    ext p
    simp [O, normalWallEquiv_apply]
  have hswap : IntegrableOn (fun p => fderiv ℝ f (normalWallEquiv d p) e)
      (Ioi (0 : ℝ) ×ˢ univ) ((volume : Measure ℝ).prod volume) := by
    rw [← hpre]
    exact ((measurePreserving_normalWallEquiv d).integrableOn_comp_preimage
      (normalWallEquiv d).measurableEmbedding).2 hint
  rw [← (measurePreserving_normalWallEquiv d).setIntegral_preimage_emb
      (normalWallEquiv d).measurableEmbedding, hpre]
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hswap
  rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hswap, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simpa only [normalWallEquiv_apply] using hline y

end Manifold
