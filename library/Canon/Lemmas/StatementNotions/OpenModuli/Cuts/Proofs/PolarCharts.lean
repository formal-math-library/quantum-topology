/-
Polar coordinates of the half-plane as local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.ThinStrip

/-!
# Polar coordinates as charts

Away from the boundary the direction and the norm of a point of the half-plane are a local
diffeomorphism to the plane; at a point of the boundary the direction, measured from there, and the
norm are one to the half-plane.

## Main results

* `StatementNotions.OpenModuli.isLocalDiffeomorphAt_polarShift`
* `StatementNotions.OpenModuli.isLocalDiffeomorphAt_polarHalf`
-/

open Set Topology Manifold HalfPlanePolar TopologicalSpace
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The direction and the distance from the half-circle of radius `3`. -/
def polarShift (x : EuclideanHalfSpace 2) : ℝ × ℝ := ((polar x.1).1, ‖x.1‖ - 3)

theorem contMDiffAt_polarShift {x : EuclideanHalfSpace 2} (hx : x.1 ≠ 0) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ polarShift x :=
  ((contDiffAt_polar x.2 hx).fst.prodMk
    ((contDiffAt_norm ℝ hx).sub contDiffAt_const)).contMDiffAt.comp x ((𝓡∂ 2).contMDiff x)

theorem point_polarShift (x : EuclideanHalfSpace 2) :
    point ((polarShift x).1, (polarShift x).2 + 3) = x.1 := by
  simp only [polarShift, sub_add_cancel]
  exact point_polar x.1

theorem isLocalDiffeomorphAt_polarShift {x : EuclideanHalfSpace 2} (hx : 0 < x.1 0) :
    IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ polarShift x := by
  let N : Opens (EuclideanHalfSpace 2) := ⟨{x | 0 < x.1 0},
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)⟩
  have hN : ∀ w : N, w.1.1 ≠ 0 := fun w h => (show 0 < w.1.1 0 from w.2).ne' (by rw [h]; rfl)
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ fun w : N => polarShift w.1 := fun w =>
    (contMDiffAt_polarShift (hN w)).comp w contMDiff_subtype_val.contMDiffAt
  have hr : range (fun w : N => polarShift w.1) = Ioo 0 1 ×ˢ Ioi (-3) := by
    ext p
    constructor
    · rintro ⟨w, rfl⟩
      have h1 := polar_fst_mem w.1.2
      have h2 : point (polar w.1.1) 0 ≠ 0 :=
        (point_polar w.1.1).symm ▸ (show 0 < w.1.1 0 from w.2).ne'
      refine ⟨⟨h1.1.lt_of_ne' fun h => h2 ?_, h1.2.lt_of_ne fun h => h2 ?_⟩, ?_⟩
      · simp [point, h]
      · simp [point, h]
      · show -3 < ‖w.1.1‖ - 3
        linarith [norm_pos_iff.2 (hN w)]
    · intro hp
      have h2 : 0 < p.2 + 3 := by linarith [show -3 < p.2 from hp.2]
      have h3 : 0 < point (p.1, p.2 + 3) 0 := mul_pos h2 (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos hp.1.1) (mul_lt_of_lt_one_right Real.pi_pos hp.1.2))
      refine ⟨⟨⟨point (p.1, p.2 + 3), h3.le⟩, h3⟩, ?_⟩
      have h4 := polar_point (Ioo_subset_Icc_self hp.1) h2
      exact Prod.ext (Prod.ext_iff.1 h4).1 (sub_eq_iff_eq_add.2 (Prod.ext_iff.1 h4).2)
  have h := (isLocalDiffeomorph_of_coordinates hf (hr ▸ isOpen_Ioo.prod isOpen_Ioi)
    (g := fun p => point (p.1, p.2 + 3)) (contDiff_point.comp (by fun_prop)).contMDiff.contMDiffOn
    fun w => point_polarShift w.1).1 ⟨x, hx⟩
  exact isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_subtype_val N ⟨x, hx⟩) h

variable {α : ℝ → ℝ}

/-- The point of the half-plane whose coordinates are the direction, changed by `α`, and the
distance from the half-circle of radius `3`. -/
def polarHalf (α : ℝ → ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm !₂[α (polarShift x).1, (polarShift x).2]

theorem val_polarHalf (hα : MapsTo α (Icc 0 1) (Icc 0 1)) (x : EuclideanHalfSpace 2) :
    (polarHalf α x).1 = !₂[α (polarShift x).1, (polarShift x).2] :=
  HalfSpace.val_symm (hα (polar_fst_mem x.2)).1

theorem isLocalDiffeomorphAt_polarHalf (hα : MapsTo α (Icc 0 1) (Icc 0 1)) (hs : ContDiff ℝ ∞ α)
    (hi : ∀ a, α (α a) = a) {x : EuclideanHalfSpace 2} (hx : x.1 ≠ 0)
    (h1 : α (polarShift x).1 < 1) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (polarHalf α) x := by
  have ho : IsOpen {x : EuclideanHalfSpace 2 | x.1 ≠ 0} :=
    isOpen_ne.preimage continuous_subtype_val
  have hc : ContinuousOn polarShift {x : EuclideanHalfSpace 2 | x.1 ≠ 0} := fun x hx =>
    (contMDiffAt_polarShift hx).continuousAt.continuousWithinAt
  let N : Opens (EuclideanHalfSpace 2) := ⟨{x | x.1 ≠ 0} ∩ {x | α (polarShift x).1 < 1},
    (hs.continuous.comp_continuousOn hc.fst).isOpen_inter_preimage ho isOpen_Iio⟩
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[α p.1, p.2] : EuclideanSpace ℝ (Fin 2)) :=
    (contDiff_piLp 2).2 <| Fin.forall_fin_two.2 ⟨hs.comp contDiff_fst, contDiff_snd⟩
  have hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun w : N => polarHalf α w.1 :=
    HalfSpace.contMDiff_symm_comp (h2.contMDiff.comp fun w =>
      (contMDiffAt_polarShift w.2.1).comp w contMDiff_subtype_val.contMDiffAt)
      fun w => (hα (polar_fst_mem w.1.2)).1
  have hr : range (fun w : N => polarHalf α w.1) = {y | y.1 0 < 1 ∧ -3 < y.1 1} := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      have h3 := norm_pos_iff.2 w.2.1
      show (polarHalf α w.1).1 0 < 1 ∧ -3 < (polarHalf α w.1).1 1
      rw [val_polarHalf hα]
      exact ⟨w.2.2, show -3 < ‖w.1.1‖ - 3 by linarith⟩
    · intro hy
      have h3 : 0 < y.1 1 + 3 := by linarith [hy.2]
      have h4 : α (y.1 0) ∈ Icc 0 1 := hα ⟨y.2, hy.1.le⟩
      have h5 := polar_point h4 h3
      have h6 : polarShift ⟨point (α (y.1 0), y.1 1 + 3), point_nonneg h4 h3.le⟩ =
          (α (y.1 0), y.1 1) :=
        Prod.ext (Prod.ext_iff.1 h5).1 (sub_eq_iff_eq_add.2 (Prod.ext_iff.1 h5).2)
      refine ⟨⟨⟨point (α (y.1 0), y.1 1 + 3), point_nonneg h4 h3.le⟩, ?_, ?_⟩, ?_⟩
      · exact norm_pos_iff.1 (h3.trans_eq (norm_point (p := (_, _)) h4 h3).symm)
      · rw [mem_ofPred_eq, h6, hi]
        exact hy.1
      · refine Subtype.ext ((val_polarHalf hα _).trans ?_)
        rw [h6, hi]
        ext i
        fin_cases i <;> rfl
  have h0 : Continuous fun y : EuclideanHalfSpace 2 => y.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  have h1' : Continuous fun y : EuclideanHalfSpace 2 => y.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
  have hg : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => point (α (y 0), y 1 + 3) := by
    refine contDiff_point.comp ((hs.comp ?_).prodMk (.add ?_ contDiff_const))
    · exact contDiff_piLp_apply 2
    · exact contDiff_piLp_apply 2
  have h := (isLocalDiffeomorph_of_coordinates hf
    (hr ▸ (isOpen_lt h0 continuous_const).and (isOpen_lt continuous_const h1'))
    (g := fun y => point (α (y.1 0), y.1 1 + 3)) (hg.contMDiff.comp (𝓡∂ 2).contMDiff).contMDiffOn
    fun w => by
      rw [val_polarHalf hα]
      exact (congrArg (fun a => point (a, _)) (hi _)).trans (point_polarShift w.1)).1 ⟨x, hx, h1⟩
  exact isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_subtype_val N ⟨x, hx, h1⟩) h

end StatementNotions.OpenModuli
