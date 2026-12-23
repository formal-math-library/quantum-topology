/-
Diffeomorphisms of cylinders over closed manifolds which keep the lower end below.
-/
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Diffeomorphisms of cylinders near the lower end

Let `Φ` be a diffeomorphism of `M × [0, 1]` onto `N × [0, 1]`, for closed manifolds `M` and `N`,
which carries `M × 0` onto `N × 0`.  Near the lower end it is a change of height along each fibre
`{x} × [0, 1]` followed by a path of diffeomorphisms from `M` to `N`.

## Main results

* `Manifold.exists_forall_strictMonoOn_height`: near the lower end the height of `Φ` increases
  along every fibre, at a positive speed.
* `Manifold.exists_isThinCollar`: there is a height `η` up to which the slices
  `y ↦ (Φ⁻¹ (y, u)).1` are bijective.
* `Manifold.IsThinCollar.sliceDiffeomorph`: these slices are diffeomorphisms, and they preserve
  orientation when `Φ` does (`Manifold.IsThinCollar.preserves_sliceDiffeomorph`).
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [TopologicalSpace W] {K : ModelWithCorners ℝ V W}
  {X : Type*} [TopologicalSpace X] [ChartedSpace W X]

/-! ### Maps into a cylinder -/

/-- A map into a cylinder given by a smooth map to the base and a smooth height with values in
the unit interval is smooth. -/
theorem contMDiff_prodMk_projIcc {n : ℕ∞ω} {f : X → M} {h : X → ℝ} (hf : ContMDiff K I n f)
    (hh : ContMDiff K 𝓘(ℝ) n h) (h01 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    ContMDiff K (I.prod (𝓡∂ 1)) n
      fun x => ((f x, projIcc 0 1 zero_le_one (h x)) : M × unitInterval) :=
  hf.prodMk (contMDiffOn_projIcc.comp_contMDiff hh h01)

/-- The height of a point of a cylinder, as a smooth real function. -/
theorem contMDiff_val_snd {n : ℕ∞ω} :
    ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) n fun p : M × unitInterval => (p.2 : ℝ) :=
  contMDiff_subtypeVal_Icc.comp contMDiff_snd

/-- Below the upper end the differential of the height is the coordinate of the interval. -/
theorem hasMFDerivAt_val_snd {p : M × unitInterval} (hp : (p.2 : ℝ) < 1) :
    HasMFDerivAt (I.prod (𝓡∂ 1)) 𝓘(ℝ) (fun q : M × unitInterval => (q.2 : ℝ)) p
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin 1)))) :=
  (hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 hp).comp p (hasMFDerivAt_snd p)

/-- The height coordinate of the velocity of a curve in a cylinder is the derivative of its
height. -/
theorem mfderiv_cylinder_snd_apply_zero {γ : ℝ → M × unitInterval} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (I.prod (𝓡∂ 1)) γ t) (ht : ((γ t).2 : ℝ) < 1) :
    (show E × EuclideanSpace ℝ (Fin 1) from mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1)) γ t (1 : ℝ)).2 0 =
      deriv (fun s => ((γ s).2 : ℝ)) t := by
  have h := ((hasMFDerivAt_val_snd (I := I) ht).comp t hγ.hasMFDerivAt).mfderiv
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  exact (congrArg (fun L => L (1 : ℝ)) h).symm

/-- The base coordinate of the velocity of a curve in a cylinder is the velocity of its
projection. -/
theorem mfderiv_cylinder_fst_apply {γ : ℝ → M × unitInterval} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (I.prod (𝓡∂ 1)) γ t) :
    (show E × EuclideanSpace ℝ (Fin 1) from mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1)) γ t (1 : ℝ)).1 =
      mfderiv 𝓘(ℝ) I (fun s => (γ s).1) t (1 : ℝ) :=
  (congrArg (fun L => L (1 : ℝ))
    ((hasMFDerivAt_fst (I := I) (I' := 𝓡∂ 1) (γ t)).comp t hγ.hasMFDerivAt).mfderiv).symm

/-- Two vectors of the line with the same coordinate are equal. -/
theorem euclideanSpaceOne_ext {v w : EuclideanSpace ℝ (Fin 1)} (h : v 0 = w 0) : v = w :=
  PiLp.ext fun i => by obtain rfl := Subsingleton.elim i 0; exact h

/-- A curve in a cylinder, below the upper end, is immersed at a parameter unless both the
projection and the height stand still there. -/
theorem mfderiv_ne_zero_of_cylinder {γ : ℝ → M × unitInterval} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (I.prod (𝓡∂ 1)) γ t) (ht : ((γ t).2 : ℝ) < 1)
    (h : mfderiv 𝓘(ℝ) I (fun s => (γ s).1) t (1 : ℝ) = 0 →
      deriv (fun s => ((γ s).2 : ℝ)) t = 0 → False) :
    mfderiv 𝓘(ℝ) (I.prod (𝓡∂ 1)) γ t ≠ 0 := fun h0 => h
  ((mfderiv_cylinder_fst_apply hγ).symm.trans (congrArg (fun L : ℝ →L[ℝ] E × EuclideanSpace ℝ (Fin 1) =>
    (L 1).1) h0))
  ((mfderiv_cylinder_snd_apply_zero hγ ht).symm.trans
    (congrArg (fun L : ℝ →L[ℝ] E × EuclideanSpace ℝ (Fin 1) => (L 1).2 0) h0))

/-! ### The height near the lower end -/

/-- The height of the image of the point of the fibre over `x` at height `τ`. -/
def cylinderHeight (Φ : M × unitInterval → N × unitInterval) (x : M) (τ : ℝ) : ℝ :=
  ((Φ (x, projIcc 0 1 zero_le_one τ)).2 : ℝ)

/-- The velocity of the fibre over `x` at an interior height, as a curve in the cylinder. -/
theorem hasMFDerivAt_fibre (x : M) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ L, HasMFDerivAt 𝓘(ℝ) (I.prod (𝓡∂ 1))
        (fun s => ((x, projIcc 0 1 zero_le_one s) : M × unitInterval)) τ L ∧
      (show E × EuclideanSpace ℝ (Fin 1) from L (1 : ℝ)) = (0, EuclideanSpace.single 0 1) := by
  have hd : MDifferentiableAt 𝓘(ℝ) (I.prod (𝓡∂ 1))
      (fun s => ((x, projIcc 0 1 zero_le_one s) : M × unitInterval)) τ :=
    (contMDiffAt_const.prodMk ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)
      ).contMDiffAt (Icc_mem_nhds hτ.1 hτ.2))).mdifferentiableAt (by simp)
  refine ⟨_, hd.hasMFDerivAt, Prod.ext ?_ (euclideanSpaceOne_ext ?_)⟩
  · refine (mfderiv_cylinder_fst_apply hd).trans ?_
    simp only [mfderiv_const]
    rfl
  · refine (mfderiv_cylinder_snd_apply_zero hd ?_).trans ?_
    · simpa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hτ)] using hτ.2
    · have h : (fun s => ((projIcc (0 : ℝ) 1 zero_le_one s : unitInterval) : ℝ)) =ᶠ[𝓝 τ] id := by
        filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with s hs
        simp [projIcc_of_mem zero_le_one hs]
      rw [h.deriv_eq]
      simp

variable (Φ : (M × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ (N × unitInterval))

/-- The differential of the height of `Φ` along the fibres is the derivative of the fibre
height. -/
theorem mfderiv_vertical_height {x : M} {u : unitInterval} (hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hΦu : ((Φ (x, u)).2 : ℝ) < 1) :
    (show F × EuclideanSpace ℝ (Fin 1) from mfderiv (I.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) Φ (x, u)
      ((0, EuclideanSpace.single 0 1) : E × EuclideanSpace ℝ (Fin 1))).2 0 =
      deriv (cylinderHeight Φ x) u := by
  obtain ⟨L, hL, hL1⟩ := hasMFDerivAt_fibre (I := I) x hu
  have hxu : ((x, projIcc 0 1 zero_le_one (u : ℝ)) : M × unitInterval) = (x, u) := by simp
  have hd : HasMFDerivAt (I.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) Φ
      ((x, projIcc 0 1 zero_le_one (u : ℝ)) : M × unitInterval)
      (mfderiv (I.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) Φ (x, projIcc 0 1 zero_le_one (u : ℝ))) :=
    (Φ.mdifferentiable (by simp) _).hasMFDerivAt
  have hc := hd.comp (u : ℝ) hL
  have h := mfderiv_cylinder_snd_apply_zero hc.mdifferentiableAt (by simpa [hxu] using hΦu)
  rw [hc.mfderiv] at h
  rw [← hxu, ← hL1]
  exact h

variable (hΦ : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0)

include hΦ in
/-- The inverse also keeps the lower end below. -/
theorem symm_snd_eq_zero_iff (q : N × unitInterval) : (Φ.symm q).2 = 0 ↔ q.2 = 0 := by
  rw [← hΦ, Diffeomorph.apply_symm_apply]

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

include hΦ in
/-- At the lower end the height of `Φ` starts with a positive speed along each fibre, near every
point of the base. -/
theorem exists_nhds_deriv_cylinderHeight_pos (x₀ : M) :
    ∃ s ∈ 𝓝 x₀, ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ x ∈ s, StrictMonoOn (cylinderHeight Φ x) (Icc 0 ε) ∧
      ∀ τ ∈ Ioo 0 ε, 0 < deriv (cylinderHeight Φ x) τ := by
  set U := interior (extChartAt I x₀).target with hU
  have hz₀ : extChartAt I x₀ x₀ ∈ U :=
    ModelWithCorners.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint
  set g : E × ℝ → ℝ := fun p => cylinderHeight Φ ((extChartAt I x₀).symm p.1) p.2 with hg
  have hS : UniqueDiffOn ℝ (U ×ˢ Icc (0 : ℝ) 1) :=
    isOpen_interior.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)
  have hgs : ContDiffOn ℝ ∞ g (U ×ˢ Icc (0 : ℝ) 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine (contMDiff_val_snd.comp Φ.contMDiff).comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
    · exact (contMDiffOn_extChartAt_symm x₀).comp contDiff_fst.contMDiff.contMDiffOn
        fun p hp => interior_subset (s := (extChartAt I x₀).target)
          (hp : p ∈ U ×ˢ Icc (0 : ℝ) 1).1
    · exact contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  set D : E × ℝ → ℝ := fun p => fderivWithin ℝ g (U ×ˢ Icc (0 : ℝ) 1) p (0, 1) with hD
  have hDc : ContinuousOn D (U ×ˢ Icc (0 : ℝ) 1) :=
    (hgs.continuousOn_fderivWithin hS (by simp)).clm_apply continuousOn_const
  have hline : ∀ z ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => g (z, s)) (D (z, τ)) (Icc 0 1) τ := fun z hz τ hτ => by
    have h := ((hgs (z, τ) ⟨hz, hτ⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    exact (h :).comp_hasDerivWithinAt_of_eq τ ((hasDerivWithinAt_const τ _ z).prodMk (hasDerivWithinAt_id τ _))
      (fun s hs => ⟨hz, hs⟩) rfl
  set z₀ := extChartAt I x₀ x₀
  have hgz : ∀ s, g (z₀, s) = cylinderHeight Φ x₀ s := fun s => by
    simp [hg, z₀]
  -- the speed at the centre is not zero
  have hne : D (z₀, 0) ≠ 0 := by
    intro h0
    set e : E × EuclideanSpace ℝ (Fin 1) :=
      (0, mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) 0 (1 : ℝ)) with he
    have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) 0 :=
      (uniqueDiffOn_Icc zero_lt_one _ hmem).uniqueMDiffWithinAt
    have hc : HasMFDerivWithinAt 𝓘(ℝ) (I.prod (𝓡∂ 1))
        (fun s => ((x₀, projIcc 0 1 zero_le_one s) : M × unitInterval)) (Icc (0 : ℝ) 1) 0
        ((0 : ℝ →L[ℝ] E).prod
          (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) 0)) :=
      (hasMFDerivWithinAt_const x₀ _ _).prodMk
        (((contMDiffOn_projIcc (n := ∞)) 0 hmem).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hp0 : ((x₀, projIcc 0 1 zero_le_one (0 : ℝ)) : M × unitInterval) = (x₀, 0) := by simp
    have hq : (Φ ((x₀, projIcc 0 1 zero_le_one (0 : ℝ)) : M × unitInterval)).2 = 0 := by
      rw [hp0, hΦ]
    have hd := (Φ.mdifferentiable (by simp) ((x₀, projIcc 0 1 zero_le_one (0 : ℝ)) :
      M × unitInterval)).hasMFDerivAt
    have hcomp := ((hasMFDerivAt_val_snd (I := J) (by rw [hq]; simp)).comp
      ((x₀, projIcc 0 1 zero_le_one (0 : ℝ)) : M × unitInterval) hd).comp_hasMFDerivWithinAt (0 : ℝ) hc
    have h1 := (hcomp.mfderivWithin hu).symm
    have h2 : fderivWithin ℝ (fun s => g (z₀, s)) (Icc 0 1) 0 1 = D (z₀, 0) :=
      (hline z₀ hz₀ 0 hmem).derivWithin (uniqueDiffOn_Icc zero_lt_one _ hmem)
    have hval : (show F × EuclideanSpace ℝ (Fin 1) from mfderiv (I.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) Φ
        (x₀, projIcc 0 1 zero_le_one (0 : ℝ)) e).2 = 0 := by
      refine euclideanSpaceOne_ext ?_
      have h3 := congrArg (fun L => L (1 : ℝ)) h1
      rw [mfderivWithin_eq_fderivWithin] at h3
      refine (h3.trans ?_).trans (show (0 : ℝ) = (0 : EuclideanSpace ℝ (Fin 1)) 0 from rfl)
      exact ((congrArg (fun f => fderivWithin ℝ f (Icc 0 1) 0 1) (funext hgz)).symm.trans
        h2).trans h0
    -- the inverse carries horizontal vectors at the lower end to horizontal ones
    set q := Φ ((x₀, projIcc 0 1 zero_le_one (0 : ℝ)) : M × unitInterval) with hqd
    set v := (show F × EuclideanSpace ℝ (Fin 1) from mfderiv (I.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) Φ
        (x₀, projIcc 0 1 zero_le_one (0 : ℝ)) e).1
    have hback : (show E × EuclideanSpace ℝ (Fin 1) from
        mfderiv (J.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) Φ.symm q ((v, 0) : F × EuclideanSpace ℝ (Fin 1))) =
          e := by
      have hh := (Φ.symm.mdifferentiable (by simp) q).hasMFDerivAt.comp _ hd
      have h4 := congrArg (fun L => L e) ((hh.congr_of_eventuallyEq (f₁ := id)
        (Eventually.of_forall fun z => (Φ.symm_apply_apply z).symm)).mfderiv.symm.trans mfderiv_id)
      refine Eq.trans (congrArg _ ?_) h4
      exact Prod.ext rfl hval.symm
    have hhor : (show E × EuclideanSpace ℝ (Fin 1) from
        mfderiv (J.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) Φ.symm q ((v, 0) : F × EuclideanSpace ℝ (Fin 1))).2
          = 0 := by
      have hin : HasMFDerivAt J (J.prod (𝓡∂ 1))
          (fun y : N => ((y, (0 : unitInterval)) : N × unitInterval)) q.1
          ((ContinuousLinearMap.id ℝ F).prod 0) :=
        (hasMFDerivAt_id q.1).prodMk (hasMFDerivAt_const (0 : unitInterval) q.1)
      have hq' : ((q.1, (0 : unitInterval)) : N × unitInterval) = q := Prod.ext rfl hq.symm
      have hcc := (hasMFDerivAt_snd (I := I) (I' := 𝓡∂ 1) _).comp q.1
        ((Φ.symm.mdifferentiable (by simp) ((q.1, (0 : unitInterval)) :
          N × unitInterval)).hasMFDerivAt.comp q.1 hin)
      have hz : (Prod.snd ∘ (Φ.symm : N × unitInterval → M × unitInterval) ∘
          fun y : N => ((y, (0 : unitInterval)) : N × unitInterval)) = fun _ => (0 : unitInterval) :=
        funext fun y => (symm_snd_eq_zero_iff Φ hΦ _).2 rfl
      rw [hz] at hcc
      have h5 := congrArg (fun L => L v) (hcc.mfderiv.symm.trans (mfderiv_const))
      rw [hq'] at h5
      exact h5
    rw [hback] at hhor
    have h6 := mfderiv_subtypeVal_Icc_one (projIcc (0 : ℝ) 1 zero_le_one 0)
    rw [← mfderivWithin_projIcc_one hmem] at h6
    exact zero_ne_one (α := ℝ) ((map_zero (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
      (projIcc (0 : ℝ) 1 zero_le_one 0))).symm.trans ((congrArg _ hhor.symm).trans h6))

  have hnonneg : 0 ≤ D (z₀, 0) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.1 (hline z₀ hz₀ 0 (left_mem_Icc.2 zero_le_one))
    have : (𝓝[Icc (0 : ℝ) 1 \ {0}] (0 : ℝ)).NeBot := by
      rw [Icc_sdiff_left]
      exact left_nhdsWithin_Ioc_neBot zero_lt_one
    refine ge_of_tendsto h (eventually_nhdsWithin_of_forall fun s hs => ?_)
    have h0 : g (z₀, 0) = 0 := by
      rw [hgz, cylinderHeight, show (Φ ((x₀, projIcc 0 1 zero_le_one (0 : ℝ)) : M × unitInterval)).2
        = 0 from (hΦ _).2 (projIcc_of_le_left zero_le_one le_rfl)]
      rfl
    rw [slope_def_field, h0, sub_zero, sub_zero]
    exact div_nonneg (by rw [hgz]; exact (Φ _).2.2.1) hs.1.1
  have hpos : ∀ᶠ p in 𝓝[U ×ˢ Icc (0 : ℝ) 1] (z₀, 0), 0 < D p :=
    (hDc _ ⟨hz₀, left_mem_Icc.2 zero_le_one⟩).eventually (lt_mem_nhds (lt_of_le_of_ne hnonneg hne.symm))
  obtain ⟨s, hs, b, hb, hsb⟩ : ∃ s ∈ 𝓝 z₀, ∃ b ∈ 𝓝 (0 : ℝ), ∀ p ∈ s ×ˢ b,
      p ∈ U ×ˢ Icc (0 : ℝ) 1 → 0 < D p := by
    rw [eventually_nhdsWithin_iff, nhds_prod_eq, eventually_iff, mem_prod_iff] at hpos
    obtain ⟨s, hs, b, hb, h⟩ := hpos
    exact ⟨s, hs, b, hb, fun p hp => h hp⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hb
  set ε := min (δ / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  refine ⟨(extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' (s ∩ U),
    inter_mem (extChartAt_source_mem_nhds x₀) ((continuousAt_extChartAt x₀).preimage_mem_nhds
      (inter_mem hs (isOpen_interior.mem_nhds hz₀))), ε, ⟨hε0, by linarith⟩, fun x hx => ?_⟩
  obtain ⟨hxs, hxz, hxU⟩ := hx
  have hgx : (fun τ => g (extChartAt I x₀ x, τ)) = cylinderHeight Φ x := funext fun τ => by
    simp only [hg, (extChartAt I x₀).left_inv hxs]
  have hderiv : ∀ τ ∈ Ioo 0 ε, 0 < deriv (cylinderHeight Φ x) τ := fun τ hτ => by
    have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, by linarith [hτ.2]⟩
    have h := (hline _ hxU τ hτ1).hasDerivAt (Icc_mem_nhds hτ.1 (by linarith [hτ.2]))
    rw [hgx] at h
    rw [h.deriv]
    refine hsb _ ⟨hxz, hball ?_⟩ ⟨hxU, hτ1⟩
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hτ.1]
    linarith [hτ.2, min_le_left (δ / 2) (1 / 2 : ℝ)]
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc 0 ε) ?_ (by rw [interior_Icc]; exact hderiv), hderiv⟩
  rw [← hgx]
  intro τ hτ
  exact ((hline _ hxU τ ⟨hτ.1, by linarith [hτ.2]⟩).continuousWithinAt).mono
    (Icc_subset_Icc_right (by linarith))

include hΦ in
/-- Near the lower end the height of `Φ` increases along every fibre, at a positive speed. -/
theorem exists_forall_strictMonoOn_height [CompactSpace M] :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ x, StrictMonoOn (cylinderHeight Φ x) (Icc 0 ε) ∧
      ∀ τ ∈ Ioo 0 ε, 0 < deriv (cylinderHeight Φ x) τ := by
  have key : ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ x ∈ (univ : Set M), StrictMonoOn (cylinderHeight Φ x) (Icc 0 ε) ∧
      ∀ τ ∈ Ioo 0 ε, 0 < deriv (cylinderHeight Φ x) τ := by
    refine isCompact_univ.induction_on (p := fun s => ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ x ∈ s,
      StrictMonoOn (cylinderHeight Φ x) (Icc 0 ε) ∧ ∀ τ ∈ Ioo 0 ε, 0 < deriv (cylinderHeight Φ x) τ)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun x hx => hx.elim⟩
      (fun s t hst ⟨ε, hε, h⟩ => ⟨ε, hε, fun x hx => h x (hst hx)⟩) ?_ fun x _ => ?_
    · rintro s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
      refine ⟨min ε ε', ⟨lt_min hε.1 hε'.1, (min_le_left _ _).trans_lt hε.2⟩, fun x hx => ?_⟩
      rcases hx with hx | hx
      · exact ⟨(h x hx).1.mono (Icc_subset_Icc_right (min_le_left _ _)), fun τ hτ =>
          (h x hx).2 τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩⟩
      · exact ⟨(h' x hx).1.mono (Icc_subset_Icc_right (min_le_right _ _)), fun τ hτ =>
          (h' x hx).2 τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩⟩
    · obtain ⟨s, hs, ε, hε, h⟩ := exists_nhds_deriv_cylinderHeight_pos Φ hΦ x
      exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, ε, hε, h⟩
  obtain ⟨ε, hε, h⟩ := key
  exact ⟨ε, hε, fun x => h x (mem_univ x)⟩

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- At the height of the preimage, the fibre through it reaches the given height. -/
theorem cylinderHeight_symm (y : N) (u : unitInterval) :
    cylinderHeight Φ (Φ.symm (y, u)).1 ((Φ.symm (y, u)).2 : ℝ) = u := by
  simp [cylinderHeight, projIcc_val]

/-- The pair `(ε, η)` bounds a thin collar of `Φ`: `Φ` keeps the lower end below and raises the
height along every fibre below `ε`, and below `η` the inverse of `Φ` stays below `ε`. -/
structure IsThinCollar (ε η : ℝ) : Prop where
  /-- The lower end goes to the lower end. -/
  bottom : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0
  /-- The collar is not empty. -/
  pos : 0 < η
  /-- The collar lies below the upper end. -/
  lt_one : ε < 1
  /-- The bound on the target lies below the upper end. -/
  eta_lt_one : η < 1
  /-- Below `η` the inverse stays below `ε`. -/
  symm_lt : ∀ (y : N) (u : unitInterval), (u : ℝ) ≤ η → ((Φ.symm (y, u)).2 : ℝ) < ε
  /-- The height increases along the fibres. -/
  mono : ∀ x, StrictMonoOn (cylinderHeight Φ x) (Icc 0 ε)
  /-- The height increases at a positive speed. -/
  deriv_pos : ∀ x, ∀ τ ∈ Ioo 0 ε, 0 < deriv (cylinderHeight Φ x) τ

include hΦ in
/-- A diffeomorphism of cylinders over closed manifolds which keeps the lower end below has a
thin collar. -/
theorem exists_isThinCollar [CompactSpace M] [CompactSpace N] :
    ∃ ε η, IsThinCollar Φ ε η := by
  obtain ⟨ε, hε, h⟩ := exists_forall_strictMonoOn_height Φ hΦ
  have hev : ∀ᶠ u in 𝓝 (0 : unitInterval), ∀ y ∈ (univ : Set N),
      ((Φ.symm (y, u)).2 : ℝ) < ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : Continuous fun z : unitInterval × N => ((Φ.symm (z.2, z.1)).2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp
        (Φ.symm.continuous.comp (continuous_snd.prodMk continuous_fst)))
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    show ((Φ.symm (y, (0 : unitInterval))).2 : ℝ) < ε
    rw [(symm_snd_eq_zero_iff Φ hΦ (y, (0 : unitInterval))).2 rfl]
    exact hε.1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h2 : min (δ / 2) (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
  refine ⟨ε, min (δ / 2) (1 / 2), hΦ, lt_min (by linarith) (by norm_num), hε.2, by linarith,
    fun y u hu => hball ?_ y (mem_univ y), fun x => (h x).1, fun x => (h x).2⟩
  rw [Subtype.dist_eq, Real.dist_eq, show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero,
    abs_of_nonneg u.2.1]
  linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]

/-- A segment of bijective linear maps carries an orientation to one orientation only. -/
theorem CarriesOrientation.of_segment {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {w : _root_.Orientation ℝ A (Fin (finrank ℝ A))}
    {w' : _root_.Orientation ℝ B (Fin (finrank ℝ B))} {L₀ L₁ : A →L[ℝ] B}
    (h : CarriesOrientation w w' L₀)
    (hbij : ∀ r ∈ Icc (0 : ℝ) 1, Function.Bijective ((1 - r) • L₀ + r • L₁)) :
    CarriesOrientation w w' L₁ := by
  have hc : Continuous fun r : ℝ => (1 - r) • L₀ + r • L₁ := by fun_prop
  set P : (_root_.Orientation ℝ B (Fin (finrank ℝ B))) → Set ℝ := fun v =>
    interior {r | CarriesOrientation w v ((1 - r) • L₀ + r • L₁)} with hP
  have hmem : ∀ v r, CarriesOrientation w v ((1 - r) • L₀ + r • L₁) → r ∈ P v := fun v r hr =>
    mem_interior_iff_mem_nhds.2 (hc.continuousAt.eventually (CarriesOrientation.eventually hr))
  by_contra h1
  obtain ⟨r, -, hr, hr'⟩ := isPreconnected_Icc (P w') (P (-w')) isOpen_interior isOpen_interior
    (fun r hr => (carriesOrientation_or_neg w w' (hbij r hr)).imp (hmem _ r) (hmem _ r))
    ⟨0, left_mem_Icc.2 zero_le_one, hmem _ 0 (by simpa using h)⟩
    ⟨1, right_mem_Icc.2 zero_le_one, hmem _ 1 (by
      rcases carriesOrientation_or_neg w w' (hbij 1 (right_mem_Icc.2 zero_le_one)) with h2 | h2
      · exact absurd (by simpa using h2) h1
      · exact h2)⟩
  exact CarriesOrientation.not_neg (interior_subset
    (s := {r | CarriesOrientation w w' ((1 - r) • L₀ + r • L₁)}) hr)
    (interior_subset (s := {r | CarriesOrientation w (-w') ((1 - r) • L₀ + r • L₁)}) hr')

namespace IsThinCollar

variable {Φ} {ε η : ℝ} (h : IsThinCollar Φ ε η)

include h

section Slices

omit [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The bound on the source is positive. -/
theorem eps_pos (x : M) : 0 < ε := by
  have := h.symm_lt (Φ (x, 0)).1 0 (by simpa using h.pos.le)
  exact lt_of_le_of_lt (Φ.symm ((Φ (x, 0)).1, 0)).2.2.1 this

/-- The inverse keeps points above the lower end above it. -/
theorem symm_pos (y : N) {u : unitInterval} (hu : 0 < (u : ℝ)) :
    0 < ((Φ.symm (y, u)).2 : ℝ) := by
  refine lt_of_le_of_ne (Φ.symm (y, u)).2.2.1 fun h0 => hu.ne' ?_
  have h1 := (symm_snd_eq_zero_iff Φ h.bottom (y, u)).1 (Subtype.ext h0.symm)
  simp [show u = 0 from h1]

/-- Below `η` the height of the inverse determines and is determined by the height, on each
fibre. -/
theorem symm_snd_lt_iff {y y' : N} {u u' : unitInterval} (hu : (u : ℝ) ≤ η) (hu' : (u' : ℝ) ≤ η)
    (hx : (Φ.symm (y, u)).1 = (Φ.symm (y', u')).1) :
    ((Φ.symm (y, u)).2 : ℝ) < (Φ.symm (y', u')).2 ↔ (u : ℝ) < u' := by
  have hlt := ((h.mono (Φ.symm (y, u)).1).lt_iff_lt ⟨(Φ.symm (y, u)).2.2.1, (h.symm_lt y u hu).le⟩
    ⟨(Φ.symm (y', u')).2.2.1, (h.symm_lt y' u' hu').le⟩)
  rw [cylinderHeight_symm, hx, cylinderHeight_symm] at hlt
  exact hlt.symm

/-- At each height up to `η` the slice of the inverse is injective. -/
theorem slice_injective {u : unitInterval} (hu : (u : ℝ) ≤ η) :
    Function.Injective fun y : N => (Φ.symm (y, u)).1 := fun y y' hyy => by
  have h1 : ((Φ.symm (y, u)).2 : ℝ) = (Φ.symm (y', u)).2 :=
    le_antisymm (not_lt.1 fun hlt => lt_irrefl _ ((h.symm_snd_lt_iff hu hu hyy.symm).1 hlt))
      (not_lt.1 fun hlt => lt_irrefl _ ((h.symm_snd_lt_iff hu hu hyy).1 hlt))
  exact congrArg Prod.fst (Φ.symm.injective
    (show Φ.symm (y, u) = Φ.symm (y', u) from Prod.ext hyy (Subtype.ext h1)))

/-- At each height up to `η` the slice of the inverse is surjective. -/
theorem slice_surjective {u : unitInterval} (hu : (u : ℝ) ≤ η) :
    Function.Surjective fun y : N => (Φ.symm (y, u)).1 := fun x => by
  have hε := h.eps_pos x
  have hc : Continuous (cylinderHeight Φ x) := continuous_subtype_val.comp
    (continuous_snd.comp (Φ.continuous.comp (continuous_const.prodMk continuous_projIcc)))
  have htop : η < cylinderHeight Φ x ε := by
    by_contra hle
    have h1 := h.symm_lt (Φ (x, projIcc 0 1 zero_le_one ε)).1
      (Φ (x, projIcc 0 1 zero_le_one ε)).2 (not_lt.1 hle)
    rw [Prod.mk.eta, Φ.symm_apply_apply, projIcc_of_mem zero_le_one ⟨hε.le, h.lt_one.le⟩] at h1
    exact lt_irrefl _ h1
  have hbot : cylinderHeight Φ x 0 = 0 := by
    rw [cylinderHeight, show (Φ ((x, projIcc 0 1 zero_le_one (0 : ℝ)) : M × unitInterval)).2 = 0 from
      (h.bottom _).2 (projIcc_of_le_left zero_le_one le_rfl)]
    rfl
  obtain ⟨τ, -, hτu⟩ := intermediate_value_Icc hε.le hc.continuousOn
    (show (u : ℝ) ∈ Icc (cylinderHeight Φ x 0) (cylinderHeight Φ x ε) from
      ⟨hbot.symm ▸ u.2.1, hu.trans htop.le⟩)
  refine ⟨(Φ (x, projIcc 0 1 zero_le_one τ)).1, ?_⟩
  have hp : Φ (x, projIcc 0 1 zero_le_one τ) =
      ((Φ (x, projIcc 0 1 zero_le_one τ)).1, u) := Prod.ext rfl (Subtype.ext hτu)
  show (Φ.symm _).1 = x
  rw [← hp, Φ.symm_apply_apply]

/-- The differential of the inverse, at a point of height in `(0, η]`, sends no vector to a
vertical one whose height, averaged with that of the vector, is zero. -/
theorem eq_zero_of_mfderiv_symm (y : N) {u : unitInterval} (hu0 : 0 < (u : ℝ)) (hu : (u : ℝ) ≤ η)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {v : F × EuclideanSpace ℝ (Fin 1)}
    (h1 : (show E × EuclideanSpace ℝ (Fin 1) from
      mfderiv (J.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) Φ.symm (y, u) v).1 = 0)
    (h2 : (1 - r) * (show E × EuclideanSpace ℝ (Fin 1) from
      mfderiv (J.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) Φ.symm (y, u) v).2 0 + r * v.2 0 = 0) :
    v = 0 := by
  set a : E × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (J.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) Φ.symm (y, u) v with ha
  set x := (Φ.symm (y, u)).1
  set τ := (Φ.symm (y, u)).2
  have hτ0 := h.symm_pos y hu0
  have hτε := h.symm_lt y u hu
  set T : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] F × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (I.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) Φ (x, τ) with hT
  have hinv : T a = v := by
    have hd := (Φ.mdifferentiable (by simp) (x, τ)).hasMFDerivAt.comp (y, u)
      (Φ.symm.mdifferentiable (by simp) (y, u)).hasMFDerivAt
    exact congrArg (fun L => L v) ((hd.congr_of_eventuallyEq (f₁ := id)
      (Eventually.of_forall fun z => (Φ.apply_symm_apply z).symm)).mfderiv.symm.trans mfderiv_id)
  have hav : a = a.2 0 • ((0, EuclideanSpace.single 0 1) : E × EuclideanSpace ℝ (Fin 1)) :=
    Prod.ext (h1.trans (smul_zero _).symm) (euclideanSpaceOne_ext (by simp))
  have hval : ((Φ (x, τ)).2 : ℝ) < 1 := by
    rw [show Φ (x, τ) = (y, u) from Φ.apply_symm_apply _]
    exact lt_of_le_of_lt hu h.eta_lt_one
  have hD := mfderiv_vertical_height Φ (x := x) (u := τ) ⟨hτ0, hτε.trans h.lt_one⟩ hval
  have hDpos := h.deriv_pos x (τ : ℝ) ⟨hτ0, hτε⟩
  have hw : v.2 0 = a.2 0 * deriv (cylinderHeight Φ x) τ := by
    rw [← hinv, ← hD]
    conv_lhs => rw [hav, map_smul]
    rfl
  have hc : a.2 0 = 0 := by
    have hsum : 0 < (1 - r) + r * deriv (cylinderHeight Φ x) τ := by
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0]; norm_num
      · exact add_pos_of_nonneg_of_pos (by linarith [hr.2]) (mul_pos h0 hDpos)
    have hmul : a.2 0 * ((1 - r) + r * deriv (cylinderHeight Φ x) τ) = 0 := by
      have h2' : (1 - r) * a.2 0 + r * v.2 0 = 0 := h2
      rw [hw] at h2'
      linarith
    exact (mul_eq_zero.1 hmul).resolve_right hsum.ne'
  rw [← hinv, hav, hc, zero_smul, map_zero]

omit h in
/-- The slice at height `u` is smooth. -/
theorem contMDiff_slice (Φ : (M × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ (N × unitInterval))
    (u : unitInterval) : ContMDiff J I ∞ fun y : N => (Φ.symm (y, u)).1 :=
  (contMDiff_fst.comp Φ.symm.contMDiff).comp (contMDiff_id.prodMk contMDiff_const)

omit h in
/-- The differential of a slice is the horizontal part of that of the inverse. -/
theorem mfderiv_slice_apply (Φ : (M × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ (N × unitInterval))
    (y : N) (u : unitInterval) (v : F) :
    mfderiv J I (fun z : N => (Φ.symm (z, u)).1) y v =
      (show E × EuclideanSpace ℝ (Fin 1) from
        mfderiv (J.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) Φ.symm (y, u)
          ((v, 0) : F × EuclideanSpace ℝ (Fin 1))).1 := by
  have hin : HasMFDerivAt J (J.prod (𝓡∂ 1)) (fun z : N => ((z, u) : N × unitInterval)) y
      ((ContinuousLinearMap.id ℝ F).prod 0) :=
    (hasMFDerivAt_id y).prodMk (hasMFDerivAt_const u y)
  exact congrArg (fun L => L v) ((hasMFDerivAt_fst (I := I) (I' := 𝓡∂ 1) _).comp y
    ((Φ.symm.mdifferentiable (by simp) (y, u)).hasMFDerivAt.comp y hin)).mfderiv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- At each height in `(0, η]` the slice has bijective differential. -/
theorem bijective_mfderiv_slice (y : N) {u : unitInterval} (hu0 : 0 < (u : ℝ))
    (hu : (u : ℝ) ≤ η) :
    Function.Bijective (mfderiv J I (fun z : N => (Φ.symm (z, u)).1) y) := by
  set B : F →L[ℝ] E := mfderiv J I (fun z : N => (Φ.symm (z, u)).1) y with hB
  have hinj : Function.Injective B := fun v w hvw => by
    have h0 : B (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have := h.eq_zero_of_mfderiv_symm y hu0 hu (right_mem_Icc.2 zero_le_one)
      (v := ((v - w, 0) : F × EuclideanSpace ℝ (Fin 1)))
      ((mfderiv_slice_apply Φ y u (v - w)).symm.trans h0) (by simp)
    exact sub_eq_zero.1 (congrArg Prod.fst this)
  have hdim : finrank ℝ F = finrank ℝ E := by
    have e := (show (F × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (E × EuclideanSpace ℝ (Fin 1)) from
      Φ.symm.mfderivToContinuousLinearEquiv (by simp) (y, u)).toLinearEquiv.finrank_eq
    rw [finrank_prod, finrank_prod] at e
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (B : F →ₗ[ℝ] E)) hdim).1 hinj⟩

end Slices

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [BoundarylessManifold J N]

/-- The slice at a height in `(0, η]`, as a diffeomorphism. -/
def sliceDiffeomorph (u : unitInterval) (hu0 : 0 < (u : ℝ)) (hu : (u : ℝ) ≤ η) :
    N ≃ₘ⟮J, I⟯ M :=
  IsLocalDiffeomorph.diffeomorphOfBijective (f := fun y : N => (Φ.symm (y, u)).1)
    (fun y => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun z => contMDiff_slice Φ u z) (h.bijective_mfderiv_slice y hu0 hu))
    ⟨h.slice_injective hu, h.slice_surjective hu⟩

omit [BoundarylessManifold I M] in
@[simp] theorem sliceDiffeomorph_apply {u : unitInterval} (hu0 : 0 < (u : ℝ)) (hu : (u : ℝ) ≤ η)
    (y : N) : h.sliceDiffeomorph u hu0 hu y = (Φ.symm (y, u)).1 := rfl

omit [BoundarylessManifold I M] in
/-- When `Φ` preserves the product orientations, so do the slices of its inverse. -/
theorem preserves_sliceDiffeomorph {o : Orientation I M} {o' : Orientation J N}
    (hpres : (o.prod (Orientation.icc 0 1)).Preserves (o'.prod (Orientation.icc 0 1)) Φ)
    {u : unitInterval} (hu0 : 0 < (u : ℝ)) (hu : (u : ℝ) ≤ η) :
    o'.Preserves o (h.sliceDiffeomorph u hu0 hu) := fun y => by
  set x := (Φ.symm (y, u)).1
  set τ := (Φ.symm (y, u)).2 with hτ
  have hG : (o'.prod (Orientation.icc 0 1)).PreservesAt (o.prod (Orientation.icc 0 1)) Φ.symm
      (y, u) := by
    have hid := (o.prod (Orientation.icc 0 1)).preservesAt_id (Φ.symm (y, u))
    rw [show (id : M × unitInterval → M × unitInterval) = Φ.symm ∘ Φ from
      (funext Φ.symm_apply_apply).symm] at hid
    simpa using Orientation.PreservesAt.of_comp_right (hpres (Φ.symm (y, u))) hid
      (Φ.symm.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _)
  set A : F × EuclideanSpace ℝ (Fin 1) →L[ℝ] E × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (J.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) Φ.symm (y, u) with hA
  set B : F →L[ℝ] E := mfderiv J I (fun z : N => (Φ.symm (z, u)).1) y with hB
  set w : _root_.Orientation ℝ (F × EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (F × EuclideanSpace ℝ (Fin 1)))) :=
    (o'.prod (Orientation.icc 0 1)).toFun (y, u) with hw
  set w' : _root_.Orientation ℝ (E × EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (E × EuclideanSpace ℝ (Fin 1)))) :=
    (o.prod (Orientation.icc 0 1)).toFun (x, u) with hw'
  have hline : ∀ v : unitInterval, (v : ℝ) < 1 →
      (Orientation.icc 0 1).toFun v = Orientation.line := fun v hv => if_pos hv
  have hxw : ((o.prod (Orientation.icc 0 1)).toFun (Φ.symm (y, u)) :
      _root_.Orientation ℝ (E × EuclideanSpace ℝ (Fin 1))
        (Fin (finrank ℝ (E × EuclideanSpace ℝ (Fin 1))))) = w' := by
    have hτ1 : ((Φ.symm (y, u)).2 : ℝ) < 1 := (h.symm_lt y u hu).trans h.lt_one
    simp only [hw', Orientation.prod, hline _ hτ1, hline u (lt_of_le_of_lt hu h.eta_lt_one)]
    rfl
  have h0 : CarriesOrientation w w' A := hxw ▸ hG
  have hdim : finrank ℝ (F × EuclideanSpace ℝ (Fin 1)) =
      finrank ℝ (E × EuclideanSpace ℝ (Fin 1)) :=
    (show (F × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (E × EuclideanSpace ℝ (Fin 1)) from
      Φ.symm.mfderivToContinuousLinearEquiv (by simp) (y, u)).toLinearEquiv.finrank_eq
  have hbij : ∀ L : F × EuclideanSpace ℝ (Fin 1) →L[ℝ] E × EuclideanSpace ℝ (Fin 1),
      (∀ v, L v = 0 → v = 0) → Function.Bijective L := fun L hL => by
    have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 hL
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : F × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] E × EuclideanSpace ℝ (Fin 1))) hdim).1 hinj⟩
  set A' := ((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin 1))).comp A).prod
    (ContinuousLinearMap.snd ℝ F (EuclideanSpace ℝ (Fin 1))) with hA'
  have h1 : CarriesOrientation w w' A' := by
    refine h0.of_segment fun r hr => hbij _ fun v hv => ?_
    have hv1 : (1 - r) • (A v).1 + r • (A v).1 = 0 := congrArg Prod.fst hv
    have hv2 : (1 - r) * (A v).2 0 + r * v.2 0 = 0 :=
      congrArg (fun z : E × EuclideanSpace ℝ (Fin 1) => z.2 0) hv
    rw [← add_smul, sub_add_cancel, one_smul] at hv1
    exact h.eq_zero_of_mfderiv_symm y hu0 hu hr hv1 hv2
  have h2 : CarriesOrientation w w'
      (B.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) := by
    refine h1.of_segment fun r hr => hbij _ fun v hv => ?_
    have hv2 : (1 - r) • v.2 + r • v.2 = 0 := congrArg Prod.snd hv
    rw [← add_smul, sub_add_cancel, one_smul] at hv2
    have hv1 : (1 - r) • (A v).1 + r • B v.1 = 0 := congrArg Prod.fst hv
    rw [show (A v).1 = B v.1 by
      rw [hB]
      refine Eq.trans ?_ (mfderiv_slice_apply Φ y u v.1).symm
      rw [← hv2]
      rfl, ← add_smul, sub_add_cancel, one_smul] at hv1
    exact Prod.ext ((h.bijective_mfderiv_slice y hu0 hu).1 (hv1.trans (map_zero B).symm)) hv2
  have hd : MDifferentiableAt J I (fun z : N => (Φ.symm (z, u)).1) y :=
    (contMDiff_slice Φ u).mdifferentiable (by simp) y
  have hmap : (o'.prod (Orientation.icc 0 1)).PreservesAt (o.prod (Orientation.icc 0 1))
      (Prod.map (fun z : N => (Φ.symm (z, u)).1) (id : unitInterval → unitInterval)) (y, u) := by
    obtain ⟨L, hL, hLo⟩ := h2
    refine ⟨L, fun v => ?_, hLo⟩
    rw [mfderiv_prodMap hd mdifferentiableAt_id, mfderiv_id]
    exact hL v
  exact hmap.fst_of_prodMap (Orientation.preservesAt_id _ _)
    (h.bijective_mfderiv_slice y hu0 hu) hd mdifferentiableAt_id

end IsThinCollar

end Manifold
