/-
Corner points of surfaces with corners.
-/
import Canon.Bordism.OpenClosed.Collared
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Corner points

A point of a surface with corners is a corner point exactly when every curve through it has zero
velocity there (`Manifold.isCornerPoint_iff_forall_curve`). So local diffeomorphisms preserve and
reflect corner points, and a point in the middle of a bicollar is never one.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold

variable {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W]

/-- The range of the quarter-plane model consists of the pairs of nonnegative coordinates. -/
theorem mem_range_quarterPlane {v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} :
    v ∈ range quarterPlane ↔ 0 ≤ v.1 0 ∧ 0 ≤ v.2 0 := by
  rw [ModelWithCorners.range_prod, mem_prod, range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- A vector of the line is zero when its coordinate is. -/
theorem eq_zero_of_apply_zero {v : EuclideanSpace ℝ (Fin 1)} (h : v 0 = 0) : v = 0 := by
  ext i
  rw [Subsingleton.elim i 0, h]
  rfl

variable [IsManifold quarterPlane ∞ W]

/-- Through a corner point, every curve passes with zero velocity, and this is characteristic of
corner points. -/
theorem isCornerPoint_iff_forall_curve (w : W) :
    IsCornerPoint w ↔ ∀ γ : ℝ → W, γ 0 = w → MDifferentiableAt 𝓘(ℝ, ℝ) quarterPlane γ 0 →
      mfderiv 𝓘(ℝ, ℝ) quarterPlane γ 0 = 0 := by
  constructor
  · intro hw γ hγ0 hγ
    subst hγ0
    set φ := extChartAt quarterPlane (γ 0) with hφdef
    set g : ℝ → (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := φ ∘ γ with hg
    have hrange : ∀ t, g t ∈ range quarterPlane := fun t => ⟨_, rfl⟩
    have hg0 : g 0 = 0 := hw
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
        g 0 :=
      (mdifferentiableAt_extChartAt (mem_chart_source _ _)).comp 0 hγ
    rw [mdifferentiableAt_iff_differentiableAt] at hd
    obtain ⟨L, hL⟩ : ∃ L, HasDerivAt g L 0 := ⟨_, hd.hasDerivAt⟩
    have h1 : HasDerivAt (fun t => (g t).1 0) (L.1 0) 0 :=
      (((EuclideanSpace.proj (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) _)).hasFDerivAt.comp_hasDerivAt
          0 hL :)
    have h2 : HasDerivAt (fun t => (g t).2 0) (L.2 0) 0 :=
      (((EuclideanSpace.proj (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) _)).hasFDerivAt.comp_hasDerivAt
          0 hL :)
    have e1 : L.1 0 = 0 := IsLocalMin.hasDerivAt_eq_zero
      (Eventually.of_forall fun t => by
        simpa [hg0] using (mem_range_quarterPlane.1 (hrange t)).1) h1
    have e2 : L.2 0 = 0 := IsLocalMin.hasDerivAt_eq_zero
      (Eventually.of_forall fun t => by
        simpa [hg0] using (mem_range_quarterPlane.1 (hrange t)).2) h2
    have hL0 : L = 0 := Prod.ext (eq_zero_of_apply_zero e1) (eq_zero_of_apply_zero e2)
    have hderiv : mfderiv 𝓘(ℝ, ℝ) quarterPlane γ 0 = fderiv ℝ g 0 := by
      simp only [mfderiv, writtenInExtChartAt, extChartAt_model_space_eq_id,
        PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, id_eq,
        modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      exact if_pos hγ
    rw [hderiv, hL.hasFDerivAt.fderiv, hL0]
    exact ContinuousLinearMap.ext fun t => by
      show t • (0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) = 0
      exact smul_zero t
  · intro h
    by_contra hw
    set φ := extChartAt quarterPlane w with hφdef
    set v := φ w with hv
    have hvr : 0 ≤ v.1 0 ∧ 0 ≤ v.2 0 := mem_range_quarterPlane.1 ⟨_, rfl⟩
    -- a direction in which the quarter plane goes on both ways
    obtain ⟨e, he, δ, hδ, hmem⟩ : ∃ e : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), e ≠ 0
        ∧ ∃ δ > (0 : ℝ),
        ∀ t : ℝ, |t| < δ → v + t • e ∈ range quarterPlane := by
      by_cases h1 : v.1 0 = 0
      · have h2 : 0 < v.2 0 := lt_of_le_of_ne hvr.2 fun h2 =>
          hw (Prod.ext (eq_zero_of_apply_zero h1) (eq_zero_of_apply_zero h2.symm))
        refine ⟨(0, EuclideanSpace.single 0 1), fun he => ?_, v.2 0, h2, fun t ht => ?_⟩
        · simpa using congrArg (fun u : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) => u.2
            0) he
        · refine mem_range_quarterPlane.2 ⟨by simp [h1], ?_⟩
          have := abs_lt.1 ht
          simp
          linarith
      · have h1' : 0 < v.1 0 := lt_of_le_of_ne hvr.1 (Ne.symm h1)
        refine ⟨(EuclideanSpace.single 0 1, 0), fun he => ?_, v.1 0, h1', fun t ht => ?_⟩
        · simpa using congrArg (fun u : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) => u.1
            0) he
        · refine mem_range_quarterPlane.2 ⟨?_, by simpa using hvr.2⟩
          have := abs_lt.1 ht
          simp
          linarith
    set g : ℝ → (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := fun t => v + t • e with hg
    have hgd : HasDerivAt g e 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
      rw [one_smul] at this
      exact this
    set γ : ℝ → W := φ.symm ∘ g with hγdef
    have hγ0 : γ 0 = w := by
      show φ.symm (g 0) = w
      rw [show g 0 = φ w by simp [hg, hv]]
      exact φ.left_inv (mem_extChartAt_source w)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ range quarterPlane :=
      eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ) fun t ht =>
        hmem t (abs_lt.2 ⟨ht.1, ht.2⟩)
    have hg0 : g 0 = v := by simp [hg]
    have hgc : ContinuousAt g 0 := hgd.continuousAt
    have htarget : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ φ.target := by
      have h1 : φ.target ∈ 𝓝[range quarterPlane] (g 0) := by
        rw [hg0]
        exact extChartAt_target_mem_nhdsWithin w
      exact (tendsto_nhdsWithin_iff.2 ⟨hgc, hev⟩).eventually_mem h1
    have hγc : MDifferentiableAt 𝓘(ℝ, ℝ) quarterPlane γ 0 := by
      have h1 : MDifferentiableWithinAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
          quarterPlane φ.symm φ.target (g 0) :=
        ((contMDiffOn_extChartAt_symm (n := ∞) w).mdifferentiableOn (by simp)) _
          (htarget.self_of_nhds)
      have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ
          (Fin 1))) g (g ⁻¹' φ.target) 0 :=
        (mdifferentiableAt_iff_differentiableAt.2 hgd.differentiableAt).mdifferentiableWithinAt
      exact (h1.comp 0 h2 subset_rfl).mdifferentiableAt htarget
    have hz := h γ hγ0 hγc
    have hcomp : φ ∘ γ =ᶠ[𝓝 0] g := htarget.mono fun t ht => φ.right_inv ht
    have hφd : MDifferentiableAt quarterPlane 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin
        1))) φ (γ 0) := by
      rw [hγ0]
      exact mdifferentiableAt_extChartAt (mem_chart_source _ _)
    have hchain : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) (φ ∘
        γ) 0) (1 : ℝ) =
        mfderiv quarterPlane 𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) φ (γ 0)
            (mfderiv 𝓘(ℝ, ℝ) quarterPlane γ 0 (1 : ℝ)) := by
      rw [mfderiv_comp 0 hφd hγc]
      rfl
    rw [hcomp.mfderiv_eq, mfderiv_eq_fderiv, hgd.hasFDerivAt.fderiv, hz] at hchain
    refine he ?_
    have he' : ((ContinuousLinearMap.toSpanSingleton ℝ e : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1)))) 1 = e := by simp
    exact he'.symm.trans (hchain.trans (map_zero _))

variable {W' : Type*} [TopologicalSpace W']
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W']
  [IsManifold quarterPlane ∞ W']

/-- A local diffeomorphism preserves and reflects corner points. -/
theorem _root_.IsLocalDiffeomorphAt.isCornerPoint_iff {f : W → W'} {w : W}
    (hf : IsLocalDiffeomorphAt quarterPlane quarterPlane ∞ f w) :
    IsCornerPoint (f w) ↔ IsCornerPoint w := by
  simp only [isCornerPoint_iff_forall_curve]
  constructor
  · intro h γ hγ0 hγ
    subst hγ0
    have hfd := hf.mdifferentiableAt (by simp)
    have h0 := h (f ∘ γ) rfl (hfd.comp 0 hγ)
    rw [mfderiv_comp 0 hfd hγ] at h0
    refine ContinuousLinearMap.ext fun t => ?_
    refine (hf.bijective_mfderiv (by simp)).1 ?_
    have h1 : mfderiv quarterPlane quarterPlane f (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) quarterPlane γ 0 t) = 0 := DFunLike.congr_fun h0 t
    exact h1.trans (map_zero (mfderiv quarterPlane quarterPlane f (γ 0))).symm
  · intro h γ hγ0 hγ
    obtain ⟨Φ, hwΦ, hΦ⟩ := hf
    have hfw : f w = Φ w := hΦ hwΦ
    have hsrc : γ 0 ∈ Φ.target := by
      rw [hγ0, hfw]
      exact Φ.map_source hwΦ
    have hinv : MDifferentiableAt quarterPlane quarterPlane Φ.symm (γ 0) :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hsrc)).mdifferentiableAt (by simp)
    have h0 := h (Φ.symm ∘ γ) (by
      show Φ.symm (γ 0) = w
      rw [hγ0, hfw]
      exact Φ.left_inv hwΦ) (hinv.comp 0 hγ)
    have hback : γ =ᶠ[𝓝 0] Φ ∘ (Φ.symm ∘ γ) :=
      (hγ.continuousAt.eventually_mem (Φ.open_target.mem_nhds hsrc)).mono fun t ht =>
        (Φ.right_inv ht).symm
    have hΦd : MDifferentiableAt quarterPlane quarterPlane Φ ((Φ.symm ∘ γ) 0) :=
      (Φ.contMDiffOn_toFun.contMDiffAt
        (Φ.open_source.mem_nhds (Φ.map_target hsrc))).mdifferentiableAt (by simp)
    rw [hback.mfderiv_eq, mfderiv_comp 0 hΦd (hinv.comp 0 hγ), h0]
    exact ContinuousLinearMap.comp_zero _

/-- The image of a point under a local diffeomorphism from a product with a line is not a corner
point. -/
theorem not_isCornerPoint_of_isLocalDiffeomorphAt {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 1) N] [IsManifold (𝓡∂ 1) ∞ N] {f : ℝ × N → W} {y : N}
    (hf : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) quarterPlane ∞ f (0, y)) :
    ¬ IsCornerPoint (f (0, y)) := by
  intro hc
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (fun t : ℝ => (t, y)) 0 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hfd := hf.mdifferentiableAt (by simp)
  have h0 := (isCornerPoint_iff_forall_curve _).1 hc (f ∘ fun t : ℝ => (t, y)) rfl
    (hfd.comp 0 hγ)
  rw [mfderiv_comp 0 hfd hγ, mfderiv_prod_left] at h0
  have h1 := congrArg (fun T => T (1 : ℝ)) h0
  have h2 := (hf.bijective_mfderiv (by simp)).1 (h1.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst h2)

end Manifold
