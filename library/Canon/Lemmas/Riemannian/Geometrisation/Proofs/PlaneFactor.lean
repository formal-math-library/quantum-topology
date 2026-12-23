/-
A split simply connected three-manifold is a line times a plane.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Splitting
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.SmoothSplitting
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The complementary factor is a plane

If the distance of a simply connected Riemannian three-manifold splits off a real factor `b` and
the zero set of `b` is not compact, the manifold is a line times a plane, with `b` the first
coordinate (`LocalModels.exists_homeomorph_real_prod_complex`).  The zero set is a surface, as `b`
is smooth with gradient of length one, and it is simply connected as a factor.
-/

open Set Filter Bundle Metric Topology
open scoped ContDiff Manifold ENNReal

set_option maxSynthPendingDepth 3

namespace LocalModels

open Riemannian Riemannian.AdmitsCompleteMetricWithCurvatureIn

variable {Y : Type*} [MetricSpace Y]

/-- A space whose squared distance splits off a real factor is homeomorphic to the product. -/
theorem exists_homeomorph_real_prod {b : Y → ℝ} {P : Y → Y} (hbP : ∀ y, b (P y) = 0)
    (hP : ∀ y, b y = 0 → P y = y)
    (hsq : ∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (P x) (P y) ^ 2)
    (hsurj : ∀ y s, ∃ z, b z = s ∧ P z = P y) :
    ∃ Θ : Y ≃ₜ ℝ × {y | b y = 0}, ∀ y, (Θ y).1 = b y ∧ ((Θ y).2 : Y) = P y := by
  choose T hTb hTP using fun (q : ℝ × {y | b y = 0}) => hsurj q.2 q.1
  have hb : LipschitzWith 1 b := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_le_of_sq_le_sq (by nlinarith [hsq x y]) dist_nonneg
  have hPc : LipschitzWith 1 P := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1
      (by nlinarith [hsq x y])
  have hTc : LipschitzWith 2 T := LipschitzWith.of_dist_le_mul fun p q => by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [hsq, hTb, hTb, hTP, hTP, hP _ p.2.2, hP _ q.2.2, Prod.dist_eq, Subtype.dist_eq,
      ← sq_abs (p.1 - q.1), ← Real.dist_eq, NNReal.coe_ofNat, mul_pow]
    have h1 := pow_le_pow_left₀ dist_nonneg (le_max_left (dist p.1 q.1) (dist (p.2 : Y) q.2)) 2
    have h2 := pow_le_pow_left₀ dist_nonneg (le_max_right (dist p.1 q.1) (dist (p.2 : Y) q.2)) 2
    nlinarith
  refine ⟨{ toFun := fun y => (b y, ⟨P y, hbP y⟩)
            invFun := T
            left_inv := fun y => ?_
            right_inv := fun q => Prod.ext (hTb q) (Subtype.ext ((hTP q).trans (hP _ q.2.2)))
            continuous_toFun := hb.continuous.prodMk (hPc.continuous.subtype_mk _)
            continuous_invFun := hTc.continuous }, fun y => ⟨rfl, rfl⟩⟩
  rw [← dist_eq_zero, ← sq_eq_zero_iff, hsq, hTb, hTP, hP _ (hbP y)]
  simp

variable [ProperSpace Y] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : Y => TangentSpace 𝓘(ℝ, E) x))
  {b : Y → ℝ} {P : Y → Y}

/-- **The complementary factor is a plane.** -/
theorem exists_homeomorph_real_prod_complex [SimplyConnectedSpace Y]
    (hd : letI : RiemannianBundle (fun x : Y => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : Y, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    (hE : Module.finrank ℝ E = 3) (hbP : ∀ y, b (P y) = 0) (hP : ∀ y, b y = 0 → P y = y)
    (hsq : ∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (P x) (P y) ^ 2)
    (hsurj : ∀ y s, ∃ z, b z = s ∧ P z = P y) (hnc : ¬ IsCompact {y | b y = 0}) :
    ∃ Θ : Y ≃ₜ ℝ × ℂ, ∀ y, (Θ y).1 = b y := by
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_real_prod hbP hP hsq hsurj
  obtain ⟨H⟩ := ContractibleSpace.hequiv_unit ℝ
  have : SimplyConnectedSpace {y | b y = 0} :=
    (Θ.toHomotopyEquiv.trans ((H.prodCongr (.refl _)).trans
      (Homeomorph.punitProd _).toHomotopyEquiv)).symm.simplyConnectedSpace
  have hsm := contMDiff_of_splitting g hd hsq hsurj
  have : ProperSpace {y | b y = 0} :=
    properSpace_of_isClosed (isClosed_eq hsm.continuous continuous_const)
  have hN : Canon.HasPlaneCharts {y | b y = 0} := by
    intro n
    classical
    set e := chartAt E (n : Y)
    have he : e ∈ atlas E Y := chart_mem_atlas E _
    have hne : (n : Y) ∈ e.source := mem_chart_source E _
    obtain ⟨-, T, hT1, hT, -⟩ := parallel_of_splitting g hd hsq hsurj he (e.map_source hne)
    set f' := fderiv ℝ (b ∘ e.symm) (e n)
    have hf : HasStrictFDerivAt (b ∘ e.symm) f' (e n) :=
      ((contMDiffOn_iff_contDiffOn.1 (hsm.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas he)))).contDiffAt
          (e.open_target.mem_nhds (e.map_source hne))).hasStrictFDerivAt (by simp)
    have hrange : f'.range = ⊤ := LinearMap.range_eq_top.2 fun s => ⟨s • T, by
      show f' (s • T) = s
      rw [map_smul, ← hT, hT1, smul_eq_mul, mul_one]⟩
    have hker : Module.finrank ℝ f'.ker = Module.finrank ℝ ℂ := by
      have := LinearMap.finrank_range_add_finrank_ker (f' : E →ₗ[ℝ] ℝ)
      rw [show LinearMap.range (f' : E →ₗ[ℝ] ℝ) = ⊤ from hrange, finrank_top, Module.finrank_self,
        hE] at this
      rw [Complex.finrank_real_complex]
      omega
    let L : f'.ker ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq hker
    let ψ := e.trans (hf.implicitToOpenPartialHomeomorph (b ∘ e.symm) f' hrange)
    have hψ : ∀ z ∈ ψ.source, (ψ z).1 = b z := fun z hz => by
      show b (e.symm (e z)) = b z
      rw [e.left_inv hz.1]
    have hinv : ∀ w, (0, L.symm w) ∈ ψ.target → b (ψ.symm (0, L.symm w)) = 0 := fun w hw => by
      rw [← hψ _ (ψ.map_target hw), ψ.right_inv hw]
    let c : OpenPartialHomeomorph {y | b y = 0} ℂ :=
      { toFun := fun z => L (ψ z).2
        invFun := fun w =>
          if hw : (0, L.symm w) ∈ ψ.target then ⟨ψ.symm (0, L.symm w), hinv w hw⟩ else n
        source := Subtype.val ⁻¹' ψ.source
        target := (fun w => ((0 : ℝ), L.symm w)) ⁻¹' ψ.target
        map_source' := fun z hz => by
          show (0, L.symm (L (ψ z).2)) ∈ ψ.target
          rw [show ((0 : ℝ), L.symm (L (ψ z).2)) = ψ z from
            Prod.ext ((hψ _ hz).trans z.2).symm (L.symm_apply_apply _)]
          exact ψ.map_source hz
        map_target' := fun w hw => by
          show ((dite _ _ _ : {y | b y = 0}) : Y) ∈ ψ.source
          rw [dif_pos (show (0, L.symm w) ∈ ψ.target from hw)]
          exact ψ.map_target hw
        left_inv' := fun z hz => by
          have hz' : ((0 : ℝ), L.symm (L (ψ z).2)) = ψ z :=
            Prod.ext ((hψ _ hz).trans z.2).symm (L.symm_apply_apply _)
          rw [dif_pos (by rw [hz']; exact ψ.map_source hz)]
          exact Subtype.ext (by simp only [hz', ψ.left_inv hz])
        right_inv' := fun w hw => by
          rw [dif_pos (show (0, L.symm w) ∈ ψ.target from hw)]
          show L (ψ (ψ.symm (0, L.symm w))).2 = w
          rw [ψ.right_inv hw, L.apply_symm_apply]
        open_source := ψ.open_source.preimage continuous_subtype_val
        open_target := ψ.open_target.preimage (continuous_const.prodMk L.symm.continuous)
        continuousOn_toFun := L.continuous.comp_continuousOn (continuous_snd.comp_continuousOn
          (ψ.continuousOn.comp continuous_subtype_val.continuousOn fun z hz => hz))
        continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
          ((ψ.continuousOn_symm.comp (continuous_const.prodMk L.symm.continuous).continuousOn
            fun w hw => hw).congr fun w hw => by
            simp only [Function.comp_apply, dif_pos (show (0, L.symm w) ∈ ψ.target from hw)]) }
    exact ⟨c, hne, hf.mem_implicitToOpenPartialHomeomorph_source hrange⟩
  obtain ⟨h⟩ := hN.nonempty_homeomorph_complex fun hc => hnc (isCompact_iff_compactSpace.2 hc)
  exact ⟨Θ.trans ((Homeomorph.refl ℝ).prodCongr h.symm), fun y => (hΘ y).1⟩

end LocalModels
