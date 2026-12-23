/-
The extension by continuity of first order operators on 1-forms over a cobordism.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.TopologicalTheories.Excision.SobolevLimits
import Canon.Lemmas.TopologicalTheories.Excision.WeightedSections
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance

/-!
# Operators on forms of class `C¹`

The linearised operator of a cobordism is given by a formula on smooth 1-forms and is extended by
continuity to 1-forms of class `C¹`.  Without a perturbation the formula holds for all of these.

## Main results

* `FarTopology.Excision.extendForms_eq_self`: an operator that is continuous in `C¹` is its
  extension.
* `FarTopology.Excision.tendsto_operator`: the divergence and the self-dual curl are continuous.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FarTopology.Excision

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} {P : BifoldBundle A}
  {D : FrameOneForm A → FrameZeroForm A × FrameTwoForm A} {u : FrameOneForm A}

/-- The 1-forms `φ n` tend to `u` with their first derivatives, uniformly on compact parts. -/
def TendsToC1 (φ : ℕ → FrameOneForm A) (u : FrameOneForm A) : Prop :=
  ∀ i, ∀ C ⊆ A.domain i, IsCompact C → TendstoUniformlyOn (fun n => φ n i) (u i) atTop C ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (φ n i)) (fderiv ℝ (u i)) atTop C

/-- The 1-form `u` is the limit of smooth 1-forms with their first derivatives. -/
def IsC1 (P : BifoldBundle A) (u : FrameOneForm A) : Prop :=
  ∃ φ : ℕ → FrameOneForm A, (∀ n, P.IsOneForm (φ n)) ∧ TendsToC1 φ u

/-- Smooth 1-forms are such limits. -/
theorem IsC1.of_isOneForm (hu : P.IsOneForm u) : IsC1 P u :=
  ⟨fun _ => u, fun _ => hu, fun _ _ _ _ =>
    ⟨fun _ hs => .of_forall fun _ _ _ => refl_mem_uniformity hs,
      fun _ hs => .of_forall fun _ _ _ => refl_mem_uniformity hs⟩⟩

/-- The 1-forms in the weighted Sobolev spaces are such limits. -/
theorem isC1_of_mem_weightedForms {M M' : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {S : Set M} {S' : Set M'}
    {A₃ : BifoldAtlas 3 (𝓡 3) M S} {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃ : BifoldMetric A₃}
    {g₃' : BifoldMetric A₃'} {collar : ℝ × M → W} {collar' : ℝ × M' → W}
    {e : CylindricalEnd g g₃ collar (Iio (-1))} {e' : CylindricalEnd g g₃' collar' (Ioi 1)} {ε : ℝ}
    (hu : u ∈ weightedForms e e' P ε) : IsC1 P u := by
  obtain ⟨φ, hφ, h⟩ := hu
  exact ⟨φ, fun n => (hφ n).1, fun i C hC hc => SobolevLimits.tendstoUniformlyOn (A.isOpen_domain i)
    (fun n => contDiffOn_of_isOneForm (hφ n).1 i) (fun z _ => h.1 i z) (h.2.1 i) hC hc⟩

/-- The operator is given by its formula on smooth 1-forms. -/
theorem extendForms_of_isOneForm (hu : P.IsOneForm u) : extendForms P D u = D u :=
  if_pos hu

/-- Pairs with the same values are equal. -/
theorem ext_valueAt {v v' : FrameZeroForm A × FrameTwoForm A}
    (h : ∀ i z, valueAt v i z = valueAt v' i z) : v = v' :=
  Prod.ext (funext fun i => funext fun z => congrArg Prod.fst (h i z))
    (funext fun i => funext fun z => congrArg Prod.snd (h i z))

/-- A smooth 1-form has its image as a limit of images. -/
theorem isLimitImage_of_isOneForm (hu : P.IsOneForm u) : IsLimitImage P D u (D u) :=
  ⟨fun _ => u, fun _ => hu, fun _ _ _ _ =>
    ⟨fun _ hs => .of_forall fun _ _ _ => refl_mem_uniformity hs,
      fun _ hs => .of_forall fun _ _ _ => refl_mem_uniformity hs⟩, fun _ _ => tendsto_const_nhds⟩

/-- The extension takes the only limit of the images. -/
theorem extendForms_eq {v : FrameZeroForm A × FrameTwoForm A} (h : IsLimitImage P D u v)
    (hu : ∀ v', IsLimitImage P D u v' → v' = v) : extendForms P D u = v := by
  by_cases hs : P.IsOneForm u
  · rw [extendForms_of_isOneForm hs]
    exact hu _ (isLimitImage_of_isOneForm hs)
  · rw [extendForms, if_neg hs, dif_pos ⟨v, h, hu⟩]
    exact hu _ (Exists.choose_spec (⟨v, h, hu⟩ : ∃! v, IsLimitImage P D u v)).1

/-- An operator that is continuous in `C¹` is its extension. -/
theorem extendForms_eq_self
    (hD : ∀ φ : ℕ → FrameOneForm A, (∀ n, P.IsOneForm (φ n)) → TendsToC1 φ u →
      ∀ i z, Tendsto (fun n => valueAt (D (φ n)) i z) atTop (𝓝 (valueAt (D u) i z)))
    (hu : IsC1 P u) : extendForms P D u = D u := by
  obtain ⟨φ, hφ, h⟩ := hu
  exact extendForms_eq ⟨φ, hφ, h, hD φ hφ h⟩ fun _ ⟨ψ, hψ, hc, hv⟩ =>
    ext_valueAt fun i z => tendsto_nhds_unique (hv i z) (hD ψ hψ hc i z)

section Limits

variable {φ : ℕ → FrameOneForm A} (hφ : ∀ n, P.IsOneForm (φ n)) (h : TendsToC1 φ u) {i : A.Index}
  {z : Coord 4} (hz : z ∈ A.domain i)
include h hz

/-- The forms converge at a point. -/
theorem TendsToC1.tendsto : Tendsto (fun n => φ n i z) atTop (𝓝 (u i z)) :=
  (h i {z} (singleton_subset_iff.2 hz) isCompact_singleton).1.tendsto_at rfl

/-- So do their derivatives. -/
theorem TendsToC1.tendsto_fderiv :
    Tendsto (fun n => fderiv ℝ (φ n i) z) atTop (𝓝 (fderiv ℝ (u i) z)) :=
  (h i {z} (singleton_subset_iff.2 hz) isCompact_singleton).2.tendsto_at rfl

/-- So do their derivatives along a vector. -/
theorem TendsToC1.tendsto_fderiv_apply (v : Coord 4) :
    Tendsto (fun n => fderiv ℝ (φ n i) z v) atTop (𝓝 (fderiv ℝ (u i) z v)) :=
  ((ContinuousLinearMap.apply ℝ (Fin 4 → End3) v).continuous.tendsto _).comp (h.tendsto_fderiv hz)

include hφ in
/-- The limit is differentiable. -/
theorem TendsToC1.differentiableAt : DifferentiableAt ℝ (u i) z := by
  have hl : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (φ n i)) (fderiv ℝ (u i)) atTop
      (A.domain i) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (A.isOpen_domain i)).2 fun C hC hc =>
      (h i C hC hc).2
  exact (hasFDerivAt_of_tendstoLocallyUniformlyOn (A.isOpen_domain i) hl
    (fun n x hx => (((contDiffOn_pi.2 fun μ => (hφ n).1 i μ).contDiffAt
      ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
    (fun x hx => h.tendsto hx) hz).differentiableAt

end Limits

/-- Limits of smooth 1-forms with their first derivatives are differentiable. -/
theorem IsC1.differentiableAt (hu : IsC1 P u) (i : A.Index) (z : Coord 4) (hz : z ∈ A.domain i) :
    DifferentiableAt ℝ (u i) z :=
  have ⟨_, hφ, h⟩ := hu
  h.differentiableAt hφ hz

/-- The raising of an index, as a linear map on the components at a point. -/
def raising (g : BifoldMetric A) (i : A.Index) (μ : Fin 4) (x : Coord 4) :
    (Fin 4 → End3) →L[ℝ] End3 :=
  Real.sqrt (g.gram i x).det •
    ∑ ν, (g.gram i x)⁻¹ μ ν • (ContinuousLinearMap.proj ν : (Fin 4 → End3) →L[ℝ] End3)

theorem raised_eq (b : FrameOneForm A) (i : A.Index) (μ : Fin 4) (x : Coord 4) :
    raised g b i μ x = raising g i μ x (b i x) := by
  simp [raised, raising]

set_option maxSynthPendingDepth 3 in
theorem hasFDerivAt_raised {b : FrameOneForm A} {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i)
    (hb : DifferentiableAt ℝ (b i) z) (μ : Fin 4) :
    HasFDerivAt (raised g b i μ) ((raising g i μ z).comp (fderiv ℝ (b i) z) +
      (fderiv ℝ (raising g i μ) z).flip (b i z)) z := by
  have hr : DifferentiableAt ℝ (raising g i μ) z := by
    have h1 := ((GaugeAnalysis.contDiffOn_sqrt_det g i).contDiffAt
      ((A.isOpen_domain i).mem_nhds hz)).differentiableAt (by simp)
    have h2 := fun ν => ((GaugeAnalysis.contDiffOn_inv_gram g i μ ν).contDiffAt
      ((A.isOpen_domain i).mem_nhds hz)).differentiableAt (by simp)
    exact h1.smul (DifferentiableAt.fun_sum fun ν _ => (h2 ν).smul_const
      (ContinuousLinearMap.proj ν : (Fin 4 → End3) →L[ℝ] End3))
  have h := hr.hasFDerivAt.clm_apply hb.hasFDerivAt
  exact h.congr_of_eventuallyEq (.of_forall fun x => raised_eq b i μ x)

section Operator

variable {φ : ℕ → FrameOneForm A} (hφ : ∀ n, P.IsOneForm (φ n)) (h : TendsToC1 φ u)
include hφ h

theorem tendsto_covAdjoint (B : FrameOneForm A) {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
    Tendsto (fun n => covAdjoint g B (φ n) i z) atTop (𝓝 (covAdjoint g B u i z)) := by
  have hd : ∀ n, DifferentiableAt ℝ (φ n i) z := fun n =>
    ((contDiffOn_pi.2 fun μ => (hφ n).1 i μ).contDiffAt
      ((A.isOpen_domain i).mem_nhds hz)).differentiableAt (by simp)
  have h0 := h.tendsto hz
  have hr : ∀ μ, Tendsto (fun n => raised g (φ n) i μ z) atTop (𝓝 (raised g u i μ z)) := fun μ => by
    simp only [raised_eq]
    exact ((raising g i μ z).continuous.tendsto _).comp h0
  have hp : ∀ μ, Tendsto (fun n => pderiv μ (raised g (φ n) i μ) z) atTop
      (𝓝 (pderiv μ (raised g u i μ) z)) := fun μ => by
    simp only [pderiv, fun n => (hasFDerivAt_raised hz (hd n) μ (g := g)).fderiv,
      (hasFDerivAt_raised hz (h.differentiableAt hφ hz) μ (g := g)).fderiv,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    exact (((raising g i μ z).continuous.tendsto _).comp (h.tendsto_fderiv_apply hz _)).add
        (((fderiv ℝ (raising g i μ) z _).continuous.tendsto _).comp h0)
  exact ((tendsto_finsetSum _ fun μ _ => (hp μ).add
    ((tendsto_const_nhds.mul (hr μ)).sub ((hr μ).mul tendsto_const_nhds))).const_smul _).neg

theorem tendsto_covCurl (B : FrameOneForm A) {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i)
    (μ ν : Fin 4) :
    Tendsto (fun n => covCurl B (φ n) i z μ ν) atTop (𝓝 (covCurl B u i z μ ν)) := by
  have hd : ∀ n, DifferentiableAt ℝ (φ n i) z := fun n =>
    ((contDiffOn_pi.2 fun μ => (hφ n).1 i μ).contDiffAt
      ((A.isOpen_domain i).mem_nhds hz)).differentiableAt (by simp)
  have h0 := fun ν => ((continuous_apply ν).tendsto _).comp (h.tendsto hz)
  have e : ∀ {b : FrameOneForm A}, DifferentiableAt ℝ (b i) z → ∀ μ ν,
      pderiv μ (fun y => b i y ν) z = fderiv ℝ (b i) z (EuclideanSpace.single μ 1) ν :=
    fun hb μ ν => by
      rw [pderiv, (hasFDerivAt_pi'.1 hb.hasFDerivAt ν).fderiv]
      rfl
  have hp : ∀ μ ν, Tendsto (fun n => pderiv μ (fun y => φ n i y ν) z) atTop
      (𝓝 (pderiv μ (fun y => u i y ν) z)) := fun μ ν => by
    simp only [fun n => e (hd n) μ ν, e (h.differentiableAt hφ hz) μ ν]
    exact ((continuous_apply ν).tendsto _).comp (h.tendsto_fderiv_apply hz _)
  exact (((hp μ ν).sub (hp ν μ)).add ((tendsto_const_nhds.mul (h0 ν)).sub
    ((h0 ν).mul tendsto_const_nhds))).sub ((tendsto_const_nhds.mul (h0 μ)).sub
      ((h0 μ).mul tendsto_const_nhds))

/-- Without a perturbation the linearised operator is continuous in `C¹`. -/
theorem tendsto_operator (B : FrameOneForm A) (i : A.Index) (z : Coord 4) :
    Tendsto (fun n => valueAt (CobordismData.linearised.operator g B (fun _ => 0) (φ n)) i z) atTop
      (𝓝 (valueAt (CobordismData.linearised.operator g B (fun _ => 0) u) i z)) := by
  by_cases hz : z ∈ A.domain i
  · refine Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.2 fun μ => tendsto_pi_nhds.2 fun ν => ?_)
    · simp only [CobordismData.linearised.operator, if_pos hz]
      exact (tendsto_covAdjoint hφ h B hz).neg
    · simp only [CobordismData.linearised.operator, if_pos hz]
      refine Tendsto.add_const _ ?_
      have hc := tendsto_covCurl hφ h B hz
      exact ((hc μ ν).add ((tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
        tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ =>
          (hc c d).const_smul _).const_smul _)).const_smul _
  · simp only [valueAt, CobordismData.linearised.operator, if_neg hz]
    exact tendsto_const_nhds

end Operator

set_option maxSynthPendingDepth 3 in
/-- Without a perturbation the linearised operator is linear on differentiable 1-forms. -/
theorem operator_add_smul (B : FrameOneForm A) {b b' : FrameOneForm A}
    (hb : ∀ i, ∀ z ∈ A.domain i, DifferentiableAt ℝ (b i) z)
    (hb' : ∀ i, ∀ z ∈ A.domain i, DifferentiableAt ℝ (b' i) z) (r : ℝ) :
    CobordismData.linearised.operator g B (fun _ => 0) (b + r • b') =
      CobordismData.linearised.operator g B (fun _ => 0) b +
        r • CobordismData.linearised.operator g B (fun _ => 0) b' := by
  refine ext_valueAt fun i z => ?_
  by_cases hz : z ∈ A.domain i
  · have hR : ∀ μ, raised g (b + r • b') i μ = fun y => raised g b i μ y + r • raised g b' i μ y :=
      fun μ => funext fun y => by simp only [raised_eq, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    have hp : ∀ μ, pderiv μ (raised g (b + r • b') i μ) z =
        pderiv μ (raised g b i μ) z + r • pderiv μ (raised g b' i μ) z := fun μ => by
      have h1 := (hasFDerivAt_raised hz (hb i z hz) μ (g := g)).differentiableAt
      have h2 := (hasFDerivAt_raised hz (hb' i z hz) μ (g := g)).differentiableAt
      simp only [pderiv, hR, (h1.hasFDerivAt.fun_add (h2.hasFDerivAt.fun_const_smul r)).fderiv]
      rfl
    have hq : ∀ μ ν, pderiv μ (fun y => b i y ν + r • b' i y ν) z =
        pderiv μ (fun y => b i y ν) z + r • pderiv μ (fun y => b' i y ν) z := fun μ ν => by
      have h1 := differentiableAt_pi.1 (hb i z hz) ν
      have h2 := differentiableAt_pi.1 (hb' i z hz) ν
      simp only [pderiv, (h1.hasFDerivAt.fun_add (h2.hasFDerivAt.fun_const_smul r)).fderiv]
      rfl
    have hA : covAdjoint g B (b + r • b') i z = covAdjoint g B b i z + r • covAdjoint g B b' i z := by
      have ht : ∀ μ, pderiv μ (raised g (b + r • b') i μ) z + (B i z μ * raised g (b + r • b') i μ z -
            raised g (b + r • b') i μ z * B i z μ) =
          (pderiv μ (raised g b i μ) z + (B i z μ * raised g b i μ z - raised g b i μ z * B i z μ)) +
            r • (pderiv μ (raised g b' i μ) z +
              (B i z μ * raised g b' i μ z - raised g b' i μ z * B i z μ)) := fun μ => by
        rw [hp, hR]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
        module
      simp only [covAdjoint, ht, Finset.sum_add_distrib, ← Finset.smul_sum]
      module
    have hC : covCurl B (b + r • b') i z = (covCurl B b + r • covCurl B b') i z :=
      funext fun μ => funext fun ν => by
        simp only [covCurl, Pi.add_apply, Pi.smul_apply, hq, mul_add, add_mul, mul_smul_comm,
          smul_mul_assoc]
        module
    have hS : ∀ μ ν, selfDual g (covCurl B (b + r • b')) i z μ ν =
        selfDual g (covCurl B b) i z μ ν + r • selfDual g (covCurl B b') i z μ ν := fun μ ν => by
      rw [← selfDual_add_smul]
      simp only [selfDual, hC]
    refine Prod.ext ?_ (funext fun μ => funext fun ν => ?_)
    · simp only [valueAt, CobordismData.linearised.operator, if_pos hz, hA, Prod.fst_add,
        Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
      module
    · simp only [valueAt, CobordismData.linearised.operator, if_pos hz, hS, Prod.snd_add,
        Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, deriv_const, add_zero]
  · refine Prod.ext ?_ (funext fun μ => funext fun ν => ?_) <;>
      simp [valueAt, CobordismData.linearised.operator, if_neg hz]

end FarTopology.Excision

end
