/-
The direction of time along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.LargeField.BoxFunction
import Canon.Lemmas.SeibergWitten.VortexPosition.NormalGraph

/-!
# The direction of time along a holomorphic curve

The almost complex structures of `ℝ × Y` do not change with the time. So the translations map
holomorphic curves to holomorphic curves, and the direction of time is a normal field that solves
the linearised equation.

## Main results

* `SeibergWitten.VortexPosition.fderiv_boxFrame_none`: the structure does not change with the time.
* `SeibergWitten.VortexPosition.IsAxisChart.exists_isNormalFunction_one`: the direction of time.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Function Manifold Metric Set
open SeibergWitten.LargeField
open SeibergWitten.VortexSurface (leftMul tangentVector)
open StableMappingClass.Moduli (wirtingerBar)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- If a structure does not change in one direction, its derivative along the corresponding vector
field is a commutator. -/
theorem fderiv_structure_eq {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → ℝ × G} {J : E → E →L[ℝ] E} {T : E → E}
    {S : G → ℝ × G →L[ℝ] ℝ × G} {p : E} (hF : ContDiffAt ℝ 2 F p) (hJ : DifferentiableAt ℝ J p)
    (hT : DifferentiableAt ℝ T p) (hS : DifferentiableAt ℝ S (F p).2)
    (hi : Injective (fderiv ℝ F p)) (h1 : ∀ᶠ q in 𝓝 p, fderiv ℝ F q (T q) = (1, 0))
    (h2 : ∀ᶠ q in 𝓝 p, ∀ u, fderiv ℝ F q (J q u) = S (F q).2 (fderiv ℝ F q u)) (u : E) :
    fderiv ℝ J p (T p) u = fderiv ℝ T p (J p u) - J p (fderiv ℝ T p u) := by
  have hF1 := (hF.differentiableAt (by simp)).hasFDerivAt
  have hF2 := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have k1 (w : E) : fderiv ℝ (fderiv ℝ F) p w (T p) + fderiv ℝ F p (fderiv ℝ T p w) = 0 := by
    have m1 := (hF2.clm_apply hT.hasFDerivAt).unique
      ((hasFDerivAt_const ((1 : ℝ), (0 : G)) p).congr_of_eventuallyEq h1)
    have m2 := congrArg (fun L => L w) m1
    simpa [add_comm] using m2
  have k2 : fderiv ℝ (fderiv ℝ F) p (T p) (J p u) + fderiv ℝ F p (fderiv ℝ J p (T p) u) =
      S (F p).2 (fderiv ℝ (fderiv ℝ F) p (T p) u) := by
    have m1 := (hF2.clm_apply (hJ.hasFDerivAt.clm_apply (hasFDerivAt_const u p))).unique
      (((hS.hasFDerivAt.comp p hF1.snd).clm_apply (hF2.clm_apply
        (hasFDerivAt_const u p))).congr_of_eventuallyEq (h2.mono fun q hq => hq u))
    have m2 := congrArg (fun L => L (T p)) m1
    simpa [h1.self_of_nhds, add_comm] using m2
  have k3 (a b : E) : fderiv ℝ (fderiv ℝ F) p a b = fderiv ℝ (fderiv ℝ F) p b a :=
    (hF.isSymmSndFDerivAt (by simp)).eq a b
  refine hi ?_
  have k4 := k1 (J p u)
  have k5 := k1 u
  rw [k3] at k4 k5
  rw [map_sub, h2.self_of_nhds, eq_neg_of_add_eq_zero_right k4, eq_neg_of_add_eq_zero_right k5,
    map_neg, ← k2]
  abel

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

theorem boxQuaternion_boxFrame_none {Ψ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ} (h : Injective (boxDeriv Ψ p)) :
    boxQuaternion he Ψ p (boxFrame he Ψ none p) = 1 :=
  (isInvertible_boxQuaternion he h).self_apply_inverse _

private theorem chartStructure_lineChange {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {x₀ x : Y}
    (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (w : ℝ × Space) :
    chartStructure X x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x w) =
      lineChange x x₀ x (X x w) := by
  rw [chartStructure, (extChartAt (𝓡 3) x₀).left_inv hx]
  exact congrArg (fun v => lineChange x x₀ x (X x v))
    (DFunLike.congr_fun (lineChange_comp (mem_extChartAt_source x) hx) w)

/-- **The structure does not change with the time.** -/
theorem fderiv_boxFrame_none {X : Y → ℝ × Space →L[ℝ] ℝ × Space} (hX : IsInvariantStructure X)
    {W : Set (ℂ × ℂ)} {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsBox X W Ψ J)
    (hW : IsOpen W) {p : ℂ × ℂ} (hp : p ∈ W) (u : ℂ × ℂ) :
    fderiv ℝ J p (boxFrame he Ψ none p) u =
      fderiv ℝ (boxFrame he Ψ none) p (J p u) - J p (fderiv ℝ (boxFrame he Ψ none) p u) := by
  obtain ⟨h1, h2⟩ := contDiffAt_chart (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp))
  have hs := (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp)).snd.continuousAt
    (extChartAt_source_mem_nhds (I := 𝓡 3) (Ψ p).2)
  have hd : ∀ᶠ q in 𝓝 p, fderiv ℝ (boxChart Ψ p) q =
      (lineChange (Ψ q).2 (Ψ p).2 (Ψ q).2).comp (boxDeriv Ψ q) := by
    filter_upwards [hs, hW.mem_nhds hp] with q hq hqW
    exact fderiv_extChartAt_eq ((h.contMDiffOn.contMDiffAt (hW.mem_nhds hqW)).mdifferentiableAt
      (by simp)) hq
  refine fderiv_structure_eq (F := boxChart Ψ p) (S := chartStructure X (Ψ p).2)
    (mod_cast contDiffAt_infty.1 h1 2)
    ((h.contDiffOn.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp))
    (((contDiffOn_boxFrame he h hW none).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp))
    (((hX.contDiffOn _).contDiffAt ((isOpen_extChartAt_target _).mem_nhds
      (mem_extChartAt_target _))).differentiableAt (by simp))
    (h2.fderiv ▸ h.injective_boxDeriv p hp) ?_ ?_ u
  · filter_upwards [hd, hW.mem_nhds hp] with q hq hqW
    rw [hq, ContinuousLinearMap.comp_apply, ← tangentVector_boxQuaternion (he := he),
      boxQuaternion_boxFrame_none (h.injective_boxDeriv q hqW)]
    have k1 : tangentVector e (Ψ q) 1 = ((1 : ℝ), (0 : Space)) := by
      simp [tangentVector]
      rfl
    rw [k1]
    exact Prod.ext rfl (map_zero (tangentCoordChange (𝓡 3) _ _ _))
  · filter_upwards [hd, hW.mem_nhds hp, hs] with q hq hqW hqs u
    rw [hq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      h.boxDeriv_apply q hqW]
    exact (chartStructure_lineChange (X := X) (x₀ := (Ψ p).2) (x := (Ψ q).2) hqs
      (boxDeriv Ψ q u)).symm

/-- **The direction of time** is a normal field that solves the linearised equation. -/
theorem IsAxisChart.exists_isNormalFunction_one {v : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {K : ℝ}
    {Z : Set (ℝ × Y)} {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (h : IsAxisChart he v K Z Ψ J) :
    ∃ g, IsNormalFunction he Ψ J (fun _ => 1) g := by
  set T := boxFrame he Ψ none with hT
  have hb (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : ((ζ, 0) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := by
    rw [mem_ball_zero_iff] at hζ ⊢
    simpa [Prod.norm_def] using hζ.trans one_lt_two
  have hTs (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ ∞ T (ζ, 0) :=
    (contDiffOn_boxFrame he h.isBox isOpen_ball none).contDiffAt (isOpen_ball.mem_nhds (hb ζ hζ))
  refine ⟨fun ζ => (T (ζ, 0)).2, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ⟨(T (ζ, 0)).1, ?_⟩⟩
  · exact ((hTs ζ hζ).comp ζ (contDiffAt_id.prodMk contDiffAt_const)).snd.contDiffWithinAt
  · have h1 := fderiv_boxFrame_none (he := he) (Flat.isInvariantStructure_leftMul_of_dotProduct
      (he := he) hv hv1) h.isBox isOpen_ball (hb ζ hζ) (1, 0)
    have h2 (c : ℂ) : fderiv ℝ (fun ζ => (T (ζ, 0)).2) ζ c = (fderiv ℝ T (ζ, 0) (c, 0)).2 := by
      have k1 : HasFDerivAt (fun ζ => T (ζ, 0)) (fderiv ℝ T (ζ, 0) ∘L .inl ℝ ℂ ℂ) ζ :=
        HasFDerivAt.comp (g := T) ζ ((hTs ζ hζ).differentiableAt (by simp)).hasFDerivAt
          (hasFDerivAt_prodMk_left ζ (0 : ℂ))
      exact congrArg (fun L => L c) k1.snd.fderiv
    have h3 (a : ℂ) : fderiv ℝ J (ζ, 0) (a, 0) = 0 := by
      have k1 : HasFDerivAt (fun ζ => J (ζ, 0)) (fderiv ℝ J (ζ, 0) ∘L .inl ℝ ℂ ℂ) ζ :=
        ((h.isBox.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hb ζ hζ))).differentiableAt
          (by simp)).hasFDerivAt.comp ζ (hasFDerivAt_prodMk_left ζ 0)
      have k2 : (fun ζ : ℂ => J (ζ, 0)) =ᶠ[𝓝 ζ] fun _ => J (ζ, 0) := by
        filter_upwards [isOpen_ball.mem_nhds hζ] with x hx
        refine ContinuousLinearMap.ext fun u => ?_
        rw [h.isAlongAxis.apply_eq x ((mem_ball_zero_iff.1 hx).trans one_lt_two),
          h.isAlongAxis.apply_eq ζ ((mem_ball_zero_iff.1 hζ).trans one_lt_two)]
      exact congrArg (fun L => L a) (k1.unique
        ((hasFDerivAt_const (J (ζ, 0)) ζ).congr_of_eventuallyEq k2))
    have h4 : fderiv ℝ J (ζ, 0) (T (ζ, 0)) = fderiv ℝ J (ζ, 0) (0, (T (ζ, 0)).2) := by
      have k1 : T (ζ, 0) = ((T (ζ, 0)).1, 0) + (0, (T (ζ, 0)).2) := by simp
      rw [k1, map_add, h3, zero_add, ← k1]
    have h5 (u : ℂ × ℂ) := h.isAlongAxis.apply_eq ζ ((mem_ball_zero_iff.1 hζ).trans one_lt_two) u
    rw [← hT, h4, h5, h5] at h1
    rw [h1, wirtingerBar, h2, h2]
    have h6 : I • ((1 : ℂ), (0 : ℂ)) = (I, 0) := by simp
    rw [h6]
    simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    linear_combination (fderiv ℝ T (ζ, 0) (1, 0)).2 / 2 * I_sq
  · exact boxQuaternion_boxFrame_none (h.isBox.injective_boxDeriv _ (hb ζ hζ))

theorem IsNormalSolution.one {v : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {Z : Set (ℝ × Y)} {V : ℝ × Y → ℍ[ℝ]}
    (h : IsNormalSolution he v Z V) : IsNormalSolution he v Z fun _ => 1 := fun p hp =>
  let ⟨K, Ψ, J, _, h0, h1, _⟩ := h p hp
  let ⟨g, hg⟩ := h1.exists_isNormalFunction_one hv hv1
  ⟨K, Ψ, J, g, h0, h1, hg⟩

end SeibergWitten.VortexPosition
