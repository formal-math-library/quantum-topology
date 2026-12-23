/-
Ambient isotopic surface-knots with generic projections have equal state sums.
-/
import Canon.Lemmas.SurfaceKnot.OfKnotColouring
import Canon.Lemmas.SurfaceKnot.Reparam
import Canon.Lemmas.SurfaceKnot.StateSumCongr
import Canon.Lemmas.SurfaceKnot.Wall
import Canon.Lemmas.SurfaceKnot.Perturb.Generic
import Canon.SurfaceKnot.StateSum

/-!
# Invariance of the state sum under ambient isotopy

An ambient isotopy moves a surface-knot along a family.  The family is put in general position,
along which the state sum of colourings of legs does not change; at the ends this is the state sum
of the diagrams.

## Main results

* `SurfaceKnot.Family.exists_stateSum_eq`: the state sums at two regular ends agree.
* `SurfaceKnot.AmbientIsotopic.stateSum_eq`: invariance.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace SurfaceKnot

namespace Family

/-- The state sums of legs at two regular ends of a family agree, for a bound high enough. -/
theorem exists_stateSum_eq {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {A : Atlas M} {X : Type*} [Quandle X] [Nonempty X] {G : Type*} [CommGroup G]
    {θ : X → X → X → G} (hθ : Quandle.IsThreeCocycle θ) (e : Family A) (H : e.Ambient)
    (h₀ : e.IsRegularAt 0) (h₁ : e.IsRegularAt 1) :
    ∃ R, (∀ a, e.level 0 a ≤ R) ∧ (∀ a, e.level 1 a ≤ R) ∧
      e.stateSum θ 0 R (X := X) = e.stateSum θ 1 R := by
  obtain ⟨e', ⟨H'⟩, he₀, he₁, hgen, hdense⟩ := exists_generic e H h₀ h₁
  obtain ⟨R, hR⟩ := exists_isBelow e' (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  refine ⟨R, fun a => ?_, fun a => ?_, ?_⟩
  · simpa [level, he₀] using hR 0 (left_mem_Icc.2 zero_le_one) a
  · simpa [level, he₁] using hR 1 (right_mem_Icc.2 zero_le_one) a
  · rw [stateSum_congr he₀.symm θ, stateSum_congr he₁.symm θ]
    exact Ambient.stateSum_eq H' hR (fun τ _ => hgen τ) hdense hθ (h₀.of_toFun_eq he₀)
      (h₁.of_toFun_eq he₁)

end Family

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]

variable {K : SurfaceKnot M} {K' : SurfaceKnot N}

/-- The surface-knot `K` on the surface of `K'`, through a diffeomorphism. -/
def pushforward (K : SurfaceKnot M) (o' : Manifold.Orientation (𝓡 2) N)
    (g : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N) : SurfaceKnot N where
  orientation := o'
  toFun := K.toFun ∘ g.symm
  contMDiff := K.contMDiff.comp g.symm.contMDiff
  injective := K.injective.comp g.symm.injective
  mfderiv_injective a := by
    rw [mfderiv_comp a (K.contMDiff.mdifferentiableAt (by simp))
      (g.symm.contMDiff.mdifferentiableAt (by simp))]
    exact (K.mfderiv_injective (g.symm a)).comp
      (g.symm.mfderivToContinuousLinearEquiv (by simp) a).injective

variable {ψ : ℝ → E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4} (hψ : ContDiff ℝ ∞ fun p : ℝ × E4 => ψ p.1 p.2)
  {g : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N}

/-- The moving surface-knot and its pushforward differ by a reparametrisation. -/
theorem isReparam_pushforward (hg : K.orientation.Preserves K'.orientation g) :
    Family.IsReparam (K.movingFamily hψ) ((K.pushforward K'.orientation g).movingFamily hψ)
      g.toHomeomorph where
  toFun_eq s a := by
    show ψ s (K.toFun (g.symm (g a))) = ψ s (K.toFun a)
    rw [g.symm_apply_apply]
  change a := by
    set o := K.orientation
    set o' := K'.orientation
    set f : E2 → E2 := writtenInExtChartAt (𝓡 2) (𝓡 2) a g with hf
    set x₀ := extChartAt (𝓡 2) a a
    have hfsm : ContDiffAt ℝ ∞ f x₀ := by
      have h := (contMDiffAt_iff.1 (g.contMDiff a)).2
      simpa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, writtenInExtChartAt, f, x₀]
        using h
    have hfx : f x₀ = extChartAt (𝓡 2) (g a) (g a) := by
      simp [f, x₀, writtenInExtChartAt]
    obtain ⟨T, hT, hTo⟩ := (Manifold.Orientation.preserves_iff _ _ _).1 hg a
    have hTf : ∀ v, T v = fderiv ℝ f x₀ v := fun v => by
      refine (hT v).trans ?_
      have h := (g.contMDiff.mdifferentiableAt (x := a) (by simp)).mfderiv
      simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h
      rw [h]
      rfl
    refine ⟨chartFlip o' (g a) ∘ f ∘ (chartFlip o a).symm, ?_, ?_, ?_, ?_⟩
    · refine (chartFlip o' (g a)).contDiff.contDiffAt.comp _ (ContDiffAt.comp (g := f) _ ?_
        (chartFlip o a).symm.contDiff.contDiffAt)
      rw [K.chartFlip_symm_chart_self]
      exact hfsm
    · show chartFlip o' (g a) (f ((chartFlip o a).symm _)) = chartFlip o' (g a) (chartAt E2 _ _)
      rw [K.chartFlip_symm_chart_self, hfx]
      simp [extChartAt]
    · rw [(chartFlip o' (g a)).comp_fderiv, (chartFlip o a).symm.comp_right_fderiv,
        K.chartFlip_symm_chart_self]
      let T' : E2 ≃ₗ[ℝ] E2 := T
      have h := det_chartFlip_mul_pos_of_map (o := o) (o' := o') (a := a) (b := g a) T' hTo
      have hdet : LinearMap.det (T' : E2 →ₗ[ℝ] E2) = (fderiv ℝ f x₀).det :=
        congrArg LinearMap.det (LinearMap.ext fun v => hTf v)
      rw [hdet] at h
      simpa [ContinuousLinearMap.det, LinearMap.det_comp, chartFlip_symm, mul_assoc, x₀] using h
    · have hsrc : ∀ᶠ x in 𝓝 ((atlas o).chart a a),
          g ((chartAt E2 a).symm ((chartFlip o a).symm x)) ∈ (chartAt E2 (g a)).source := by
        have hc : ContinuousAt (fun x => g (((atlas o).chart a).symm x)) ((atlas o).chart a a) :=
          g.continuous.continuousAt.comp (((atlas o).chart a).continuousAt_symm
            (((atlas o).chart a).map_source ((atlas o).mem_source a)))
        refine hc.eventually ?_
        show _ ∈ 𝓝 (g (((atlas o).chart a).symm ((atlas o).chart a a)))
        rw [((atlas o).chart a).left_inv ((atlas o).mem_source a)]
        exact (chartAt E2 (g a)).open_source.mem_nhds (mem_chart_source E2 (g a))
      filter_upwards [hsrc] with x hx
      show g ((chartAt E2 a).symm ((chartFlip o a).symm x)) = (chartAt E2 (g a)).symm
        ((chartFlip o' (g a)).symm (chartFlip o' (g a) (f ((chartFlip o a).symm x))))
      rw [(chartFlip o' (g a)).symm_apply_apply]
      simp only [f, writtenInExtChartAt, Function.comp_apply, extChartAt,
        OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
      exact ((chartAt E2 (g a)).left_inv hx).symm

variable {X : Type*} [Quandle X] [Nonempty X] {G : Type*} [CommGroup G]
  {θ : X → X → X → G}

include hψ in
/-- **Ambient isotopic surface-knots with generic projections have equal state sums.** -/
theorem stateSum_eq_of_moving (hθ : Quandle.IsThreeCocycle θ)
    (h0 : ψ 0 = Diffeomorph.refl (𝓡 4) E4 ∞)
    (hg : K.orientation.Preserves K'.orientation g) (h1 : ψ 1 ∘ K.toFun = K'.toFun ∘ g)
    (hK : K.HasGenericProjection) (hK' : K'.HasGenericProjection) :
    K.stateSum θ = K'.stateSum θ := by
  set e := K.movingFamily hψ
  set e' := (K.pushforward K'.orientation g).movingFamily hψ
  have hm0 : K.moved (ψ 0) = K := by
    rw [h0]
    cases K
    rfl
  have hm1 : (K.pushforward K'.orientation g).moved (ψ 1) = K' := by
    have : (⇑(ψ 1) ∘ K.toFun ∘ ⇑g.symm) = K'.toFun := by
      rw [← Function.comp_assoc, h1]
      funext b
      simp
    cases K'
    simp only [moved, pushforward]
    congr 1
  have hrep := isReparam_pushforward (K := K) (K' := K') hψ hg
  have hr0 : e.IsRegularAt 0 := K.isRegularAt_movingFamily hψ (by rw [hm0]; exact hK)
  have hr1' : e'.IsRegularAt 1 :=
    (K.pushforward K'.orientation g).isRegularAt_movingFamily hψ (by rw [hm1]; exact hK')
  have hr1 : e.IsRegularAt 1 := (hrep.isRegularAt_iff 1).1 hr1'
  have hfin : {a | ¬ e.IsImmersedAt 1 a}.Finite :=
    ((((K.pushforward K'.orientation g).finite_branch hψ (s := 1)
      (by rw [hm1]; exact hK')).image g.symm)).subset fun a ha =>
        ⟨g a, fun h => ha ((hrep.isImmersedAt_iff 1 a).2 h), g.symm_apply_apply a⟩
  obtain ⟨R, hR0, hR1, hsum⟩ := e.exists_stateSum_eq hθ (K.movingAmbient hψ) hr0 hr1
  have hR1' : ∀ b, e'.level 1 b ≤ R := g.surjective.forall.2 fun a =>
    (hrep.level_eq 1 a).trans_le (hR1 a)
  calc K.stateSum θ = e.stateSum θ 0 R := by
        rw [K.stateSum_movingFamily hψ θ (by rw [hm0]; exact hK) hR0, hm0]
    _ = e.stateSum θ 1 R := hsum
    _ = e'.stateSum θ 1 R := hrep.stateSum_eq θ (K.movingAmbient hψ)
        ((K.pushforward K'.orientation g).movingAmbient hψ) hr1 hfin hR1
    _ = K'.stateSum θ := by
        rw [(K.pushforward K'.orientation g).stateSum_movingFamily hψ θ
          (by rw [hm1]; exact hK') hR1', hm1]

end SurfaceKnot
