/-
Lemmas only: the borders of a family of cones depend continuously on the parameter.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.Cone
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields

/-!
# Continuity of the borders of a family of cones

Fields glued from open pieces move continuously in square mean as soon as their values on each
piece do so in parameter and point together.  If the chain map and the finite complex of a family
of cones move continuously vector by vector, then so do the borders, as the transposes out of a
finite-dimensional space follow.

## Main results

* `FarTopology.InstantonClosed.Casson.continuous_uncurry_of_pieces`: gluing.
* `FarTopology.InstantonClosed.Casson.continuous_frameFields`: continuity in square mean.
* `FarTopology.InstantonClosed.Casson.continuous_of_inner_eq`: transposes.
* `FarTopology.InstantonClosed.Casson.ConeData.exists_continuous_borders`: the borders.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Casson

/-- **Gluing**: a family of sections which is continuous in parameter and point on two open pieces
that cover is continuous in both. -/
theorem continuous_uncurry_of_pieces {Y X Q : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace Q] {v : Y → X → Q} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hu : ContinuousOn (fun q : Y × X => v q.1 q.2) (univ ×ˢ U))
    (hv : ContinuousOn (fun q : Y × X => v q.1 q.2) (univ ×ˢ V)) :
    Continuous fun q : Y × X => v q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases hUV.ge (mem_univ q.2) with h | h
  · exact hu.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, h⟩)
  · exact hv.continuousAt ((isOpen_univ.prod hV).mem_nhds ⟨trivial, h⟩)

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- **Values continuous in parameter and point give continuity in square mean.** -/
theorem continuous_frameFields {Y : Type*} [TopologicalSpace Y] {v : Y → FrameFields he P}
    (hv : Continuous fun q : Y × M => v q.1 q.2) : Continuous v := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  set μ := Manifold.frameVolume e
  refine continuous_iff_continuousAt.2 fun y => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hc : 0 < ε / (Real.sqrt (μ.real univ) + 1) := by positivity
  have hnear : ∀ᶠ z in 𝓝 y, ∀ x ∈ (univ : Set M),
      ‖v z x - v y x‖ < ε / (Real.sqrt (μ.real univ) + 1) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have h : Continuous fun q : Y × M => ‖v q.1 q.2 - v y q.2‖ :=
      (hv.sub (hv.comp (continuous_const.prodMk continuous_snd))).norm
    exact (h.tendsto (y, x)).eventually_lt_const (by simpa using hc)
  filter_upwards [hnear] with z hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (b := ε / (Real.sqrt (μ.real univ) + 1) * Real.sqrt (μ.real univ)) ?_ ?_
  · refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt measureReal_nonneg, ← real_inner_self_eq_norm_sq,
      FrameFields.inner_def, mul_comm, ← smul_eq_mul, ← integral_const]
    refine integral_mono (FrameFields.integrable_inner _ _) (integrable_const _) fun x => ?_
    rw [real_inner_self_eq_norm_sq, FrameFields.coe_sub, Pi.sub_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz x trivial).le 2
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (μ.real univ)]

end Fields

/-- **Transposes out of a finite-dimensional space move continuously** when the maps do so vector
by vector. -/
theorem continuous_of_inner_eq {Y S F : Type*} [TopologicalSpace Y] [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Φ : Y → F →ₗ[ℝ] S} (hΦ : ∀ f, Continuous fun y => Φ y f)
    {Ψ : Y → S →ₗ[ℝ] F} (h : ∀ y s f, ⟪Ψ y s, f⟫ = ⟪s, Φ y f⟫) :
    ∃ V : Y → S →L[ℝ] F, Continuous V ∧ ∀ y s, V y s = Ψ y s := by
  set b := stdOrthonormalBasis ℝ F
  refine ⟨fun y => ∑ i, (innerSL ℝ (Φ y (b i))).smulRight (b i), ?_, fun y s => ?_⟩
  · exact continuous_finsetSum _ fun i _ =>
      ((ContinuousLinearMap.smulRightL ℝ S F).flip (b i)).continuous.comp
        ((innerSL ℝ).continuous.comp (hΦ (b i)))
  · refine Eq.trans ?_ (b.sum_repr (Ψ y s))
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, b.repr_apply_apply,
      real_inner_comm, ← h, real_inner_comm]

/-- Maps on a finite-dimensional space that move continuously vector by vector do so in norm. -/
theorem exists_continuous_of_apply {Y F G : Type*} [TopologicalSpace Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Y → F →ₗ[ℝ] G} (hA : ∀ f, Continuous fun y => A y f) :
    ∃ N : Y → F →L[ℝ] G, Continuous N ∧ ∀ y f, N y f = A y f :=
  ⟨fun y => (A y).toContinuousLinearMap, continuous_clm_apply.2 hA, fun _ _ => rfl⟩

variable {V₀ V₁ F₀ F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃]

/-- **The borders of a family of cones move continuously**, read on a space split isometrically
into functions and forms, with the target of the finite part carried back to its source. -/
theorem ConeData.exists_continuous_borders [FiniteDimensional ℝ F₀] [FiniteDimensional ℝ F₁]
    [FiniteDimensional ℝ F₂] [FiniteDimensional ℝ F₃] {Y S : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] (e : S ≃ₗ[ℝ] V₀ × V₁)
    (he : ∀ u u', ⟪u, u'⟫ = ⟪(e u).1, (e u').1⟫ + ⟪(e u).2, (e u').2⟫)
    (θ : (F₁ × F₃) ≃ₗ[ℝ] F₂ × F₀) (c : Y → ConeData V₀ V₁ F₀ F₁ F₂ F₃)
    (h₀ : ∀ f, Continuous fun y => (c y).Φ₀ f) (h₁ : ∀ f, Continuous fun y => (c y).Φ₁ f)
    (h₂ : ∀ f, Continuous fun y => (c y).Φ₂ f) (h₃ : ∀ f, Continuous fun y => (c y).Φ₃ f)
    (hJ : ∀ f, Continuous fun y => (c y).J f) (hD : ∀ f, Continuous fun y => (c y).D f)
    (hR : ∀ f, Continuous fun y => (c y).R f) :
    (∀ w, Continuous fun y => e.symm ((c y).border w)) ∧
      ∃ (V : Y → S →L[ℝ] F₂ × F₀) (N : Y → F₂ × F₀ →L[ℝ] F₂ × F₀), Continuous V ∧ Continuous N ∧
        (∀ y u, V y u = θ ((c y).coborder (e u))) ∧ ∀ y w, N y w = θ ((c y).corner w) := by
  have hn : ∀ u, ‖u‖ ^ 2 = ‖(e u).1‖ ^ 2 + ‖(e u).2‖ ^ 2 := fun u => by
    rw [← real_inner_self_eq_norm_sq, he, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hfst : ∀ u, ‖(e u).1‖ ≤ 1 * ‖u‖ := fun u => by
    nlinarith [hn u, norm_nonneg u, sq_nonneg ‖(e u).2‖, norm_nonneg (e u).1]
  have hsnd : ∀ u, ‖(e u).2‖ ≤ 1 * ‖u‖ := fun u => by
    nlinarith [hn u, norm_nonneg u, sq_nonneg ‖(e u).1‖, norm_nonneg (e u).2]
  let p₀ : S →L[ℝ] V₀ := (LinearMap.fst ℝ V₀ V₁ ∘ₗ e.toLinearMap).mkContinuous 1 hfst
  let p₁ : S →L[ℝ] V₁ := (LinearMap.snd ℝ V₀ V₁ ∘ₗ e.toLinearMap).mkContinuous 1 hsnd
  let j : V₀ × V₁ →L[ℝ] S := e.symm.toLinearMap.mkContinuous 2 fun v => by
    show ‖e.symm v‖ ≤ 2 * ‖v‖
    have h := hn (e.symm v)
    rw [e.apply_symm_apply] at h
    nlinarith [norm_fst_le v, norm_snd_le v, norm_nonneg v, norm_nonneg v.1, norm_nonneg v.2,
      norm_nonneg (e.symm v)]
  refine ⟨fun w => j.continuous.comp ((h₀ w.2).prodMk (h₂ w.1)), ?_⟩
  obtain ⟨V₁', hV₁, hV₁eq⟩ := continuous_of_inner_eq h₁ fun y => (c y).inner_Ψ₁
  obtain ⟨V₃', hV₃, hV₃eq⟩ := continuous_of_inner_eq h₃ fun y => (c y).inner_Ψ₃
  obtain ⟨Dt, hDt, hDteq⟩ := continuous_of_inner_eq hD fun y => (c y).inner_Dt
  let θ' : F₁ × F₃ →L[ℝ] F₂ × F₀ := θ.toLinearMap.toContinuousLinearMap
  obtain ⟨N, hN, hNeq⟩ := exists_continuous_of_apply
    (A := fun y => θ.toLinearMap ∘ₗ (c y).corner) fun w => by
    refine θ'.continuous.comp (Continuous.prodMk ?_ (hR w.1).neg)
    have h := (hDt.clm_apply (continuous_const (y := w.1))).neg.sub (hJ w.2)
    simp only [hDteq] at h
    exact h
  refine ⟨fun y => θ' ∘L ((V₁' y ∘L p₁).prod (V₃' y ∘L p₀)), N, ?_, hN, fun y u => ?_, hNeq⟩
  · exact continuous_const.clm_comp <|
      (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := S) (F := F₁) (G := F₃) (S := ℝ)).continuous.comp
        ((hV₁.clm_comp continuous_const).prodMk (hV₃.clm_comp continuous_const))
  · show θ (V₁' y (p₁ u), V₃' y (p₀ u)) = _
    rw [hV₁eq, hV₃eq]
    rfl

end FarTopology.InstantonClosed.Casson

end
