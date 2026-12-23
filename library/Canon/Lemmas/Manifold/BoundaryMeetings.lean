/-
Common points of two maps near a boundary point.
-/
import Canon.Lemmas.Manifold.HalfSpaceInverse
import Canon.Lemmas.Manifold.Intersection
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Common points near a boundary point

Let `f : A → N` and `g : S → N` have a common point at a boundary point of `S`, where `f` and the
restriction of `g` to the boundary are transverse, of complementary dimensions.  Then near this
point `f` has, for each small `c ≥ 0`, exactly one common point with the points of `S` at the
height `c * ρ`, if `ρ` is a positive function on `A`.

## Main results

* `Manifold.exists_tendsto_eventually_boundary_iff`
-/

open scoped Manifold Topology ContDiff
open Module Set Filter Function

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {f : A → N} {ρ : A → ℝ} {g : S → N}

omit [FiniteDimensional ℝ EN] in
/-- In charts, a map of a manifold with boundary extends past the boundary, strictly differentiable
at the given point. -/
theorem exists_hasStrictFDerivAt_halfSpace (hg : ContMDiff (𝓡∂ n) IN 1 g) (b : S) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → EN,
      HasStrictFDerivAt ψ (show EuclideanSpace ℝ (Fin n) →L[ℝ] EN from mfderiv (𝓡∂ n) IN g b)
        (extChartAt (𝓡∂ n) b b) ∧
      ∀ u, 0 ≤ u 0 → ψ u = extChartAt IN (g b) (g ((extChartAt (𝓡∂ n) b).symm u)) := by
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hr : range (𝓡∂ n) = {u | 0 ≤ ℓ u} := range_modelWithCornersEuclideanHalfSpace n
  have h1 := (contMDiffAt_iff.1 (hg b)).2
  have h2 := ((hg b).mdifferentiableAt one_ne_zero).hasMFDerivAt.2
  rw [hr] at h1 h2
  obtain ⟨ψ, h3, h4, -⟩ := HalfSpace.exists_hasStrictFDerivAt_eqOn ℓ
    (e₀ := EuclideanSpace.single 0 1) (by simp [ℓ])
    (hr.le (extChartAt_target_subset_range b (mem_extChartAt_target b))) h1 h2
  exact ⟨ψ, h3, h4⟩

/-- **Common points near a boundary point**: near a point where `f` is transverse to the boundary
of `g`, there is one common point at each small height, and it depends continuously on it. -/
theorem exists_tendsto_eventually_boundary_iff [IA.Boundaryless] (hf : ContMDiff IA IN 1 f)
    (hρ : ContMDiff IA 𝓘(ℝ, ℝ) 1 ρ) (hg : ContMDiff (𝓡∂ n) IN 1 g) {a₀ : A} {b₀ : S}
    (hb : extChartAt (𝓡∂ n) b₀ b₀ 0 = 0) (h₀ : f a₀ = g b₀) (hρ₀ : 0 < ρ a₀)
    (hT : Bijective fun w : EA × EuclideanSpace ℝ (Fin n) =>
      (sumDeriv IA (𝓡∂ n) IN f g a₀ b₀ w, w.2 0)) :
    ∃ ξ : ℝ → A × S, Tendsto ξ (𝓝[≥] 0) (𝓝 (a₀, b₀)) ∧
      ∀ᶠ q : ℝ × A × S in 𝓝[≥] 0 ×ˢ 𝓝 (a₀, b₀),
        (f q.2.1 = g q.2.2 ∧ extChartAt (𝓡∂ n) b₀ q.2.2 0 = q.1 * ρ q.2.1) ↔ q.2 = ξ q.1 := by
  obtain ⟨ψ, hψ, hψe⟩ := exists_hasStrictFDerivAt_halfSpace hg b₀
  rw [← h₀] at hψe
  set α := extChartAt IA a₀ with hα
  set β := extChartAt (𝓡∂ n) b₀ with hβ
  set ν := extChartAt IN (f a₀) with hν
  let df : EA →L[ℝ] EN := mfderiv IA IN f a₀
  let dg : EuclideanSpace ℝ (Fin n) →L[ℝ] EN := mfderiv (𝓡∂ n) IN g b₀
  let dρ : EA →L[ℝ] ℝ := mfderiv IA 𝓘(ℝ, ℝ) ρ a₀
  have hβ0 (p : S) : 0 ≤ β p 0 := ((chartAt (EuclideanHalfSpace n) b₀) p).2
  have hαl : α.symm (α a₀) = a₀ := α.left_inv (mem_extChartAt_source a₀)
  have hβl : β.symm (β b₀) = b₀ := β.left_inv (mem_extChartAt_source b₀)
  have hF1 : HasStrictFDerivAt (fun y => ν (f (α.symm y))) df (α a₀) :=
    hasStrictFDerivAt_writtenInExtChartAt hf a₀
  have hF2 : HasStrictFDerivAt (fun y => ρ (α.symm y))
      dρ (α a₀) :=
    hasStrictFDerivAt_writtenInExtChartAt hρ a₀
  -- the equation of the common points in charts
  let F : ℝ × EA × EuclideanSpace ℝ (Fin n) → EN × ℝ := fun z =>
    (ν (f (α.symm z.2.1)) - ψ z.2.2, z.2.2 0 - z.1 * ρ (α.symm z.2.1))
  set u₀ : ℝ × EA × EuclideanSpace ℝ (Fin n) := (0, α a₀, β b₀) with hu₀
  let P : ℝ × EA × EuclideanSpace ℝ (Fin n) →L[ℝ] EA :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let Q : ℝ × EA × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hP : HasStrictFDerivAt P P u₀ := P.hasStrictFDerivAt
  have hQ : HasStrictFDerivAt Q Q u₀ := Q.hasStrictFDerivAt
  let F' : ℝ × EA × EuclideanSpace ℝ (Fin n) →L[ℝ] EN × ℝ := (df.comp P - dg.comp Q).prod
    ((EuclideanSpace.proj (0 : Fin n)).comp Q -
      (u₀.1 • dρ.comp P + ρ (α.symm (P u₀)) • ContinuousLinearMap.fst ℝ ℝ _))
  have hF : HasStrictFDerivAt F F' u₀ := ((HasStrictFDerivAt.comp u₀ (f := P) hF1 hP).sub
    (HasStrictFDerivAt.comp u₀ (f := Q) hψ hQ)).prodMk
    (((EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasStrictFDerivAt.comp
      u₀ hQ).sub ((hasStrictFDerivAt_fst (𝕜 := ℝ) (p := u₀)).mul
        (HasStrictFDerivAt.comp u₀ (f := P) hF2 hP)))
  let D : (EA × EuclideanSpace ℝ (Fin n)) →L[ℝ] EN × ℝ :=
    (df.comp (ContinuousLinearMap.fst ℝ _ _) - dg.comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((EuclideanSpace.proj (0 : Fin n)).comp (ContinuousLinearMap.snd ℝ _ _))
  have hD : Bijective D := by
    have : ⇑D = Prod.map id (Equiv.neg ℝ) ∘ (fun w : EA × EuclideanSpace ℝ (Fin n) =>
        (sumDeriv IA (𝓡∂ n) IN f g a₀ b₀ w, w.2 0)) ∘ Prod.map id (Equiv.neg _) := by
      funext w
      refine Prod.ext ?_ (neg_neg _).symm
      refine (sub_eq_add_neg _ _).trans ?_
      exact congrArg (df w.1 + ·) (map_neg dg w.2).symm
    rw [this]
    exact (bijective_id.prodMap (Equiv.neg ℝ).bijective).comp
      (hT.comp (bijective_id.prodMap (Equiv.neg _).bijective))
  let De : (EA × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EN × ℝ :=
    (LinearEquiv.ofBijective D.toLinearMap hD).toContinuousLinearEquiv
  have hinv : (F'.comp (ContinuousLinearMap.inr ℝ ℝ _)).IsInvertible := by
    refine ⟨De, ContinuousLinearMap.ext fun w => Prod.ext rfl ?_⟩
    change w.2 0 = w.2 0 - ((0 : ℝ) * dρ w.1 + ρ (α.symm (P u₀)) * 0)
    ring
  let φ := hF.implicitFunctionOfProdDomain hinv
  have hφ : Tendsto φ (𝓝[≥] 0) (𝓝 (α a₀, β b₀)) :=
    (hF.tendsto_implicitFunctionOfProdDomain hinv).mono_left nhdsWithin_le_nhds
  have hF0 : F u₀ = 0 := by
    refine Prod.ext ?_ ?_
    · change ν (f (α.symm (α a₀))) - ψ (β b₀) = 0
      rw [hαl, hψe _ (hβ0 b₀), hβl, h₀, sub_self]
    · change β b₀ 0 - 0 * _ = (0 : ℝ)
      rw [hb, zero_mul, sub_zero]
  let ξ : ℝ → A × S := fun c => (α.symm (φ c).1, β.symm (φ c).2)
  have hφ1 : Tendsto (fun c => (φ c).1) (𝓝[≥] 0) (𝓝 (α a₀)) := (continuous_fst.tendsto _).comp hφ
  have hφ2 : Tendsto (fun c => (φ c).2) (𝓝[≥] 0) (𝓝 (β b₀)) := (continuous_snd.tendsto _).comp hφ
  have hξ1 : Tendsto (fun c => (ξ c).1) (𝓝[≥] 0) (𝓝 a₀) := by
    have := (continuousAt_extChartAt_symm (I := IA) a₀).tendsto.comp hφ1
    rwa [← hα, hαl] at this
  have hξ2 : Tendsto (fun c => (ξ c).2) (𝓝[≥] 0) (𝓝 b₀) := by
    have := (continuousAt_extChartAt_symm (I := 𝓡∂ n) b₀).tendsto.comp hφ2
    rwa [← hβ, hβl] at this
  -- the solution lies in the charts
  have hsol : ∀ᶠ c in 𝓝[≥] (0 : ℝ), (φ c).1 ∈ α.target ∧ (φ c).2 ∈ β.target := by
    have hpos : ∀ᶠ c in 𝓝[≥] (0 : ℝ), 0 ≤ (φ c).2 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (hF.eventually_apply_implicitFunctionOfProdDomain hinv),
        hξ1.eventually (hρ.continuous.continuousAt.eventually (lt_mem_nhds hρ₀))] with c hc h1 h2
      have h3 : (φ c).2 0 - c * ρ (ξ c).1 = 0 := congrArg Prod.snd (h1.trans hF0)
      rw [sub_eq_zero.1 h3]
      exact mul_nonneg hc h2.le
    have hr : ∀ᶠ c in 𝓝[≥] (0 : ℝ), (φ c).2 ∈ range (𝓡∂ n) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hpos
    exact (hφ1.eventually (extChartAt_target_mem_nhds a₀)).and
      ((tendsto_nhdsWithin_iff.2 ⟨hφ2, hr⟩).eventually (extChartAt_target_mem_nhdsWithin b₀))
  refine ⟨ξ, hξ1.prodMk_nhds hξ2, ?_⟩
  have hψq : Tendsto (fun q : ℝ × A × S => (q.1, α q.2.1, β q.2.2)) (𝓝[≥] 0 ×ˢ 𝓝 (a₀, b₀))
      (𝓝 u₀) := by
    rw [hu₀, nhds_prod_eq, nhds_prod_eq, nhds_prod_eq]
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMap
      ((continuousAt_extChartAt a₀).tendsto.prodMap (continuousAt_extChartAt b₀).tendsto)
  have ha : Tendsto (fun q : ℝ × A × S => q.2.1) (𝓝[≥] 0 ×ˢ 𝓝 (a₀, b₀)) (𝓝 a₀) :=
    (continuous_fst.tendsto _).comp tendsto_snd
  have hb' : Tendsto (fun q : ℝ × A × S => q.2.2) (𝓝[≥] 0 ×ˢ 𝓝 (a₀, b₀)) (𝓝 b₀) :=
    (continuous_snd.tendsto _).comp tendsto_snd
  filter_upwards [hψq.eventually (hF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv),
    tendsto_fst.eventually hsol, ha.eventually (extChartAt_source_mem_nhds (I := IA) a₀),
    hb'.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ n) b₀),
    ((hf.continuous.tendsto _).comp ha).eventually (extChartAt_source_mem_nhds (I := IN) (f a₀)),
    ((hg.continuous.tendsto _).comp hb').eventually
      (by rw [← h₀]; exact extChartAt_source_mem_nhds (I := IN) (f a₀) : ν.source ∈ 𝓝 (g b₀))]
    with q h1 h2 hqa hqb hqf hqg
  have h3 : F (q.1, α q.2.1, β q.2.2) =
      (ν (f q.2.1) - ν (g q.2.2), β q.2.2 0 - q.1 * ρ q.2.1) := by
    change (ν (f (α.symm (α q.2.1))) - ψ (β q.2.2), β q.2.2 0 - q.1 * ρ (α.symm (α q.2.1))) = _
    rw [hψe _ (hβ0 _), α.left_inv hqa, β.left_inv hqb]
  have h4 : ν (f q.2.1) = ν (g q.2.2) ↔ f q.2.1 = g q.2.2 := ν.injOn.eq_iff hqf hqg
  rw [h3, hF0, Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero, h4] at h1
  rw [h1]
  constructor
  · intro h
    refine Prod.ext ?_ ?_
    · exact ((congrArg (fun w => α.symm w.1) h).trans (α.left_inv hqa)).symm
    · exact ((congrArg (fun w => β.symm w.2) h).trans (β.left_inv hqb)).symm
  · intro h
    rw [h]
    exact Prod.ext (α.right_inv h2.1).symm (β.right_inv h2.2).symm

end Manifold
