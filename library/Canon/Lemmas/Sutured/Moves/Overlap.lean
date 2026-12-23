/-
Surfaces in a manifold with the same points in an open set.
-/
import Canon.Lemmas.Sutured.Moves.Transport

/-!
# The overlap of two surfaces

Two immersed embedded surfaces with the same points in an open set of the manifold are
diffeomorphic over it.  Circles, crossings and crossing charts pass from one to the other.

## Main results

* `Sutured.exists_overlap`: the partial diffeomorphism.
* `Sutured.exists_circles_overlap`: crossing circles pass over.
* `Sutured.exists_crossingChart_overlap`: crossing charts pass over, shrunk.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open Manifold3 (IsCrossingChart)
open HeegaardFloer.CurveFamily (Crosses)

noncomputable section

namespace Sutured

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S'] [ChartedSpace ℂ S']

/-- Over an open set where two immersed embedded surfaces have the same points they are
diffeomorphic. -/
theorem exists_overlap [Nonempty S] [Nonempty S'] {ι : S → N} {ι' : S' → N}
    (hι : ContMDiff 𝓘(ℝ, ℂ) J ∞ ι) (hι' : ContMDiff 𝓘(ℝ, ℂ) J ∞ ι')
    (he : Topology.IsEmbedding ι) (he' : Topology.IsEmbedding ι')
    (hd : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) J ι z))
    (hd' : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) J ι' z)) {V : Set N} (hV : IsOpen V)
    (hr : range ι ∩ V = range ι' ∩ V) :
    ∃ j : OpenPartialHomeomorph S S', j.source = ι ⁻¹' V ∧ j.target = ι' ⁻¹' V ∧
      (∀ x ∈ j.source, ι' (j x) = ι x) ∧ (∀ x ∈ j.target, ι (j.symm x) = ι' x) ∧
      (∀ x ∈ j.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ j x) ∧
      ∀ x ∈ j.source, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j x) := by
  have h1 : ∀ x, ι x ∈ V → ι' (Function.invFun ι' (ι x)) = ι x := fun x hx =>
    Function.invFun_eq (hr.subset ⟨mem_range_self x, hx⟩).1
  have h2 : ∀ x, ι' x ∈ V → ι (Function.invFun ι (ι' x)) = ι' x := fun x hx =>
    Function.invFun_eq (hr.symm.subset ⟨mem_range_self x, hx⟩).1
  have hs : ∀ x, ι x ∈ V → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => Function.invFun ι' (ι x)) x :=
    fun x hx => Manifold.contMDiffAt_of_immersion_comp hι' he'.isInducing (hd' _)
      ((hι x).congr_of_eventuallyEq
        ((hV.preimage he.continuous).mem_nhds hx |> eventually_of_mem <| h1))
  have hs' : ∀ x, ι' x ∈ V →
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => Function.invFun ι (ι' x)) x :=
    fun x hx => Manifold.contMDiffAt_of_immersion_comp hι he.isInducing (hd _)
      ((hι' x).congr_of_eventuallyEq
        ((hV.preimage he'.continuous).mem_nhds hx |> eventually_of_mem <| h2))
  let j : OpenPartialHomeomorph S S' :=
    { toFun := fun x => Function.invFun ι' (ι x)
      invFun := fun x => Function.invFun ι (ι' x)
      source := ι ⁻¹' V
      target := ι' ⁻¹' V
      map_source' := fun x hx => show ι' _ ∈ V by rw [h1 x hx]; exact hx
      map_target' := fun x hx => show ι _ ∈ V by rw [h2 x hx]; exact hx
      left_inv' := fun x hx => by
        show Function.invFun ι (ι' (Function.invFun ι' (ι x))) = x
        rw [h1 x hx, Function.leftInverse_invFun he.injective x]
      right_inv' := fun x hx => by
        show Function.invFun ι' (ι (Function.invFun ι (ι' x))) = x
        rw [h2 x hx, Function.leftInverse_invFun he'.injective x]
      open_source := hV.preimage he.continuous
      open_target := hV.preimage he'.continuous
      continuousOn_toFun := fun x hx => (hs x hx).continuousAt.continuousWithinAt
      continuousOn_invFun := fun x hx => (hs' x hx).continuousAt.continuousWithinAt }
  refine ⟨j, rfl, rfl, h1, h2, hs, fun x hx u v huv => hd x ?_⟩
  have heq : ι =ᶠ[𝓝 x] ι' ∘ j :=
    eventually_of_mem (j.open_source.mem_nhds hx) fun y hy => (h1 y hy).symm
  have hfd := (((hι' (j x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    (((hs x hx).mdifferentiableAt (by simp)).hasMFDerivAt :
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j x))).congr_of_eventuallyEq heq
  rw [hfd.mfderiv]
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) J ι' (j x)) huv

variable {n : ℕ} {j : OpenPartialHomeomorph S S'}

/-- Crossing circles inside the source of a local diffeomorphism pass to crossing circles. -/
theorem exists_circles_overlap [RiemannSurface S] [RiemannSurface S']
    (hj : ∀ x ∈ j.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ j x)
    (hjd : ∀ x ∈ j.source, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j x))
    {a b : Fin n → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hsa : ∀ i u, a i u ∈ j.source) (hsb : ∀ i u, b i u ∈ j.source) (h : Crosses a b) :
    (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (j ∘ a i)) ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (j ∘ b i)) ∧
      Crosses (fun i => j ∘ a i) fun i => j ∘ b i := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S' := HeegaardFloer.SmoothEmbedding.isManifold_real S'
  have hemb : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      (∀ u, c u ∈ j.source) → Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (j ∘ c) := by
    intro c hc hs
    refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (fun u => (hj _ (hs u)).comp u (hc.contMDiff u))
      (fun u v huv => hc.isEmbedding.injective (j.injOn (hs u) (hs v) huv)) fun u => ?_
    rw [mfderiv_comp u ((hj _ (hs u)).mdifferentiableAt (by simp))
      ((hc.contMDiff u).mdifferentiableAt (by simp))]
    exact (hjd _ (hs u)).comp
      ((hc.isImmersion.isImmersionAt u).injective_mfderiv (by simp))
  refine ⟨fun i => hemb (ha i) (hsa i), fun i => hemb (hb i) (hsb i), fun i k s t hst => ?_⟩
  have hst' : a i s = b k t := j.injOn (hsa i s) (hsb k t) hst
  have hvel : ∀ {c : Circle → S}, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c → ∀ u, c u ∈ j.source →
      HeegaardFloer.velocity (j ∘ c) u =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j (c u) (HeegaardFloer.velocity c u) := by
    intro c hc u hu
    have hd := FloerAnalysis.MOV.mdifferentiableAt_angle hc u 0
    have hjc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j (c (u * Circle.exp 0)) := by
      simpa using (hj _ hu).mdifferentiableAt (by simp)
    rw [FloerAnalysis.MOV.velocity_eq_mfderiv hd,
      FloerAnalysis.MOV.velocity_eq_mfderiv (c := j ∘ c) (MDifferentiableAt.comp (g := j) 0 hjc hd),
      show (fun θ => (j ∘ c) (u * Circle.exp θ)) = j ∘ fun θ => c (u * Circle.exp θ) from rfl,
      mfderiv_comp 0 hjc hd]
    exact DFunLike.congr_fun (congrArg (fun x => (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j x))
      (show c (u * Circle.exp 0) = c u by simp)) _
  rw [hvel (ha i).contMDiff s (hsa i s), hvel (hb k).contMDiff t (hsb k t), hst']
  refine (FloerAnalysis.MOV.im_conj_mul_apply
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j (b k t) : ℂ →L[ℝ] ℂ) _ _).trans_ne
    (mul_ne_zero ?_ (h i k s t hst'))
  intro h0
  have hlt := LinearMap.bot_lt_ker_of_det_eq_zero h0
  exact hlt.ne' (LinearMap.ker_eq_bot.2 (hjd _ (hsb k t)))

omit [ChartedSpace ℂ S] [ChartedSpace ℂ S'] in
/-- A crossing chart at a point of the source gives, shrunk, one at the image. -/
theorem exists_crossingChart_overlap {A B : Set S} {A' B' : Set S'}
    (hA : ∀ x ∈ j.source, j x ∈ A' ↔ x ∈ A) (hB : ∀ x ∈ j.source, j x ∈ B' ↔ x ∈ B)
    {p : S} (hp : p ∈ j.source) {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ A B p c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ c' : OpenPartialHomeomorph (univ : Set S') ℂ,
      IsCrossingChart univ A' B' (j p) c' ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((c.symm (r • z) : (univ : Set S)) : S) ∈ j.source ∧
        ((c'.symm z : (univ : Set S')) : S') =
          j ((c.symm (r • z) : (univ : Set S)) : S) := by
  obtain ⟨hct, hc0, hax⟩ := hc
  have hpre : ∀ᶠ z in 𝓝 (0 : ℂ), ((c.symm z : (univ : Set S)) : S) ∈ j.source := by
    have h1 : ContinuousAt (fun z => ((c.symm z : (univ : Set S)) : S)) 0 :=
      continuous_subtype_val.continuousAt.comp
        (c.continuousAt_symm (hct ▸ Metric.mem_ball_self one_pos))
    exact h1.eventually_mem (j.open_source.mem_nhds (hc0.symm ▸ hp))
  obtain ⟨r₀, hr₀, hr⟩ := Metric.mem_nhds_iff.1 hpre
  set r := min r₀ 1
  have hr0 : 0 < r := lt_min hr₀ one_pos
  have hsmul : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      r • z ∈ c.target ∧ ((c.symm (r • z) : (univ : Set S)) : S) ∈ j.source := by
    intro z hz
    have hn : ‖r • z‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.1 hz)
    exact ⟨hct ▸ mem_ball_zero_iff.2 (hn.trans_le (min_le_right _ _)),
      hr (mem_ball_zero_iff.2 (hn.trans_le (min_le_left _ _)))⟩
  set sc : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr0.ne')
  have hsc : ∀ z, sc.symm z = r • z := fun z => sc.symm_apply_eq.2 (inv_smul_smul₀ hr0.ne' z).symm
  set c₀ := (Homeomorph.Set.univ S').toOpenPartialHomeomorph.trans (j.symm.trans
    ((Homeomorph.Set.univ S).symm.toOpenPartialHomeomorph.trans
      (c.trans sc.toOpenPartialHomeomorph)))
  have ht : Metric.ball (0 : ℂ) 1 ⊆ c₀.target := fun z hz => by
    simp only [c₀, Homeomorph.toOpenPartialHomeomorph_target, mfld_simps, hsc]
    exact ⟨(hsmul z hz).1, (hsmul z hz).2⟩
  have hsymm : ∀ z, ((c₀.symm z : (univ : Set S')) : S') =
      j ((c.symm (r • z) : (univ : Set S)) : S) := fun z => by
    simp [c₀, hsc]
  refine ⟨r, hr0, min_le_right _ _, (c₀.symm.restrOpen (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball).symm,
    ⟨?_, ?_, fun z hz => ?_⟩, fun z hz => ⟨(hsmul z hz).2, ?_⟩⟩
  · exact inter_eq_right.2 ht
  · show ((c₀.symm 0 : (univ : Set S')) : S') = j p
    rw [hsymm, smul_zero, hc0]
  · show (((c₀.symm z : (univ : Set S')) : S') ∈ A' ↔ _) ∧
      (((c₀.symm z : (univ : Set S')) : S') ∈ B' ↔ _)
    rw [hsymm]
    obtain ⟨h1, h2⟩ := hax _ (hct ▸ (hsmul z hz).1)
    refine ⟨(hA _ (hsmul z hz).2).trans (h1.trans ?_), (hB _ (hsmul z hz).2).trans (h2.trans ?_)⟩
    · simp [Complex.real_smul, hr0.ne']
    · simp [Complex.real_smul, hr0.ne']
  · exact hsymm z

end Sutured
