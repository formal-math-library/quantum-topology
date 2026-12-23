/-
Lemmas only: maps of manifolds with boundary that leave each other at their boundaries.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.StrictCharts

/-!
# Moving maps near their boundaries

Two maps of manifolds with boundary take their boundaries to one submanifold.  When the first map
moves, in a direction independent of the submanifold and of the directions in which the two maps
leave it, it leaves the second one near a common boundary point.

## Main results

* `Manifold.eventually_eq_zero_of_apply_eq`: the common points near a submanifold.
* `Manifold.eventually_eq_zero_and_mem_boundary`: those near a common boundary point.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function Asymptotics

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

section Filter

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
  {EW HW W : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW] [TopologicalSpace HW]
  {IW : ModelWithCorners ℝ EW HW} [TopologicalSpace W] [ChartedSpace HW W]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- Let the maps `f` and `g` take the points `q`, `w` to one point, and points `q'`, `w'` near them
to an embedded submanifold.  Let the steps from `q'` to `q` and from `w'` to `w` depend linearly on
`a`, in charts, and let their images and the tangent vectors of the submanifold be independent.
Then there are no such steps near the submanifold. -/
theorem eventually_eq_zero_of_apply_eq {f : Q → X} {g : W → X} {i : M → X} {q₀ : Q} {w₀ : W}
    {m₀ : M} (hf : ContMDiffAt IQ 𝓘(ℝ, E) 1 f q₀) (hg : ContMDiffAt IW 𝓘(ℝ, E) 1 g w₀)
    (hi : Topology.IsEmbedding i) (hi' : ContMDiffAt IM 𝓘(ℝ, E) 1 i m₀) (hm : i m₀ = f q₀)
    (hfg₀ : f q₀ = g w₀) {ι : Type*} {l : Filter ι} {q q' : ι → Q} {w w' : ι → W}
    (hq : Tendsto q l (𝓝 q₀)) (hq' : Tendsto q' l (𝓝 q₀)) (hw : Tendsto w l (𝓝 w₀))
    (hw' : Tendsto w' l (𝓝 w₀)) (hfi : ∀ᶠ x in l, f (q' x) ∈ range i)
    (hgi : ∀ᶠ x in l, g (w' x) ∈ range i) (hfg : ∀ᶠ x in l, f (q x) = g (w x))
    {a : ι → A} {φ : A →L[ℝ] EQ} {ψ : A →L[ℝ] EW}
    (hφ : ∀ᶠ x in l, extChartAt IQ q₀ (q x) - extChartAt IQ q₀ (q' x) = φ (a x))
    (hψ : ∀ᶠ x in l, extChartAt IW w₀ (w x) - extChartAt IW w₀ (w' x) = ψ (a x))
    (hT : ∀ (d : F) (v : A), (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) i m₀) d +
      (show EQ →L[ℝ] E from mfderiv IQ 𝓘(ℝ, E) f q₀) (φ v) -
      (show EW →L[ℝ] E from mfderiv IW 𝓘(ℝ, E) g w₀) (ψ v) = 0 → (d, v) = 0) :
    ∀ᶠ x in l, a x = 0 := by
  set Di : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) i m₀
  set Df : EQ →L[ℝ] E := mfderiv IQ 𝓘(ℝ, E) f q₀
  set Dg : EW →L[ℝ] E := mfderiv IW 𝓘(ℝ, E) g w₀
  let T : F × A →ₗ[ℝ] E := (Di.coprod (Df.comp φ - Dg.comp ψ)).toLinearMap
  have hT' : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx => hT x.1 x.2 (by
    rw [add_sub_assoc]
    exact hx)
  -- the points of the submanifold below
  obtain ⟨μ, hμ, hμ'⟩ := exists_tendsto_lift hi hfi (hm ▸ hf.continuousAt.tendsto.comp hq')
  obtain ⟨ν, hν, hν'⟩ := exists_tendsto_lift hi hgi
    (hm.trans hfg₀ ▸ hg.continuousAt.tendsto.comp hw')
  have o₁ := (isLittleO_extChartAt hi' hm).comp_tendsto (hμ.prodMk hν)
  have o₂ := (isLittleO_extChartAt hf rfl).comp_tendsto (hq.prodMk hq')
  have o₃ := (isLittleO_extChartAt hg hfg₀.symm).comp_tendsto (hw.prodMk hw')
  let ξ : ι → F × A := fun x => (extChartAt IM m₀ (μ x) - extChartAt IM m₀ (ν x), a x)
  have b₁ : (fun x => extChartAt IM m₀ (μ x) - extChartAt IM m₀ (ν x)) =O[l] ξ :=
    isBigO_of_le _ fun x => norm_fst_le (ξ x)
  have ha : a =O[l] ξ := isBigO_of_le _ fun x => norm_snd_le (ξ x)
  have b₂ : (fun x => extChartAt IQ q₀ (q x) - extChartAt IQ q₀ (q' x)) =O[l] ξ :=
    ((φ.isBigO_comp a l).trans ha).congr' (hφ.mono fun x hx => hx.symm) EventuallyEq.rfl
  have b₃ : (fun x => extChartAt IW w₀ (w x) - extChartAt IW w₀ (w' x)) =O[l] ξ :=
    ((ψ.isBigO_comp a l).trans ha).congr' (hψ.mono fun x hx => hx.symm) EventuallyEq.rfl
  have hξ : (fun x => T (ξ x)) =o[l] ξ := by
    refine (((o₃.trans_isBigO b₃).sub (o₂.trans_isBigO b₂)).sub (o₁.trans_isBigO b₁)).congr' ?_
      EventuallyEq.rfl
    filter_upwards [hφ, hψ, hμ', hν', hfg] with x h₂ h₃ h₁ h₁' hx
    simp only [comp_apply, h₁, h₁', hx, h₂, h₃]
    change _ - Dg (ψ (a x)) - (_ - Df (φ (a x))) - (_ - Di _) =
      Di _ + (Df (φ (a x)) - Dg (ψ (a x)))
    abel
  exact (eventually_eq_zero_of_isLittleO hT' hξ).mono fun x hx => congrArg Prod.snd hx

end Filter

variable {n k : ℕ} [NeZero n] [NeZero k]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace k) W] [IsManifold (𝓡∂ k) ∞ W]

/-- Let `Φ t` and `g` be maps of manifolds with boundary, both with the boundary on an embedded
submanifold `L` for `t = 0`.  At a common point of the boundaries let the tangent vectors of `L`,
the velocity of `Φ` and vectors pointing into the two manifolds be independent.  Then nearby `Φ t`
meets `g` only for `t = 0`, and on its boundary. -/
theorem eventually_eq_zero_and_mem_boundary {Φ : ℝ × S → X}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, E) 1 Φ) {g : W → X}
    (hg : ContMDiff (𝓡∂ k) 𝓘(ℝ, E) 1 g) {i : M → X} (hi : Topology.IsEmbedding i)
    (hi' : ContMDiff IM 𝓘(ℝ, E) 1 i) (hΦi : ∀ p ∈ (𝓡∂ n).boundary S, Φ (0, p) ∈ range i)
    (hgi : ∀ w ∈ (𝓡∂ k).boundary W, g w ∈ range i) {p : S} (hp : p ∈ (𝓡∂ n).boundary S) {w : W}
    (hw : w ∈ (𝓡∂ k).boundary W) {m : M} (hm : i m = Φ (0, p)) (hpw : Φ (0, p) = g w)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a 0 = 1) {b : EuclideanSpace ℝ (Fin k)} (hb : b 0 = 1)
    (hT : ∀ (d : F) (t y r : ℝ), (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) i m) d +
      (show ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] E from
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, E) Φ (0, p)) (t, y • a) -
      r • (show EuclideanSpace ℝ (Fin k) →L[ℝ] E from mfderiv (𝓡∂ k) 𝓘(ℝ, E) g w) b = 0 →
      (d, t, y, r) = 0) :
    ∀ᶠ x : ℝ × S × W in 𝓝 (0, p, w), Φ (x.1, x.2.1) = g x.2.2 →
      x.1 = 0 ∧ x.2.1 ∈ (𝓡∂ n).boundary S := by
  obtain ⟨π, hπ, hπ'⟩ := exists_tendsto_boundary hp ha
  obtain ⟨ρ, hρ, hρ'⟩ := exists_tendsto_boundary hw hb
  let l := 𝓝 ((0 : ℝ), p, w) ⊓ 𝓟 {x : ℝ × S × W | Φ (x.1, x.2.1) = g x.2.2}
  have t₀ : Tendsto Prod.fst l (𝓝 0) := (continuous_fst.tendsto _).mono_left inf_le_left
  have t₁ : Tendsto (fun x : ℝ × S × W => x.2.1) l (𝓝 p) :=
    ((continuous_fst.comp continuous_snd).tendsto _).mono_left inf_le_left
  have t₂ : Tendsto (fun x : ℝ × S × W => x.2.2) l (𝓝 w) :=
    ((continuous_snd.comp continuous_snd).tendsto _).mono_left inf_le_left
  have h := eventually_eq_zero_of_apply_eq (l := l) (hΦ (0, p)) (hg w) hi (hi' m) hm hpw
    (t₀.prodMk_nhds t₁) (tendsto_const_nhds.prodMk_nhds (hπ.comp t₁)) t₂ (hρ.comp t₂)
    ((t₁.eventually hπ').mono fun x hx => hΦi _ hx.1)
    ((t₂.eventually hρ').mono fun x hx => hgi _ hx.1) (mem_inf_of_right (mem_principal_self _))
    (a := fun x => (x.1, extChartAt (𝓡∂ n) p x.2.1 0, extChartAt (𝓡∂ k) w x.2.2 0))
    (φ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight a))
    (ψ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight b)
    ((t₁.eventually hπ').mono fun x hx => ?_) ((t₂.eventually hρ').mono fun x hx => hx.2)
    fun d v hv => ?_
  · have hs : ∀ᶠ x : ℝ × S × W in 𝓝 (0, p, w), x.2.1 ∈ (extChartAt (𝓡∂ n) p).source :=
      (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds p)
    filter_upwards [eventually_inf_principal.1 h, hs] with x hx hs hx'
    have h0 := hx hx'
    refine ⟨congrArg (fun y => y.1) h0, ?_⟩
    rw [extChartAt_source] at hs
    exact (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hs).2 (congrArg (fun y => y.2.1) h0)
  · rw [extChartAt_prod]
    exact Prod.ext (sub_zero x.1) hx.2
  · exact hT d v.1 v.2.1 v.2.2 (by rw [← map_smul]; exact hv)

end Manifold
