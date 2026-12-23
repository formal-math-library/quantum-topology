/-
The framed secant of two points of a three-manifold.
-/
import Canon.Lemmas.Jacobi.Compactification.DividedDifference
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The framed secant

For a framing of the complement of a point of a compact three-manifold there is a map of pairs of
points to three-space, odd under the exchange, zero on the diagonal, whose derivative in the
second point at the diagonal is the framed direction.  So in the polar coordinates at the diagonal
it is the depth times a smooth function that is the framed direction at depth zero.

## Main definitions

* `Manifold3.KKT.chartDirection`: the framed direction of a vector given in a chart.

## Main results

* `Manifold3.KKT.exists_secant`: the secant.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The framed direction at `x` of the vector with coordinates `v` in the chart at `c`. -/
def chartDirection (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (c x : M) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  framedDirection c τ (extChartAt (𝓡 3) c x, v)

/-- The framed direction is additive in the vector. -/
theorem framedDirection_add (c : M) (z v w : E3) :
    framedDirection c τ (z, v + w) = framedDirection c τ (z, v) + framedDirection c τ (z, w) := by
  simp only [framedDirection]
  rw [map_add]
  exact map_add _ _ _

/-- The framed direction is homogeneous in the vector. -/
theorem framedDirection_smul (c : M) (z v : E3) (t : ℝ) :
    framedDirection c τ (z, t • v) = t • framedDirection c τ (z, v) := by
  simp only [framedDirection]
  rw [map_smul]
  exact map_smul _ _ _

/-- The framed direction of the zero vector. -/
theorem framedDirection_zero (c : M) (z : E3) : framedDirection c τ (z, 0) = 0 := by
  simpa using framedDirection_smul (τ := τ) c z 0 0

/-- The derivative of the framed direction at a zero vector. -/
theorem fderiv_framedDirection_zero (c : M) {p : E3}
    (hd : DifferentiableAt ℝ (framedDirection c τ) (p, 0)) (a b : E3) :
    fderiv ℝ (framedDirection c τ) (p, 0) (a, b) = framedDirection c τ (p, b) := by
  set Z := fderiv ℝ (framedDirection c τ) (p, 0)
  have h1 : Z (a, 0) = 0 := by
    have hc : HasFDerivAt (fun q : E3 => framedDirection c τ (q, (0 : E3)))
        (Z.comp (ContinuousLinearMap.inl ℝ E3 E3)) p :=
      HasFDerivAt.comp (f := fun q : E3 => (q, (0 : E3))) p hd.hasFDerivAt
        ((hasFDerivAt_id p).prodMk (hasFDerivAt_const (0 : E3) p))
    simp only [framedDirection_zero] at hc
    simpa using DFunLike.congr_fun (hc.unique (hasFDerivAt_const (0 : E3) p)) a
  have h2 : Z (0, b) = framedDirection c τ (p, b) := by
    let L : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
      { toFun := fun v => framedDirection c τ (p, v)
        map_add' := framedDirection_add c p
        map_smul' := fun t v => framedDirection_smul c p v t }
    have hc : HasFDerivAt (fun v : E3 => framedDirection c τ (p, v))
        (Z.comp (ContinuousLinearMap.inr ℝ E3 E3)) 0 :=
      HasFDerivAt.comp (f := fun v : E3 => (p, v)) (0 : E3) hd.hasFDerivAt
        ((hasFDerivAt_const p (0 : E3)).prodMk (hasFDerivAt_id 0))
    have hl : HasFDerivAt (fun v : E3 => framedDirection c τ (p, v)) L 0 :=
      L.hasFDerivAt
    simpa [L] using DFunLike.congr_fun (hc.unique hl) b
  rw [show (a, b) = (a, (0 : E3)) + (0, b) by simp, map_add, h1, h2, zero_add]

/-- The derivative of the framed direction in the vector. -/
theorem fderiv_linear_framedDirection (c : M) (z u : E3) :
    fderiv ℝ (fun v : E3 => framedDirection c τ (z, v)) 0 u = framedDirection c τ (z, u) := by
  let L : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    { toFun := fun v => framedDirection c τ (z, v)
      map_add' := framedDirection_add c z
      map_smul' := fun t v => framedDirection_smul c z v t }
  have h : HasFDerivAt (fun v : E3 => framedDirection c τ (z, v)) L 0 := L.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The framed direction does not depend on the chart in which the vector is given. -/
theorem chartDirection_tangentCoordChange {x₀ c x : M} (hx₀ : x ∈ (extChartAt (𝓡 3) x₀).source)
    (hc : x ∈ (extChartAt (𝓡 3) c).source) (v : E3) :
    chartDirection τ c x (tangentCoordChange (𝓡 3) x₀ c x v) =
      chartDirection τ x₀ x v := by
  simp only [chartDirection, framedDirection]
  rw [(extChartAt (𝓡 3) c).left_inv hc, (extChartAt (𝓡 3) x₀).left_inv hx₀,
    tangentCoordChange_comp ⟨⟨hx₀, hc⟩, mem_extChartAt_source x⟩]

variable [T2Space M] [CompactSpace M]

/-- **The framed secant exists.** -/
theorem exists_secant {a : M}
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ p (EuclideanSpace.single i 1)) {a}ᶜ) :
    ∃ D : M × M → EuclideanSpace ℝ (Fin 3),
      (∀ p : M × M, p.1 ≠ a → p.2 ≠ a → ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ D p) ∧
      (∀ x y, D (y, x) = -D (x, y)) ∧ (∀ x, D (x, x) = 0) ∧
      ∀ (x₀ : M), ∀ z ∈ (extChartAt (𝓡 3) x₀).target, (extChartAt (𝓡 3) x₀).symm z ≠ a →
        ∀ v, fderiv ℝ (fun w => D ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w))
          z v = framedDirection x₀ τ (z, v) := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) M
  set T := (ρ.locallyFinite.finite_nonempty_of_compact).toFinset with hT
  have hsum : ∀ x, ∑ c ∈ T, ρ c x = 1 := fun x => by
    rw [← ρ.sum_eq_one (mem_univ x), finsum_eq_sum_of_support_subset]
    intro c hc
    simp only [hT, Set.Finite.coe_toFinset]
    exact ⟨x, hc⟩
  have hsrc : ∀ c x, ρ c x ≠ 0 → x ∈ (extChartAt (𝓡 3) c).source := fun c x h => by
    rw [extChartAt_source]
    exact hρ c (subset_tsupport _ h)
  set den : M × M → ℝ := fun p => ∑ c ∈ T, (ρ c p.1 ^ 2 + ρ c p.2 ^ 2) with hden
  set term : M → M × M → E3 := fun c p => (ρ c p.1 * ρ c p.2) •
    (chartDirection τ c p.1 (extChartAt (𝓡 3) c p.2 - extChartAt (𝓡 3) c p.1) +
      chartDirection τ c p.2 (extChartAt (𝓡 3) c p.2 - extChartAt (𝓡 3) c p.1)) with hterm
  have hpos : ∀ p, den p ≠ 0 := fun p h => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ => add_nonneg (sq_nonneg (ρ c p.1)) (sq_nonneg (ρ c p.2)))).1 h
    have : ∑ c ∈ T, ρ c p.1 = 0 := Finset.sum_eq_zero fun c hc => by
      have := h0 c hc
      nlinarith [sq_nonneg (ρ c p.1), sq_nonneg (ρ c p.2)]
    rw [hsum] at this
    exact one_ne_zero this
  refine ⟨fun p => (den p)⁻¹ • ∑ c ∈ T, term c p, fun p h1 h2 => ?_, fun x y => ?_, fun x => ?_,
    fun x₀ z hz hza v => ?_⟩
  · have hρs : ∀ c, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ρ c) := fun c => (ρ c).contMDiff
    have hd : ContMDiffAt ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ den p := by
      refine ContMDiffAt.sum fun c _ => ?_
      exact ((((hρs c).comp contMDiff_fst).contMDiffAt).pow 2).add
        ((((hρs c).comp contMDiff_snd).contMDiffAt).pow 2)
    refine ContMDiffAt.smul (hd.inv₀ (hpos p)) (ContMDiffAt.sum fun c _ => ?_)
    by_cases hc : p.1 ∈ tsupport (ρ c) ∧ p.2 ∈ tsupport (ρ c)
    · have hc1 : p.1 ∈ (chartAt E3 c).source := hρ c hc.1
      have hc2 : p.2 ∈ (chartAt E3 c).source := hρ c hc.2
      have e1 : ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : M × M => extChartAt (𝓡 3) c q.1) p :=
        (contMDiffAt_extChartAt' hc1).comp p contMDiffAt_fst
      have e2 : ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : M × M => extChartAt (𝓡 3) c q.2) p :=
        (contMDiffAt_extChartAt' hc2).comp p contMDiffAt_snd
      have key : ∀ (f : M × M → E3) (y : M), y ∈ (chartAt E3 c).source → y ≠ a →
          f p = extChartAt (𝓡 3) c y → ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ f p →
          ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ (fun q : M × M => framedDirection c τ
            (f q, extChartAt (𝓡 3) c q.2 - extChartAt (𝓡 3) c q.1)) p := by
        intro f y hy hya hfy hf
        have hy' : y ∈ (extChartAt (𝓡 3) c).source := by rwa [extChartAt_source]
        have hfd : ContDiffAt ℝ ∞ (framedDirection c τ)
            (f p, extChartAt (𝓡 3) c p.2 - extChartAt (𝓡 3) c p.1) := by
          refine contDiffAt_framedDirection isOpen_compl_singleton hτ c ?_ ?_
          · rw [hfy]
            exact (extChartAt (𝓡 3) c).map_source hy'
          · rw [hfy, (extChartAt (𝓡 3) c).left_inv hy']
            exact hya
        exact hfd.contMDiffAt.comp p (hf.prodMk_space (e2.sub e1))
      exact ((((hρs c).comp contMDiff_fst).contMDiffAt).mul
        (((hρs c).comp contMDiff_snd).contMDiffAt)).smul
          ((key _ p.1 hc1 h1 rfl e1).add (key _ p.2 hc2 h2 rfl e2))
    · have hev : term c =ᶠ[𝓝 p] fun _ => 0 := by
        rcases not_and_or.1 hc with hc | hc
        · filter_upwards [continuousAt_fst.preimage_mem_nhds
            ((isClosed_tsupport _).isOpen_compl.mem_nhds hc)] with q hq
          simp [hterm, image_eq_zero_of_notMem_tsupport hq]
        · filter_upwards [continuousAt_snd.preimage_mem_nhds
            ((isClosed_tsupport _).isOpen_compl.mem_nhds hc)] with q hq
          simp [hterm, image_eq_zero_of_notMem_tsupport hq]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  · have hd : den (y, x) = den (x, y) := Finset.sum_congr rfl fun c _ => add_comm _ _
    simp only []
    rw [hd, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hterm]
    rw [← smul_neg, mul_comm, neg_add_rev]
    congr 2
    all_goals
      rw [← neg_sub, chartDirection, chartDirection, ← neg_one_smul ℝ (_ - _),
        framedDirection_smul, neg_one_smul]
  · simp [hterm, chartDirection, framedDirection_zero]
  · set s := extChartAt (𝓡 3) x₀ with hs
    set x := s.symm z with hx
    have hxs : x ∈ s.source := s.map_target hz
    have hsc : ContinuousAt s.symm z := continuousAt_extChartAt_symm'' hz
    have hρd : ∀ c, DifferentiableAt ℝ (fun w => ρ c (s.symm w)) z := fun c =>
      ((contMDiffAt_iff_contDiffAt.1 (((ρ c).contMDiff _).comp z
        ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hz)))).differentiableAt (by simp))
    have hdd : DifferentiableAt ℝ (fun w => den (x, s.symm w)) z := by
      simp only [hden]
      exact DifferentiableAt.fun_sum fun c _ => (differentiableAt_const _).fun_add ((hρd c).fun_pow 2)
    -- the derivative of a term
    have hd1 : ∀ c ∈ T, HasFDerivAt (fun w => term c (x, s.symm w))
        ((2 * ρ c x ^ 2) • fderiv ℝ (fun u => framedDirection x₀ τ (z, u)) 0) z := by
      intro c _
      by_cases hρx : ρ c x = 0
      · have hzero : (fun w => term c (x, s.symm w)) = fun _ => 0 :=
          funext fun w => by simp [hterm, hρx]
        rw [hzero]
        refine (hasFDerivAt_const (0 : E3) z).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
        simp [hρx]
      have hxc : x ∈ (extChartAt (𝓡 3) c).source := hsrc c x hρx
      set ψ : E3 → E3 := fun w => extChartAt (𝓡 3) c (s.symm w) with hψ
      have hψd : HasFDerivAt ψ (tangentCoordChange (𝓡 3) x₀ c x) z := by
        have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 3) (x := x₀) (y := c) (z := x)
          ⟨hxs, hxc⟩
        rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ, ← hs, hx,
          s.right_inv hz] at h
        exact h
      have hΔ : HasFDerivAt (fun w => ψ w - ψ z) (tangentCoordChange (𝓡 3) x₀ c x) z :=
        hψd.sub_const _
      have hψz : ψ z = extChartAt (𝓡 3) c x := rfl
      have hfd : DifferentiableAt ℝ (framedDirection c τ) (ψ z, 0) := by
        refine (contDiffAt_framedDirection isOpen_compl_singleton hτ c ?_ ?_).differentiableAt
          (by simp)
        · exact (extChartAt (𝓡 3) c).map_source hxc
        · simp only [hψz, (extChartAt (𝓡 3) c).left_inv hxc]
          exact hza
      have hA : HasFDerivAt (fun w => framedDirection c τ (ψ z, ψ w - ψ z))
          (fderiv ℝ (fun u => framedDirection x₀ τ (z, u)) 0) z := by
        have h := ((show DifferentiableAt ℝ (framedDirection c τ) (ψ z, ψ z - ψ z) by
          rwa [sub_self]).hasFDerivAt).comp z ((hasFDerivAt_const (ψ z) z).prodMk hΔ)
        refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          zero_apply, sub_self]
        rw [fderiv_framedDirection_zero c hfd, fderiv_linear_framedDirection x₀ z]
        have h' := chartDirection_tangentCoordChange (τ := τ) hxs hxc u
        rw [chartDirection, chartDirection, ← hs, hx, s.right_inv hz] at h'
        exact h'
      have hB : HasFDerivAt (fun w => framedDirection c τ (ψ w, ψ w - ψ z))
          (fderiv ℝ (fun u => framedDirection x₀ τ (z, u)) 0) z := by
        have h := ((show DifferentiableAt ℝ (framedDirection c τ) (ψ z, ψ z - ψ z) by
          rwa [sub_self]).hasFDerivAt).comp z (hψd.prodMk hΔ)
        refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, sub_self]
        rw [fderiv_framedDirection_zero c hfd, fderiv_linear_framedDirection x₀ z]
        have h' := chartDirection_tangentCoordChange (τ := τ) hxs hxc u
        rw [chartDirection, chartDirection, ← hs, hx, s.right_inv hz] at h'
        exact h'
      have hw : HasFDerivAt (fun w => ρ c x * ρ c (s.symm w))
          (fderiv ℝ (fun w => ρ c x * ρ c (s.symm w)) z) z :=
        ((hρd c).const_mul _).hasFDerivAt
      have h := hw.smul (hA.add hB)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
      simp [← hx, framedDirection_zero, sq, two_mul, add_smul]
    have hsumd := HasFDerivAt.fun_sum hd1
    have hinv : DifferentiableAt ℝ (fun w => (den (x, s.symm w))⁻¹) z := hdd.inv (hpos _)
    have hmain := hinv.hasFDerivAt.smul hsumd
    have hm : fderiv ℝ (fun w => (den (x, s.symm w))⁻¹ • ∑ c ∈ T, term c (x, s.symm w)) z = _ :=
      hmain.fderiv
    simp only []
    rw [hm]
    have h0 : ∑ c ∈ T, term c (x, s.symm z) = 0 := Finset.sum_eq_zero fun c _ => by
      simp [hterm, ← hx, chartDirection, framedDirection_zero]
    have hden' : den (x, s.symm z) = ∑ c ∈ T, 2 * ρ c x ^ 2 :=
      Finset.sum_congr rfl fun c _ => by simp only [← hx]; ring
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, h0, smul_zero, add_zero, sum_apply,
      fderiv_linear_framedDirection]
    rw [← Finset.sum_smul, smul_smul, ← hden', inv_mul_cancel₀ (hpos _), one_smul]

end Manifold3.KKT

end
