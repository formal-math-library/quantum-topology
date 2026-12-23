/-
Exteriors adapted to surfaces that are graphs near their boundary.
-/
import Canon.Knot.AdaptedExterior
import Canon.Lemmas.Knot.CarrierComponents
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exteriors adapted to a surface that is a graph near the link

If near each component a surface is, in some tube `S¹ × ℂ` about that component, the graph
`Im w = g(z, Re w)` over `Re w ≥ 0` of a continuous function with `g(z, 0) = 0`, then shearing and
shrinking the tubes gives exteriors of the link adapted to the surface, one for each small
radius.

## Main results

* `SkeinStructure.StateSurface.eventually_isExteriorAdaptedTo_of_graph`
* `SkeinStructure.StateSurface.exists_isExteriorAdaptedTo_of_graph`
-/

open scoped Manifold
open Metric Set Filter Topology

namespace SkeinStructure.StateSurface

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Two tubes about disjoint cores are disjoint near the cores. -/
theorem eventually_tubes_ne {X : Type*} [TopologicalSpace X] [T2Space X] {f g : Circle × ℂ → X}
    (hf : Continuous f) (hg : Continuous g)
    (h : Disjoint (f '' {p | p.2 = 0}) (g '' {p | p.2 = 0})) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 0, ∀ z z' : Circle, f (z, p.1) ≠ g (z', p.2) := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ × ℂ))
    (P := fun p (zz : Circle × Circle) => f (zz.1, p.1) ≠ g (zz.2, p.2)) fun zz _ => ?_).mono
    fun p hp z z' => hp (z, z') (mem_univ _)
  exact (isOpen_ne_fun
    (hf.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst)))
    (hg.comp ((continuous_snd.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)))).mem_nhds
    (h.ne_of_mem ⟨(zz.1, 0), rfl, rfl⟩ ⟨(zz.2, 0), rfl, rfl⟩)

/-- The plane squeezed into the disc of radius `2`, the closed unit disc left in place. -/
theorem exists_squeeze : ∃ Ψ : ℂ → ℂ, IsOpenEmbedding Ψ ∧ (∀ w, ‖w‖ ≤ 1 → Ψ w = w) ∧
    (∀ w, ‖Ψ w‖ < 2) ∧ ∀ w, ‖Ψ w‖ < 1 → ‖w‖ < 1 := by
  have hk : ∀ m : ℝ, 1 ≤ m → 0 < (2 * m - 1) / m ^ 2 := fun m hm =>
    div_pos (by linarith) (by positivity)
  have hnorm : ∀ w : ℂ, ‖((2 * max 1 ‖w‖ - 1) / max 1 ‖w‖ ^ 2) • w‖ =
      (2 * max 1 ‖w‖ - 1) / max 1 ‖w‖ ^ 2 * ‖w‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (hk _ (le_max_left _ _)).le]
  have hlt : ∀ w : ℂ, ‖((2 * max 1 ‖w‖ - 1) / max 1 ‖w‖ ^ 2) • w‖ < 2 := fun w => by
    rw [hnorm]
    rcases le_total ‖w‖ 1 with h | h
    · rw [max_eq_left h]
      norm_num
      linarith
    · rw [max_eq_right h, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  have hc1 : Continuous fun w : ℂ => (2 * max 1 ‖w‖ - 1) / max 1 ‖w‖ ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun w => by
      have := le_max_left 1 ‖w‖
      positivity
  have hc2 : Continuous fun u : ball (0 : ℂ) 2 =>
      (max 1 ‖(u : ℂ)‖ * (2 - max 1 ‖(u : ℂ)‖))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun u => (mul_pos (lt_max_of_lt_left one_pos)
      (sub_pos.2 (max_lt one_lt_two (mem_ball_zero_iff.1 u.2)))).ne'
  let e : ℂ ≃ₜ ball (0 : ℂ) 2 :=
    { toFun := fun w => ⟨((2 * max 1 ‖w‖ - 1) / max 1 ‖w‖ ^ 2) • w,
        mem_ball_zero_iff.2 (hlt w)⟩
      invFun := fun u => (max 1 ‖(u : ℂ)‖ * (2 - max 1 ‖(u : ℂ)‖))⁻¹ • (u : ℂ)
      left_inv := fun w => by
        simp only [hnorm, smul_smul]
        refine (congrArg (· • w) ?_).trans (one_smul ℝ w)
        rcases le_total ‖w‖ 1 with h | h
        · norm_num [max_eq_left h]
        · have h0 : 0 < ‖w‖ := by linarith
          have h1 : 2 * ‖w‖ - 1 ≠ 0 := by linarith
          rw [max_eq_right h, show (2 * ‖w‖ - 1) / ‖w‖ ^ 2 * ‖w‖ = (2 * ‖w‖ - 1) / ‖w‖ by
            field_simp, max_eq_right ((one_le_div h0).2 (by linarith)),
            show 2 - (2 * ‖w‖ - 1) / ‖w‖ = 1 / ‖w‖ by field_simp; ring]
          field_simp
      right_inv := fun u => by
        have hu := mem_ball_zero_iff.1 u.2
        have hm : 0 < 2 - max 1 ‖(u : ℂ)‖ := sub_pos.2 (max_lt one_lt_two hu)
        refine Subtype.ext ?_
        show ((2 * max 1 ‖(max 1 ‖(u : ℂ)‖ * (2 - max 1 ‖(u : ℂ)‖))⁻¹ • (u : ℂ)‖ - 1) /
          max 1 ‖(max 1 ‖(u : ℂ)‖ * (2 - max 1 ‖(u : ℂ)‖))⁻¹ • (u : ℂ)‖ ^ 2) •
            (max 1 ‖(u : ℂ)‖ * (2 - max 1 ‖(u : ℂ)‖))⁻¹ • (u : ℂ) = (u : ℂ)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
        refine (congrArg (· • (u : ℂ)) ?_).trans (one_smul ℝ _)
        rcases le_total ‖(u : ℂ)‖ 1 with h | h
        · norm_num [max_eq_left h]
        · rw [max_eq_right h] at hm ⊢
          have h0 : 0 < ‖(u : ℂ)‖ := by linarith
          rw [show (‖(u : ℂ)‖ * (2 - ‖(u : ℂ)‖))⁻¹ * ‖(u : ℂ)‖ = 1 / (2 - ‖(u : ℂ)‖) by
            field_simp, max_eq_right ((one_le_div hm).2 (by linarith))]
          field_simp
          ring
      continuous_toFun := (hc1.smul continuous_id).subtype_mk _
      continuous_invFun := hc2.smul continuous_subtype_val }
  refine ⟨fun w => (e w : ℂ), isOpen_ball.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,
    fun w hw => ?_, hlt, fun w hw => ?_⟩
  · show ((2 * max 1 ‖w‖ - 1) / max 1 ‖w‖ ^ 2) • w = w
    norm_num [max_eq_left hw]
  · by_contra h
    push Not at h
    replace hw : ‖((2 * max 1 ‖w‖ - 1) / max 1 ‖w‖ ^ 2) • w‖ < 1 := hw
    rw [hnorm, max_eq_right h, div_mul_eq_mul_div, div_lt_one (by positivity)] at hw
    nlinarith

/-- **The adapted exteriors of a graph.** If in tubes about the components the surface is the
graph of a continuous function over a half-plane that vanishes on the link, then for every small
`ρ` the points off the `ρ`-discs moved onto the graph form an exterior adapted to it. -/
theorem eventually_isExteriorAdaptedTo_of_graph
    (μ : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hμ : ∀ i, IsOpenEmbedding (μ i)) (hcore : ∀ i, μ i '' {p | p.2 = 0} = range (L i))
    (g : Fin n → C(Circle × ℝ, ℝ)) (hg : ∀ i z, g i (z, 0) = 0)
    (hF : ∀ i, ∀ᶠ w : ℂ in 𝓝 0, ∀ z : Circle,
      μ i (z, w) ∈ F ↔ 0 ≤ w.re ∧ w.im = g i (z, w.re)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), L.IsExteriorAdaptedTo F
      (⋃ i, μ i '' {p | ‖p.2 - (g i (p.1, max p.2.re 0) : ℝ) * Complex.I‖ < ρ})ᶜ := by
  -- the shear that carries the radius onto the graph
  let sh : Fin n → Circle × ℂ ≃ₜ Circle × ℂ := fun i =>
    { toFun := fun p => (p.1, p.2 + (g i (p.1, max p.2.re 0) : ℝ) * Complex.I)
      invFun := fun p => (p.1, p.2 - (g i (p.1, max p.2.re 0) : ℝ) * Complex.I)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hsh0 : ∀ i z, sh i (z, 0) = (z, 0) := fun i z => by simp [sh, hg]
  have hre : ∀ i p, (sh i p).2.re = p.2.re := fun i p => by simp [sh]
  -- a radius that keeps the sheared tubes small
  have hsmall : ∀ i, ∀ P : ℂ → Prop, (∀ᶠ w in 𝓝 0, P w) →
      ∀ᶠ w in 𝓝 0, ∀ z : Circle, P (sh i (z, w)).2 := by
    intro i P hP
    refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
      (P := fun w z => P (sh i (z, w)).2) fun z _ => ?_).mono fun w hw z => hw z (mem_univ z)
    exact ((continuous_snd.comp ((sh i).continuous.comp continuous_swap)).tendsto'
      (0, z) 0 (by simp [hsh0])).eventually hP
  have hdis : ∀ i j, ∀ᶠ p : ℂ × ℂ in 𝓝 0, i ≠ j →
      ∀ z z' : Circle, μ i (z, p.1) ≠ μ j (z', p.2) := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun p h => absurd hij h
    · exact (eventually_tubes_ne (hμ i).continuous (hμ j).continuous
        (by rw [hcore, hcore]; exact L.pairwise_disjoint_range hij)).mono fun p hp _ => hp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 <|
    (eventually_all.2 fun i => eventually_all.2 fun j => hdis i j)
  obtain ⟨R, hR, hRball⟩ := Metric.eventually_nhds_iff.1 <|
    (eventually_all.2 fun i => hsmall i _ ((hF i).and (ball_mem_nhds (0 : ℂ) hδ)))
  obtain ⟨Ψ, hΨ, hΨid, hΨ2, hΨ1⟩ := exists_squeeze
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with ρ ⟨hρ, hρR⟩
  -- the shrunk tubes
  let shrink : Circle × ℂ → Circle × ℂ := fun p => (p.1, (ρ : ℂ) * Ψ p.2)
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hshrink : IsOpenEmbedding shrink :=
    IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ _ hρ0).isOpenEmbedding.comp hΨ)
  have hnorm : ∀ v : ℂ, ‖(ρ : ℂ) * v‖ = ρ * ‖v‖ := fun v => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hlt : ∀ p, ‖(shrink p).2‖ < R := fun p => by
    rw [hnorm]
    nlinarith [hΨ2 p.2]
  have himage : ∀ i, (fun p => μ i (sh i (shrink p))) '' {p | ‖p.2‖ < 1} =
      μ i '' {p | ‖p.2 - (g i (p.1, max p.2.re 0) : ℝ) * Complex.I‖ < ρ} := fun i => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, w⟩, (hw : ‖w‖ < 1), rfl⟩
      refine ⟨_, ?_, rfl⟩
      show ‖((sh i).symm (sh i (shrink (z, w)))).2‖ < ρ
      rw [(sh i).symm_apply_apply, hnorm, hΨid w hw.le]
      exact mul_lt_of_lt_one_right hρ hw
    · rintro _ ⟨q, hq, rfl⟩
      replace hq : ‖((sh i).symm q).2‖ < ρ := hq
      set v := ((sh i).symm q).2 / (ρ : ℂ) with hv
      have hv1 : ‖v‖ < 1 := by
        rwa [hv, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]
      refine ⟨(q.1, v), hv1, congrArg (μ i) ?_⟩
      rw [show shrink (q.1, v) = (sh i).symm q from Prod.ext rfl (by
        show (ρ : ℂ) * Ψ v = _
        rw [hΨid v hv1.le, hv, mul_div_cancel₀ _ hρ0]), (sh i).apply_symm_apply]
  refine ⟨fun i p => μ i (sh i (shrink p)),
    fun i => (hμ i).comp ((sh i).isOpenEmbedding.comp hshrink), fun i => ?_, fun i j hij => ?_,
    fun i => ⟨ContinuousMap.const _ 1, fun z w hw => ?_⟩, by simp only [himage]⟩
  · have h0 : ∀ z : Circle, sh i (shrink (z, 0)) = (z, 0) := fun z => by
      rw [show shrink (z, 0) = (z, 0) by simp [shrink, hΨid], hsh0]
    rw [← hcore i]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, w⟩, (rfl : w = 0), rfl⟩
      exact ⟨(z, 0), rfl, (congrArg (μ i) (h0 z)).symm⟩
    · rintro _ ⟨⟨z, w⟩, (rfl : w = 0), rfl⟩
      exact ⟨(z, 0), rfl, congrArg (μ i) (h0 z)⟩
  · show Disjoint _ _
    rw [disjoint_range_iff]
    intro p q
    refine hball (y := ((sh i (shrink p)).2, (sh j (shrink q)).2)) ?_ i j hij _ _
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt
      (mem_ball_zero_iff.1 (hRball (y := (shrink p).2) (by
        rw [dist_zero_right]; exact hlt p) i p.1).2)
      (mem_ball_zero_iff.1 (hRball (y := (shrink q).2) (by
        rw [dist_zero_right]; exact hlt q) j q.1).2)
  · have h1 := (hRball (y := (shrink (z, w)).2) (by
      rw [dist_zero_right]; exact hlt (z, w)) i z).1 z
    simp only [ContinuousMap.const_apply, Circle.coe_one, mul_one]
    refine h1.trans ⟨fun ⟨ha, hb⟩ => ?_, fun hp => ?_⟩
    · rw [hre] at ha hb
      simp only [shrink, hΨid w hw, Complex.re_ofReal_mul] at ha hb
      have hw0 : 0 ≤ w.re := nonneg_of_mul_nonneg_right ha hρ
      simp [sh, max_eq_left ha, hρ.ne'] at hb
      rw [show w = (w.re : ℂ) from Complex.ext rfl hb, Complex.norm_real,
        Real.norm_of_nonneg hw0]
    · have hw0 : 0 ≤ w.re := by rw [hp, Complex.ofReal_re]; exact norm_nonneg w
      have him : w.im = 0 := by rw [hp, Complex.ofReal_im]
      have ha : 0 ≤ ρ * w.re := mul_nonneg hρ.le hw0
      exact ⟨by simp [sh, shrink, hΨid w hw, ha],
        by simp [sh, shrink, hΨid w hw, him, max_eq_left ha]⟩

/-- **Adapted exteriors from graphs.** If in tubes about the components the surface is the graph
of a continuous function over a half-plane that vanishes on the link, there is an exterior
adapted to it. -/
theorem exists_isExteriorAdaptedTo_of_graph
    (μ : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hμ : ∀ i, IsOpenEmbedding (μ i)) (hcore : ∀ i, μ i '' {p | p.2 = 0} = range (L i))
    (g : Fin n → C(Circle × ℝ, ℝ)) (hg : ∀ i z, g i (z, 0) = 0)
    (hF : ∀ i, ∀ᶠ w : ℂ in 𝓝 0, ∀ z : Circle,
      μ i (z, w) ∈ F ↔ 0 ≤ w.re ∧ w.im = g i (z, w.re)) :
    ∃ E, L.IsExteriorAdaptedTo F E :=
  let ⟨_, hρ⟩ := (eventually_isExteriorAdaptedTo_of_graph μ hμ hcore g hg hF).exists
  ⟨_, hρ⟩

end SkeinStructure.StateSurface
