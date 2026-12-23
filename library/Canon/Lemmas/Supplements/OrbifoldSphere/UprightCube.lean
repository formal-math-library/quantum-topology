/-
An upright cube about a point where a ribbon goes up.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Realisation.CubeSquash
import Canon.Lemmas.FurtherNotions.CubeReplace.AllCubes
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.StrandTube
import Canon.RibbonDiagram.Figure

/-!
# Upright cubes about the ribbons of a diagram

About a point where a ribbon goes up there is a cube, bent as little as one likes, whose vertical
lines go up and in which the diagram is one vertical strand.

## Main results

* `Supplements.exists_uprightCube`.
-/

open CategoryTheory Set Metric RibbonGraphB FurtherNotions.CubeReplace
open scoped ContDiff Topology

noncomputable section

universe v u

namespace Supplements

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coloured points of a single strand: the segment of the axis of the cube. -/
theorem mem_figure_id_iff {c : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (RibbonDiagramB.id (FreeMonoidalCategory.of (c, true))).figure.1 ↔
      ∃ t, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧ ∃ x > (0 : ℝ), ∃ y > (0 : ℝ),
        ∃ w : ℝ, z = ((1 / 2, 1 / 2, t), (0, 0, x), (y, 0, w), c) := by
  have ht : ∀ t : ℝ, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 :=
    fun t => by
      simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
      norm_num
  simp only [ht]
  simp [RibbonDiagramB.figure, Boundary.cylinder, RibbonDiagramB.boundary, RibbonDiagramB.point,
    outward]

variable {A B : Boundary C} (D : Diagram A B)

/-- **An upright cube about a point where a ribbon goes up.** -/
theorem exists_uprightCube (ρ : Fin D.graph.ribbons) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hup : 0 < (outward (D.graph.dir ρ) • deriv (D.strand ρ) s₀).2.2) {N : Set (ℝ × ℝ × ℝ)}
    (hN : IsOpen N) (hmem : D.strand ρ s₀ ∈ N) :
    ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Φ ∧ (∀ p, Φ p ∈ N) ∧
      (∀ p, spaceManifoldOrientation.PreservesAt spaceManifoldOrientation Φ p) ∧
      InjOn Φ (Icc 0 1) ∧ (∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < (fderiv ℝ Φ p (0, 0, 1)).2.2) ∧
      D.strand ρ s₀ ∈ Φ '' Icc 0 1 ∧
      MeetsIn D.figure Φ
        (RibbonDiagramB.id (FreeMonoidalCategory.of (D.colouring.ribbon ρ, true))).figure := by
  obtain ⟨Ψ, U, hUo, hU, hΨ, hinj, hmaps, hc, hpos, hplaque, hfig⟩ :=
    D.exists_strandTube ρ hs₀ hN hmem one_pos
  let c : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2)
  have hcU : c ∈ U := hU (mem_closedBall_self zero_le_one)
  -- the axis goes up at the centre
  have hup' : 0 < (fderiv ℝ Ψ c (0, 0, 1)).2.2 := by
    obtain ⟨⟨r, s, hs, x, hx, y, -, w, h⟩, -⟩ := (hfig {c} (singleton_subset_iff.2 hcU)).superset
      ⟨_, ⟨1 / 2, rfl, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, -⟩ := h
    obtain ⟨rfl, rfl | ⟨-, h3⟩⟩ := D.strand_injective r ρ s s₀ hs (Ioo_subset_Icc_self hs₀)
      (h1.symm.trans hc)
    · rw [show c = (1 / 2, 1 / 2, 1 / 2) from rfl, h2, mul_smul]
      exact mul_pos hx hup
    · rcases abs_eq (zero_le_one' ℝ) |>.1 h3 with h3 | h3 <;> linarith [hs.1, hs.2, hs₀.1, hs₀.2]
  have hcont : Continuous fun p => (fderiv ℝ Ψ p (0, 0, 1)).2.2 :=
    ((hΨ.continuous_fderiv (by simp)).clm_apply continuous_const).snd.snd
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hUo.eventually_mem hcU).and (continuousAt_const.eventually_lt hcont.continuousAt hup'))
  -- a smaller cube about the centre
  let a : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => c + δ • (p - c)
  have ha : ∀ p ∈ ball c 1, a p ∈ ball c δ := fun p hp => by
    rw [mem_ball, dist_eq_norm] at hp ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ hp
  have hac : ContDiff ℝ ∞ a := contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul δ)
  have had : ∀ p, HasFDerivAt a (δ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p := fun p =>
    (((hasFDerivAt_id p).sub_const c).const_smul δ).const_add c
  have hcube : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ ball c 1 := fun p hp => by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hp
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
    rw [mem_ball, dist_eq_norm]
    simp only [c, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_lt_iff, abs_lt]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨s, hs, hdet, hid, hsU⟩ := LatticeConjectures.Skein.exists_cubeSquash isOpen_ball hcube
  have hmem' : ∀ p, a (s p) ∈ U := fun p => (hball _ (ha _ (hsU p))).1
  have hev : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ψ ∘ a ∘ s =ᶠ[𝓝 p] Ψ ∘ a := fun p hp =>
    (hid p hp).fun_comp (Ψ ∘ a)
  have hfd : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ v, fderiv ℝ (Ψ ∘ a ∘ s) p v =
      fderiv ℝ Ψ (a p) (δ • v) := fun p hp v => by
    rw [(hev p hp).fderiv_eq,
      ((hΨ.differentiable (by simp) (a p)).hasFDerivAt.comp p (had p)).fderiv]
    rfl
  have himage : (Ψ ∘ a ∘ s) '' Icc 0 1 = Ψ '' (a '' Icc 0 1) := by
    rw [← image_comp]
    exact image_congr fun p hp => (hev p hp).self_of_nhds
  have haU : a '' Icc 0 1 ⊆ U := image_subset_iff.2 fun p hp => (hball _ (ha _ (hcube hp))).1
  have hainj : Function.Injective a := fun p q h =>
    sub_left_injective (smul_right_injective _ hδ.ne' (add_left_cancel h))
  refine ⟨Ψ ∘ a ∘ s, hΨ.comp (hac.comp hs), fun p => hmaps (hmem' p), fun p => ?_,
    fun p hp q hq h => ?_, fun p hp => ?_, ?_, Set.ext fun z => ?_, ?_⟩
  · have h1 : spaceManifoldOrientation.PreservesAt spaceManifoldOrientation a (s p) :=
      preservesAt_space_of_det3_pos (by
        rw [(had _).fderiv]
        simpa [det3] using mul_pos hδ (mul_pos hδ hδ))
    have h2 : spaceManifoldOrientation.PreservesAt spaceManifoldOrientation (a ∘ s) p :=
      h1.comp (preservesAt_space_of_det3_pos (hdet p)) (had _).differentiableAt.mdifferentiableAt
        (hs.differentiable (by simp) p).mdifferentiableAt
    exact Manifold.Orientation.PreservesAt.comp (f := a ∘ s) (hpos _ (hmem' p)) h2
      (hΨ.differentiable (by simp) _).mdifferentiableAt
      ((hac.comp hs).differentiable (by simp) p).mdifferentiableAt
  · rw [(hev p hp).self_of_nhds, (hev q hq).self_of_nhds] at h
    exact hainj (hinj (haU (mem_image_of_mem a hp)) (haU (mem_image_of_mem a hq)) h)
  · rw [hfd p hp, map_smul]
    exact mul_pos hδ (hball _ (ha _ (hcube hp))).2
  · rw [himage, ← hc]
    exact ⟨c, ⟨c, by norm_num [c, Prod.le_def], by simp [a]⟩, rfl⟩
  · rw [himage]
    refine (Set.ext_iff.1 (hfig _ haU) z).trans ⟨?_, ?_⟩
    · rintro ⟨_, ⟨t, ⟨p, hp, hpt⟩, x, hx, y, hy, w, rfl⟩, rfl⟩
      have hp' : p = (1 / 2, 1 / 2, p.2.2) := by
        have h1 : δ * (p.1 - 1 / 2) = 0 := by
          have := congrArg Prod.fst hpt
          simp only [a, c, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at this
          linarith
        have h2 : δ * (p.2.1 - 1 / 2) = 0 := by
          have := congrArg (fun q => q.2.1) hpt
          simp only [a, c, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.fst_add, Prod.smul_fst,
            Prod.fst_sub, smul_eq_mul] at this
          linarith
        rw [mul_eq_zero, or_iff_right hδ.ne', sub_eq_zero] at h1 h2
        exact Prod.ext h1 (Prod.ext h2 rfl)
      refine ⟨(p, (0, 0, x / δ), (y / δ, 0, w / δ), _), mem_figure_id_iff.2 ⟨p.2.2, hp' ▸ hp,
        x / δ, div_pos hx hδ, y / δ, div_pos hy hδ, w / δ, by rw [← hp']⟩, ?_⟩
      simp only [hfd p hp, (hev p hp).self_of_nhds, Function.comp_apply, hpt, Prod.smul_mk,
        smul_eq_mul, mul_zero, mul_div_cancel₀ _ hδ.ne']
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := mem_figure_id_iff.1 hv
      refine ⟨(a (1 / 2, 1 / 2, t), (0, 0, δ * x), (δ * y, 0, δ * w), D.colouring.ribbon ρ),
        ⟨(a (1 / 2, 1 / 2, t)).2.2, ⟨_, ht, ?_⟩, δ * x, mul_pos hδ hx, δ * y, mul_pos hδ hy, δ * w,
          ?_⟩, ?_⟩
      · simp [a, c]
      · simp [a, c]
      · simp only [hfd _ ht, (hev _ ht).self_of_nhds, Function.comp_apply, Prod.smul_mk,
          smul_eq_mul, mul_zero]
  · refine (eq_empty_of_forall_notMem ?_).trans (eq_empty_of_forall_notMem ?_).symm
    · rintro w ⟨⟨k, rfl⟩, _, ⟨q, rfl⟩, hw⟩
      rw [himage] at hw
      exact hplaque k q q.2 (image_mono haU hw)
    · rintro w ⟨w₀, hw₀, -⟩
      exact hw₀.elim

end Supplements

end
