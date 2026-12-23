import Canon.Lemmas.Manifold3.AxisGerm.Lift
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Periodic germs closed up

A homeomorphism of `ℂ × ℝ` near a segment of the axis that fixes the axis and commutes with the unit
translation where both make sense closes up to an open embedding of `S¹ × ℂ`.

## Main results

* `Manifold3.AxisGerm.exists_isOpenEmbedding_thin`
* `Manifold3.AxisGerm.exists_closed`
-/

noncomputable section

open Set Metric Topology Real Filter

namespace Manifold3.AxisGerm

/-- The covering of the solid torus is a local homeomorphism. -/
theorem isLocalHomeomorph_unroll : IsLocalHomeomorph unroll := by
  have h : IsLocalHomeomorph fun t : ℝ => Circle.exp (2 * π * t) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.comp
      (Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne').isLocalHomeomorph
  refine IsLocalHomeomorph.mk _ fun p => ?_
  obtain ⟨e, hp, he⟩ := h p.2
  exact ⟨((OpenPartialHomeomorph.refl ℂ).prod e).trans
    (Homeomorph.prodComm ℂ Circle).toOpenPartialHomeomorph, by simpa using hp,
    fun q _ => Prod.ext (congrFun he q.2) rfl⟩

/-- A local homeomorphism near the core that fixes it is an open embedding of a thin tube. -/
theorem exists_isOpenEmbedding_thin {β : Circle × ℂ → Circle × ℂ}
    (hβ : IsLocalHomeomorphOn β (range fun z : Circle => (z, (0 : ℂ))))
    (h0 : ∀ z, β (z, 0) = (z, 0)) :
    ∃ δ ∈ Ioc (0 : ℝ) 1,
      IsOpenEmbedding (β ∘ Prod.map id (OpenPartialHomeomorph.univBall (0 : ℂ) δ)) := by
  have hc : IsCompact (range fun z : Circle => (z, (0 : ℂ))) := isCompact_range (by fun_prop)
  obtain ⟨t, hto, ht, hinj⟩ := InjOn.exists_isOpen_superset (f := β)
    (by
      rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ e
      rwa [h0, h0] at e) hc
    (fun x hx => hβ.continuousAt hx) fun x hx => by
      obtain ⟨e, hxe, he⟩ := hβ x hx
      exact ⟨e.source, e.open_source.mem_nhds hxe, he ▸ e.injOn⟩
  have hW : IsOpen {x | ∃ e : OpenPartialHomeomorph (Circle × ℂ) (Circle × ℂ),
      x ∈ e.source ∧ β = e} := isOpen_iff_forall_mem_open.2 fun x ⟨e, hx, he⟩ =>
    ⟨e.source, fun y hy => ⟨e, hy, he⟩, e.open_source, hx⟩
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hto.inter hW) (by
      rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
      exact ⟨ht ⟨z, rfl⟩, hβ _ ⟨z, rfl⟩⟩)
  obtain ⟨δ', hδ', hδv'⟩ := nhds_basis_ball.mem_iff.1 (hv.mem_nhds (hv0 rfl))
  obtain ⟨δ, hδ, hδ1, hδv⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ball 0 δ ⊆ v :=
    ⟨min δ' 1, lt_min hδ' one_pos, min_le_right _ _,
      (ball_subset_ball (min_le_left _ _)).trans hδv'⟩
  let s := OpenPartialHomeomorph.univBall (0 : ℂ) δ
  have hs : IsOpenEmbedding (Prod.map (id : Circle → Circle) s) :=
    IsOpenEmbedding.id.prodMap (s.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _))
  have hgood : ∀ p : Circle × ℂ, Prod.map id s p ∈ t ∩ _ := fun p =>
    huv ⟨hu (mem_univ p.1), hδv (by
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hδ]
      exact s.map_source (by simp [s]))⟩
  refine ⟨δ, ⟨hδ, hδ1⟩, IsLocalHomeomorph.isOpenEmbedding_of_injective ?_ fun p q e =>
    hs.injective (hinj (hgood p).1 (hgood q).1 e)⟩
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  exact IsLocalHomeomorphOn.comp (t := {x | ∃ e : OpenPartialHomeomorph (Circle × ℂ) (Circle × ℂ),
      x ∈ e.source ∧ β = e}) (fun x hx => hx) hs.isLocalHomeomorph.isLocalHomeomorphOn
    fun p _ => (hgood p).2

/-- The covering has period one. -/
theorem unroll_sub_one (p : ℂ × ℝ) : unroll (p.1, p.2 - 1) = unroll p :=
  Prod.ext (by simp [unroll, mul_sub, Circle.exp_sub]) rfl

/-- The covering read in the fundamental domain. -/
theorem arg_unroll {p : ℂ × ℝ} (h₁ : -(1 / 2) < p.2) (h₂ : p.2 ≤ 1 / 2) :
    Complex.arg (unroll p).1 / (2 * π) = p.2 := by
  have hπ := pi_pos
  rw [unroll, Circle.arg_exp (by nlinarith) (by nlinarith), mul_div_cancel_left₀ _ two_pi_pos.ne']

/-- A germ along a segment of length one of the axis that fixes the axis and commutes with the unit
translation at the ends closes up to a germ along the core of the solid torus. -/
theorem exists_closed (G : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ))
    (hG : ∀ t ∈ Ioc (-(1 / 2) : ℝ) (1 / 2), ((0 : ℂ), t) ∈ G.source ∧ G (0, t) = (0, t))
    (hper : ∀ᶠ p in 𝓝 ((0 : ℂ), (1 / 2 : ℝ)), G (p.1, p.2 - 1) = ((G p).1, (G p).2 - 1)) :
    ∃ β : Circle × ℂ → Circle × ℂ, IsLocalHomeomorphOn β (range fun z : Circle => (z, (0 : ℂ))) ∧
      (∀ z, β (z, 0) = (z, 0)) ∧ ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), β (unroll p) = unroll (G p) := by
  let β : Circle × ℂ → Circle × ℂ := fun q => unroll (G (q.2, Complex.arg q.1 / (2 * π)))
  have hβ : ∀ p : ℂ × ℝ, -(1 / 2) < p.2 → p.2 ≤ 1 / 2 → β (unroll p) = unroll (G p) :=
    fun p h₁ h₂ => by
      show unroll (G ((unroll p).2, _)) = _
      rw [arg_unroll h₁ h₂]
      rfl
  have key : ∀ t ∈ Ioc (-(1 / 2) : ℝ) (1 / 2),
      ∀ᶠ p in 𝓝 ((0 : ℂ), t), β (unroll p) = unroll (G p) := fun t ht => by
    have hc : ContinuousAt (fun p : ℂ × ℝ => p.2) (0, t) := by fun_prop
    rcases ht.2.lt_or_eq with h | rfl
    · filter_upwards [hc.eventually (Ioo_mem_nhds ht.1 h)] with p hp using hβ p hp.1 hp.2.le
    · filter_upwards [hper, hc.eventually (Ioo_mem_nhds (a := 0) (b := 1) (by norm_num)
        (by norm_num))] with p hp hp'
      rcases le_or_gt p.2 (1 / 2) with h | h
      · exact hβ p (by linarith [hp'.1]) h
      · rw [← unroll_sub_one p, hβ _ (by simp; linarith) (by simp; linarith [hp'.2]), hp,
          unroll_sub_one]
  have hcore : ∀ z : Circle, ∃ t ∈ Ioc (-(1 / 2) : ℝ) (1 / 2), unroll (0, t) = (z, 0) :=
    fun z => ⟨Complex.arg z / (2 * π), ⟨by
      rw [lt_div_iff₀ two_pi_pos]; linarith [Complex.neg_pi_lt_arg z], by
      rw [div_le_iff₀ two_pi_pos]; linarith [Complex.arg_le_pi z]⟩,
      Prod.ext (by simp [unroll, mul_div_cancel₀ _ two_pi_pos.ne']) rfl⟩
  refine ⟨β, ?_, fun z => ?_, key 0 (by norm_num)⟩
  · have h : IsLocalHomeomorphOn (β ∘ unroll)
        ((fun t : ℝ => ((0 : ℂ), t)) '' Ioc (-(1 / 2)) (1 / 2)) := by
      refine IsLocalHomeomorphOn.mk _ _ ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨O, hO, hOo, htO⟩ := _root_.eventually_nhds_iff.1 (key t ht)
      obtain ⟨e, he, hue⟩ := isLocalHomeomorph_unroll (0, t)
      refine ⟨(G.trans e).restrOpen O hOo, ⟨⟨(hG t ht).1, ?_⟩, htO⟩, fun p hp => ?_⟩
      · simpa [(hG t ht).2] using he
      · exact (hO p hp.2).trans (congrFun hue _)
    refine (h.of_comp_right isLocalHomeomorph_unroll.isLocalHomeomorphOn).mono ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨t, ht, e⟩ := hcore z
    exact ⟨_, ⟨t, ht, rfl⟩, e⟩
  · obtain ⟨t, ht, e⟩ := hcore z
    rw [← e, (key t ht).self_of_nhds, (hG t ht).2]

end Manifold3.AxisGerm

end
