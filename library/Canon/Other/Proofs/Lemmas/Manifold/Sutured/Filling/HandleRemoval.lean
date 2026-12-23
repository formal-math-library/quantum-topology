import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.HandleSlide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SameSigns
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.CompetitorEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.PartEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerRimDisc
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# A filling without one of its handles

Without the open inside of one cylinder a filling has the cylinder in its edge, in place of two
caps. So each part of the edge has one less in Euler characteristic, and a competitor that is flat
in the handle is one there with a disc added.

## Main results

* `Canon.Sutured.IsHandleChart.edge_eq_of_side_eq`
* `Canon.Sutured.IsHandleChart.eulerCharacteristic_parts_eq`
* `Canon.Sutured.IsHandleChart.eulerCharacteristic_flat_le`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
variable {ι : N → M} {γ : ℝ → M} {P P' : Piece N} {Q Q' : Piece M} {a : N} {e : ℂ × ℝ → M}
  {τ : ℝ → ℝ}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- Two functions of which one vanishes up the cylinder and the other on the level disc have joint
differential onto the plane, when neither differential is zero. -/
private theorem surjective_mfderiv_pair_of_cylinder {F G : M → ℝ}
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e handleBox) {z : ℂ} (hz : ‖z‖ = 1)
    (hd : Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (z, 0)))
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F (e (z, 0)))
    (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (e (z, 0)))
    (hF' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (e (z, 0)) ≠ 0) (hG' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (e (z, 0)) ≠ 0)
    (hF0 : ∀ t ∈ Ioo (-2 : ℝ) 2, F (e (z, t)) = 0)
    (hG0 : ∀ w ∈ closedBall (0 : ℂ) 1, G (e (w, 0)) = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, G y)) (e (z, 0))) := by
  set p : ℂ × ℝ := (z, 0)
  have hp : p ∈ handleBox := ⟨mem_ball_zero_iff.2 (hz.trans_lt one_lt_two), by norm_num [p]⟩
  have hed : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p :=
    (he.contMDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds hp)).mdifferentiableAt (by simp)
  set D := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p
  let a : ℂ × ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (e p)).comp D
  let b : ℂ × ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (e p)).comp D
  have ha : HasFDerivAt (F ∘ e) a p := (hF.hasMFDerivAt.comp p hed.hasMFDerivAt).hasFDerivAt
  have hb : HasFDerivAt (G ∘ e) b p := (hG.hasMFDerivAt.comp p hed.hasMFDerivAt).hasFDerivAt
  -- the first kills the axis, the second the plane
  have ha0 : a (0, 1) = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (F ∘ e) (z, t)) (a (0, 1)) 0 :=
      ha.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const 0 z).prodMk (hasDerivAt_id 0))
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)] with t ht
      using hF0 t ht
  have hb0 : ∀ v : ℂ, b (v, 0) = 0 := fun v => by
    have hin : HasFDerivAt (fun w : ℂ => ((w, (0 : ℝ)) : ℂ × ℝ))
        ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ)) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z)
    have hzm : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    have h1 := (hb.comp z hin).hasFDerivWithinAt (s := closedBall (0 : ℂ) 1)
    have h2 : HasFDerivWithinAt ((G ∘ e) ∘ fun w : ℂ => ((w, (0 : ℝ)) : ℂ × ℝ))
        (0 : ℂ →L[ℝ] ℝ) (closedBall 0 1) z :=
      (hasFDerivWithinAt_const (0 : ℝ) z _).congr (fun w hw => hG0 w hw) (hG0 z hzm)
    have h := (uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ⟨0,
      interior_mono ball_subset_closedBall (by
        rw [isOpen_ball.interior_eq]; exact mem_ball_self one_pos)⟩ z hzm).eq h1 h2
    exact DFunLike.congr_fun h v
  have hsur : ∀ {H : M → ℝ}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (e p) ≠ 0 → ∃ v,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (e p) (D v)) ≠ 0 := fun {H} hH => by
    by_contra! hno
    exact hH (ContinuousLinearMap.ext fun u => by obtain ⟨v, rfl⟩ := hd.2 u; exact hno v)
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := hsur hF'
  obtain ⟨w, hw⟩ : ∃ w, b w ≠ 0 := hsur hG'
  have hc : b (0, 1) ≠ 0 := fun h0 => hw <| by
    rw [show w = (w.1, (0 : ℝ)) + w.2 • ((0 : ℂ), (1 : ℝ)) by ext <;> simp, map_add, map_smul,
      hb0, h0, smul_zero, add_zero]
  rintro ⟨α, β⟩
  set u := (α / a v) • v
  refine ⟨D (u + ((β - b u) / b (0, 1)) • ((0 : ℂ), (1 : ℝ))), ?_⟩
  refine (mfderiv_pair_apply hF hG _).trans (Prod.ext ?_ ?_)
  · show a (u + ((β - b u) / b (0, 1)) • ((0 : ℂ), (1 : ℝ))) = α
    simp only [u, map_add, map_smul, smul_eq_mul, ha0, mul_zero, add_zero]
    exact div_mul_cancel₀ _ hv
  · show b (u + ((β - b u) / b (0, 1)) • ((0 : ℂ), (1 : ℝ))) = β
    simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc]
    ring

namespace IsHandleChart

variable (h : IsHandleChart ι γ P Q a e τ)
include h

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The open inside of the cylinder is open. -/
theorem isOpen_inside : IsOpen (e '' {p ∈ handleBox | ‖p.1‖ < 1}) :=
  h.isOpen_image ((isOpen_ball.prod isOpen_Ioo).inter
    (isOpen_lt continuous_fst.norm continuous_const)) fun _ hp => hp.1

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- Off the closed cylinder the inside of the handle stays away from the filling. -/
theorem exists_nhds_disjoint_inside [T2Space M] {x : M}
    (hx : x ∉ e '' {p ∈ handleBox | ‖p.1‖ < 1}) (hc : x ∉ e '' {p ∈ handleBox | ‖p.1‖ = 1}) :
    ∀ᶠ y in 𝓝 x, y ∈ Q.side → y ∉ e '' {p ∈ handleBox | ‖p.1‖ < 1} := by
  obtain ⟨Φ, hΦc, -, hΦ, hΦcov⟩ := h.exists_param
  set K := e '' (Φ '' (closedBall 0 1 ×ˢ Icc 0 1))
  have hK : IsCompact K := (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    hΦc).image_of_continuousOn (h.continuousOn.mono (image_subset_iff.2 fun q hq => (hΦ q hq).2.1))
  have hxK : x ∉ K := by
    rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hle : ‖(Φ q).1‖ ≤ 1 := (hΦ q hq).1.symm ▸ mem_closedBall_zero_iff.1 hq.1
    exact hle.lt_or_eq.elim (fun h1 => hx ⟨Φ q, ⟨(hΦ q hq).2.1, h1⟩, rfl⟩)
      fun h1 => hc ⟨Φ q, ⟨(hΦ q hq).2.1, h1⟩, rfl⟩
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy hys
  rintro ⟨p, hp, rfl⟩
  exact hy (mem_image_of_mem e (hΦcov p hp.1 hp.2 ((h.mem_filling p hp.1).1 hys)))

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The cylinder is in the filling and not in the open inside. -/
theorem mem_side_of_norm_eq_one (hside : Q'.side = Q.side \ e '' {p ∈ handleBox | ‖p.1‖ < 1})
    {p : ℂ × ℝ} (hp : p ∈ handleBox) (h1 : ‖p.1‖ = 1) : e p ∈ Q'.side := by
  rw [hside]
  refine ⟨(h.mem_filling p hp).2 ?_, fun ⟨q, hq, hqp⟩ => ?_⟩
  · rw [handleHeight, h1]
    linarith [h.isHandleProfile.nonneg _ hp.2]
  · rw [h.injOn hq.1 hp hqp] at hq
    exact hq.2.ne h1

omit [IsManifold (𝓡 3) ∞ M] in
/-- Without the open inside of the cylinder the edge gains the cylinder and loses the caps. -/
theorem edge_eq_of_side_eq (hside : Q'.side = Q.side \ e '' {p ∈ handleBox | ‖p.1‖ < 1}) :
    Q'.edge = Q.edge \ e '' {p ∈ handleBox | ‖p.1‖ < 1} ∪
      e '' {p ∈ handleBox | ‖p.1‖ = 1} := by
  have hint : ∀ {R : Piece M} {x}, R.side ∈ 𝓝 x → 0 < R.height x := fun {R x} hx => by
    have := mem_interior_iff_mem_nhds.2 hx
    rwa [show interior R.side = _ from R.isCompactSide.interior_eq] at this
  refine Subset.antisymm (fun x hx => ?_) (union_subset (fun x hx => ?_) ?_)
  · have hxs : x ∈ Q'.side := (show Q'.height x = 0 from hx).ge
    obtain ⟨hxQ, hxC⟩ := hside.le hxs
    by_cases hc : x ∈ e '' {p ∈ handleBox | ‖p.1‖ = 1}
    · exact Or.inr hc
    refine Or.inl ⟨le_antisymm (not_lt.1 fun hpos => ?_) hxQ, hxC⟩
    refine (hint (R := Q') ?_).ne' hx
    rw [hside]
    filter_upwards [Q.isCompactSide.isOpen_pos.mem_nhds hpos, h.exists_nhds_disjoint_inside hxC hc]
      with y hy hyC using ⟨le_of_lt hy, hyC (le_of_lt hy)⟩
  · have hxs : x ∈ Q'.side := hside.ge ⟨(show Q.height x = 0 from hx.1).ge, hx.2⟩
    refine le_antisymm (not_lt.1 fun hpos => ?_) hxs
    exact (hint (R := Q) (mem_of_superset (Q'.isCompactSide.isOpen_pos.mem_nhds hpos)
      fun y hy => (hside.le (show y ∈ Q'.side from le_of_lt (α := ℝ) hy)).1)).ne' hx.1
  · rintro _ ⟨p, ⟨hp, h1⟩, rfl⟩
    refine le_antisymm (not_lt.1 fun hpos => ?_) (h.mem_side_of_norm_eq_one hside hp h1)
    have hlim : Tendsto (fun r : ℝ => e (r • p.1, p.2)) (𝓝[<] 1) (𝓝 (e p)) := by
      refine ((h.continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_Ioo).mem_nhds hp)).tendsto.comp ?_).mono_left nhdsWithin_le_nhds
      simpa using (show Continuous fun r : ℝ => (r • p.1, p.2) by fun_prop).tendsto 1
    obtain ⟨r, hr, hr'⟩ := ((hlim.eventually (Q'.isCompactSide.isOpen_pos.mem_nhds hpos)).and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    have hn : ‖r • p.1‖ = r := by
      rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos hr'.1]
    exact (hside.le (show e (r • p.1, p.2) ∈ Q'.side from le_of_lt (α := ℝ) hr)).2
      ⟨(r • p.1, p.2), ⟨⟨mem_ball_zero_iff.2 (by linarith [hr'.2] : ‖r • p.1‖ < 2), hp.2⟩,
        show ‖r • p.1‖ < 1 by linarith [hr'.2]⟩, rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- On the cylinder the sign is that of the height along the axis. -/
theorem sign_of_norm_eq_one (hQ' : IsFilling ι γ P' Q') (hdem : IsDemotion P P')
    (hside : Q'.side = Q.side \ e '' {p ∈ handleBox | ‖p.1‖ < 1}) {p : ℂ × ℝ} (hp : p ∈ handleBox)
    (h1 : ‖p.1‖ = 1) :
    (0 < Q'.sign (e p) ↔ 0 < p.2) ∧ (Q'.sign (e p) = 0 ↔ p.2 = 0) := by
  obtain ⟨U, hU, hPU, hιo, -, -⟩ := hQ'.exists_nhds
  obtain ⟨hh, hs, -⟩ := hdem
  have hPU' : P.side ⊆ U := fun y hy => hPU (show 0 ≤ P'.height y from hh.symm ▸ hy)
  obtain ⟨y, hy, hye, hys⟩ := h.exists_edge_point hU hPU' hιo hp h1
  have hye' : ι y ∈ Q'.edge := hye ▸ (h.edge_eq_of_side_eq hside).ge (Or.inr ⟨p, ⟨hp, h1⟩, rfl⟩)
  obtain ⟨hs1, hs2⟩ := hQ'.sign y (show P'.height y = 0 from hh.symm ▸ hy) hye'
  rw [hs] at hs1 hs2
  exact hye ▸ ⟨hs1.symm.trans hys.1, hs2.symm.trans hys.2⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- One part of the edge loses one in Euler characteristic. -/
private theorem eulerCharacteristic_part_eq (hQ' : IsFilling ι γ P' Q') (hdem : IsDemotion P P')
    (hside : Q'.side = Q.side \ e '' {p ∈ handleBox | ‖p.1‖ < 1})
    (hsign : ∀ z ∈ Q'.side, z ∈ Q.edge →
      (0 < Q'.sign z ↔ 0 < Q.sign z) ∧ (Q'.sign z = 0 ↔ Q.sign z = 0))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {lev : ℂ → ℝ} (hlev : ContinuousOn lev (closedBall 0 1))
    (hl : ∀ z ∈ closedBall (0 : ℂ) 1,
      lev z ∈ Ioo (-2 : ℝ) 2 ∧ 1 < σ * lev z ∧ handleHeight τ (z, lev z) = 0)
    (hin : ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Ioo (-2 : ℝ) 2, 0 ≤ σ * t → σ * t < σ * lev z →
      0 < handleHeight τ (z, t))
    (hout : ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Ioo (-2 : ℝ) 2, σ * lev z ≤ σ * t →
      handleHeight τ (z, t) = 0)
    (hcap : ∀ z ∈ ball (0 : ℂ) 1, ∀ t ∈ Ioo (-2 : ℝ) 2, 0 < σ * t → handleHeight τ (z, t) = 0 →
      t = lev z)
    {R R' : Set M} (hR : R = {x | Q.height x = 0 ∧ 0 ≤ σ * Q.sign x})
    (hR' : R' = {x | Q'.height x = 0 ∧ 0 ≤ σ * Q'.sign x}) {χ : ℤ} (hχ : HasEulerChar R' χ) :
    HasEulerChar R (χ + 1) := by
  classical
  have hσs : ∀ {u v : ℝ}, (0 < u ↔ 0 < v) ∧ (u = 0 ↔ v = 0) → (0 ≤ σ * u ↔ 0 ≤ σ * v) := by
    intro u v huv
    rcases lt_trichotomy v 0 with hv | hv | hv
    · have hu : u < 0 := lt_of_le_of_ne (not_lt.1 fun h0 => hv.not_gt (huv.1.1 h0))
        fun h0 => hv.ne (huv.2.1 h0)
      rcases hσ with rfl | rfl
      · exact iff_of_false (by linarith) (by linarith)
      · exact iff_of_true (by linarith) (by linarith)
    · simp [huv.2.2 hv, hv]
    · have hu : 0 < u := huv.1.2 hv
      rcases hσ with rfl | rfl
      · exact iff_of_true (by linarith) (by linarith)
      · exact iff_of_false (by linarith) (by linarith)
  set C := e '' {p ∈ handleBox | ‖p.1‖ < 1}
  set Cyl := e '' {p ∈ handleBox | ‖p.1‖ = 1}
  have hedge : Q'.edge = Q.edge \ C ∪ Cyl := h.edge_eq_of_side_eq hside
  set A := R \ C
  have hRc : IsCompact R := hR ▸ Q.isCompact_edge.inter_right
    (isClosed_le continuous_const (continuous_const.mul Q.continuous_sign))
  have hR'c : IsCompact R' := hR' ▸ Q'.isCompact_edge.inter_right
    (isClosed_le continuous_const (continuous_const.mul Q'.continuous_sign))
  have hAc : IsCompact A := hRc.diff h.isOpen_inside
  -- the cap and the band
  let c : ℂ → M := fun z => e (z, lev z)
  let b : ℂ × ℝ → M := fun q => e (q.1, q.2 * lev q.1)
  set D := sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1
  have hsb : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z ∈ closedBall (0 : ℂ) 1 :=
    fun hz => sphere_subset_closedBall hz
  have hcbox : ∀ z ∈ closedBall (0 : ℂ) 1, (z, lev z) ∈ handleBox := fun z hz =>
    ⟨closedBall_subset_ball one_lt_two hz, (hl z hz).1⟩
  have hbbox : ∀ q ∈ D, (q.1, q.2 * lev q.1) ∈ handleBox := fun q hq =>
    ⟨closedBall_subset_ball one_lt_two (hsb hq.1), by
      simpa using (convex_Ioo (-2 : ℝ) 2).smul_mem_of_zero_mem (by norm_num)
        (hl _ (hsb hq.1)).1 hq.2⟩
  have hlev0 : ∀ z ∈ closedBall (0 : ℂ) 1, lev z ≠ 0 := fun z hz h0 => by
    have := (hl z hz).2.1
    rw [h0, mul_zero] at this
    linarith
  have hcc : ContinuousOn c (closedBall 0 1) :=
    h.continuousOn.comp (continuousOn_id.prodMk hlev) hcbox
  have hci : InjOn c (closedBall 0 1) := fun z hz w hw he =>
    congrArg Prod.fst (h.injOn (hcbox z hz) (hcbox w hw) he)
  have hbc : ContinuousOn b D := h.continuousOn.comp (continuousOn_fst.prodMk
    (continuousOn_snd.mul (hlev.comp continuousOn_fst fun q hq => hsb hq.1))) hbbox
  have hbi : InjOn b D := fun q hq r hr he => by
    have := Prod.ext_iff.1 (h.injOn (hbbox q hq) (hbbox r hr) he)
    refine Prod.ext this.1 (mul_right_cancel₀ (hlev0 _ (hsb hq.1)) ?_)
    exact this.2.trans (congrArg (fun z => r.2 * lev z) this.1.symm)
  have hDc : IsCompact D := (isCompact_sphere _ _).prod isCompact_Icc
  -- membership
  have hcC : ∀ z ∈ closedBall (0 : ℂ) 1, (c z ∈ C ↔ ‖z‖ < 1) := fun z hz => by
    refine ⟨fun ⟨p, hp, hpz⟩ => ?_, fun hz1 => ⟨_, ⟨hcbox z hz, hz1⟩, rfl⟩⟩
    rw [h.injOn hp.1 (hcbox z hz) hpz] at hp
    exact hp.2
  have hcyl : ∀ p ∈ handleBox, ‖p.1‖ = 1 → e p ∈ Q'.edge ∧ e p ∉ C ∧
      (0 ≤ σ * Q'.sign (e p) ↔ 0 ≤ σ * p.2) := fun p hp h1 =>
    ⟨hedge.ge (Or.inr ⟨p, ⟨hp, h1⟩, rfl⟩), (hside.le (h.mem_side_of_norm_eq_one hside hp h1)).2,
      hσs (h.sign_of_norm_eq_one hQ' hdem hside hp h1)⟩
  have hcR : c '' closedBall 0 1 ⊆ R := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hR]
    have h0 := (hl z hz).2.2
    refine ⟨(h.mem_edge_iff (hcbox z hz)).2 h0, ?_⟩
    have hp : 0 ≤ σ * lev z := (zero_lt_one.trans (hl z hz).2.1).le
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz1 | hz1
    · obtain ⟨hs1, hs2⟩ := h.sign_cap _ (hcbox z hz) hz1 h0
      exact (hσs ⟨hs1, iff_of_false hs2 (hlev0 z hz)⟩).2 hp
    · obtain ⟨hE, hC, hs⟩ := hcyl _ (hcbox z hz) hz1
      exact (hσs (hsign _ (hside.ge ⟨(h.mem_filling _ (hcbox z hz)).2 h0.ge, hC⟩)
        ((h.mem_edge_iff (hcbox z hz)).2 h0))).1 (hs.2 hp)
  have hRA : R = A ∪ c '' closedBall 0 1 := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset sdiff_subset hcR)
    by_cases hxC : x ∈ C
    · obtain ⟨⟨z, t⟩, ⟨hp, hz1⟩, rfl⟩ := hxC
      rw [hR] at hx
      have h0 := (h.mem_edge_iff hp).1 hx.1
      obtain ⟨hs1, hs2⟩ := h.sign_cap _ hp hz1 h0
      have ht0 : t ≠ 0 := fun ht => (h.pos (z, t)
        ⟨mem_closedBall_zero_iff.2 hz1.le, by rw [ht]; norm_num⟩).ne' h0
      have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have hpos : 0 < σ * t := ((hσs ⟨hs1, iff_of_false hs2 ht0⟩).1 hx.2).lt_of_ne'
        (mul_ne_zero hσ0 ht0)
      refine Or.inr ⟨z, mem_closedBall_zero_iff.2 hz1.le, ?_⟩
      show e (z, lev z) = e (z, t)
      rw [hcap z (mem_ball_zero_iff.2 hz1) t hp.2 hpos h0]
    · exact Or.inl ⟨hx, hxC⟩
  have hA' : A ⊆ R' := fun x hx => by
    have hx' := hR.le hx.1
    rw [hR']
    exact ⟨hedge.ge (Or.inl ⟨hx'.1, hx.2⟩),
      (hσs (hsign x (hside.ge ⟨hx'.1.ge, hx.2⟩) hx'.1)).2 hx'.2⟩
  have hbσ : ∀ q ∈ D, 0 ≤ σ * (q.2 * lev q.1) ∧ σ * (q.2 * lev q.1) ≤ σ * lev q.1 :=
    fun q hq => by
      have := (hl _ (hsb hq.1)).2.1
      constructor <;> nlinarith [hq.2.1, hq.2.2]
  have hR'b : R' = A ∪ b '' D := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset hA' ?_)
    · rw [hR'] at hx
      rcases hedge.le hx.1 with hxe | ⟨⟨z, t⟩, ⟨hp, h1⟩, rfl⟩
      · refine Or.inl ⟨hR.ge ⟨hxe.1, (hσs (hsign x (show x ∈ Q'.side from hx.1.ge) hxe.1)).1 hx.2⟩,
          hxe.2⟩
      · have hz : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 h1
        obtain ⟨hE, hC, hs⟩ := hcyl _ hp h1
        have ht0 : 0 ≤ σ * t := hs.1 hx.2
        rcases le_or_gt (σ * t) (σ * lev z) with hle | hgt
        · have hl1 := (hl z (hsb hz)).2.1
          have hlne := hlev0 z (hsb hz)
          have hdiv : t / lev z = σ * t / (σ * lev z) :=
            (mul_div_mul_left t (lev z) (by rcases hσ with rfl | rfl <;> norm_num)).symm
          refine Or.inr ⟨(z, t / lev z), ⟨hz, ?_⟩, ?_⟩
          · show t / lev z ∈ Icc (0 : ℝ) 1
            rw [hdiv]
            exact ⟨div_nonneg ht0 (by linarith), (div_le_one (by linarith)).2 hle⟩
          · show e (z, t / lev z * lev z) = e (z, t)
            rw [div_mul_cancel₀ _ hlne]
        · have h0 := hout z hz t hp.2 hgt.le
          refine Or.inl ⟨hR.ge ⟨(h.mem_edge_iff hp).2 h0, ?_⟩, hC⟩
          exact (hσs (hsign _ (show e (z, t) ∈ Q'.side from hx.1.ge)
            ((h.mem_edge_iff hp).2 h0))).1 hx.2
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨hE, -, hs⟩ := hcyl _ (hbbox q hq) (mem_sphere_zero_iff_norm.1 hq.1)
      exact hR'.ge ⟨hE, hs.2 (hbσ q hq).1⟩
  have hbA : ∀ q ∈ D, b q ∈ A → q.2 = 1 := fun q hq hqA => by
    have h0 := (h.mem_edge_iff (hbbox q hq)).1 (hR.le hqA.1).1
    by_contra h1
    have hlt : q.2 < 1 := hq.2.2.lt_of_ne h1
    refine (hin q.1 hq.1 _ (hbbox q hq).2 (hbσ q hq).1 ?_).ne' h0
    nlinarith [(hl _ (hsb hq.1)).2.1]
  -- the band is squeezed into the cap
  let φ : ℂ × ℝ → ℂ := fun q => ((1 + q.2) / 2) • q.1
  have hφn : ∀ q ∈ D, ‖φ q‖ = (1 + q.2) / 2 := fun q hq => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hq.1, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hq.2.1])]
  have hφmem : ∀ q ∈ D, φ q ∈ closedBall (0 : ℂ) 1 := fun q hq =>
    mem_closedBall_zero_iff.2 (by rw [hφn q hq]; linarith [hq.2.2])
  let T : M → M := fun y => if y ∈ b '' D then c (φ (invFunOn b D y)) else y
  have hTb : ∀ q ∈ D, T (b q) = c (φ q) := fun q hq => by
    simp only [T, if_pos (mem_image_of_mem b hq), hbi.leftInvOn_invFunOn hq]
  have hTA : ∀ y ∈ A, T y = y := fun y hy => by
    by_cases hyb : y ∈ b '' D
    · obtain ⟨q, hq, rfl⟩ := hyb
      have hq1 := hbA q hq hy
      rw [hTb q hq]
      show e (φ q, lev (φ q)) = e (q.1, q.2 * lev q.1)
      simp [φ, hq1]
    · exact if_neg hyb
  set Ann := closedBall (0 : ℂ) 1 \ ball 0 (1 / 2)
  set X := A ∪ c '' Ann
  have hAnn : IsCompact (c '' Ann) :=
    ((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn (hcc.mono sdiff_subset)
  have hTc : ContinuousOn T R' := by
    rw [hR'b]
    refine ContinuousOn.union_of_isClosed (continuousOn_id.congr hTA) ?_ hAc.isClosed
      (hDc.image_of_continuousOn hbc).isClosed
    refine (hcc.comp ((show Continuous φ by fun_prop).comp_continuousOn
      (continuousOn_invFunOn hDc hbc hbi)) fun y hy =>
        hφmem _ (invFunOn_mem hy)).congr fun y hy => if_pos hy
  have hTi : InjOn T R' := by
    have hmix : ∀ x ∈ A, ∀ q ∈ D, x = c (φ q) → x = b q := fun x hx q hq he => by
      have hφ : ¬‖φ q‖ < 1 := fun hlt => hx.2 (he ▸ (hcC _ (hφmem q hq)).2 hlt)
      have hq1 : q.2 = 1 := by rw [hφn q hq] at hφ; linarith [hq.2.2]
      rw [he]
      show e (φ q, lev (φ q)) = e (q.1, q.2 * lev q.1)
      simp [φ, hq1]
    rw [hR'b]
    rintro x (hx | ⟨q, hq, rfl⟩) y (hy | ⟨r, hr, rfl⟩) he
    · rwa [hTA x hx, hTA y hy] at he
    · rw [hTA x hx, hTb r hr] at he
      exact hmix x hx r hr he
    · rw [hTb q hq, hTA y hy] at he
      exact (hmix y hy q hq he.symm).symm
    · rw [hTb q hq, hTb r hr] at he
      have hφe := hci (hφmem q hq) (hφmem r hr) he
      have h2 : q.2 = r.2 := by
        have := congrArg norm hφe
        rw [hφn q hq, hφn r hr] at this
        linarith
      have h1 : q.1 = r.1 := smul_right_injective ℂ
        (show (1 + q.2) / 2 ≠ 0 by linarith [hq.2.1]) (hφe.trans (by simp [φ, h2]))
      rw [Prod.ext h1 h2]
  have hTX : T '' R' = X := by
    refine Subset.antisymm ?_ ?_
    · rw [hR'b]
      rintro _ ⟨x, hx | ⟨q, hq, rfl⟩, rfl⟩
      · exact Or.inl (by rwa [hTA x hx])
      · exact Or.inr ⟨φ q, ⟨hφmem q hq, fun hlt => by
          rw [mem_ball_zero_iff, hφn q hq] at hlt; linarith [hq.2.1]⟩, (hTb q hq).symm⟩
    · rintro x (hx | ⟨w, ⟨hw, hw'⟩, rfl⟩)
      · exact ⟨x, hA' hx, hTA x hx⟩
      · rw [mem_closedBall_zero_iff] at hw
        rw [mem_ball_zero_iff, not_lt] at hw'
        have hn : ‖w‖⁻¹ • w ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)])
        have hq : (‖w‖⁻¹ • w, 2 * ‖w‖ - 1) ∈ D := ⟨hn, by linarith, by linarith⟩
        refine ⟨b _, hR'b.ge (Or.inr (mem_image_of_mem b hq)), (hTb _ hq).trans (congrArg c ?_)⟩
        show ((1 + (2 * ‖w‖ - 1)) / 2) • ‖w‖⁻¹ • w = w
        rw [smul_smul, show (1 + (2 * ‖w‖ - 1)) / 2 = ‖w‖ by ring, mul_inv_cancel₀ (by linarith),
          one_smul]
  have hX : HasEulerChar X χ := by
    have : CompactSpace R' := isCompact_iff_compactSpace.1 hR'c
    have hbij : BijOn T R' X := ⟨fun x hx => hTX.le (mem_image_of_mem T hx), hTi, hTX.ge⟩
    exact hχ.of_homeomorph (Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv T)
      ((hTc.domRestrict.subtype_mk fun v => hbij.mapsTo v.2) : Continuous _))
  have hhalf : ∀ w ∈ closedBall (0 : ℂ) 1,
      (1 / 2 : ℝ) • w ∈ closedBall (0 : ℂ) 1 ∧ ‖(1 / 2 : ℝ) • w‖ = ‖w‖ / 2 := fun w hw => by
    have hn : ‖(1 / 2 : ℝ) • w‖ = ‖w‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; ring
    exact ⟨mem_closedBall_zero_iff.2 (by rw [hn]; linarith [mem_closedBall_zero_iff.1 hw]), hn⟩
  have hfin := hX.union_disc (hAc.union hAnn).isClosed
    (f := fun w => c ((1 / 2 : ℝ) • w))
    (hcc.comp (continuous_const_smul (1 / 2 : ℝ)).continuousOn fun w hw => (hhalf w hw).1)
    (fun w hw v hv he => smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (hci (hhalf w hw).1 (hhalf v hv).1 he))
    (fun w hw => ?_)
  · refine hfin.of_homeomorph (Homeomorph.setCongr ?_)
    rw [hRA]
    refine Subset.antisymm (union_subset (union_subset_union_right _ (image_mono sdiff_subset)) ?_)
      (union_subset (subset_union_left.trans subset_union_left) ?_)
    · rintro _ ⟨w, hw, rfl⟩
      exact Or.inr (mem_image_of_mem c (hhalf w hw).1)
    · rintro _ ⟨z, hz, rfl⟩
      rcases lt_or_ge ‖z‖ (1 / 2) with hlt | hge
      · have h2 : (2 : ℝ) • z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by
          rw [norm_smul, Real.norm_eq_abs, abs_two]; linarith)
        exact Or.inr ⟨_, h2, show c ((1 / 2 : ℝ) • (2 : ℝ) • z) = c z by simp⟩
      · exact Or.inl (Or.inr ⟨z, ⟨hz, fun h' => (mem_ball_zero_iff.1 h').not_ge hge⟩, rfl⟩)
  · obtain ⟨hwm, hwn⟩ := hhalf w hw
    have hw1 := mem_closedBall_zero_iff.1 hw
    constructor
    · rintro (hA1 | ⟨v, hv, hve⟩)
      · have hlt : ‖(1 / 2 : ℝ) • w‖ < 1 := by linarith
        exact absurd ((hcC _ hwm).2 hlt) hA1.2
      · have := hci hv.1 hwm hve
        subst this
        have := hv.2
        rw [mem_ball_zero_iff, hwn, not_lt] at this
        linarith
    · intro h1
      exact Or.inr ⟨_, ⟨hwm, by rw [mem_ball_zero_iff, hwn, h1, not_lt]⟩, rfl⟩

variable [SigmaCompactSpace M]

/-- Both parts of the edge of the filling have one more in Euler characteristic than those of the
filling without the handle: a band of the cylinder is replaced by a cap. -/
theorem eulerCharacteristic_parts_eq (o : ManifoldOrientation (𝓡 3) M)
    (hQ' : IsFilling ι γ P' Q') (hdem : IsDemotion P P')
    (hside : Q'.side = Q.side \ e '' {p ∈ handleBox | ‖p.1‖ < 1})
    (hsign : ∀ z ∈ Q'.side, z ∈ Q.edge →
      (0 < Q'.sign z ↔ 0 < Q.sign z) ∧ (Q'.sign z = 0 ↔ Q.sign z = 0)) :
    eulerCharacteristic Q.rPlus = eulerCharacteristic Q'.rPlus + 1 ∧
      eulerCharacteristic Q.rMinus = eulerCharacteristic Q'.rMinus + 1 := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hN := isOrientableManifold_of_manifoldOrientation o
  obtain ⟨bot, top, hbc, htc, hlev⟩ := h.exists_levels
  obtain ⟨χp, hp⟩ := Q'.exists_hasEulerChar_rPlus hN
  obtain ⟨χm, hm⟩ := Q'.exists_hasEulerChar_rMinus hN
  have hs1 : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → ‖z‖ = 1 := fun hz =>
    mem_sphere_zero_iff_norm.1 hz
  have hp' := h.eulerCharacteristic_part_eq hQ' hdem hside hsign (σ := 1) (Or.inl rfl) htc
    (fun z hz => ⟨⟨by linarith [(hlev z hz).2.1.1], (hlev z hz).2.1.2⟩,
      by rw [one_mul]; exact (hlev z hz).2.1.1, (hlev z hz).2.2.2.1⟩)
    (fun z hz t _ h0 hlt => by
      obtain ⟨hb, -, -, -, hpos, -⟩ := hlev z (sphere_subset_closedBall hz)
      exact hpos t ⟨by linarith [hb.2], by linarith⟩)
    (fun z hz t ht hle => by
      obtain ⟨-, -, -, h0, -, hout⟩ := hlev z (sphere_subset_closedBall hz)
      rw [one_mul, one_mul] at hle
      rcases hle.lt_or_eq with hlt | heq
      · exact (hout t ht (Or.inr hlt)).2 (hs1 hz)
      · rwa [← heq])
    (fun z hz t ht hpos h0 => by
      obtain ⟨hb, -, -, -, hin, hout⟩ := hlev z (ball_subset_closedBall hz)
      have hout' : ¬(t < bot z ∨ top z < t) := fun ho =>
        ((hout t ht ho).1 (mem_ball_zero_iff.1 hz)).ne h0
      simp only [not_or, not_lt] at hout'
      rw [one_mul] at hpos
      exact hout'.2.antisymm (not_lt.1 fun hlt => (hin t ⟨by linarith [hb.2], hlt⟩).ne' h0))
    (R := Q.rPlus) (by simp [Piece.rPlus]) (by simp [Piece.rPlus]) hp
  have hm' := h.eulerCharacteristic_part_eq hQ' hdem hside hsign (σ := -1) (Or.inr rfl) hbc
    (fun z hz => ⟨⟨(hlev z hz).1.1, by linarith [(hlev z hz).1.2]⟩,
      by linarith [(hlev z hz).1.2], (hlev z hz).2.2.1⟩)
    (fun z hz t _ h0 hlt => by
      obtain ⟨-, ht, -, -, hpos, -⟩ := hlev z (sphere_subset_closedBall hz)
      exact hpos t ⟨by linarith, by linarith [ht.1]⟩)
    (fun z hz t ht hle => by
      obtain ⟨-, -, h0, -, -, hout⟩ := hlev z (sphere_subset_closedBall hz)
      rcases (show t ≤ bot z by linarith).lt_or_eq with hlt | heq
      · exact (hout t ht (Or.inl hlt)).2 (hs1 hz)
      · rwa [heq])
    (fun z hz t ht hpos h0 => by
      obtain ⟨-, htop, -, -, hin, hout⟩ := hlev z (ball_subset_closedBall hz)
      have hout' : ¬(t < bot z ∨ top z < t) := fun ho =>
        ((hout t ht ho).1 (mem_ball_zero_iff.1 hz)).ne h0
      simp only [not_or, not_lt] at hout'
      exact (not_lt.1 fun hlt => (hin t ⟨hlt, by linarith [htop.1]⟩).ne' h0).antisymm hout'.1)
    (R := Q.rMinus) (by simp [Piece.rMinus]) (by simp [Piece.rMinus]) hm
  exact ⟨hp'.eulerCharacteristic_eq.trans (by rw [hp.eulerCharacteristic_eq]),
    hm'.eulerCharacteristic_eq.trans (by rw [hm.eulerCharacteristic_eq])⟩

/-- A competitor that is flat in the handle is one of the filling without it and a disc. -/
theorem eulerCharacteristic_flat_le (o : ManifoldOrientation (𝓡 3) M)
    (hQ' : IsFilling ι γ P' Q') (hdem : IsDemotion P P') (ht : Q'.IsTaut)
    (hside : Q'.side = Q.side \ e '' {p ∈ handleBox | ‖p.1‖ < 1})
    (hsign : ∀ z ∈ Q'.side, z ∈ Q.edge →
      (0 < Q'.sign z ↔ 0 < Q.sign z) ∧ (Q'.sign z = 0 ↔ Q.sign z = 0))
    {g : M → ℝ} (hg : Q.IsCompetitor g)
    (hflat : ∀ p ∈ handleBox, ‖p.1‖ ≤ 1 → 0 ≤ handleHeight τ p →
      (g (e p) = 0 ↔ p.2 = 0) ∧ (0 < g (e p) ↔ 0 < p.2)) :
    eulerCharacteristic ↥(Q.side ∩ g ⁻¹' {0}) ≤ eulerCharacteristic Q'.rPlus + 1 := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hN := isOrientableManifold_of_manifoldOrientation o
  set C := e '' {p ∈ handleBox | ‖p.1‖ < 1}
  have hedge := h.edge_eq_of_side_eq hside
  have hsub : Q'.side ⊆ Q.side := hside.le.trans sdiff_subset
  set d : ℂ → M := fun w => e (w, 0)
  set K := d '' closedBall 0 1
  have hdbox : ∀ w ∈ closedBall (0 : ℂ) 1, ((w, (0 : ℝ)) : ℂ × ℝ) ∈ handleBox := fun w hw =>
    ⟨closedBall_subset_ball one_lt_two hw, by norm_num⟩
  have hdpos : ∀ w ∈ closedBall (0 : ℂ) 1, 0 < handleHeight τ (w, 0) := fun w hw =>
    h.pos _ ⟨hw, by norm_num⟩
  have hdc : ContinuousOn d (closedBall 0 1) :=
    h.continuousOn.comp (by fun_prop) hdbox
  have hdg : ∀ w ∈ closedBall (0 : ℂ) 1, g (d w) = 0 := fun w hw =>
    (hflat _ (hdbox w hw) (mem_closedBall_zero_iff.1 hw) (hdpos w hw).le).1.2 rfl
  have hcylg : ∀ p ∈ handleBox, ‖p.1‖ = 1 → (g (e p) = 0 ↔ p.2 = 0) ∧
      (0 < g (e p) ↔ 0 < p.2) := fun p hp h1 => hflat p hp h1.le <| by
    rw [handleHeight, h1]
    linarith [h.isHandleProfile.nonneg _ hp.2]
  -- the competitor below
  have htr : ∀ x ∈ Q'.edge, g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (Q'.height y, g y)) x) := fun x hx hx0 => by
    have hdg' := (hg.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    by_cases hc : x ∈ e '' {p ∈ handleBox | ‖p.1‖ = 1}
    · obtain ⟨⟨z, t⟩, ⟨hp, h1⟩, rfl⟩ := hc
      obtain rfl : t = 0 := (hcylg _ hp h1).1.1 hx0
      exact surjective_mfderiv_pair_of_cylinder h.contMDiffOn h1 (h.bijective _ hp)
        (Q'.isCompactSide.contMDiff.mdifferentiableAt (by simp)) hdg'
        (Q'.isCompactSide.regular _ hx)
        (hg.regular _ ((h.mem_filling _ hp).2 (hdpos z (mem_closedBall_zero_iff.2 h1.le)).le) hx0)
        (fun s hs => hedge.ge (Or.inr ⟨(z, s), ⟨⟨hp.1, hs⟩, h1⟩, rfl⟩)) hdg
    · have hxe : x ∈ Q.edge \ C := (hedge.le hx).resolve_right hc
      refine surjective_mfderiv_prodMk_congr (Q.isCompactSide.contMDiff.mdifferentiableAt
        (by simp)) (Q'.isCompactSide.contMDiff.mdifferentiableAt (by simp)) hdg' hxe.1 hx
        (Q'.isCompactSide.regular x hx) ?_ (hg.transverse x hxe.1 hx0)
      filter_upwards [h.exists_nhds_disjoint_inside hxe.2 hc] with y hy hpos
      exact hside.ge ⟨le_of_lt hpos, hy (le_of_lt hpos)⟩
  have hg' : Q'.IsCompetitor g := by
    refine ⟨hg.contMDiff, fun x hx => hg.regular x (hsub hx), htr, fun x hx => ?_, fun x hx => ?_,
      ?_⟩
    · rcases hedge.le hx with hxe | ⟨p, ⟨hp, h1⟩, rfl⟩
      · exact (hg.zero_iff x hxe.1).trans (hsign x (show Q'.height x = 0 from hx).ge hxe.1).2.symm
      · exact (hcylg p hp h1).1.trans (h.sign_of_norm_eq_one hQ' hdem hside hp h1).2.symm
    · rcases hedge.le hx with hxe | ⟨p, ⟨hp, h1⟩, rfl⟩
      · exact (hg.pos_iff x hxe.1).trans (hsign x (show Q'.height x = 0 from hx).ge hxe.1).1.symm
      · exact (hcylg p hp h1).2.trans (h.sign_of_norm_eq_one hQ' hdem hside hp h1).1.symm
    -- a sphere below misses the disc
    intro x hx
    refine ⟨fun s => ?_⟩
    set L := Q.side ∩ g ⁻¹' {0}
    set L' := Q'.side ∩ g ⁻¹' {0}
    set S := connectedComponentIn L' x
    obtain ⟨hMb, hB⟩ := isTopologicalManifoldWithBoundary_levelPart Q'.isCompactSide hg.contMDiff
      isOpen_univ (L := L') (Set.ext fun y => ⟨fun hy => ⟨trivial, hy⟩, fun hy => hy.2⟩)
      (Q'.isCompact_side.inter_right (isClosed_singleton.preimage hg.contMDiff.continuous))
      (fun y hy => hg.regular y (hsub hy.1) hy.2) fun y hy h0 => surjective_mfderiv_swap_pair
        (hg.contMDiff.mdifferentiableAt (by simp))
        (Q'.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (htr y h0 hy.2)
    have := hMb.locallyPathConnectedSpace
    have hSL : S ⊆ L' := connectedComponentIn_subset _ _
    have hrange : range (inclusion hSL) = connectedComponent (⟨x, hx⟩ : L') := by
      rw [range_inclusion, show S = _ from connectedComponentIn_eq_image hx]
      exact Subtype.val_injective.preimage_image _
    have hι : IsOpenEmbedding (inclusion hSL) :=
      ⟨IsEmbedding.inclusion hSL, hrange ▸ isOpen_connectedComponent⟩
    have hno : ∀ y ∈ S, Q'.height y ≠ 0 := fun y hy h0 => by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      have hmem : s ⟨y, hy⟩ ∈ manifoldBoundary 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
        rw [← image_manifoldBoundary s]
        refine mem_image_of_mem _ ?_
        rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hι, hB]
        exact h0
      rw [manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace] at hmem
      exact hmem
    have hSK : ∀ y ∈ S, y ∉ K := by
      rintro _ hy ⟨w, hw, rfl⟩
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h1 | h1
      · exact (hside.le (hSL hy).1).2 ⟨_, ⟨hdbox w hw, h1⟩, rfl⟩
      · exact hno _ hy (hedge.ge (Or.inr ⟨_, ⟨hdbox w hw, h1⟩, rfl⟩))
    obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 hι.isOpen_range
    have hSO : ∀ y, y ∈ L' → (y ∈ O ↔ y ∈ S) := fun y hy => by
      rw [range_inclusion] at hOS
      exact Set.ext_iff.1 hOS ⟨y, hy⟩
    have hLL : ∀ y ∈ L, y ∉ K → y ∈ L' := fun y hy hyK => by
      refine ⟨hside.ge ⟨hy.1, ?_⟩, hy.2⟩
      rintro ⟨⟨w, t⟩, ⟨hp, h1⟩, rfl⟩
      obtain rfl : t = 0 := (hflat _ hp h1.le ((h.mem_filling _ hp).1 hy.1)).1.1 hy.2
      exact hyK ⟨w, mem_closedBall_zero_iff.2 h1.le, rfl⟩
    have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn hdc).isClosed
    have hSc : IsClosed S := closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx)) (closure_minimal hSL
          (Q'.isCompact_side.inter_right
            (isClosed_singleton.preimage hg.contMDiff.continuous)).isClosed))
    have hcomp : connectedComponentIn L x = S := by
      have hxL : x ∈ L := ⟨hsub hx.1, hx.2⟩
      refine Subset.antisymm (fun y hy => by_contra fun hyS => ?_)
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx) fun y hy => ⟨hsub (hSL hy).1, (hSL hy).2⟩)
      obtain ⟨w, hw, ⟨hwO, hwK⟩, hwS⟩ := isPreconnected_connectedComponentIn (O \ K) Sᶜ
        (hO.sdiff hKc) hSc.isOpen_compl
        (fun w _ => (em (w ∈ S)).imp (fun hwS => ⟨(hSO w (hSL hwS)).2 hwS, hSK w hwS⟩) id)
        ⟨x, mem_connectedComponentIn hxL, (hSO x hx).2 (mem_connectedComponentIn hx),
          hSK x (mem_connectedComponentIn hx)⟩ ⟨y, hy, hyS⟩
      exact hwS ((hSO w (hLL w (connectedComponentIn_subset _ _ hw) hwK)).1 hwO)
    exact (hg.not_sphere x ⟨hsub hx.1, hx.2⟩).false ((Homeomorph.setCongr hcomp).trans s)
  -- the disc adds one
  obtain ⟨χ, hχ⟩ := hg'.exists_hasEulerChar hN
  have hL' : IsClosed (Q'.side ∩ g ⁻¹' {0}) := hg'.isCompact.isClosed
  have hu := hχ.union_disc hL' hdc (fun w hw v hv he =>
    congrArg Prod.fst (h.injOn (hdbox w hw) (hdbox v hv) he)) fun w hw => ?_
  · have hset : Q'.side ∩ g ⁻¹' {0} ∪ K = Q.side ∩ g ⁻¹' {0} := by
      refine Subset.antisymm (union_subset (inter_subset_inter_left _ hsub) ?_) fun y hy => ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨(h.mem_filling _ (hdbox w hw)).2 (hdpos w hw).le, hdg w hw⟩
      by_cases hyC : y ∈ C
      · obtain ⟨⟨w, t⟩, ⟨hp, h1⟩, rfl⟩ := hyC
        obtain rfl : t = 0 := (hflat _ hp h1.le ((h.mem_filling _ hp).1 hy.1)).1.1 hy.2
        exact Or.inr ⟨w, mem_closedBall_zero_iff.2 h1.le, rfl⟩
      · exact Or.inl ⟨hside.ge ⟨hy.1, hyC⟩, hy.2⟩
    have := ht.chi_le g hg'
    rw [hχ.eulerCharacteristic_eq] at this
    rw [(hu.of_homeomorph (Homeomorph.setCongr hset)).eulerCharacteristic_eq]
    omega
  · refine ⟨fun hy => ?_, fun h1 => ⟨h.mem_side_of_norm_eq_one hside (hdbox w hw) h1, hdg w hw⟩⟩
    refine (mem_closedBall_zero_iff.1 hw).eq_of_not_lt fun h1 => ?_
    exact (hside.le hy.1).2 ⟨_, ⟨hdbox w hw, h1⟩, rfl⟩

end IsHandleChart

end Canon.Sutured

end
