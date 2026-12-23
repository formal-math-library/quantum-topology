import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutLevel
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The part of a regular level in a piece

A level transversal to the edge meets the piece in a bordered region of itself, and when it is
transversal to the sutures on the edge it crosses them in finitely many points.

## Main results

* `Canon.Sutured.Piece.IsRegularLevel.isBorderedRegion`
* `Canon.Sutured.Piece.finite_sutures_inter_level`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {z : N → ℝ} {r : ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- An affine map of full rank keeps a submersion one. -/
private theorem surjective_affine {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) (hL : Surjective L) (c : W)
    {G : N → V} {x : N} (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G x)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, W) (fun y => L (G y) - c) x) := by
  have hd := ((L.hasFDerivAt (x := G x)).sub_const c).hasMFDerivAt.comp x hG.hasMFDerivAt
  rw [show (fun y => L (G y) - c) = (fun v => L v - c) ∘ G from rfl, hd.mfderiv]
  exact hL.comp h

/-- A level transversal to the edge meets the piece in a bordered region. -/
theorem IsRegularLevel.isBorderedRegion (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) :
    IsBorderedRegion (z ⁻¹' {r}) (P.side ∩ z ⁻¹' {r}) (P.edge ∩ z ⁻¹' {r}) where
  isCompact := P.isCompact_side.inter_right (isClosed_singleton.preimage hz.continuous)
  subset := inter_subset_right
  border_subset := inter_subset_inter_left _ fun x (hx : P.height x = 0) => hx.ge
  eventually_mem x hx := by
    have h0 : 0 < P.height x :=
      lt_of_le_of_ne hx.1.1 fun h => hx.2 ⟨h.symm, hx.1.2⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const P.continuous_height).mem_nhds h0)] with y hy hy0
    exact ⟨show 0 ≤ P.height y from le_of_lt (show 0 < P.height y from hy0), hy⟩
  chart x hx := by
    have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => z y - r := hz.sub contMDiff_const
    have hd : ∀ y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => z y - r) y = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z y :=
      fun y => by
        have h := ((hz y).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.sub
          (hasMFDerivAt_const (I := 𝓡 3) r y)
        refine (HasMFDerivAt.mfderiv (f := fun y => z y - r) h).trans ?_
        exact sub_zero _
    obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros hp fun y hy => by
      rw [hd y]
      exact hl.regular y (sub_eq_zero.1 hy)
    have := hι.isManifold
    set Z := {y // z y - r = 0}
    set p : Z := ⟨x, sub_eq_zero.2 hx.2⟩
    have hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (P.height ∘ (Subtype.val : Z → N)) :=
      P.isCompactSide.contMDiff.comp hι.contMDiff
    have hs : Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (P.height ∘ (Subtype.val : Z → N)) p) := by
      refine (hι.surjective_mfderiv_comp_iff (z := p) ((hp x).mdifferentiableAt (by simp))
        (fun w => w.2) ?_ ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))).2 ?_
      · rw [hd]
        exact hl.regular x hx.2
      · rw [show (fun y => (z y - r, P.height y)) = fun y => ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) (P.height y, z y) - (r, 0) from funext fun y => by simp]
        exact surjective_affine ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) (fun v => ⟨(v.2, v.1), rfl⟩) (r, 0)
          ((P.isCompactSide.contMDiff.prodMk_space hz x).mdifferentiableAt (by simp))
          (hl.transverse x hx.1 hx.2)
    obtain ⟨e, -, hpe, -, he0, he⟩ :=
      exists_chart_axis_of_surjective hr (z := p) hx.1 hs isOpen_univ (mem_univ p)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 (he0 ▸ e.map_source hpe)
    set L := Complex.orthonormalBasisOneI.repr
    let b : ℂ → EuclideanSpace ℝ (Fin 2) := fun w => ρ • L (Homeomorph.unitBall w : ℂ)
    have hb : IsEmbedding b := ((Homeomorph.smulOfNeZero ρ hρ.ne').isEmbedding.comp
      L.toHomeomorph.isEmbedding).comp
        (IsEmbedding.subtypeVal.comp Homeomorph.unitBall.isEmbedding)
    have hbr : range b = ball 0 ρ := by
      ext v
      constructor
      · rintro ⟨w, rfl⟩
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, L.norm_map]
        exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 (Homeomorph.unitBall w).2)
      · intro hv
        have hu : L.symm (ρ⁻¹ • v) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, L.symm.norm_map, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 hρ), inv_mul_lt_iff₀ hρ, mul_one]
          exact mem_ball_zero_iff.1 hv
        exact ⟨Homeomorph.unitBall.symm ⟨_, hu⟩, by
          simp only [b, Homeomorph.apply_symm_apply, L.apply_symm_apply, smul_inv_smul₀ hρ.ne']⟩
    have hbmem : ∀ w, b w ∈ e.target := fun w => hball (hbr ▸ mem_range_self w)
    have hub : ∀ w : ℂ, (Homeomorph.unitBall w : ℂ) = (√(1 + ‖w‖ ^ 2))⁻¹ • w := fun _ => rfl
    have hb1 : ∀ w, b w 1 = ρ * (√(1 + ‖w‖ ^ 2))⁻¹ * w.im := fun w => by
      simp [b, L, hub, mul_assoc]
    let g : ℂ → N := fun w => (e.symm (b w) : Z).1
    have hge : IsEmbedding fun w => e.symm (b w) := by
      have h1 : IsEmbedding fun w => (⟨b w, hbmem w⟩ : e.target) :=
        hb.codRestrict _ hbmem
      exact IsEmbedding.subtypeVal.comp (e.symm.toHomeomorphSourceTarget.isEmbedding.comp h1)
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (e.isOpen_inter_preimage
      (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := ρ)))
    refine ⟨g, O, IsEmbedding.subtypeVal.comp hge, hO, ?_, ?_, fun w => ?_⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨w, rfl⟩
        refine ⟨sub_eq_zero.1 (e.symm (b w)).2, ?_⟩
        have : e.symm (b w) ∈ e.source ∩ e ⁻¹' ball 0 ρ := ⟨e.map_target (hbmem w), by
          rw [mem_preimage, e.right_inv (hbmem w)]
          exact hbr ▸ mem_range_self w⟩
        exact hOe.ge this
      · rintro y ⟨hy, hyO⟩
        obtain ⟨hye, hyb⟩ : (⟨y, sub_eq_zero.2 hy⟩ : Z) ∈ e.source ∩ e ⁻¹' ball 0 ρ :=
          hOe.le hyO
        obtain ⟨w, hw⟩ := hbr.ge hyb
        exact ⟨w, by rw [show g w = (e.symm (b w)).1 from rfl, hw, e.left_inv hye]⟩
    · have h0 : b 0 = 0 := by simp [b, hub]
      rw [show g 0 = (e.symm (b 0)).1 from rfl, h0, ← he0, e.left_inv hpe]
    · have hh : P.height (g w) = ρ * (√(1 + ‖w‖ ^ 2))⁻¹ * w.im := by
        rw [← hb1, ← e.right_inv (hbmem w), he _ (e.map_target (hbmem w))]
        rfl
      have hc : 0 < ρ * (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
      have hgL : g w ∈ z ⁻¹' {r} := sub_eq_zero.1 (e.symm (b w)).2
      refine ⟨⟨fun h => ?_, fun h => ⟨?_, hgL⟩⟩, ⟨fun h => ?_, fun h => ⟨?_, hgL⟩⟩⟩
      · exact (mul_nonneg_iff_of_pos_left hc).1 (show 0 ≤ _ * _ * w.im by rw [← hh]; exact h.1)
      · show 0 ≤ P.height (g w)
        rw [hh]
        exact mul_nonneg hc.le h
      · exact (mul_eq_zero_iff_left hc.ne').1 (hh.symm.trans h.1)
      · show P.height (g w) = 0
        rw [hh, h, mul_zero]

/-- Outside the piece it is bordered by the same curves. -/
theorem IsRegularLevel.isBorderedRegion_nonpos [CompactSpace N] (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) :
    IsBorderedRegion (z ⁻¹' {r}) ({x | P.height x ≤ 0} ∩ z ⁻¹' {r})
      (P.edge ∩ z ⁻¹' {r}) where
  isCompact := ((isClosed_le P.continuous_height continuous_const).inter
    (isClosed_singleton.preimage hz.continuous)).isCompact
  subset := inter_subset_right
  border_subset := inter_subset_inter_left _ fun x (hx : P.height x = 0) => hx.le
  eventually_mem x hx := by
    have h0 : P.height x < 0 := lt_of_le_of_ne hx.1.1 fun h => hx.2 ⟨h, hx.1.2⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt P.continuous_height continuous_const).mem_nhds h0)] with y hy hy0
    exact ⟨show P.height y ≤ 0 from le_of_lt (show P.height y < 0 from hy0), hy⟩
  chart x hx := by
    obtain ⟨g, O, hg, hO, hrange, hg0, hiff⟩ := (hl.isBorderedRegion hz).chart x hx
    have hgL : ∀ w, g w ∈ z ⁻¹' {r} := fun w => (hrange ▸ mem_range_self w : g w ∈ _ ∩ O).1
    let σ : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
    refine ⟨g ∘ σ, O, hg.comp σ.isEmbedding, hO,
      by rw [range_comp, σ.surjective.range_eq, image_univ, hrange], by simp [σ, hg0],
      fun w => ⟨?_, ?_⟩⟩
    · have h := hiff (σ w)
      have him : (σ w).im = -w.im := Complex.conj_im w
      simp only [him, neg_eq_zero, Left.nonneg_neg_iff] at h
      show g (σ w) ∈ _ ↔ _
      refine ⟨fun hw => not_lt.1 fun hw' => ?_,
        fun hw => ⟨show P.height (g (σ w)) ≤ 0 from not_lt.1 fun hpos => ?_, hgL _⟩⟩
      · have h0 : P.height (g (σ w)) = 0 := le_antisymm hw.1 (h.1.2 hw'.le).1
        exact hw'.ne (h.2.1 ⟨h0, hgL _⟩)
      · have hpos : 0 < P.height (g (σ w)) := hpos
        exact hpos.ne' (h.2.2 (le_antisymm (h.1.1 ⟨hpos.le, hgL _⟩) hw)).1
    · have h := (hiff (σ w)).2
      rwa [show (σ w).im = -w.im from Complex.conj_im w, neg_eq_zero] at h

/-- A level transversal to the edge and to the sutures there crosses these finitely often. -/
theorem finite_sutures_inter_level (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x)) :
    (P.sutures ∩ z ⁻¹' {r}).Finite := by
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => z y - r := hz.sub contMDiff_const
  have hA : P.IsCurve (P.edge ∩ (fun y => z y - r) ⁻¹' {0}) :=
    P.isCurve_zeros hp fun x hx h0 => by
      rw [show (fun y => (P.height y, z y - r)) = fun y =>
        ContinuousLinearMap.id ℝ (ℝ × ℝ) (P.height y, z y) - (0, r) from funext fun y => by simp]
      exact surjective_affine (.id ℝ (ℝ × ℝ)) surjective_id (0, r)
        ((P.isCompactSide.contMDiff.prodMk_space hz x).mdifferentiableAt (by simp))
        (hl.transverse x hx (sub_eq_zero.1 h0))
  refine ((finite_inter hA P.isCurve_sutures fun x hx => ?_).subset fun x hx => ?_)
  · refine ⟨fun y => z y - r, P.sign, univ, isOpen_univ, mem_univ x, hp, P.contMDiff_sign,
      by simp, by simp [sutures, edge, Set.ext_iff], ?_⟩
    rw [show (fun y => (P.height y, z y - r, P.sign y)) = fun y =>
      (ContinuousLinearMap.id ℝ ℝ).prodMap ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) (P.height y, P.sign y, z y) - (0, r, 0) from
      funext fun y => by simp]
    exact surjective_affine ((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (fun v => ⟨(v.1, v.2.2, v.2.1), rfl⟩) (0, r, 0)
      ((P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hz) x
        ).mdifferentiableAt (by simp))
      (hs x hx.2.1 hx.2.2 (sub_eq_zero.1 hx.1.2))
  · exact ⟨⟨hx.1.1, sub_eq_zero.2 hx.2⟩, hx.1⟩

end Canon.Sutured.Piece

end
