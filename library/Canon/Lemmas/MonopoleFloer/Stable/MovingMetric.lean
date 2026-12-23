/-
Non-degenerate monopoles persist when the metric moves.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TimeDerivative
import Canon.Lemmas.MonopoleFloer.Stable.MovingEquation

/-!
# Monopoles for a moving metric

The frame of a closed three-manifold, which stands for its metric, and the one-form in the monopole
equations depend smoothly on the time.  A non-degenerate monopole at one time belongs to a path of
non-degenerate monopoles near this time, which is continuous in all norms.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_monopole_near`: the path.
-/

open scoped ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module UniformSpace FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The norms of the pair of a section in the orders of a frame and another one. -/
private theorem exists_fieldNorm_le_norm_embed {o : Manifold.Orientation (𝓡 3) Y}
    {e : OrientedFrame o} {T : End ℝ (FrameFields e.isFrame SpinorPair)} {hT : SolvableOperator T}
    (hj : IsJetScale hT) {g : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ) (k : ℕ) :
    ∃ C : ℝ, ∀ w : FrameFields e.isFrame SpinorPair,
      fieldNorm g k (extendedSection.symm ⇑w).2 ≤ C * ‖hT.embed k w‖ := by
  obtain ⟨C₁, h1⟩ := exists_fieldNorm_symm_le hg k
  obtain ⟨C₂, hC₂, h2⟩ := FarTopology.InstantonClosed.Cylinder.exists_jetNorm_le_of_frames
    (V := SpinorPair) e.isFrame hg k
  obtain ⟨C₃, h3⟩ := hj.exists_jetNorm_le k
  refine ⟨|C₁| * (C₂ * C₃), fun w => ?_⟩
  rw [mul_assoc, mul_assoc]
  exact (h1 _ w.contMDiff).trans (mul_le_mul (le_abs_self C₁) ((h2 _ w.contMDiff).trans
    (mul_le_mul_of_nonneg_left (h3 w) hC₂)) (jetNorm_nonneg _ _) (abs_nonneg _))

variable [T2Space Y] [ConnectedSpace Y] {f : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {hf : ∀ t, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f t) univ}
  {u : ℝ → (y : Y) → TangentSpace (𝓡 3) y}
  (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun p : ℝ × Y => frameMatrix (hf 0) (f p.1) p.2 i j)
  (hA0 : ∀ t y, 0 < (frameMatrix (hf 0) (f t) y).det)
  (hu : ∀ t, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u t x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ t x, u t x ≠ 0)
  (hd : ∀ t, direction (hf t) (u t) = direction (hf 0) (u 0))
  {b : ℝ → Field Y} (hb : IsSmoothFamily b) (hq : ∀ t, IsTame (hf t) (u t) fun _ => b t)
  {x : Field Y} (hx : IsMonopole (hf 0) (u 0) (fun _ => b 0) x)
  (hK : HasGaugeKernel (hf 0) (u 0) (fun _ => b 0) x)

include hA hA0 hu hu0 hd hb hq hx hK

/-- **Monopoles for a moving frame**: if the derivative of the gradient at a monopole vanishes only
along the gauge orbit, then the monopole belongs to a path of such monopoles. -/
theorem exists_monopole_moving : ∃ z : ℝ → Field Y, z 0 = x ∧ ∀ᶠ t in 𝓝 0,
    (IsMonopole (hf t) (u t) (fun _ => b t) (z t) ∧
      HasGaugeKernel (hf t) (u t) (fun _ => b t) (z t)) ∧
        ∀ {g} (_ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ) (k : ℕ),
          Tendsto (fun s => fieldNorm g k (z s - z t)) (𝓝 t) (𝓝 0) := by
  obtain ⟨o, e, he⟩ := FurtherProofs.PropertyP.exists_orientedFrame (hf 0)
  obtain ⟨hA, hA0, hd⟩ : (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℝ × Y => frameMatrix e.isFrame (f p.1) p.2 i j) ∧
        (∀ t y, 0 < (frameMatrix e.isFrame (f t) y).det) ∧
          ∀ t, direction (hf t) (u t) = direction e.isFrame (u 0) := by
    generalize e.isFrame = h
    revert h
    rw [he]
    exact fun _ => ⟨hA, hA0, hd⟩
  have hn := contMDiff_direction e.isFrame (u 0) (hu 0) (hu0 0)
  have hn' (t : ℝ) := contMDiff_direction (hf t) (u t) (hu t) (hu0 t)
  have hT : SolvableOperator (freeOperator (he := e.isFrame) hn) :=
    solvableOperator_freeOperator (hu 0) (hu0 0) hn
  have hj := isJetScale_freeOperator (hu 0) (hu0 0) hn hT
  have hn0 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × Y => direction (hf p.1) (u p.1) p.2 := by
    simp only [hd]
    exact hn.comp contMDiff_snd
  have hσ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℝ × Y => 1 - frameRatio e.isFrame (f p.1) p.2 :=
    contMDiff_const.sub (SeibergWitten.contMDiff_frameRatio_family e.isFrame hA0 hA)
  have hσ' (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => 1 - frameRatio e.isFrame (f t) y :=
    contMDiff_const.sub (contMDiff_frameRatio e.isFrame (hf t))
  have hχ := hx.smooth.2
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hq0 : IsTame e.isFrame (u 0) fun _ => 0 := isTame_zero_of_frame (hu 0) (hu0 0)
  -- the terms that do not depend on the pair
  set c : ℝ → Field Y := fun t =>
    gradient e.isFrame (u 0) (fun _ => 0) 0 - gradient (hf t) (u t) (fun _ => b t) 0 with hcdef
  have hc : IsSmoothFamily c := by
    have h1 := isSmoothFamily_gradient_zero hA hn0
    have h2 := isSmoothField_apply (isSmoothMap_gradient hn isSmoothMap_zero) h0
    simp only [hcdef, gradient_eq_add _ _ fun _ => b _]
    exact ⟨(h2.1.comp contMDiff_snd).sub (h1.1.add hb.1),
      (h2.2.comp contMDiff_snd).sub (h1.2.add hb.2)⟩
  set κ := fixingAdjoint (hf 0) (u 0) x.2 x
  have hκ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ κ := (isSmoothExtended_pairHessian (hn' 0) isSmoothMap_zero h0
    (w := (0, x)) ⟨contMDiff_const, hx.smooth⟩).1.add contMDiff_const
  have hs : FarTopology.InstantonClosed.IsSmoothFamily fun t => extendedSection (κ, c t) :=
    isSmoothFamily_extendedSection_iff.2 ⟨hκ.comp contMDiff_snd, hc⟩
  let s (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (κ, c t))
    (contMDiff_extendedSection ⟨hκ, isSmoothField_slice hc t⟩)
  -- the equation
  let N (t : ℝ) (w : FrameFields e.isFrame SpinorPair) : FrameFields e.isFrame SpinorPair :=
    fixedMap hn hq0.isSmoothMap hχ w + densityTerm hn hχ (hσ' t) w + s t
  have hN : IsSmoothFamilyTerm hT N := by
    have h1 : IsSmoothFamilyTerm hT fun (_ : ℝ) => fixedMap hn hq0.isSmoothMap hχ := fun n h => by
      obtain ⟨G, hG, h⟩ := exists_contDiff_of_isSmoothTerm
        (isSmoothTerm_fixedTerm hn hχ (hu 0) (hu0 0) hq0 hT) h (hasDerivAt_fixedMap hn _ hχ hj n)
      exact ⟨fun p => G p.2, hG.comp contDiff_snd, fun _ w => (h w).1⟩
    exact (h1.add (isSmoothFamilyTerm_densityTerm hn hχ hj hσ hσ')).add fun n _ =>
      ⟨fun p => hT.embed n (s p.1), (hj.contDiff_embed hs n).comp contDiff_fst, fun _ _ => rfl⟩
  have hF (t : ℝ) (w : FrameFields e.isFrame SpinorPair) :
      ⇑(movedOperator e (hn' t) w + N t w) = -extendedSection
        (fixingAdjoint (hf t) (u t) x.2 (extendedSection.symm ⇑w).2 - κ,
          gradient (hf t) (u t) (fun _ => b t) (extendedSection.symm ⇑w).2 +
            fixingDirection (hf t) (u t) x.2 (extendedSection.symm ⇑w).1) := by
    rw [← add_assoc, FrameFields.coe_add, coe_movedOperator_add hn hχ (hd t) (hn' t) (hσ' t)
      (b := b t), FrameFields.coe_mk, ← map_neg, ← map_neg, ← map_add]
    refine congrArg extendedSection (Prod.ext (neg_add_eq_sub _ _ |>.trans (neg_sub _ _).symm) ?_)
    simp only [hcdef, Prod.snd_add, Prod.snd_neg]
    abel
  have hD (t : ℝ) (w v : FrameFields e.isFrame SpinorPair) : HasDerivAt
      (fun r : ℝ => hT.embed 2 (N t (w + r • v))) (hT.embed 2
        (fixedTerm hn hq0.isSmoothMap hχ w v + densityTerm hn hχ (hσ' t) v)) 0 := by
    have h1 := hasDerivAt_fixedMap hn hq0.isSmoothMap hχ hj 2 w v
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed 2 (densityTerm hn hχ (hσ' t) v)))
    rw [one_smul] at h2
    refine (((h1.add h2).add_const (hT.embed 2 (densityTerm hn hχ (hσ' t) w + s t))).congr_deriv
      (map_add _ _ _).symm).congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp only [N, map_add, map_smul, Pi.add_apply, id]
    abel
  have hL0 : movedOperator e (hn' 0) = freeOperator hn := movedOperator_eq_freeOperator _ he _
  have hpos := integral_norm_sq_pos (hf 0) hχ.continuous hx.spinor_ne_zero
  have hpos' : ∫ y, ⟪x.2 y, x.2 y⟫ ∂frameVolume (f 0) ≠ 0 := by
    simpa only [real_inner_self_eq_norm_sq] using hpos.ne'
  set w₀ := MonopoleFloer.pairSection e hx.smooth
  obtain ⟨z, hz0, hz, hzL⟩ := (isSmoothOperatorFamily_movedOperator hA hn0 hj hn').exists_zeros
    (hasSmoothCore_freeOperator (hu 0) (hu0 0) hn hT) hL0
    (fun t ht => movedOperator_regular (hn' t) (hu t) (hu0 t) hj ht) hN
    (fun t w v => ⟨_, hD t w v⟩) (z₀ := w₀) (by
      rw [← hL0]
      refine FrameFields.ext' ((hF 0 w₀).trans ?_)
      rw [symm_pairSection, sub_self, hx.gradient_eq_zero, fixingDirection_zero, add_zero]
      simp) (fun v v' h h1 => by
      rw [← hL0, hT.embed_injective 2 (h.unique (hD 0 w₀ v))] at h1
      have h2 := congrArg DFunLike.coe h1
      rw [coe_movedOperator_add_fixedTerm hn hχ (hd 0) (hn' 0) (hσ' 0) _ _
        (hq 0).isSmoothMap, symm_pairSection] at h2
      exact FrameFields.ext' ((map_eq_zero_iff _ extendedSection.symm.injective).1
        (hK.eq_zero_of_fixedHessian (hu 0) (hu0 0) (hq 0) hx.toIsStationary hpos'
          (isSmoothExtended_symm v.contMDiff)
          ((map_eq_zero_iff _ extendedSection.injective).1 (neg_eq_zero.1 h2)))))
  -- the products with the old spinor
  have hρ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => frameRatio e.isFrame (f p.1) p.2 :=
    SeibergWitten.contMDiff_frameRatio_family e.isFrame hA0 hA
  set a := MonopoleFloer.pairSection e (y := (0, x.2)) ⟨contMDiff_const, hχ⟩
  let p (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (fun y => frameRatio e.isFrame (f t) y • a y)
      ((contMDiff_frameRatio e.isFrame (hf t)).smul a.contMDiff)
  have hp (t : ℝ) (w : FrameFields e.isFrame SpinorPair) : ⟪p t, w⟫ =
      ∫ y, ⟪x.2 y, (extendedSection.symm ⇑w).2.2 y⟫ ∂frameVolume (f t) := by
    have h1 (y : Y) := inner_extendedSection ((0, 0, x.2) : Extended Y) (extendedSection.symm ⇑w) y
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [integral_frameVolume_eq_integral_frameRatio_smul e.isFrame (hf t), FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y => (real_inner_smul_left _ _ _).trans ?_)
    exact congrArg (_ * ·) ((h1 y).trans (by simp))
  have hpair : ∀ᶠ t in 𝓝 0,
      ∫ y, ⟪x.2 y, (extendedSection.symm ⇑(z t)).2.2 y⟫ ∂frameVolume (f t) ≠ 0 := by
    have h1 := (hj.contDiff_embed (p := p) (hρ.smul (a.contMDiff.comp contMDiff_snd)) 0).continuous
    have h2 := (h1.tendsto 0).inner (hz.self_of_nhds 0) (𝕜 := ℝ)
    simp only [hT.embed_zero, Completion.inner_coe, hp, hz0] at h2
    refine h2.eventually_ne ?_
    rwa [symm_pairSection]
  refine ⟨fun t => (extendedSection.symm ⇑(z t)).2, ?_, ?_⟩
  · simp only [hz0]
    exact congrArg Prod.snd (symm_pairSection hx.smooth)
  filter_upwards [hz, hzL, hpair] with t h1 ⟨h2, h3⟩ h4
  have hw := isSmoothExtended_symm (z t).contMDiff
  have h5 := congrArg DFunLike.coe h2
  rw [hF] at h5
  have h6 : gradient (hf t) (u t) (fun _ => b t) (extendedSection.symm ⇑(z t)).2 +
      fixingDirection (hf t) (u t) x.2 (extendedSection.symm ⇑(z t)).1 = 0 :=
    congrArg Prod.snd ((map_eq_zero_iff _ extendedSection.injective).1 (neg_eq_zero.1 h5))
  have h7 := eq_zero_of_fieldInner_fixingDirection (hu t) (hu0 t) h4 hw.1 fun f' hf' => by
    rw [eq_neg_of_add_eq_zero_right h6, ← neg_one_smul ℝ, fieldInner_smul_left,
      fieldInner_gradient_orbitDirection hf' (hu t) (hu0 t) (hq t) hw.2, mul_zero]
  rw [h7, fixingDirection_zero, add_zero] at h6
  have hM : IsMonopole (hf t) (u t) (fun _ => b t) (extendedSection.symm ⇑(z t)).2 :=
    ⟨⟨hw.2, h6⟩, fun h => h4 (by simp [h])⟩
  refine ⟨⟨hM, hasGaugeKernel_of_fixed (hu t) (hu0 t) (hq t) hχ hM h4 fun h hh hh0 hh1 => ?_⟩,
    fun {g} hg k => ?_⟩
  · have h8 := h3 (MonopoleFloer.pairSection e hh) _ (hD t (z t) _) (FrameFields.ext' (by
      rw [coe_movedOperator_add_fixedTerm hn hχ (hd t) (hn' t) (hσ' t) _ _ (hq t).isSmoothMap,
        symm_pairSection, fixedHessian, fixingDirection_zero, add_zero, hh0, hh1]
      simp))
    have h9 := symm_pairSection (e := e) hh
    rw [h8] at h9
    exact (congrArg Prod.snd h9).symm.trans (congrArg Prod.snd extendedSection.symm.map_zero)
  · obtain ⟨C, hC⟩ := exists_fieldNorm_le_norm_embed hj hg k
    have h8 := (tendsto_iff_norm_sub_tendsto_zero.1 (h1 k)).const_mul C
    rw [mul_zero] at h8
    refine squeeze_zero (fun s => Real.sqrt_nonneg _) (fun s => ?_) h8
    rw [← map_sub]
    refine .trans (le_of_eq (congrArg (fieldNorm g k) ?_)) (hC _)
    rw [FrameFields.coe_sub, map_sub, Prod.snd_sub]

end MonopoleFloer

open MonopoleFloer

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- **Non-degenerate monopoles persist** when the metric moves: each one belongs to a path of
non-degenerate monopoles near its time. -/
theorem exists_monopole_near {t₀ : ℝ} {x : MonopoleFloer.Field Y}
    (hx : (P.datum t₀).IsNondegenerate x) : ∃ z : ℝ → MonopoleFloer.Field Y, z t₀ = x ∧
      ∀ᶠ t in 𝓝 t₀, (P.datum t).IsNondegenerate (z t) ∧
        ∀ k, Tendsto (fun s => fieldNorm (P.datum 0).frame k (z s - z t)) (𝓝 t) (𝓝 0) := by
  borelize Y
  have hs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (t₀ + p.1, p.2) :=
    (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
  let u (t : ℝ) : (y : Y) → TangentSpace (𝓡 3) y := (P.datum (t₀ + t)).field
  have hu (t : ℝ) : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u t y⟩ : TangentBundle (𝓡 3) Y)) := (P.datum (t₀ + t)).contMDiff_field
  have hu0 (t : ℝ) (y : Y) : u t y ≠ 0 := (P.datum (t₀ + t)).field_ne_zero y
  have hN (t : ℝ) {x : MonopoleFloer.Field Y} (h : IsMonopole (P.isLocalFrameOn (t₀ + t)) (u t)
      (fun _ => (P.form (t₀ + t), 0)) x) := isNondegenerate_blowUp_iff_hasGaugeKernel (hu t) (hu0 t)
    (P.isTame (t₀ + t)) h
  have hx' : (P.datum (t₀ + 0)).IsNondegenerate x := by rwa [add_zero]
  obtain ⟨z, hz0, hz⟩ := exists_monopole_moving (f := fun t => P.frame (t₀ + t))
    (hf := fun t => P.isLocalFrameOn (t₀ + t)) (fun i j => (P.contMDiff_frameMatrix _ i j).comp hs)
    (fun t => P.det_frameMatrix_pos (t₀ + t) (t₀ + 0)) hu hu0
    (fun t => funext fun y => (direction_datum (t₀ + t) y).trans (direction_datum (t₀ + 0) y).symm)
    (b := fun t => (P.form (t₀ + t), 0)) ⟨P.contMDiff_form.comp hs, contMDiff_const⟩
    (fun t => P.isTame (t₀ + t)) hx'.1 ((hN 0 hx'.1).1 hx'.2)
  refine ⟨fun t => z (t - t₀), by simp [hz0], ?_⟩
  have h1 (t : ℝ) : Tendsto (fun s => s - t₀) (𝓝 (t₀ + t)) (𝓝 t) :=
    Continuous.tendsto' (by fun_prop) _ _ (add_sub_cancel_left t₀ t)
  rw [← add_zero t₀, ← map_add_left_nhds, eventually_map]
  filter_upwards [hz] with t ⟨⟨h2, h3⟩, h4⟩
  simp only [add_zero, add_sub_cancel_left]
  exact ⟨⟨h2, (hN t h2).2 h3⟩, fun k => (h4 (P.isLocalFrameOn 0) k).comp (h1 t)⟩

end FurtherProofs.MonopoleKnot.DataPath
