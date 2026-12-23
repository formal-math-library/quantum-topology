/-
The sign of a vertical band read on the velocity of its core.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcBand
import Canon.Lemmas.Skein.RogerYang.Classical.SpinorField

/-!
# Flattening the band of a vertical arc

The band of an arc with vertical framing turns about a positive multiple of the transverse field,
so sliding its slope to zero carries its curve of frames to the curve of frames of the velocity of
the projected core.  The slides at the two ends change the signs at the punctures from those of
the slopes to those of the horizontal directions.

## Main statements

* `Skein.RogerYang.Classical.hasMFDerivAt_core`: the velocity of the projected core.
* `Skein.RogerYang.Classical.exists_flatten`: the sign of the band from the velocity of its core.
-/

open scoped Manifold ContDiff
open Set Topology FundamentalGroup Skein.FrameSign Manifold

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {V : Set Sbar} {β : ℝ × ℝ → Sbar × ℝ}

/-- The projected core of a smooth rectangle has the horizontal part of the velocity as its
derivative at the interior times. -/
theorem hasMFDerivAt_core
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (β (s, 0)).1) t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (β (s, 0)).1) t (1 : ℝ) = (coreVelocity β t).1 := by
  have hd : HasFDerivWithinAt (fun s : ℝ => ((s, 0) : ℝ × ℝ))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) (Icc 0 1) t :=
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℝ) t)).hasFDerivWithinAt
  have h2 := HasMFDerivWithinAt.comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) t
    ((hβ (t, 0) (core_mem_bandRect (Ioo_subset_Icc_self ht))).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt hd.hasMFDerivWithinAt fun s hs => core_mem_bandRect hs
  have h3 := ((hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (β (t, 0))).comp_hasMFDerivWithinAt
    t h2).hasMFDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨h3.mdifferentiableAt, ?_⟩
  erw [h3.mfderiv]
  rfl

variable [IsManifold (𝓡 2) ∞ Sbar]

/-- **The sign of a vertical band.**  The velocity of the projected core of a vertical band is a
continuous path of nonzero vectors, and the sign of the band with the signs of the slopes at its
two ends is the sign of this path with the signs of the horizontal directions there. -/
theorem exists_flatten (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j)
    (hNc : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hβ : IsLinkParam V Fin.elim0 (fun _ : Fin 1 => β))
    (hvert : ∀ q ∈ bandRect, (β q).1 = (β (q.1, 0)).1) :
    ∃ W : ℝ → PuncturedTangentBundle (𝓡 2) Sbar, ContinuousOn W (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (W t).1 =
        (⟨(β (t, 0)).1, (coreVelocity β t).1⟩ : TangentBundle (𝓡 2) Sbar)) ∧
      ∀ (κ₀ κ₁ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (θ₀ θ₁ s₀ s₁ : ℝ), 0 < s₀ → 0 < s₁ →
        (coreVelocity β 0).1 = s₀ • planeDir κ₀ θ₀ → (coreVelocity β 1).1 = s₁ • planeDir κ₁ θ₁ →
        seg (fun t => rectFrame (thickenedParallelization (𝓡 2) j N) β (t, 0)) 0 1 *
            punctureSign j N (β (0, 0)).1 κ₀ θ₀ (endSlope β 0) *
            punctureSign j N (β (1, 0)).1 κ₁ θ₁ (endSlope β 1) =
          seg (fun t => vectorFrame j N (W t)) 0 1 * punctureSign j N (β (0, 0)).1 κ₀ θ₀ 0 *
            punctureSign j N (β (1, 0)).1 κ₁ θ₁ 0 := by
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect := by
    obtain ⟨-, -, hs, -⟩ := id hβ
    exact hs 0
  have hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => β q.2)
      (univ ×ˢ bandRect) :=
    hs.comp (f := fun q : ℝ × ℝ × ℝ => q.2) contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  have htan : ∀ w : ℝ × ℝ, ContinuousOn (fun t : ℝ => (⟨β (t, 0),
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect (t, 0) w⟩ :
        TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Sbar × ℝ))) (Icc 0 1) := fun w =>
    (continuousOn_core_tangent (B := fun _ => β) hB w).comp
      (Continuous.continuousOn (f := fun t : ℝ => ((0, t) : ℝ × ℝ)) (by fun_prop))
      fun t ht => ⟨mem_univ _, ht⟩
  let D : ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := fun t =>
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect (t, 0)
  have hsnd : ∀ w : ℝ × ℝ, ContinuousOn (fun t => (D t w).2) (Icc 0 1) := fun w => by
    have h := (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
      ((contMDiff_snd : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (Prod.snd : Sbar × ℝ → ℝ)).continuous_tangentMap (by simp))
    refine (h.comp_continuousOn (htan w)).congr fun t _ => ?_
    simp only [Function.comp_apply, tangentMap, mfderiv_snd]
    rfl
  have hvel : ContinuousOn (fun t => (⟨(β (t, 0)).1, (D t (1, 0)).1⟩ :
      TangentBundle (𝓡 2) Sbar)) (Icc 0 1) := by
    have h := ((contMDiff_fst : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞
      (Prod.fst : Sbar × ℝ → Sbar)).continuous_tangentMap (by simp)).comp_continuousOn (htan (1, 0))
    refine h.congr fun t _ => Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    simp only [Function.comp_apply, tangentMap, mfderiv_fst]
    rfl
  -- the transverse vector of a vertical band has no horizontal part
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, (D t (0, 1)).1 = 0 := fun t ht => by
    have hmem : ((t, 0) : ℝ × ℝ) ∈ bandRect := core_mem_bandRect ht
    have h1 := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (β (t, 0))).comp_hasMFDerivWithinAt
      ((t, 0) : ℝ × ℝ) ((hs _ hmem).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hd : HasFDerivWithinAt (fun q : ℝ × ℝ => ((q.1, 0) : ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) bandRect (t, 0) :=
      (hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : ℝ) ((t, 0) : ℝ × ℝ))).hasFDerivWithinAt
    have h2 := h1.comp (f := fun q : ℝ × ℝ => ((q.1, 0) : ℝ × ℝ)) ((t, 0) : ℝ × ℝ)
      hd.hasMFDerivWithinAt fun q hq => core_mem_bandRect hq.1
    have h3 := HasMFDerivWithinAt.congr_of_eventuallyEq (f₁ := fun q => (β q).1) h2
      (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq => hvert q hq) (hvert _ hmem)
    have e := congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (0, 1))
      ((h1.mfderivWithin (KRel.uniqueMDiffOn_bandRect _ hmem)).symm.trans
        (h3.mfderivWithin (KRel.uniqueMDiffOn_bandRect _ hmem)))
    change (D t (0, 1)).1 = (D t (0, 0)).1 at e
    rw [e, show ((0, 0) : ℝ × ℝ) = 0 from rfl, map_zero, Prod.fst_zero]
  have hDinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (D t) := fun t ht => by
    obtain ⟨-, -, -, himm, -⟩ := id hβ
    exact himm 0 _ (core_mem_bandRect ht)
  have hb0 : ∀ t ∈ Icc (0 : ℝ) 1, (D t (0, 1)).2 ≠ 0 := fun t ht h => by
    have h' : D t (0, 1) = D t 0 := by
      rw [map_zero]
      exact Prod.ext (hw t ht) h
    exact absurd (congrArg Prod.snd (hDinj t ht h')) one_ne_zero
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (D t (0, 1)).2 := fun t ht => by
    have hpos : 0 < (D 0 (0, 1)).2 :=
      hβ.snd_mfderivWithin_end_pos 0 (Or.inl rfl) (by norm_num)
    by_contra h
    obtain ⟨r, hr, hr0⟩ := isPreconnected_Icc.intermediate_value ht (left_mem_Icc.2 zero_le_one)
      (hsnd (0, 1)) ⟨not_lt.1 h, hpos.le⟩
    exact hb0 r hr hr0
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (D t (1, 0)).1 ≠ 0 := fun t ht h => by
    have h' : D t (1, 0) = D t (((D t (1, 0)).2 / (D t (0, 1)).2) • ((0, 1) : ℝ × ℝ)) := by
      rw [map_smul]
      refine Prod.ext ?_ ?_
      · rw [Prod.smul_fst, hw t ht, smul_zero, h]
      · rw [Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ (hb0 t ht)]
    exact absurd (congrArg Prod.fst (hDinj t ht h')) (by simp)
  have hclamp : ∀ r : ℝ, max 0 (min 1 r) ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp' : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min 1 t) = t := fun t ht => by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let W : ℝ → PuncturedTangentBundle (𝓡 2) Sbar := fun t =>
    ⟨⟨(β (max 0 (min 1 t), 0)).1, (D (max 0 (min 1 t)) (1, 0)).1⟩, hne _ (hclamp t)⟩
  refine ⟨W, ?_, fun t ht => ?_, fun κ₀ κ₁ θ₀ θ₁ s₀ s₁ hs₀ hs₁ hv₀ hv₁ => ?_⟩
  · exact (IsInducing.subtypeVal.continuousOn_iff).2 (hvel.congr fun t ht => by
      show (⟨(β (max 0 (min 1 t), 0)).1, (D (max 0 (min 1 t)) (1, 0)).1⟩ :
        TangentBundle (𝓡 2) Sbar) = _
      rw [hclamp' t ht])
  · show (⟨(β (max 0 (min 1 t), 0)).1, (D (max 0 (min 1 t)) (1, 0)).1⟩ :
      TangentBundle (𝓡 2) Sbar) = _
    rw [hclamp' t ht]
    rfl
  set τ := thickenedParallelization (𝓡 2) j N
  have hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ :=
    isParallelization_thickenedParallelization hj hNc hinj htr
  let A : ℝ → Fin 3 → ℝ := fun t => immersionDeriv (𝓡 2) j (β (t, 0)).1 (D t (1, 0)).1
  let M : ℝ → Fin 3 → ℝ := fun t => WithLp.ofLp (N (β (t, 0)).1)
  have hAτ : ∀ t, τ ⟨β (t, 0), D t (1, 0)⟩ = A t + (D t (1, 0)).2 • M t := fun t => rfl
  have hM : ContinuousOn M (Icc 0 1) := (PiLp.continuous_ofLp 2 _).comp_continuousOn
    (hNc.comp_continuousOn (continuous_fst.comp_continuousOn (hs.continuousOn.comp
      (Continuous.continuousOn (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (by fun_prop))
      fun t ht => core_mem_bandRect ht)))
  have hA : ContinuousOn A (Icc 0 1) :=
    ((hτ.continuous.comp_continuousOn (htan (1, 0))).sub ((hsnd (1, 0)).smul hM)).congr
      fun t _ => (eq_sub_of_add_eq (hAτ t).symm)
  have hcr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, crossProduct (A t + c • M t) (M t) ≠ 0 :=
    fun t ht c => by
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero,
        add_zero]
      exact immersionDeriv_cross_ne_zero (hinj _) (htr _) (hne t ht)
  let G : ℝ × ℝ → Frame := fun q =>
    flagFrame (A q.1 + (q.2 * (D q.1 (1, 0)).2) • M q.1) (M q.1)
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hG : ContinuousOn G (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1) := by
    rw [hI]
    have hfst : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) :=
      fun q hq => hq.1
    exact continuousOn_flagFrame_comp ((hA.comp continuousOn_fst hfst).add
      ((continuousOn_snd.mul ((hsnd (1, 0)).comp continuousOn_fst hfst)).smul
        (hM.comp continuousOn_fst hfst))) (hM.comp continuousOn_fst hfst)
      fun q hq => hcr q.1 hq.1 _
  have hsq := segValue_square (φ := spin) (η := spider) hG
  change seg (fun t => G (t, 0)) 0 1 * seg (fun r => G (1, r)) 0 1 =
    seg (fun r => G (0, r)) 0 1 * seg (fun t => G (t, 1)) 0 1 at hsq
  have ebot : seg (fun t => G (t, 0)) 0 1 = seg (fun t => vectorFrame j N (W t)) 0 1 :=
    segValue_congr fun t ht => by
      show flagFrame _ _ = immersionFrame (𝓡 2) j N
        (⟨(β (max 0 (min 1 t), 0)).1, (D (max 0 (min 1 t)) (1, 0)).1⟩ : TangentBundle (𝓡 2) Sbar)
      rw [hclamp' t (hI ▸ ht), zero_mul, zero_smul, add_zero]
      rfl
  have etop : seg (fun t => G (t, 1)) 0 1 = seg (fun t => rectFrame τ β (t, 0)) 0 1 :=
    segValue_congr fun t ht => by
      rw [hI] at ht
      have e : τ ⟨β (t, 0), D t (0, 1)⟩ =
          (0 : ℝ) • (A t + (D t (1, 0)).2 • M t) + (D t (0, 1)).2 • M t := by
        show immersionDeriv (𝓡 2) j (β (t, 0)).1 (D t (0, 1)).1 + (D t (0, 1)).2 • M t = _
        rw [hw t ht, zero_smul]
        erw [map_zero]
      show flagFrame _ _ = flagFrame (τ ⟨β (t, 0), D t (1, 0)⟩) (τ ⟨β (t, 0), D t (0, 1)⟩)
      rw [hAτ, e, one_mul]
      conv_rhs => rw [← one_smul ℝ (A t + (D t (1, 0)).2 • M t), smul_smul, mul_one,
        flagFrame_smul_add _ _ one_pos _ (hb t ht)]
  -- at an end only the slope moves
  have hside : ∀ t ∈ ({0, 1} : Set ℝ), ∀ (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (θ s : ℝ),
      0 < s → (coreVelocity β t).1 = s • planeDir κ θ →
        punctureSign j N (β (t, 0)).1 κ θ 0 * seg (fun r => G (t, r)) 0 1 =
          punctureSign j N (β (t, 0)).1 κ θ (endSlope β t) := by
    intro t ht κ θ s hs' hv
    have h := punctureSign_mul_seg (hinj (β (t, 0)).1) (htr (β (t, 0)).1) (κ := κ)
      (c := fun r => (θ, r * endSlope β t)) (by fun_prop)
    simp only [zero_mul, one_mul] at h
    refine Eq.trans (congrArg _ (segValue_congr fun r _ => ?_)) h
    have ha : endSlope β t = (D t (1, 0)).2 / s := by
      change (D t (1, 0)).2 / ‖(coreVelocity β t).1‖ = _
      rw [hv, norm_smul, norm_planeDir, mul_one, Real.norm_of_nonneg hs'.le]
    show flagFrame _ _ = punctureFrame j N (β (t, 0)).1 κ θ (r * endSlope β t)
    rw [punctureFrame, ha, ← flagFrame_smul_add
      (immersionDeriv (𝓡 2) j (β (t, 0)).1 (planeDir κ θ) +
        (r * ((D t (1, 0)).2 / s)) • WithLp.ofLp (N (β (t, 0)).1))
      (WithLp.ofLp (N (β (t, 0)).1)) hs' 0 one_pos]
    rw [zero_smul, zero_add, one_smul, smul_add, smul_smul,
      show s * (r * ((D t (1, 0)).2 / s)) = r * (D t (1, 0)).2 by field_simp]
    erw [← map_smul (immersionDeriv (𝓡 2) j (β (t, 0)).1) s (planeDir κ θ), ← hv]
    rfl
  have hl := hside 0 (Or.inl rfl) κ₀ θ₀ s₀ hs₀ hv₀
  have hr := hside 1 (Or.inr rfl) κ₁ θ₁ s₁ hs₁ hv₁
  rw [← hl, ← hr, ← ebot, ← etop]
  set x := punctureSign j N (β (0, 0)).1 κ₀ θ₀ 0
  set y := punctureSign j N (β (1, 0)).1 κ₁ θ₁ 0
  set l := seg (fun r => G (0, r)) 0 1
  set m := seg (fun r => G (1, r)) 0 1
  set a := seg (fun t => G (t, 1)) 0 1
  set b := seg (fun t => G (t, 0)) 0 1
  rw [show a * (x * l) * (y * m) = x * y * (l * a * m) by ac_rfl, ← hsq, mul_assoc b m m,
    Int.units_mul_self, mul_one, mul_comm (x * y) b, mul_assoc]

end Skein.RogerYang.Classical

end
