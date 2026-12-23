/-
Untwisted bands with horizontal ends are those whose ends run in opposite directions.
-/
import Canon.Lemmas.MixedLemmas.Manifold.CompactPart
import Canon.Lemmas.MixedLemmas.Skein.Proofs.BandImage

/-!
# Untwisted bands and the directions of their ends

A rectangle of a thickened oriented surface with horizontal ends is untwisted exactly when its two
ends run in opposite directions along the boundary of the surface.  On a compact surface the
rectangle is first pushed off the boundary, so that it meets it transversally, and then flattened;
any surface has a compact part with smooth boundary that carries the rectangle.

## Main results

* `MixedLemmas.Skein.endSpeed_mul_neg_of_isUntwistedBand`: the ends of untwisted rectangles.
* `MixedLemmas.Skein.isUntwistedBand_iff_endSpeed_mul_neg`: the criterion.
-/

open Set Filter Function Manifold Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : Canon.ManifoldOrientation (𝓡∂ 2) F) {g : ℝ × ℝ → F × ℝ}

/-- The speed of an end of a rectangle along the boundary of the surface, with the sign of the
orientation. -/
def endSpeed (g : ℝ × ℝ → F × ℝ) (p : ℝ × ℝ) : ℝ := chartSign o (g p).1 * (bandAcross g p).1 1

/-- The volume at an end of a rectangle, by the speeds inwards and along the boundary. -/
theorem vol_up_end (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) (he : p.1 = 0 ∨ p.1 = 1) :
    vol o (g p).1 (bandVel g p) (bandAcross g p) (0, 1) = (bandVel g p).1 0 * endSpeed o g p := by
  rw [vol_up, Canon.SmoothDisc.cross, (bandAcross_end hg hh hp he).1, endSpeed]
  ring

/-- Rectangles with the same end have the same speed there. -/
theorem endSpeed_eq_of_eqOn {g' : ℝ × ℝ → F × ℝ} (hg : IsRectBand (𝓡∂ 2) g)
    (hg' : IsRectBand (𝓡∂ 2) g') {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (h : ∀ b ∈ Icc (-1 : ℝ) 1, g (p.1, b) = g' (p.1, b)) : endSpeed o g p = endSpeed o g' p := by
  rw [endSpeed, endSpeed, bandAcross_eq_of_eqOn hg hg' hp h, show g p = g' p from h p.2 hp.2]

/-- **The ends of an untwisted rectangle run in opposite directions** along the boundary. -/
theorem endSpeed_mul_neg_of_isUntwistedBand (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hu : IsUntwistedBand (𝓡∂ 2) g) {s₀ s₁ : ℝ} (h₀ : s₀ ∈ Icc (-1 : ℝ) 1)
    (h₁ : s₁ ∈ Icc (-1 : ℝ) 1) : endSpeed o g (0, s₀) * endSpeed o g (1, s₁) < 0 := by
  obtain ⟨G, -, hb, he, -, hf⟩ := hu
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hG : IsRectBand (𝓡∂ 2) (G 1 0) := isBandSystem_single_iff.1 (hb 1 h1)
  have hp₀ : ((0 : ℝ), s₀) ∈ bandRect := mem_bandRect_end (.inl rfl) h₀
  have hp₁ : ((1 : ℝ), s₁) ∈ bandRect := mem_bandRect_end (.inr rfl) h₁
  have hhG : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
      (G 1 0 p).2 = (G 1 0 q).2 := fun p hp q hq e hpe => by
    rw [he 1 h1 p hp hpe, he 1 h1 q hq (e ▸ hpe)]
    exact hh p hp q hq e hpe
  have hmid := vol_mul_pos_of_isPreconnected o (X := ℝ × ℝ) (s := bandRect)
    convex_rect.isPreconnected
    (contMDiffOn_bandDir_self hG.smooth (1, 0)).continuousOn
    (contMDiffOn_bandDir_self hG.smooth (0, 1)).continuousOn
    (contMDiffOn_up hG.smooth).continuousOn (fun _ _ => rfl) (fun _ _ => rfl)
    (fun y hy => vol_up_ne_zero_of_isFlatBand o hG hf hy) hp₀ hp₁
  change 0 < vol o _ (bandVel (G 1 0) _) (bandAcross (G 1 0) _) (0, 1) *
    vol o _ (bandVel (G 1 0) _) (bandAcross (G 1 0) _) (0, 1) at hmid
  rw [vol_up_end o hG hhG hp₀ (.inl rfl), vol_up_end o hG hhG hp₁ (.inr rfl)] at hmid
  have b₀ := bandVel_normal_sign hG.smooth hp₀
    (TangleStack.mem_boundary_prod_real_iff.1 ((hG.boundary_iff _ hp₀).2 (.inl rfl)))
  have b₁ := bandVel_normal_sign hG.smooth hp₁
    (TangleStack.mem_boundary_prod_real_iff.1 ((hG.boundary_iff _ hp₁).2 (.inr rfl)))
  norm_num at b₀ b₁
  rw [endSpeed_eq_of_eqOn o hg hG hp₀ fun b hb' =>
      (he 1 h1 (0, b) (mem_bandRect_end (.inl rfl) hb') (.inl rfl)).symm,
    endSpeed_eq_of_eqOn o hg hG hp₁ fun b hb' =>
      (he 1 h1 (1, b) (mem_bandRect_end (.inr rfl) hb') (.inr rfl)).symm]
  by_contra hn
  nlinarith [mul_nonneg (mul_nonneg b₀ (neg_nonneg.2 b₁)) (not_lt.1 hn)]

section Compact

variable [T2Space F] [CompactSpace F]

include o in
/-- On a compact surface a rectangle transversal to the boundary at its ends, which run in opposite
directions, is untwisted. -/
theorem isUntwistedBand_of_isGood (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hgood : IsGood g) {s₀ s₁ : ℝ} (h₀ : s₀ ∈ Icc (-1 : ℝ) 1) (h₁ : s₁ ∈ Icc (-1 : ℝ) 1)
    (hs : endSpeed o g (0, s₀) * endSpeed o g (1, s₁) < 0) : IsUntwistedBand (𝓡∂ 2) g := by
  set σ := levelLine s₀ s₁ with hσdef
  have hσ : ContDiff ℝ ∞ σ :=
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have hσm : MapsTo σ (Icc 0 1) (Icc (-1) 1) := fun t ht =>
    (convex_Icc (-1 : ℝ) 1) h₀ h₁ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  obtain ⟨G, hGs, hGb, hG0, hGe, hGi⟩ := exists_immersed_deformation hg hh hgood hσ hσm
  have hval : ∀ u, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → G u p = g p := fun u p hp he =>
    (hGe u p hp he).eq_of_nhdsWithin hp
  have hvel : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → bandVel (G 1) p = bandVel g p := fun p hp he =>
    DFunLike.congr_fun ((hGe 1 p hp he).mfderivWithin_eq (hval 1 p hp he)) _
  have hhG : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
      (G 1 p).2 = (G 1 q).2 := fun p hp q hq e he => by
    rw [hval 1 p hp he, hval 1 q hq (e ▸ he)]
    exact hh p hp q hq e he
  have hσ₀ : σ 0 = s₀ := by simp [hσdef, levelLine]
  have hσ₁ : σ 1 = s₁ := by simp [hσdef, levelLine]
  have hp₀ : ((0 : ℝ), s₀) ∈ bandRect := mem_bandRect_end (.inl rfl) h₀
  have hp₁ : ((1 : ℝ), s₁) ∈ bandRect := mem_bandRect_end (.inr rfl) h₁
  refine isUntwistedBand_of_deformation hGs (fun u _ => hGb u) (fun u _ => hval u)
    (fun p _ => hG0 p) (isUntwistedBand_of_immersed o (hGb 1) hhG
      (fun p hp he => by rw [hvel p hp he]; exact hgood p hp he) hσ hσm hGi ?_)
  rw [hσ₀, hσ₁, vol_up_end o (hGb 1) hhG hp₀ (.inl rfl), vol_up_end o (hGb 1) hhG hp₁ (.inr rfl),
    hvel _ hp₀ (.inl rfl), hvel _ hp₁ (.inr rfl),
    endSpeed_eq_of_eqOn o (hGb 1) hg hp₀ fun b hb =>
      hval 1 (0, b) (mem_bandRect_end (.inl rfl) hb) (.inl rfl),
    endSpeed_eq_of_eqOn o (hGb 1) hg hp₁ fun b hb =>
      hval 1 (1, b) (mem_bandRect_end (.inr rfl) hb) (.inr rfl)]
  have b₀ := bandVel_normal_sign hg.smooth hp₀
    (TangleStack.mem_boundary_prod_real_iff.1 ((hg.boundary_iff _ hp₀).2 (.inl rfl)))
  have b₁ := bandVel_normal_sign hg.smooth hp₁
    (TangleStack.mem_boundary_prod_real_iff.1 ((hg.boundary_iff _ hp₁).2 (.inr rfl)))
  norm_num at b₀ b₁
  nlinarith [mul_pos (mul_pos (b₀.lt_of_ne' (hgood _ hp₀ (.inl rfl)))
    (neg_pos.2 (b₁.lt_of_ne (hgood _ hp₁ (.inr rfl))))) (neg_pos.2 hs)]

include o in
/-- On a compact surface a rectangle whose ends run in opposite directions is untwisted. -/
theorem isUntwistedBand_of_endSpeed_mul_neg (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    {s₀ s₁ : ℝ} (h₀ : s₀ ∈ Icc (-1 : ℝ) 1) (h₁ : s₁ ∈ Icc (-1 : ℝ) 1)
    (hs : endSpeed o g (0, s₀) * endSpeed o g (1, s₁) < 0) : IsUntwistedBand (𝓡∂ 2) g := by
  obtain ⟨Ψ, hΨ, hΨ0, hint, hspeed⟩ := exists_contMDiff_normalSpeed_pos (n := 2) (M := F)
  obtain ⟨κ, hκ, hsys⟩ := exists_pos_forall_isBandSystem_timedPush hΨ hΨ0
    (isInteriorPoint_push hΨ0 hint) (C := fun _ => (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ))
    (A := fun _ => ![g])
    ⟨fun i => i.elim0, fun j => by
      fin_cases j
      exact hg.smooth.comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2⟩
    (fun _ _ => isBandSystem_single_iff.2 hg) (T := fun _ e p => pushTime e.1 p.1)
    (fun _ => by
      refine ContDiff.contDiffOn ?_
      unfold pushTime
      fun_prop)
    (fun _ e p hp => ⟨pushTime_nonneg _ hp.1, pushTime_end _⟩)
    (fun _ _ p _ => pushTime_zero_left _)
  have hrect : ∀ u ∈ Icc (0 : ℝ) 1, IsRectBand (𝓡∂ 2) (pushBand Ψ (κ * u) g) := fun u hu =>
    isBandSystem_single_iff.1 ((hsys (κ * u) (by
      rw [abs_of_nonneg (mul_nonneg hκ.le hu.1)]
      exact mul_le_of_le_one_right hκ.le hu.2) 0 (left_mem_Icc.2 zero_le_one)).2 0)
  have hend : ∀ u, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → pushBand Ψ (κ * u) g p = g p :=
    fun u p _ he => timedPush_of_eq_zero hΨ0 g (pushTime_end _ he)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine isUntwistedBand_of_deformation (G := fun u => pushBand Ψ (κ * u) g)
    (contMDiffOn_pushBand hΨ (contDiff_const.mul contDiff_fst).contDiffOn contDiff_snd.contDiffOn
      (fun x hx => hx.2) (hg.smooth.comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2))
    hrect (fun u _ => hend u) (fun p _ => by rw [mul_zero, pushBand_zero hΨ0])
    (isUntwistedBand_of_isGood o (hrect 1 h1) (fun p hp q hq e he => hh p hp q hq e he)
      (fun p hp he => ?_) h₀ h₁ ?_)
  · have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => pushTime (κ * 1) q.1 := by unfold pushTime; fun_prop
    show (bandVel (timedPush Ψ (fun q => pushTime (κ * 1) q.1) g) p).1 0 ≠ 0
    rw [bandVel_timedPush_normal hΨ hΨ0 hg.smooth hc.contDiffOn
      (fun q hq => pushTime_nonneg _ hq.1) hp (pushTime_end _ he), fderivWithin_pushTime _ hp]
    have hbd := TangleStack.mem_boundary_prod_real_iff.1 ((hg.boundary_iff p hp).2 he)
    have hn := bandVel_normal_sign hg.smooth hp hbd
    have hpos : 0 < (κ * 1) ^ 2 * normalSpeed 2 Ψ (g p).1 :=
      mul_pos (by positivity) (hspeed _ hbd)
    rcases he with he | he <;> rw [he] at hn ⊢ <;> intro hc <;> linarith
  · have e : ∀ t, t = 0 ∨ t = 1 → ∀ s ∈ Icc (-1 : ℝ) 1,
        endSpeed o (pushBand Ψ (κ * 1) g) (t, s) = endSpeed o g (t, s) := fun t ht s hs =>
      endSpeed_eq_of_eqOn o (hrect 1 h1) hg (mem_bandRect_end ht hs) fun b hb =>
        hend 1 (t, b) (mem_bandRect_end ht hb) ht
    rwa [e 0 (.inl rfl) s₀ h₀, e 1 (.inr rfl) s₁ h₁]

end Compact

/-- **A rectangle is untwisted as soon as its ends run in opposite directions** along the boundary
of the surface. -/
theorem isUntwistedBand_iff_endSpeed_mul_neg [T2Space F] (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    {s₀ s₁ : ℝ} (h₀ : s₀ ∈ Icc (-1 : ℝ) 1) (h₁ : s₁ ∈ Icc (-1 : ℝ) 1) :
    IsUntwistedBand (𝓡∂ 2) g ↔ endSpeed o g (0, s₀) * endSpeed o g (1, s₁) < 0 := by
  classical
  refine ⟨fun hu => endSpeed_mul_neg_of_isUntwistedBand o hg hh hu h₀ h₁, fun hs => ?_⟩
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p => (g p).1) bandRect :=
    contMDiff_fst.comp_contMDiffOn hg.smooth
  obtain ⟨K, hKc, hK₀, hK⟩ := exists_isSmoothPart (n := 2)
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hfst.continuousOn)
  have hmem : ∀ p ∈ bandRect, (g p).1 ∈ interior K := fun p hp => hK₀ (mem_image_of_mem _ hp)
  let _ := hK.chartedSpace
  have : IsManifold (𝓡∂ 2) ∞ K := hK.isManifold
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let x₀ : K := ⟨(g (0, s₀)).1, interior_subset (hmem _ (mem_bandRect_end (.inl rfl) h₀))⟩
  let r : F → K := fun y => if hy : y ∈ K then ⟨y, hy⟩ else x₀
  have hr : ∀ p ∈ bandRect, (r (g p).1 : F) = (g p).1 := fun p hp =>
    congrArg Subtype.val (dif_pos (interior_subset (hmem p hp)))
  set g' : ℝ × ℝ → K × ℝ := fun p => (r (g p).1, (g p).2)
  set j : K → F := Subtype.val
  have hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j := hK.contMDiff_val
  have hgg' : EqOn (Prod.map j (id : ℝ → ℝ) ∘ g') g bandRect := fun p hp =>
    Prod.ext (hr p hp) rfl
  have hbd : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (𝓡∂ 2).IsBoundaryPoint (j (g' p).1) :=
    fun p hp he => by
      rw [show j (g' p).1 = (g p).1 from hr p hp]
      exact TangleStack.mem_boundary_prod_real_iff.1 ((hg.boundary_iff p hp).2 he)
  have hg' : IsRectBand (𝓡∂ 2) g' := by
    have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g' bandRect :=
      ContMDiffOn.prodMk (fun p hp => hK.contMDiffWithinAt_of_comp_val
        ((hfst p hp).congr (fun q hq => hr q hq) (hr p hp)))
        (contMDiff_snd.comp_contMDiffOn hg.smooth)
    refine ⟨hs, fun p hp => ?_, fun p hp q hq e => ?_, fun p hp => ?_⟩
    · have hi := hg.immersion p hp
      rw [← mfderivWithin_congr hgg' (hgg' hp), mfderiv_comp_mfderivWithin p
        ((hj.prodMap contMDiff_id).mdifferentiableAt (by simp))
        ((hs.mdifferentiableOn (by simp)) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)] at hi
      exact Injective.of_comp hi
    · exact hg.injOn hp hq ((hgg' hp).symm.trans ((congrArg (Prod.map j id) e).trans (hgg' hq)))
    · rw [TangleStack.mem_boundary_prod_real_iff]
      refine ⟨fun hb => ?_, fun he => ?_⟩
      · by_contra he
        have hi : (𝓡∂ 2).IsInteriorPoint (g p).1 :=
          ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb' =>
            he ((hg.boundary_iff p hp).1 (TangleStack.mem_boundary_prod_real_iff.2 hb'))
        have e : ((g' p).1 : F) = (g p).1 := hr p hp
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hK.isInteriorPoint_of_mem_nhds (e ▸ mem_interior_iff_mem_nhds.1 (hmem p hp)) (e ▸ hi)) hb
      · by_contra hb
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hK.isInteriorPoint_val
          (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hb)) (hbd p hp he)
  let o' : Canon.ManifoldOrientation (𝓡∂ 2) K :=
    o.comap j (hj.of_le (by simp)) hK.bijective_mfderiv_val
  have hinj : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) j x) := fun x => (hK.bijective_mfderiv_val x).1
  have hjg : IsRectBand (𝓡∂ 2) (Prod.map j (id : ℝ → ℝ) ∘ g') :=
    isRectBand_map hj Subtype.val_injective hinj (fun x hx => hK.isInteriorPoint_val hx) hg' hbd
  have hh' : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
      (g' p).2 = (g' q).2 := hh
  have hspeed : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
      ∃ c > 0, endSpeed o g p = c * endSpeed o' g' p := fun p hp he => by
    obtain ⟨c, hc, hcv⟩ := exists_pos_chartSign_mul_differential o' o (f := j)
      (hj.mdifferentiableAt (by simp)) (TangleStack.mem_boundary_prod_real_iff.1
        ((hg'.boundary_iff p hp).2 he)) (hbd p hp he)
      (Canon.ManifoldOrientation.isOrientationPreserving_comap _ _ _ _ (g' p).1)
    refine ⟨c, hc, ?_⟩
    rw [← endSpeed_eq_of_eqOn o hjg hg hp fun b hb =>
        hgg' (show (p.1, b) ∈ bandRect from ⟨hp.1, hb⟩),
      endSpeed, bandAcross_map hj hg' hp]
    exact hcv _ (bandAcross_end hg' hh' hp he).1
  obtain ⟨c₀, hc₀, e₀⟩ := hspeed (0, s₀) (mem_bandRect_end (.inl rfl) h₀) (.inl rfl)
  obtain ⟨c₁, hc₁, e₁⟩ := hspeed (1, s₁) (mem_bandRect_end (.inr rfl) h₁) (.inr rfl)
  have hs' : endSpeed o' g' (0, s₀) * endSpeed o' g' (1, s₁) < 0 := by
    rw [e₀, e₁] at hs
    by_contra h
    nlinarith [mul_nonneg (mul_pos hc₀ hc₁).le (not_lt.1 h)]
  obtain ⟨G, hd, hb, he, hG0, hf⟩ := isUntwistedBand_map hj Subtype.val_injective hinj
    (fun x hx => hK.isInteriorPoint_val hx)
    (isUntwistedBand_of_endSpeed_mul_neg o' hg' hh' h₀ h₁ hs') hbd
  exact ⟨G, hd, hb, fun u hu p hp hpe => (he u hu p hp hpe).trans (hgg' hp),
    fun p hp => (hG0 p hp).trans (hgg' hp), hf⟩

end MixedLemmas.Skein
