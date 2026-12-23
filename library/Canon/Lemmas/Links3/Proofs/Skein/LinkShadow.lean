import Canon.Bridge.Proofs.Export.TQFT.FlatShadow
import Canon.Export.Skein.VerticalLift
import Canon.Lemmas.Links3.Proofs.Skein.Thickening
import Canon.Lemmas.Skein.VerticalTangle

/-!
# Shadows of framed links and of stated tangles

The shadow of a framed link of `F × (0, 1)`, given by curves with framing vectors, is the
projection of its curves to the surface `F`; the shadow of a stated tangle of `F × ℝ` is the
projection of its bands. A framed link is turned into a stated tangle without ends by thickening it
along its framing.

## Main definition and results

* `Published3.Links.lineLink`: a framed link of `F × (0, 1)` seen in `F × ℝ`.
* `Published3.Links.shadow_eq_iInter_tangleShadow`: the shadow of a framed link is the intersection
  of the shadows of its thickenings.
* `Published3.Links.exists_tangleShadow_eq_shadow`: a vertically framed link and a suitable
  thickening have the same shadow.
-/

noncomputable section

open Set Function Skein Skein.OtherBridge
open scoped Manifold ContDiff

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- The framed link of `F × ℝ` that corresponds to a framed link of `F × (0, 1)` when the height
`h` of `F × (0, 1)` is read as the height `log (h / (1 - h))`. -/
def lineLink (L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) :
    Canon.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ) :=
  L.map contMDiff_fromThickening fromThickening_injective injective_mfderiv_fromThickening

/-- A family of bands, as a stated tangle without ends. -/
private def bandTangle (X : Set F) (A : Type*) {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) : StatedTangle I X A :=
  ⟨(bandSet b, fun _ => ∅), n, 0, b, fun j => j.elim0, fun j => j.elim0,
    isTangleParam_of_isBandFamily hb _, (bandSystemSet_fin_zero_right _ _).symm,
    funext fun l => (bandEnds_fin_zero _ _ l).symm⟩

/-- Thin bands around a framed link sweep out a thickening of it. -/
private theorem isThickening_thinBand {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {L : Canon.FramedLink I M} {b : Fin L.numComponents → ℝ × ℝ → M}
    (hb : IsGermOf L b) {ε : ℝ} (hε : 0 < ε) (h : IsBandFamily I (thinBand ε b)) :
    IsThickening L (bandSet (thinBand ε b)) := by
  refine ⟨_, h, rfl, fun i t => ⟨ε⁻¹, inv_pos.2 hε, ?_⟩⟩
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, ε * p.2)
  have hT : HasFDerivAt T ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, 0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul ε)
  have hTt : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T ⟨(t, 0), ((0 : ℝ), ε⁻¹)⟩ =
      ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ := by
    refine Bundle.TotalSpace.ext (Prod.ext rfl (mul_zero ε)) (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T (t, 0) ((0 : ℝ), ε⁻¹) = ((0 : ℝ), (1 : ℝ))
    rw [hT.hasMFDerivAt.mfderiv]
    exact Prod.ext rfl (mul_inv_cancel₀ hε.ne')
  have hcomp : thinBand ε b i = b i ∘ T := funext fun p => thinBand_apply ε b i p.1 p.2
  have hd : Differentiable ℝ T := by fun_prop
  rw [← hb.2 i t, ← hTt, hcomp, tangentMap_comp (I' := 𝓘(ℝ, ℝ × ℝ))
    ((hb.1.1 i).mdifferentiable (by simp)) hd.mdifferentiable]
  rfl

/-- **Shadows.** Let `L` be a framed link of `F × (0, 1)` over the interior of `F`. The shadow of
`L` is the intersection of the shadows of all stated tangles that are thickenings of `L` in
`F × ℝ`. -/
theorem shadow_eq_iInter_tangleShadow [T2Space F] [FiniteDimensional ℝ E] (X : Set F) (A : Type*)
    {L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    (hL : ∀ x ∈ L.shadow, I.IsInteriorPoint x) :
    L.shadow = ⋂ T ∈ {T : StatedTangle I X A | IsThickening (lineLink L) T.1.1},
      Export.tangleShadow T := by
  refine Subset.antisymm (fun x hx => mem_iInter₂.2 fun T hT => ?_) fun x hx => ?_
  · obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_shadow.1 hx
    obtain ⟨b, -, hT, hb⟩ := hT
    obtain ⟨c, -, h⟩ := hb i t
    have h' : b i (t, 0) = fromThickening (L.curve i t) := congrArg Bundle.TotalSpace.proj h
    exact ⟨b i (t, 0), hT ▸ ⟨i, t, 0, by simp, rfl⟩, congrArg Prod.fst h'⟩
  by_contra hxL
  obtain ⟨b, hb⟩ := exists_isGermOf (L := lineLink L) fun y hy => by
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hy
    exact isInteriorPoint_prod_real_iff.2 (hL _ (Canon.FramedLink.mem_shadow.2 ⟨i, t, rfl⟩))
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily hb.1
  have hcore : ∀ i t, (b i (t, 0)).1 ≠ x := fun i t h => hxL <| by
    have h' : b i (t, 0) = fromThickening (L.curve i t) :=
      congrArg Bundle.TotalSpace.proj (hb.2 i t)
    exact Canon.FramedLink.mem_shadow.2 ⟨i, t, (congrArg Prod.fst h').symm.trans h⟩
  have hnear : ∀ᶠ s in nhds (0 : ℝ), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (b i (t, s)).1 ≠ x := by
    refine Filter.eventually_all.2 fun i =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun z : ℝ × ℝ => (b i (z.2, z.1)).1 :=
      continuous_fst.comp ((hb.1.1 i).continuous.comp continuous_swap)
    exact hc.continuousAt.eventually_ne (hcore i t)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
  have hw : 0 < min ε (δ / 2) := lt_min hε (half_pos hδ)
  have hthin := hfam _ hw (min_le_left _ _)
  obtain ⟨_, ⟨i, t, s, hs, rfl⟩, h⟩ := mem_iInter₂.1 hx (bandTangle X A hthin)
    (isThickening_thinBand hb hw hthin)
  rw [thinBand_apply] at h
  refine hnear (y := min ε (δ / 2) * s) ?_ i (Int.fract t)
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ ?_
  · rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos hw]
    calc min ε (δ / 2) * |s| ≤ δ / 2 * 1 :=
          mul_le_mul (min_le_right _ _) hs (abs_nonneg s) (half_pos hδ).le
      _ < δ := by linarith
  · have hper : Periodic (fun t => b i (t, min ε (δ / 2) * s)) 1 := fun t => hb.1.2.1 i t _
    have h1 : b i (Int.fract t, min ε (δ / 2) * s) = b i (t, min ε (δ / 2) * s) := by
      have := hper.sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one, Int.self_sub_floor] at this
    rw [h1]
    exact h

/-- The derivative of the change of height from the unit interval to the line is the multiplication
by a positive number. -/
private theorem exists_mfderiv_lineHeight (s : Canon.openUnitInterval) : ∃ k : ℝ, 0 < k ∧
    ∀ d : ℝ, (mfderiv 𝓘(ℝ) 𝓘(ℝ) lineHeight s : ℝ →L[ℝ] ℝ) d = d * k := by
  let D : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ) lineHeight s
  let G : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ) unitHeight (lineHeight s)
  have hD : ∀ d : ℝ, D d = d * D 1 := fun d => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hG : 0 < G 1 := Export.mfderiv_unitHeight_pos (lineHeight s)
  have h : mfderiv 𝓘(ℝ) 𝓘(ℝ) (lineHeight ∘ unitHeight) (lineHeight s) =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) lineHeight (unitHeight (lineHeight s))).comp
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) unitHeight (lineHeight s)) :=
    mfderiv_comp _ (contMDiff_lineHeight.mdifferentiableAt (by simp))
      (contMDiff_unitHeight.mdifferentiableAt (by simp))
  rw [show lineHeight ∘ unitHeight = id from funext lineHeight_unitHeight, mfderiv_id,
    unitHeight_lineHeight] at h
  have h1 : (1 : ℝ) = D (G 1) := DFunLike.congr_fun h (1 : ℝ)
  rw [hD] at h1
  exact ⟨D 1, (mul_pos_iff_of_pos_left hG).1 (h1 ▸ one_pos), hD⟩

/-- **Shadows of vertically framed links.** Let `L` be a vertically framed link of `F × (0, 1)` over
the interior of `F`. Some stated tangle that is a thickening of `L` in `F × ℝ` has the same shadow
as `L`. -/
theorem exists_tangleShadow_eq_shadow [T2Space F] (X : Set F) (A : Type*)
    {L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)} (hv : L.IsVerticallyFramed)
    (hL : ∀ x ∈ L.shadow, I.IsInteriorPoint x) :
    ∃ T : StatedTangle I X A, IsThickening (lineLink L) T.1.1 ∧
      Export.tangleShadow T = L.shadow := by
  let x : Fin L.numComponents → ℝ → F := fun i t => (L.curve i t).1
  let h : Fin L.numComponents → ℝ → ℝ := fun i t => lineHeight (L.curve i t).2
  have hx : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (x i) := fun i => L.contMDiff_curve_fst i
  have hh : ∀ i, ContDiff ℝ ∞ (h i) := fun i => contMDiff_iff_contDiff.1
    (contMDiff_lineHeight.comp (contMDiff_snd.comp (L.isFramedLinkBand.contMDiff_proj i)))
  have hper : ∀ i t, L.curve i (t + 1) = L.curve i t := fun i => L.periodic_band_proj i
  have hB : IsBandGerm (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (x i) (h i) 1 := by
    refine ⟨fun i => contMDiff_verticalBand (hx i) (hh i) 1, fun i s t => ?_, fun i s =>
      mfderiv_verticalBand_injective one_ne_zero ((hx i).mdifferentiableAt (by simp))
        ((hh i).differentiable (by simp) _) fun h0 => hv.curveVelocity_fst_ne_zero i s
          (congrArg (fun D => D (1 : ℝ)) h0), fun i j s s' e => ?_, fun i s => ?_⟩
    · simp only [verticalBand, x, h, hper]
    · have h1 : (L.curve i s).1 = (L.curve j s').1 := (congrArg Prod.fst e :)
      have h2 : lineHeight (L.curve i s).2 = lineHeight (L.curve j s').2 := by
        have := congrArg Prod.snd e
        simpa [verticalBand] using this
      exact L.isFramedLinkBand.injective i j s s' (Prod.ext h1
        ((unitHeight_lineHeight _).symm.trans ((congrArg unitHeight h2).trans
          (unitHeight_lineHeight _))))
    · exact isInteriorPoint_prod_real_iff.2 (hL _ (Canon.FramedLink.mem_shadow.2 ⟨i, s, rfl⟩))
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily hB
  have hBe : (thinBand ε fun i => verticalBand (x i) (h i) 1) =
      fun i => verticalBand (x i) (h i) ε := funext fun i => funext fun ⟨t, s⟩ => by
    rw [thinBand_apply]
    simp [verticalBand]
  have hthin : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (x i) (h i) ε :=
    hBe ▸ hfam ε hε le_rfl
  have hband : ∀ i t, ∃ c : ℝ, 0 < c ∧ tangentMap 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ))
      (verticalBand (x i) (h i) ε) ⟨(t, 0), ((0 : ℝ), c)⟩ =
        tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) fromThickening (L.band i t) := fun i t => by
    obtain ⟨d, hd, hb⟩ := hv i t
    obtain ⟨k, hk, hD⟩ := exists_mfderiv_lineHeight (L.curve i t).2
    refine ⟨d * k / ε, by positivity, Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)⟩
    · show verticalBand (x i) (h i) ε (t, 0) = fromThickening (L.curve i t)
      simp [verticalBand, fromThickening, x, h]
    have h2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalBand (x i) (h i) ε) (t, 0)
        ((0 : ℝ), d * k / ε) : E × ℝ) = (0, d * k) := by
      rw [mfderiv_verticalBand ε ((hx i).mdifferentiableAt (by simp))
        ((hh i).differentiable (by simp) _)]
      refine Prod.ext (map_zero (mfderiv 𝓘(ℝ) I (x i) t)) ?_
      show deriv (h i) t * (0 : ℝ) + ε * (d * k / ε) = d * k
      field_simp
      ring
    have h3 : (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
        (fromThickening : F × Canon.openUnitInterval → F × ℝ) (L.curve i t)
        ((0, d) : E × ℝ) : E × ℝ) = (0, d * k) := by
      rw [show (fromThickening : F × Canon.openUnitInterval → F × ℝ) = Prod.map id lineHeight
        from rfl, mfderiv_prodMap mdifferentiableAt_id
        (contMDiff_lineHeight.mdifferentiableAt (by simp)), mfderiv_id]
      exact Prod.ext rfl (hD d)
    refine h2.trans (h3.symm.trans ?_)
    rw [← hb]
    rfl
  refine ⟨bandTangle X A hthin, ⟨_, hthin, rfl, hband⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨i, t, s, -, rfl⟩, rfl⟩
    exact Canon.FramedLink.mem_shadow.2 ⟨i, t, rfl⟩
  · intro hy
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_shadow.1 hy
    exact ⟨_, ⟨i, t, 0, by simp, rfl⟩, rfl⟩

end Published3.Links

end
