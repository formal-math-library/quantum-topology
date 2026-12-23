import Canon.Bridge.Proofs.Skein.BandLink
import Canon.Export.Skein.FibreFramedLink
import Canon.Other.Proofs.Lemmas.Skein.Layers.HeightMap

/-!
# Vertically framed links and bands with the fibre framing

In a thickened surface, bands carry the fibre framing over the surface exactly when, some of them
turned over, the framed link of their cores and widths is vertically framed.

## Main results

* `Published3.Links.isVerticallyFramed`
* `Published3.Links.exists_isFibreFramedOver`
-/

noncomputable section

open Set Function Skein Skein.OtherBridge
open scoped Manifold ContDiff

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The transverse derivative of the projected band is the horizontal part of its width. -/
private theorem mfderiv_fst_transverse {n : ℕ} {b : Fin n → ℝ × ℝ → F × Canon.openUnitInterval}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) ∞ (b i)) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun u => (b i (t, u)).1) 0 (1 : ℝ) =
      (Prod.fst : E × ℝ → E) (coreWidth (I := I.prod 𝓘(ℝ)) b i t) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (t, u)) 0
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    ((hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).hasMFDerivAt
  have h2 := (mdifferentiableAt_fst (I := I) (I' := 𝓘(ℝ)) (x := b i (t, 0))).hasMFDerivAt.comp
    (0 : ℝ) ((((hb i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) h1))
  rw [mfderiv_fst] at h2
  exact DFunLike.congr_fun h2.mfderiv (1 : ℝ)

/-- The vertical part of the width of a band varies continuously along the core. -/
private theorem continuous_snd_coreWidth {n : ℕ} {b : Fin n → ℝ × ℝ → F × Canon.openUnitInterval}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) ∞ (b i)) (i : Fin n) :
    Continuous fun t => (Prod.snd : E × ℝ → ℝ) (coreWidth (I := I.prod 𝓘(ℝ)) b i t) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ fun q => ((b i q).2 : ℝ) :=
    (contMDiff_subtype_val (n := ∞)).comp (contMDiff_snd.comp (hb i))
  have hc : Continuous fun t : ℝ => fderiv ℝ (fun q => ((b i q).2 : ℝ)) (t, 0) ((0 : ℝ), (1 : ℝ)) :=
    ((hs.contDiff.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  refine hc.congr fun t => ?_
  have h2 := ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt.comp _
    ((mdifferentiableAt_snd (I := I) (I' := 𝓘(ℝ)) (x := b i (t, 0))).hasMFDerivAt.comp (t, 0)
      ((hb i).mdifferentiableAt (by simp)).hasMFDerivAt)
  rw [mfderiv_snd, Canon.mfderiv_opens_val] at h2
  rw [← mfderiv_eq_fderiv]
  exact DFunLike.congr_fun h2.mfderiv ((0 : ℝ), (1 : ℝ))

variable [IsManifold I ∞ F]

/-- **Vertical framing and fibre framing agree.** Let the bands `b` sweep out a framed link in the
thickening `F × (0, 1)`. They carry the fibre framing over `F` exactly when, after some of them are
turned over about their cores, the framed link with their cores as curves and their widths as
framing vectors is vertically framed. Turning over is needed because a vertical framing vector
points towards `1`, while a fibre framing may leave the core towards either end. -/
theorem isVerticallyFramed {n : ℕ}
    {L : Skein.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    {b : Fin n → ℝ × ℝ → F × Canon.openUnitInterval} (hb : IsBandFamily (I.prod 𝓘(ℝ)) b)
    (hL : (L : Set (F × Canon.openUnitInterval)) = bandSet b) :
    Export.IsFibreFramedOver I Prod.fst L b ↔
      ∃ (ε : Fin n → ℝ) (h : IsBandGerm (I.prod 𝓘(ℝ)) (flipGerm ε b)),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧ (bandLink h).IsVerticallyFramed := by
  have hw := mfderiv_fst_transverse hb.1
  constructor
  · rintro ⟨-, -, -, -, hv⟩
    have h1 : ∀ i t, (Prod.fst : E × ℝ → E) (coreWidth (I := I.prod 𝓘(ℝ)) b i t) = 0 :=
      fun i t => by rw [← hw, hv]; rfl
    have h2 : ∀ i t, (Prod.snd : E × ℝ → ℝ) (coreWidth (I := I.prod 𝓘(ℝ)) b i t) ≠ 0 :=
      fun i t h0 => ((injective_mfderiv_iff_linearIndependent b i t).1
        (hb.isBandGerm.2.2.1 i t)).ne_zero 1 (Prod.ext (h1 i t) h0)
    let ε : Fin n → ℝ := fun i =>
      if 0 < (Prod.snd : E × ℝ → ℝ) (coreWidth (I := I.prod 𝓘(ℝ)) b i 0) then 1 else -1
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by
      by_cases h : 0 < (Prod.snd : E × ℝ → ℝ) (coreWidth (I := I.prod 𝓘(ℝ)) b i 0) <;> simp [ε, h]
    refine ⟨ε, (flipGerm_spec hε hb.isBandGerm).1, hε, fun i t =>
      ⟨ε i * (Prod.snd : E × ℝ → ℝ) (coreWidth (I := I.prod 𝓘(ℝ)) b i t), ?_, ?_⟩⟩
    · have hc := continuous_snd_coreWidth hb.1 i
      by_cases h0 : 0 < (Prod.snd : E × ℝ → ℝ) (coreWidth (I := I.prod 𝓘(ℝ)) b i 0)
      · rw [show ε i = 1 from if_pos h0, one_mul]
        by_contra ht
        obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.1 ht⟩ ⟨0, h0.le⟩
        exact h2 i s hs
      · rw [show ε i = -1 from if_neg h0, neg_one_mul]
        refine neg_pos.2 ?_
        by_contra ht
        obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, not_lt.1 h0⟩ ⟨t, not_lt.1 ht⟩
        exact h2 i s hs
    · refine ((flipGerm_spec hε hb.isBandGerm).2.2.2.2 i t).trans (Prod.ext ?_ rfl)
      exact (congrArg (ε i • ·) (h1 i t)).trans (smul_zero _)
  · rintro ⟨ε, h, hε, hv⟩
    have h0 : ∀ i s, (bandLink h).curve i s = b i (s, 0) :=
      (flipGerm_spec hε hb.isBandGerm).2.2.1
    refine ⟨contMDiff_fst, hb, hL, fun i t => ?_, fun i t => ?_⟩
    · have hne := hv.curveVelocity_fst_ne_zero i t
      rw [show (fun u => ((bandLink h).curve i u).1) = fun u => (b i (u, 0)).1 from
        funext fun u => congrArg Prod.fst (h0 i u)] at hne
      have hD : ∀ D : ℝ →L[ℝ] E, D 1 ≠ 0 → Injective D := fun D hD =>
        (injective_iff_map_eq_zero D).2 fun x hx => (smul_eq_zero.1
          (by rw [← map_smul, smul_eq_mul, mul_one, hx] : x • D 1 = 0)).resolve_right hD
      exact hD _ hne
    · obtain ⟨c, -, hc⟩ := hv i t
      have h3 := ((flipGerm_spec hε hb.isBandGerm).2.2.2.2 i t).symm.trans hc
      have h4 : ε i • (Prod.fst : E × ℝ → E) (coreWidth (I := I.prod 𝓘(ℝ)) b i t) = 0 :=
        congrArg (Prod.fst : E × ℝ → E) h3
      exact ContinuousLinearMap.ext_ring ((hw i t).trans ((smul_eq_zero.1 h4).resolve_left
        (by rcases hε i with h | h <;> simp [h])))

/-- **Every vertically framed link comes from bands with the fibre framing.** A vertically framed
link in the interior of the thickening runs along the cores of bands which carry the fibre framing
over `F`, and it is isotopic to the framed link of their cores and widths. -/
theorem exists_isFibreFramedOver [FiniteDimensional ℝ E] [T2Space F]
    {K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)} (hK : K.IsVerticallyFramed)
    (hint : ∀ x ∈ K.image, (I.prod 𝓘(ℝ)).IsInteriorPoint x) :
    ∃ (L : Skein.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval))
      (b : Fin K.numComponents → ℝ × ℝ → F × Canon.openUnitInterval)
      (hb : IsBandFamily (I.prod 𝓘(ℝ)) b), Export.IsFibreFramedOver I Prod.fst L b ∧
        (∀ i t, b i (t, 0) = K.curve i t) ∧ (bandLink hb.isBandGerm).IsIsotopic K := by
  obtain ⟨B, hB⟩ := exists_isGermOf hint
  obtain ⟨w, hw, hfam⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ : ℝ => B)
    (fun i => (hB.1.1 i).comp contDiff_snd.contMDiff) fun _ _ => hB.1
  have hb := hfam 0 (left_mem_Icc.2 zero_le_one) w hw le_rfl
  have hflip : flipGerm (fun _ => 1) (thinBand w B) = flipGerm (fun _ => w) B :=
    funext fun i => funext fun p => by simp [flipGerm, thinBand, widthAffine]
  refine ⟨⟨bandSet (thinBand w B), _, _, hb, rfl⟩, thinBand w B, hb, ?_, fun i t => ?_, ?_⟩
  · refine (isVerticallyFramed hb rfl).2 ⟨fun _ => 1,
      (flipGerm_spec (fun _ => .inl rfl) hb.isBandGerm).1, fun _ => .inl rfl, fun i t => ?_⟩
    obtain ⟨c, hc, hv⟩ := hK i t
    refine ⟨w * c, mul_pos hw hc, ?_⟩
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (flipGerm (fun _ => w) B i) (t, 0)
        ((0 : ℝ), (1 : ℝ)) = ((0, w * c) : E × ℝ) := by
      let D : ℝ × ℝ →L[ℝ] E × ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (B i) (t, 0)
      have h2 : D (0, 1) = ((0, c) : E × ℝ) := (hB.width i t).trans hv
      refine (mfderiv_flipGerm (fun _ => w) i (hB.1.1 i) t (0, 1)).trans ?_
      refine (show D (0, w * 1) = w • D (0, 1) by rw [← map_smul]; simp).trans ?_
      rw [h2, Prod.smul_mk, smul_zero, smul_eq_mul]
    rw [← hflip] at h1
    exact h1
  · rw [thinBand_apply, mul_zero, hB.core]
  · exact (isIsotopic_bandLink_thinBand hB.1 hw hb.isBandGerm).trans _ _ _
      (.rel _ _ (Canon.FramedLink.IsotopyStep.of_band_eq (Equiv.refl _) (fun _ => false)
        fun i t => (hB.2 i t).symm))

end Published3.Links
