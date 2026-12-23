import Canon.Other.Proofs.Lemmas.Manifold.DiscModel.Parametrisation
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BoundaryBand

/-!
# Collars of boundary arcs in a parametrised disc

A band along a boundary ideal arc, read in a parametrisation of the surface by the closed disc, is
a collar of an arc of the circle, after a reflection of the band if need be.

## Main results

* `Canon.IdealArc.exists_collar`
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- A linear map from the plane of pairs to `ℂ` that is injective has a nonzero wedge. -/
private lemma planeWedge_ne_zero {L : ℝ × ℝ →L[ℝ] ℂ} (h : Injective L) :
    planeWedge (L (1, 0)) (L (0, 1)) ≠ 0 := fun h0 => by
  have key : ∀ a b : ℝ, a • L (1, 0) + b • L (0, 1) = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    have := h ((show L (a • (1, 0) + b • (0, 1)) = 0 by rw [map_add, map_smul, map_smul, hab]).trans
      (map_zero L).symm)
    simpa using this
  simp only [planeWedge, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0
  have hre := key (L (0, 1)).re (-(L (1, 0)).re) (Complex.ext (by simp; ring) (by
    simp; linarith))
  have him := key (L (0, 1)).im (-(L (1, 0)).im) (Complex.ext (by simp; linarith) (by simp; ring))
  have hu : L (1, 0) = 0 :=
    Complex.ext (by simpa using hre.2) (by simpa using him.2)
  simpa using h (hu.trans (map_zero L).symm)

namespace IdealArc

variable {S : MarkedSurface} {H : ℂ → S.carrier} (a : IdealArc S)

/-- The reflection of a band across the axis of its second coordinate. -/
private def reflectBand : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The properties of a band along a boundary arc that matter for its collar. -/
private def IsBand (b : ℝ × ℝ → S.carrier) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b {z | 0 ≤ z.2} ∧ InjOn b {z | 0 ≤ z.2} ∧
  (∀ z : ℝ × ℝ, 0 ≤ z.2 →
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b {z | 0 ≤ z.2} z)) ∧
  (range fun s => b (s, 0)) = a.inner ∧ (∀ z : ℝ × ℝ, 0 < z.2 → b z ∉ S.boundary) ∧
  (∃ p ∈ S.marked, Tendsto (fun s => b (s, 0)) atBot (𝓝 p)) ∧
  ∃ p ∈ S.marked, Tendsto (fun s => b (s, 0)) atTop (𝓝 p)

/-- The properties of a band are kept by the reflection. -/
private lemma IsBand.reflect {b : ℝ × ℝ → S.carrier} (h : a.IsBand b) :
    a.IsBand (b ∘ reflectBand) := by
  obtain ⟨hs, hi, hd, hr, hn, ⟨p, hp, hp'⟩, q, hq, hq'⟩ := h
  have hR : ∀ z, reflectBand z = (-z.1, z.2) := fun z => by simp [reflectBand]
  have hinv : Involutive reflectBand := fun z => by simp [hR]
  have hmaps : MapsTo reflectBand {z | 0 ≤ z.2} {z | 0 ≤ z.2} := fun z hz => by
    show 0 ≤ (reflectBand z).2
    rw [hR]
    exact hz
  refine ⟨hs.comp reflectBand.contDiff.contMDiff.contMDiffOn hmaps,
    hi.comp hinv.injective.injOn hmaps, fun z hz => ?_, ?_, fun z hz => hn _ (by rw [hR]; exact hz),
    ⟨q, hq, ?_⟩, p, hp, ?_⟩
  · set B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b {z | 0 ≤ z.2} (reflectBand z)
    have hD : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (b ∘ reflectBand) {z | 0 ≤ z.2} z
        (B.comp reflectBand) :=
      ((hs _ (hmaps hz)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp z
        reflectBand.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hmaps
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) {z : ℝ × ℝ | 0 ≤ z.2} z := by
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt,
        show {z : ℝ × ℝ | 0 ≤ z.2} = univ ×ˢ Ici (0 : ℝ) by ext; simp]
      exact uniqueDiffWithinAt_univ.prod (uniqueDiffOn_Ici 0 _ hz)
    rw [hD.mfderivWithin hu]
    exact (hd _ (hmaps hz)).comp hinv.injective
  · simp only [comp_apply, hR]
    rw [← hr]
    exact neg_surjective.range_comp fun s => b (s, 0)
  · simp only [comp_apply, hR]
    exact hq'.comp tendsto_neg_atBot_atTop
  · simp only [comp_apply, hR]
    exact hp'.comp tendsto_neg_atTop_atBot

/-- A boundary ideal arc of a parametrised disc is the image of the arc of a collar in the open
disc, whose ends go to marked points and whose coordinates are a band along the arc. -/
theorem exists_collar (hc : ContinuousOn H (closedBall 0 1))
    (hbij : BijOn H (closedBall 0 1) univ)
    (hb : ∀ z ∈ closedBall (0 : ℂ) 1, H z ∈ S.boundary ↔ ‖z‖ = 1)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ H z) (ha : a.IsBoundary) :
    ∃ (c : BoundaryCollar (ball (0 : ℂ) 1)) (b : ℝ × ℝ → S.carrier),
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b {z | 0 ≤ z.2} ∧
      (∀ z : ℝ × ℝ, 0 ≤ z.2 →
        Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b {z | 0 ≤ z.2} z)) ∧
      (∀ z, c z ∈ closedBall (0 : ℂ) 1 ∧ H (c z) = b z) ∧ H '' c.arc = a.inner ∧
      c.left ∈ closedBall (0 : ℂ) 1 ∧ H c.left ∈ S.marked ∧
      c.right ∈ closedBall (0 : ℂ) 1 ∧ H c.right ∈ S.marked := by
  classical
  set g := invFunOn H (closedBall (0 : ℂ) 1)
  have hg : ∀ x, g x ∈ closedBall (0 : ℂ) 1 ∧ H (g x) = x := fun x =>
    invFunOn_pos (hbij.surjOn (mem_univ x))
  have hgc : Continuous g := by
    refine continuous_iff_isClosed.2 fun K hK => ?_
    have : g ⁻¹' K = H '' (closedBall (0 : ℂ) 1 ∩ K) := by
      ext x
      refine ⟨fun hx => ⟨g x, ⟨(hg x).1, hx⟩, (hg x).2⟩, ?_⟩
      rintro ⟨z, ⟨hz, hzK⟩, rfl⟩
      show g (H z) ∈ K
      rwa [hbij.injOn (hg (H z)).1 hz (hg (H z)).2]
    rw [this]
    exact ((((isCompact_closedBall _ _).inter_right hK)).image_of_continuousOn
      (hc.mono inter_subset_left)).isClosed
  have hgint : ∀ x, x ∉ S.boundary → g x ∈ ball (0 : ℂ) 1 := fun x hx =>
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hg x).1).lt_of_ne fun h =>
      hx ((hg x).2 ▸ (hb _ (hg x).1).2 h))
  have hgd : ∀ x, x ∉ S.boundary → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g x := fun x hx => by
    have hl := hd _ (hgint x hx)
    have h := hl.localInverse_contMDiffAt
    rw [(hg x).2] at h
    refine h.congr_of_eventuallyEq ?_
    have hr := hl.localInverse_eventuallyEq_right
    rw [(hg x).2] at hr
    have hlx : hl.localInverse x = g x := (congrArg hl.localInverse (hg x).2).symm.trans
      (hl.localInverse_left_inv hl.localInverse_mem_target)
    filter_upwards [hr, h.continuousAt.preimage_mem_nhds
      ((isOpen_ball).mem_nhds (hlx.symm ▸ hgint x hx))] with y hy hy'
    exact hbij.injOn (hg y).1 (ball_subset_closedBall hy') ((hg y).2.trans hy.symm)
  -- the sign of a band read in the disc
  have hband : ∀ b, a.IsBand b → ∀ z : ℝ × ℝ, 0 < z.2 → ContDiffAt ℝ ∞ (fun z => g (b z)) z ∧
      planeWedge (fderiv ℝ (fun z => g (b z)) z (1, 0))
        (fderiv ℝ (fun z => g (b z)) z (0, 1)) ≠ 0 := by
    rintro b ⟨hs, -, hdb, -, hn, -, -⟩ z hz
    have hH : {w : ℝ × ℝ | 0 ≤ w.2} ∈ 𝓝 z :=
      mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds hz)
        fun w hw => (show (0 : ℝ) < w.2 from hw).le
    have hbz : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b z :=
      (hs z hz.le).contMDiffAt hH
    have hgb : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun z => g (b z)) z :=
      (hgd _ (hn z hz)).comp z hbz
    refine ⟨hgb.contDiffAt, planeWedge_ne_zero ?_⟩
    set D : ℝ × ℝ →L[ℝ] ℂ := fderiv ℝ (fun z => g (b z)) z
    set B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) H (g (b z))
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z (B.comp D) :=
      (((hd _ (hgint _ (hn z hz))).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
        (hgb.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ((hg (b w)).2).symm)
    have h2 := hdb z hz.le
    rw [mfderivWithin_of_mem_nhds hH, h1.mfderiv] at h2
    exact Injective.of_comp (f := B) h2
  obtain ⟨b, hB, hpos⟩ : ∃ b, a.IsBand b ∧ ∀ z ∈ openStrip,
      0 < planeWedge (fderiv ℝ (fun z => g (b z)) z (1, 0))
        (fderiv ℝ (fun z => g (b z)) z (0, 1)) := by
    obtain ⟨b, hbs, hbi, hbd, -, hbase, -, hbint, hb0, hb1⟩ :=
      a.exists_band_boundary ha isOpen_univ (subset_univ _)
    have hB : a.IsBand b := ⟨hbs, hbi, hbd, by
        simp only [hbase]
        rw [IdealArc.inner, ← Real.range_sigmoid, ← range_comp]
        rfl,
      hbint,
      ⟨_, a.zero_mem, hb0.comp (tendsto_id.prodMk (tendsto_principal.2
        (Eventually.of_forall fun _ => self_mem_Ici)))⟩,
      _, a.one_mem, hb1.comp (tendsto_id.prodMk (tendsto_principal.2
        (Eventually.of_forall fun _ => self_mem_Ici)))⟩
    set W : ℝ × ℝ → ℝ := fun z => planeWedge (fderiv ℝ (fun z => g (b z)) z (1, 0))
      (fderiv ℝ (fun z => g (b z)) z (0, 1))
    have hop : IsOpen openStrip :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    have hW : ContinuousOn W openStrip := by
      have hf := ((show ContDiffOn ℝ ∞ (fun z => g (b z)) openStrip from fun z hz =>
        (hband b hB z hz.1).1.contDiffWithinAt)).continuousOn_fderiv_of_isOpen hop (by simp)
      simp only [W, planeWedge]
      exact Complex.continuous_im.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn (hf.clm_apply continuousOn_const)).mul
          (hf.clm_apply continuousOn_const))
    have hconn : IsPreconnected openStrip := by
      have : openStrip = univ ×ˢ Ioo (0 : ℝ) 1 := by ext; simp [openStrip]
      rw [this]
      exact isPreconnected_univ.prod isPreconnected_Ioo
    have hsign : (∀ z ∈ openStrip, 0 < W z) ∨ ∀ z ∈ openStrip, W z < 0 := by
      by_contra hcon
      simp only [not_or, not_forall, not_lt] at hcon
      obtain ⟨⟨z, hz, h₁⟩, w, hw, h₂⟩ := hcon
      obtain ⟨y, hy, hy0⟩ := hconn.intermediate_value hz hw hW ⟨h₁, h₂⟩
      exact (hband b hB y hy.1).2 hy0
    rcases hsign with h | h
    · exact ⟨b, hB, h⟩
    refine ⟨b ∘ reflectBand, hB.reflect a, fun z hz => ?_⟩
    have hR : reflectBand z ∈ openStrip := by simpa [openStrip, reflectBand] using hz
    have hd' := ((hband b hB _ hR.1).1.differentiableAt (by simp)).hasFDerivAt.comp z
      reflectBand.hasFDerivAt
    rw [show fderiv ℝ (fun z => g ((b ∘ reflectBand) z)) z = _ from hd'.fderiv]
    have e₁ : reflectBand (1, 0) = -(1, 0) := by simp [reflectBand]
    have e₂ : reflectBand (0, 1) = (0, 1) := by simp [reflectBand]
    simp only [ContinuousLinearMap.comp_apply, e₁, e₂, map_neg]
    have := h _ hR
    simp only [W, planeWedge, map_neg, neg_mul, Complex.neg_im] at this ⊢
    linarith
  have hband' := hband b hB
  obtain ⟨hbs, hbi, hbd, hrange, hbint, ⟨p, hp, hp'⟩, q, hq, hq'⟩ := hB
  have hinner : ∀ s, b (s, 0) ∈ a.inner := fun s => hrange ▸ mem_range_self s
  have hnm : ∀ s, b (s, 0) ∉ S.marked := fun s h => by
    obtain ⟨t, ht, e⟩ := hinner s
    exact a.notMem_marked t ht (e ▸ h)
  have hfr : ∀ x ∈ S.boundary, g x ∈ frontier (ball (0 : ℂ) 1) := fun x hx => by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm, ← hb _ (hg x).1, (hg x).2]
    exact hx
  refine ⟨{ toFun := fun z => g (b z)
            left := g p
            right := g q
            continuousOn := hgc.comp_continuousOn (hbs.continuousOn.mono fun z hz => hz.1)
            injOn := fun z hz w hw e => hbi hz.1 hw.1
              ((hg (b z)).2.symm.trans ((congrArg H e).trans (hg (b w)).2))
            mapsTo := fun z hz => hgint _ (hbint z hz.1)
            base_mem_frontier := fun s => hfr _ (ha (hinner s))
            contDiffOn := fun z hz => (hband' z hz.1).1.contDiffWithinAt
            det_pos := hpos
            tendsto_left := (hgc.tendsto p).comp hp'
            tendsto_right := (hgc.tendsto q).comp hq'
            left_notMem := fun s e => hnm s (by rw [← (hg (b (s, 0))).2, e, (hg p).2]; exact hp)
            right_notMem := fun s e => hnm s (by rw [← (hg (b (s, 0))).2, e, (hg q).2]; exact hq)
            left_mem_frontier :=
              isClosed_frontier.mem_of_tendsto ((hgc.tendsto p).comp hp')
                (Eventually.of_forall fun s => hfr _ (ha (hinner s)))
            right_mem_frontier :=
              isClosed_frontier.mem_of_tendsto ((hgc.tendsto q).comp hq')
                (Eventually.of_forall fun s => hfr _ (ha (hinner s))) },
    b, hbs, hbd, fun z => hg (b z), ?_, (hg p).1, ?_, (hg q).1, ?_⟩
  · rw [BoundaryCollar.arc, ← range_comp, ← hrange]
    exact congrArg range (funext fun s => (hg (b (s, 0))).2)
  · show H (g p) ∈ _
    rwa [(hg p).2]
  · show H (g q) ∈ _
    rwa [(hg q).2]

end IdealArc

end Canon

end
