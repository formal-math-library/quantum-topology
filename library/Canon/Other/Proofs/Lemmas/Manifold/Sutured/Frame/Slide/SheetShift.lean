import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChartFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Angle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents

/-!
# Translations in a slide box

A translation along the real axis of a slide box that vanishes near and below the edge moves the
sheet to a swap of it. If no suture crosses the box, any translation moves the frame to one of the
same measure.

## Main results

* `Canon.Sutured.Frame.IsSlideBox.exists_shiftedSheet`
* `Canon.Sutured.Frame.IsSlideBox.exists_shiftedFrame`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.IsSlideBox

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {Λ : ℝ} {A : ℂ ≃L[ℝ] ℂ}
  {M Lv : Finset ℝ} {top r : ℝ} {C : Finset ℝ} {g : ℝ × ℝ → ℝ} {a L : ℝ → ℝ}
  {f : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- The translation by a profile as a motion of the manifold that keeps the sides. -/
private theorem exists_shift (he : F.IsSlideBox φ i Λ A M Lv top r C g a L f) {L₁ : ℝ → ℝ}
    (hL₁ : ContDiff ℝ ∞ L₁) (hr : ∀ x, L₁ x ∈ Icc 0 (Λ - 1))
    (hend : ∀ x, 3 / 4 ≤ x → L₁ x = 0) :
    ∃ (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (T : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (K : Set (ℂ × ℝ)), IsCompact K ∧
      K ⊆ {p | |p.1.re| < Λ ∧ |p.1.im| < 3 ∧ |p.2| < 1} ∧ IsClosed (f '' K) ∧
      (∀ p ∉ K, T p = p) ∧
      (∀ p, (T p).1.im = p.1.im ∧ (T p).2 = p.2) ∧ (∀ p, L₁ p.2 = 0 → T p = p) ∧
      (∀ p : ℂ × ℝ, 0 ≤ p.2 → -(Λ / 2) ≤ p.1.re →
        p.1.re + L₁ p.2 * smoothTransition (2 - p.1.im) ≤ Λ - 3 / 4 → -1 ≤ p.1.im →
        T p = (p.1 + ((L₁ p.2 * smoothTransition (2 - p.1.im) : ℝ) : ℂ), p.2)) ∧
      (∀ x, (0 < P.height (G x) ↔ 0 < P.height x) ∧ (P.height (G x) = 0 ↔ P.height x = 0)) ∧
      (∀ p ∈ slideBox Λ, T p ∈ slideBox Λ ∧ G (f p) = f (T p)) ∧
      ∀ x ∉ f '' K, G x = x := by
  obtain ⟨T, K, hK, hKbox, hfix, hTim, -, hzero, hform⟩ := exists_slideShift hL₁ hr hend
  have hKs : K ⊆ slideBox Λ := fun p hp =>
    ⟨(hKbox hp).1.le, (hKbox hp).2.1.le, (hKbox hp).2.2.le⟩
  obtain ⟨G, hG, hGe, hGfix⟩ := exists_diffeomorph_keeping_sides (L := Prod.snd) f
    he.isLevelChart.contMDiffOn he.isLevelChart.contMDiffOn_symm
    (fun p hp => ⟨he.isLevelChart.pos_iff p hp, he.isLevelChart.eq_zero_iff p hp⟩) T hK
    (hKs.trans he.box_subset) hfix fun p _ => by simp only [(hTim p).2, and_self]
  exact ⟨G, T, K, hK, hKbox, (hK.image_of_continuousOn (f.continuousOn.mono
    (hKs.trans he.box_subset))).isClosed, hfix, hTim, hzero, hform, hG, fun p hp =>
    ⟨by_contra fun h => h ((T.injective (hfix _ fun h' => h (hKs h'))).symm ▸ hp),
      hGe p (he.box_subset hp)⟩, hGfix⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- The sheet moved against a translation that vanishes near and below the edge is a swap. -/
theorem exists_shiftedSheet [SigmaCompactSpace N]
    (he : F.IsSlideBox φ i Λ A M Lv top r C g a L f) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    {L₁ : ℝ → ℝ} (hL₁ : ContDiff ℝ ∞ L₁) (hr : ∀ x, L₁ x ∈ Icc 0 (Λ - 1))
    (hend : ∀ x, 3 / 4 ≤ x → L₁ x = 0) {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ x ≤ δ, L₁ x = 0) :
    ∃ φ₁, P.IsSwapOf φ φ₁ ∧ (∀ x ∉ f '' slideBox Λ, φ₁ =ᶠ[𝓝 x] φ) ∧
      ∀ p ∈ slideBox Λ, 0 ≤ p.2 → -(Λ / 2) ≤ p.1.re →
        p.1.re + L₁ p.2 * smoothTransition (2 - p.1.im) ≤ Λ - 3 / 4 → -1 ≤ p.1.im →
        φ₁ (f p) = φ (f (p.1 + ((L₁ p.2 * smoothTransition (2 - p.1.im) : ℝ) : ℂ), p.2)) := by
  obtain ⟨G, T, K, hK, hKbox, hKcl, -, hTim, hzero, hform, hG, hGe, hGfix⟩ :=
    he.exists_shift hL₁ hr hend
  have hKs : K ⊆ slideBox Λ := fun p hp =>
    ⟨(hKbox hp).1.le, (hKbox hp).2.1.le, (hKbox hp).2.2.le⟩
  -- nothing moves near and below the edge
  set K₁ : Set N := f '' (K ∩ {p | δ ≤ p.2})
  have hK₁ : IsClosed K₁ := ((hK.inter_right (isClosed_le continuous_const continuous_snd))
    |>.image_of_continuousOn (f.continuousOn.mono
      (inter_subset_left.trans (hKs.trans he.box_subset)))).isClosed
  have hfix₁ : ∀ x ∉ K₁, G x = x := fun x hx => by
    by_cases h : x ∈ f '' K
    · obtain ⟨p, hp, rfl⟩ := h
      have hpδ : p.2 < δ := not_le.1 fun h => hx (mem_image_of_mem f ⟨hp, h⟩)
      rw [(hGe p (hKs hp)).2, hzero p (hlow _ hpδ.le)]
    · exact hGfix x h
  have hsub : {x | P.height x ≤ 0} ⊆ K₁ᶜ := by
    rintro _ hx ⟨p, ⟨hp, hpδ⟩, rfl⟩
    exact (not_lt.2 hx) ((he.isLevelChart.pos_iff p (he.box_subset (hKs hp))).2
      (hδ.trans_le hpδ))
  have hφ₁ : P.IsSheet (φ ∘ G) := hφ.comp_symm G.symm hK₁.isOpen_compl hsub fun x hx =>
    (congrArg G.symm (hfix₁ x hx).symm).trans (G.symm_apply_apply x)
  have hedge : ∀ x ∈ P.edge, G x = x := fun x hx => hfix₁ x (hsub (le_of_eq hx))
  have hside : ∀ x, G x ∈ P.side ↔ x ∈ P.side := fun x => by
    show 0 ≤ P.height (G x) ↔ 0 ≤ P.height x
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, eq_comm (a := (0 : ℝ)), (hG x).1, (hG x).2]
  have hsheet : P.sheet (φ ∘ G) = G ⁻¹' P.sheet φ :=
    Set.ext fun x => and_congr_left' (hside x).symm
  have hm₁ : P.MeetsEdge (φ ∘ G) := fun x hx => by
    rw [hsheet, connectedComponentIn_preimage]
    obtain ⟨y, hy, hye⟩ := hm (G x) (hsheet ▸ hx :)
    exact ⟨y, by rwa [mem_preimage, hedge y hye], hye⟩
  obtain ⟨ψ, hψ, -, hψe⟩ := exists_angleChange (ι := Unit) (f := fun _ => f) (T := fun _ => T)
    (G := G) (K := fun _ => K) hφ (fun _ => zero_le_one.trans he.one_le)
    (fun _ => he.box_subset) Subsingleton.pairwise (fun _ p hp => he.nonneg_iff hp)
    (fun _ => T.continuous) (fun _ p => (hTim p).2) (fun _ => hKbox) (fun _ => hGe)
    fun x hx => hGfix x (hx ())
  refine ⟨φ ∘ G, ⟨hφ₁, hm₁, fun x hx => congrArg φ (hedge x hx), ⟨ψ, hψ, hψe⟩,
    .inr fun x hx => ⟨fun e => ?_⟩, ?_⟩, fun x hx => ?_, fun p hp h0 h1 h2 h3 => ?_⟩
  · obtain ⟨y, hy, hye⟩ := hm₁ x hx
    exact hφ₁.height_ne_zero_of_sphere hy e hye
  · rw [hsheet]
    exact (eulerCharacteristic_eq_of_homotopyEquiv (G.toHomeomorph.subtype
      (p := fun x => x ∈ G ⁻¹' P.sheet φ) fun _ => Iff.rfl).toHomotopyEquiv).ge
  · filter_upwards [hKcl.isOpen_compl.mem_nhds fun h => hx (image_mono hKs h)] with y hy
    exact congrArg φ (hGfix y hy)
  · show φ (G (f p)) = _
    rw [(hGe p hp).2, hform p h0 h1 h2 h3]

/-- With no suture in the box a translation moves the frame. -/
theorem exists_shiftedFrame (he : F.IsSlideBox φ i Λ A M Lv top r ∅ g a L f) {L₀ : ℝ → ℝ}
    (hL₀ : ContDiff ℝ ∞ L₀) (hr : ∀ x, L₀ x ∈ Icc 0 (Λ - 1))
    (hend : ∀ x, 3 / 4 ≤ x → L₀ x = 0) :
    ∃ (F₃ : Frame O P) (h : F₃.card = F.card), F₃.measure = F.measure ∧
      (∀ j, ∀ x ∉ f '' slideBox Λ, F₃.core j =ᶠ[𝓝 x] F.core (Fin.cast h j)) ∧
      (∀ j, ∀ p ∈ slideBox Λ, 0 ≤ p.2 →
        (Fin.cast h j ≠ i → F₃.core j (f p) < 0) ∧
        (Fin.cast h j = i → (0 ≤ F₃.core j (f p) ↔ ‖A (p.1 - L₀ p.2)‖ ≤ 1) ∧
          (F₃.core j (f p) = 0 ↔ ‖A (p.1 - L₀ p.2)‖ = 1))) ∧
      ∀ j, ∀ p ∈ slideBox Λ, L₀ =ᶠ[𝓝 p.2] 0 →
        F₃.core j =ᶠ[𝓝 (f p)] F.core (Fin.cast h j) := by
  obtain ⟨G, T, K, -, hKbox, hKcl, hTfix, hTim, hzero, hform, hG, hGe, hGfix⟩ :=
    he.exists_shift hL₀ hr hend
  have hKs : K ⊆ slideBox Λ := fun p hp =>
    ⟨(hKbox hp).1.le, (hKbox hp).2.1.le, (hKbox hp).2.2.le⟩
  have hout : ∀ x ∉ f '' K, G.symm x = x := fun x hx =>
    (congrArg G.symm (hGfix x hx).symm).trans (G.symm_apply_apply x)
  -- the inverse in the box
  have hsymm : ∀ p ∈ slideBox Λ, T.symm p ∈ slideBox Λ ∧ (T.symm p).1.im = p.1.im ∧
      (T.symm p).2 = p.2 ∧ G.symm (f p) = f (T.symm p) := fun p hp => by
    set q := T.symm p
    have hTq : T q = p := T.apply_symm_apply p
    have hq1 : q.1.im = p.1.im := by rw [← (hTim q).1, hTq]
    have hq2 : q.2 = p.2 := by rw [← (hTim q).2, hTq]
    have hq : q ∈ slideBox Λ := by
      by_cases hqK : q ∈ K
      · exact hKs hqK
      · rwa [← hTfix q hqK, hTq]
    exact ⟨hq, hq1, hq2, by rw [← hTq, ← (hGe q hq).2, G.symm_apply_apply]⟩
  -- no suture is in the box, so the sets of the piece are kept
  have hsets : Piece.HasSameSets P (P.comap G.symm) := by
    have hkeep : ∀ x, (0 < P.height (G.symm x) ↔ 0 < P.height x) ∧
        (P.height (G.symm x) = 0 ↔ P.height x = 0) := fun x => by
      simpa only [G.apply_symm_apply] using And.intro (hG (G.symm x)).1.symm (hG (G.symm x)).2.symm
    refine Piece.HasSameSets.of_side_eq (Set.ext fun x => ?_) (fun x hx => ?_) (Set.ext fun x => ?_)
    · show 0 ≤ P.height (G.symm x) ↔ 0 ≤ P.height x
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, eq_comm (a := (0 : ℝ)), (hkeep x).1,
        (hkeep x).2]
    · show (0 < P.sign (G.symm x) ↔ _) ∧ (P.sign (G.symm x) = 0 ↔ _)
      by_cases hxb : x ∈ f '' K
      swap
      · rw [hout x hxb]
        exact ⟨Iff.rfl, Iff.rfl⟩
      obtain ⟨p, hpK, rfl⟩ := hxb
      have hp := hKs hpK
      have hp2 : p.2 = 0 := (he.isLevelChart.eq_zero_iff p (he.box_subset hp)).1 hx
      obtain ⟨hq, hq1, hq2, hGq⟩ := hsymm p hp
      rw [hGq]
      -- the segment between them meets no suture
      set γ : ℝ → ℂ × ℝ := fun u => (⟨u, p.1.im⟩, 0)
      have hγ : ∀ u ∈ uIcc p.1.re (T.symm p).1.re, γ u ∈ slideBox Λ := fun u hu =>
        ⟨abs_le.2 (uIcc_subset_Icc (abs_le.1 hp.1) (abs_le.1 hq.1) hu), hp.2.1, by simp [γ]⟩
      have hne : ∀ u ∈ uIcc p.1.re (T.symm p).1.re, P.sign (f (γ u)) ≠ 0 := fun u hu h =>
        Finset.notMem_empty _ ((he.suture_iff _ (hγ u hu) rfl).1 h)
      have hc : ContinuousOn (fun u => P.sign (f (γ u))) (uIcc p.1.re (T.symm p).1.re) :=
        P.continuous_sign.comp_continuousOn (f.continuousOn.comp
          ((Complex.equivRealProdCLM.symm.continuous.comp
            (continuous_id.prodMk continuous_const)).prodMk continuous_const).continuousOn
          fun u hu => he.box_subset (hγ u hu))
      have hγp : γ p.1.re = p := Prod.ext (Complex.ext rfl rfl) hp2.symm
      have hγq : γ (T.symm p).1.re = T.symm p :=
        Prod.ext (Complex.ext rfl hq1.symm) (hq2.trans hp2).symm
      have hp0 := hne _ left_mem_uIcc
      have hq0 := hne _ right_mem_uIcc
      rw [hγp] at hp0
      rw [hγq] at hq0
      refine ⟨?_, iff_of_false hq0 hp0⟩
      by_contra hiff
      have hmem : (0 : ℝ) ∈ uIcc (P.sign (f p)) (P.sign (f (T.symm p))) := by
        rcases lt_or_gt_of_ne hp0 with h | h <;> rcases lt_or_gt_of_ne hq0 with h' | h'
        exacts [(hiff (iff_of_false h'.not_gt h.not_gt)).elim, mem_uIcc.2 (.inl ⟨h.le, h'.le⟩),
          mem_uIcc.2 (.inr ⟨h'.le, h.le⟩), (hiff (iff_of_true h' h)).elim]
      rw [← congrArg (fun q => P.sign (f q)) hγp, ← congrArg (fun q => P.sign (f q)) hγq] at hmem
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hc hmem
      exact hne u hu hu0
    · show G.symm x ∈ P.filled ↔ x ∈ P.filled
      have hfil : ∀ y ∈ P.filled, G y = y ∧ G.symm y = y := fun y hy => by
        have hy' : y ∉ f '' K := by
          rintro ⟨p, hp, rfl⟩
          obtain ⟨h0, hs⟩ := P.filled_subset hy
          exact Finset.notMem_empty _ ((he.suture_iff p (hKs hp)
            ((he.isLevelChart.eq_zero_iff p (he.box_subset (hKs hp))).1 h0)).1 hs)
        exact ⟨hGfix y hy', hout y hy'⟩
      exact ⟨fun h => by rwa [← (hfil _ h).1, G.apply_symm_apply] at h,
        fun h => (hfil x h).2.symm ▸ h⟩
  obtain ⟨F₃, h, hcore, -, -, hmeas⟩ := F.exists_moved hsets
  have hev : ∀ {x}, (∀ᶠ y in 𝓝 x, G.symm y = y) → ∀ j,
      F₃.core j =ᶠ[𝓝 x] F.core (Fin.cast h j) := fun hx j => hx.mono fun y hy => by
    rw [hcore, comp_apply, hy]
  refine ⟨F₃, h, hmeas, fun j x hx => hev ?_ j, fun j p hp hp0 => ?_,
    fun j p hp hL => hev ?_ j⟩
  · exact eventually_of_mem (hKcl.isOpen_compl.mem_nhds fun h' => hx (image_mono hKs h')) hout
  · obtain ⟨hq, -, hq2, hGq⟩ := hsymm p hp
    have hq0 : 0 ≤ (T.symm p).2 := hq2 ▸ hp0
    obtain ⟨hle, heq, -⟩ := he.norm_shift_iff hr (fun p => (hTim p).2) hform hp0
    rw [hcore, comp_apply, hGq]
    exact ⟨fun hj => he.core_neg _ hj _ hq hq0, fun hj => hj ▸
      ⟨(he.core_iff _ hq hq0).1.trans hle, (he.core_iff _ hq hq0).2.trans heq⟩⟩
  · have hs := he.box_subset hp
    have : ∀ᶠ y in 𝓝 (f p), L₀ (f.symm y).2 = 0 :=
      (continuousAt_snd.comp (f.continuousAt_symm (f.map_source hs))).tendsto.eventually
        (by rw [comp_apply, f.left_inv hs]; exact hL)
    filter_upwards [this] with y hy0
    by_cases hyK : y ∈ f '' K
    · obtain ⟨q, hqK, rfl⟩ := hyK
      rw [f.left_inv (he.box_subset (hKs hqK))] at hy0
      rw [(hsymm q (hKs hqK)).2.2.2]
      conv_rhs => rw [← T.symm_apply_apply q, hzero q hy0]
    · exact hout y hyK

end Canon.Sutured.Frame.IsSlideBox

end
