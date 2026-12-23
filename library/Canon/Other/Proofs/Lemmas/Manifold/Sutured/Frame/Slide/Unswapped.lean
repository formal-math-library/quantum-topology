import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.LevelArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Swapped

/-!
# The sheet after slides without a swap

If before the slides every arc of the sheet on the discs comes to the edge or to a core, and in
the copies of the squares of the bases every arc comes to the edge, then every arc of the sheet on
the moved discs comes to the edge: an arc that met no inner strip would be one from before that
stays off the cores. So the moved frame is transversal to the sheet itself and no swap is needed.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.eq_one_of_arcs`
* `Canon.Sutured.Frame.Slides.exists_isSlid_self`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ}

namespace Frame.Slides

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- If the arcs before and those in the copies of the base squares come to the edge or to cores,
the sheet on the moved discs survives the swap. -/
theorem IsSlid.eq_one_of_arcs (h : S.IsSlid F₂ G σ ψ φ') (hφ : P.IsSheet φ)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (harcs : ∀ x ∈ discSet P F.core F.disc, φ x = 1 →
      (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x ∩
        {y | P.height y = 0 ∨ ∃ i, F.core i y = 0}).Nonempty)
    {z : N} (hz : z ∈ discSet P F₂.core F₂.disc) (hz1 : φ z = 1) : φ' z = 1 := by
  by_contra hne
  set Z := discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1}
  set W := Z \ φ' ⁻¹' {1}
  -- the part that would be lost lies beyond the inner strips
  have him : ∀ b, ∀ p ∈ slideBox (S.len b), S.chart b p ∈ W → 5 / 2 < p.1.im := by
    intro b p hp hw
    refine not_le.1 fun hle => hw.2 ?_
    obtain ⟨m, hm, hq, heq⟩ :=
      h.exists_eq_point hp (((S.isSlideChart b).nonneg_iff hp).1 hw.1.1.1.1) hw.1.1
    have hpt : S.point b m (p.1.im, p.2) = S.chart b p := congrArg (S.chart b) heq
    obtain ⟨C, -, hpC, -, hC⟩ := h.exists_to_edge (hplanar b) hm hq hle
      ((congrArg φ hpt).trans hw.1.2)
    exact (congrArg φ' hpt).symm.trans (hC hpC).2
  have hfix : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, G y = y := by
    intro x hx
    by_cases hb : x ∈ S.boxes
    swap
    · filter_upwards [(S.isClosed_boxes).1.isOpen_compl.mem_nhds hb] with y hy
      exact (h.eq_of_notMem_boxes hy).1
    obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hb
    have he := S.isSlideChart b
    have hsrc := he.box_subset hp
    rw [← (S.chart b).map_nhds_eq hsrc, eventually_map]
    filter_upwards [((S.chart b).continuousAt hsrc).tendsto.eventually
        (eventually_notMem_box hp),
      (Complex.continuous_im.comp continuous_fst).continuousAt.eventually_const_lt
        (him b p hp hx), (S.chart b).open_source.mem_nhds hsrc] with q hqo hq2 hqs
    by_cases hqb : S.chart b q ∈ S.boxes
    · obtain ⟨b', p', hp', hpp⟩ := mem_iUnion.1 hqb
      obtain rfl : b' = b := by_contra fun hne => hqo b' hne ⟨p', hp', hpp⟩
      obtain rfl := (S.chart b').injOn (he.box_subset hp') hqs hpp
      exact (h.chart_map b' _ hp').2.1
        (.inl ((show (2 : ℝ) ≤ p'.1.im by simp only [comp_apply] at hq2; linarith).trans
          (le_abs_self _)))
    · exact (h.eq_of_notMem_boxes hqb).1
  -- it is clopen in the sheet on the discs from before
  have hWA : W ⊆ discSet P F.core F.disc ∩ φ ⁻¹' {1} := fun x hx =>
    ⟨(h.mem_discSet_iff_of_fixed (hfix x hx).self_of_nhds).1 hx.1.1, hx.1.2⟩
  have hWc : IsClosed W := by
    have : W = Z \ interior {y | φ' y = φ y} := by
      refine Set.ext fun x => and_congr_right fun hxZ => not_congr ⟨fun h1 => ?_, fun hi => ?_⟩
      · exact mem_interior_iff_mem_nhds.2 (h.eventuallyEq x ⟨hxZ.1.1.1, h1⟩ (.inl hxZ.1))
      · exact (interior_subset (s := {y | φ' y = φ y}) hi).trans hxZ.2
    rw [this]
    exact (F₂.isCompact_discSet.isClosed.inter
      (isClosed_singleton.preimage hφ.contMDiff.continuous)).inter isOpen_interior.isClosed_compl
  have hWo : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc ∩ φ ⁻¹' {1} → y ∈ W := by
    intro x hx
    filter_upwards [hfix x hx,
      h.isSheet.contMDiff.continuous.continuousAt.eventually_ne hx.2] with y hy hy1 hyA
    exact ⟨⟨(h.mem_discSet_iff_of_fixed hy).2 hyA.1, hyA.2⟩, hy1⟩
  have hzW : z ∈ W := ⟨⟨hz, hz1⟩, hne⟩
  obtain ⟨u, hu, hend⟩ := harcs z (hWA hzW).1 hz1
  rw [← connectedComponentIn_of_clopen hWA hWc hWo hzW] at hu
  have huW := connectedComponentIn_subset _ _ hu
  obtain h0 | ⟨i, hi⟩ := hend
  · exact huW.2 ((h.eqOn_edge h0).trans huW.1.2)
  obtain ⟨b, rfl⟩ := S.exists_core i ⟨u, huW.1.1.1.1, hi.ge, huW.1.2⟩
  have he := S.isSlideChart b
  obtain ⟨p, hp, rfl⟩ := he.sections_subset u huW.1.1.1.1 hi.ge huW.1.2
  have hlt := (he.core_small p.1
    ((he.core_iff p hp ((he.nonneg_iff hp).1 huW.1.1.1.1)).2.1 hi).le).2
  linarith [him b p hp huW, le_abs_self p.1.im]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The moved cores are off the sheet from before the swap. -/
private theorem off_cores_before (h : S.IsSlid F₂ G σ ψ φ') {k : Fin F₂.card} {x : N}
    (hx0 : 0 ≤ P.height x) (hk : 0 ≤ F₂.core k x) : φ x ≠ 1 := by
  intro h1
  by_cases hb : x ∈ S.boxes
  · obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hb
    have he := S.isSlideChart b
    have hp0 := (he.nonneg_iff hp).1 hx0
    obtain ⟨j, -, hiff, -, hneg, -⟩ := h.box b p hp hp0
    obtain rfl : k = j := by_contra fun hne => (hneg k hne).not_ge hk
    have hsmall := (he.core_small _ (hiff.1 hk)).1
    simp only [Complex.sub_re, Complex.ofReal_re] at hsmall
    exact (he.clear p.2 ⟨hp0, (abs_le.1 hp.2.2).2⟩ p.1.re (by linarith)).1
      ((he.sheet_iff p hp hp0).1 h1)
  · have hfix := (h.eq_of_notMem_boxes hb).1
    rw [h.core_eq, show G.symm x = x by
      conv_lhs => rw [← hfix]
      exact G.symm_apply_apply _] at hk
    obtain ⟨b, hb'⟩ := S.exists_core (σ k) ⟨x, hx0, hk, h1⟩
    exact hb (mem_iUnion.2 ⟨b, (S.isSlideChart b).sections_subset x hx0 (hb' ▸ hk) h1⟩)

/-- **The moved frame without a swap of the sheet.** -/
theorem exists_isSlid_self [SimplyConnectedSpace N] (hN : IsOrientableManifold 3 N)
    (S : F.Slides φ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (htre : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))
    (hoff : ∀ x ∈ discSet P F.core F.disc, x ∈ P.sutures → φ x ≠ 1)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (harcs : ∀ x ∈ discSet P F.core F.disc, φ x = 1 →
      (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x ∩
        {y | P.height y = 0 ∨ ∃ i, F.core i y = 0}).Nonempty) :
    ∃ (F₂ : Frame O P) (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (σ : Fin F₂.card ≃ Fin F.card) (ψ : N → ℝ),
      S.IsSlid F₂ G σ ψ φ ∧
      F₂.collarIndex = F.collarIndex + ∑ b, (S.cuts b).card * (S.slopes b).card ∧
      F₂.leading = (Finset.univ.val.map F.label, F₂.collarIndex, F.total,
        F.total - F.posDiscs.ncard, 2 * F.total - F.posRegions.ncard) ∧
      (F₂.IsNullOffBands φ → F.IsNullOffBands φ) := by
  obtain ⟨F₂, G, σ, ψ, φ', h, -, ⟨θ, hθ, hθe⟩, -, -, hindex, hlead, hnull⟩ :=
    S.exists_isSlid hN hφ hm htr htre hoff
  have hsame : ∀ x ∈ discSet P F₂.core F₂.disc, φ x = 1 → φ' x = 1 := fun x hx =>
    h.eq_one_of_arcs hφ hplanar harcs hx
  have hnear : ∀ x ∈ discSet P F₂.core F₂.disc, φ x = 1 → φ' =ᶠ[𝓝 x] φ := fun x hx h1 =>
    h.eventuallyEq x ⟨hx.1.1, hsame x hx h1⟩ (.inl hx)
  have hZ : discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} = discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} :=
    Set.ext fun x => and_congr_right fun hx =>
      ⟨fun h1 => h.eq_one_of_eq_one hx h1, hsame x hx⟩
  refine ⟨F₂, G, σ, ψ, { h with
    isSheet := hφ
    eqOn_edge := fun _ _ => rfl
    eventuallyEq := fun _ _ _ => EventuallyEq.rfl
    arcs_kept := fun _ _ h1 _ => h1
    isTransversal := ⟨fun k x hx0 hk => off_cores_before h hx0 hk, fun x hx h1 => ?_,
      fun x hx h0 h1 => ?_, fun x hx hs h1 => h.isTransversal.off_sutures x hx hs
        ((h.eqOn_edge hs.1).trans h1), fun x hx h1 => ?_⟩ }, hindex, hlead, fun hn => hnull ?_⟩
  · have := h.isTransversal.transverse x hx (hsame x hx h1)
    rwa [EventuallyEq.mfderiv_eq (show (fun y => ((φ' y).im, (F₂.disc y).im)) =ᶠ[𝓝 x]
      fun y => ((φ y).im, (F₂.disc y).im) from (hnear x hx h1).fun_comp
        (fun v => v.im) |>.prodMk EventuallyEq.rfl)] at this
  · have := h.isTransversal.transverse_edge x hx h0 (hsame x hx h1)
    rwa [EventuallyEq.mfderiv_eq (show (fun y => (P.height y, (φ' y).im, (F₂.disc y).im)) =ᶠ[𝓝 x]
      fun y => (P.height y, (φ y).im, (F₂.disc y).im) from EventuallyEq.prodMk EventuallyEq.rfl
        (((hnear x hx h1).fun_comp (fun v => v.im)).prodMk EventuallyEq.rfl))] at this
  · exact hZ ▸ h.isTransversal.arcs x hx (hsame x hx h1)
  · obtain ⟨θ', hθ', hθ'e⟩ := hn
    refine ⟨θ + θ', (hθ.mono sdiff_subset).add hθ', fun x hx => ?_⟩
    rw [← hθe x hx.1, ← hθ'e x hx, Pi.add_apply, Complex.ofReal_add, add_mul, Complex.exp_add]

end Frame.Slides

end Canon.Sutured

end
