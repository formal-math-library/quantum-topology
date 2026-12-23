import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.WidthChange
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Small
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.PositiveComponent

/-!
# Spheres in the parts of the edge of a cut

A sphere in the zeros of a regular function is open there, so a sphere in the plus part of the edge
of a cut misses the sutures of the cut and stays a component when the width changes. So it gives a
circle of the rim, on the positive side of the sutures, that bounds a disc in the piece; likewise on
the negative side.

## Main results

* `Canon.Sutured.exists_isOpen_inter_eq_of_sphere`
* `Canon.Sutured.Piece.IsSheet.exists_disc_of_sphere`
* `Canon.Sutured.Piece.IsChildOfWidth.exists_disc_of_not_sphereFree`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A sphere in the zeros of a function that is regular there is open in them. -/
theorem exists_isOpen_inter_eq_of_sphere {u : N → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    {K : Set N} (hK : K ⊆ {x | u x = 0})
    (hreg : ∀ x ∈ K, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    (h : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ U : Set N, IsOpen U ∧ K = {x | u x = 0} ∩ U := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨⋃₀ {W | IsOpen W ∧ {x | u x = 0} ∩ W ⊆ K}, isOpen_sUnion fun W hW => hW.1,
    subset_antisymm ?_ ?_⟩
  swap
  · rintro x ⟨hx, W, hW, hxW⟩
    exact hW.2 ⟨hx, hxW⟩
  intro p hp
  refine ⟨hK hp, ?_⟩
  obtain ⟨e, hpe, he⟩ := exists_submersionChart hu (p := p) (k := 2)
    (surjective_mfderiv_of_ne_zero (hreg p hp)) (by simp)
  set d := chartAt (EuclideanSpace ℝ (Fin 2)) (h ⟨p, hp⟩)
  let g : EuclideanSpace ℝ (Fin 2) → N := fun v => (h.symm (d.symm v)).1
  have hg : ContinuousOn g d.target :=
    (continuous_subtype_val.comp h.symm.continuous).comp_continuousOn d.continuousOn_symm
  set V := d.target ∩ g ⁻¹' e.source
  have hV : IsOpen V := hg.isOpen_inter_preimage d.open_target e.open_source
  have hcont : ContinuousOn (fun v => (e (g v)).2) V := continuous_snd.comp_continuousOn
    (e.continuousOn.comp (hg.mono inter_subset_left) fun v hv => hv.2)
  have hzero : ∀ v ∈ V, (e (g v)).1 = 0 := fun v hv => (he _ hv.2).trans (hK (h.symm _).2)
  have hinj : InjOn (fun v => (e (g v)).2) V := fun v hv w hw hvw =>
    d.symm.injOn hv.1 hw.1 (h.symm.injective (Subtype.ext
      (e.injOn hv.2 hw.2 (Prod.ext ((hzero v hv).trans (hzero w hw).symm) hvw))))
  have hO := isOpen_image_of_continuousOn_injOn hV hcont hinj
  have hgp : g (d (h ⟨p, hp⟩)) = p := by
    simp only [g, d.left_inv (mem_chart_source _ _), h.symm_apply_apply]
  refine ⟨e.source ∩ e ⁻¹' (univ ×ˢ ((fun v => (e (g v)).2) '' V)),
    ⟨e.isOpen_inter_preimage (isOpen_univ.prod hO), ?_⟩, hpe, trivial, d (h ⟨p, hp⟩),
    ⟨d.map_source (mem_chart_source _ _), ?_⟩, ?_⟩
  · rintro y ⟨hy, hye, -, v, hv, hvy⟩
    have : g v = y := e.injOn hv.2 hye
      (Prod.ext ((hzero v hv).trans ((he y hye).trans hy).symm) hvy)
    exact this ▸ (h.symm (d.symm v)).2
  · show g _ ∈ e.source
    rwa [hgp]
  · simp only [hgp]

namespace Piece

variable [T2Space N] {P P' : Piece N} {φ : N → ℂ} {ε : ℝ}

/-- A sphere in the plus part of the edge of a cut gives a circle of the rim on the positive side
that bounds a disc in the piece. -/
theorem IsSheet.exists_disc_of_sphere [SigmaCompactSpace N] (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hne : P.sutures.Nonempty) (hE : IsPreconnected P.edge) (h : P.IsAdmissibleWidth φ ε)
    {K : Set N} (hK : K ⊆ {x | P.cutHeight φ ε x = 0 ∧ 0 ≤ P.cutSign φ x})
    (e : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
      InjOn f (sphere 0 1) ∧ f '' sphere 0 1 ⊆ P.rim φ ∩ {x | 0 < P.sign x} := by
  obtain ⟨hh, htr⟩ := h.2 ε ⟨h.1, le_rfl⟩
  obtain ⟨U, hU, hKU⟩ := exists_isOpen_inter_eq_of_sphere hh.contMDiff (fun x hx => (hK hx).1)
    (fun x hx => hh.regular x (hK hx).1) e
  -- no point of it is a suture of the cut
  have hpos : ∀ x ∈ K, 0 < P.cutSign φ x := fun x hx => (hK hx).2.lt_of_ne fun h0 => by
    obtain ⟨c, hxc, hc⟩ := exists_submersionChart
      (hh.contMDiff.prodMk_space (P.contMDiff_cutSign hφ.contMDiff)) (k := 1)
      (htr x (hK hx).1 h0.symm) (by simp)
    have hnear : ∀ᶠ η in 𝓝 (0 : ℝ), ((0, η), (c x).2) ∈ c.target ∧
      c.symm ((0, η), (c x).2) ∈ U := by
      have hx0 : ((0, 0), (c x).2) = c x := Prod.ext (by
        rw [hc x hxc]; exact Prod.ext (hK hx).1.symm h0) rfl
      have hm : ∀ᶠ q in 𝓝 (c x), q ∈ c.target ∧ c.symm q ∈ U := by
        filter_upwards [c.open_target.mem_nhds (c.map_source hxc),
          (c.continuousAt_symm (c.map_source hxc)).preimage_mem_nhds
            (hU.mem_nhds (by rw [c.left_inv hxc]; exact (hKU.le hx).2))] with q h1 h2
        exact ⟨h1, h2⟩
      rw [← hx0] at hm
      exact ((continuous_const.prodMk continuous_id).prodMk
        continuous_const).continuousAt.eventually hm
    obtain ⟨η, ⟨hηt, hηU⟩, hη⟩ :=
      ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
        ∀ᶠ η in 𝓝[<] (0 : ℝ), _).exists
    have hv := hc _ (c.map_target hηt)
    rw [c.right_inv hηt] at hv
    have := (hK (hKU.ge ⟨(congrArg Prod.fst hv).symm, hηU⟩)).2
    rw [show P.cutSign φ (c.symm ((0, η), (c x).2)) = η from (congrArg Prod.snd hv).symm] at this
    exact not_lt.2 this hη
  -- it is a component of the thin cuts too
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c, hc, hsmall⟩ := B.exists_isThin
  obtain ⟨ε₀, hε₀, hthin⟩ := hsmall c ⟨hc, le_rfl⟩
  have hδ : 0 < min ε ε₀ := lt_min h.1 hε₀
  obtain ⟨T, -, hT, hsign, -⟩ := h.exists_homeomorph hφ ⟨hδ, min_le_left ε ε₀⟩
  have hKe : IsCompact K := isCompact_iff_compactSpace.2 e.symm.compactSpace
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have : SimplyConnectedSpace (T '' K) :=
    ((T.image K).symm.trans e).toHomotopyEquiv.simplyConnectedSpace
  refine (hthin (min ε ε₀) ⟨hδ, min_le_right _ _⟩).exists_disc_of_positive_component hφ hm hne hE
    (T.isOpenMap U hU) (K := T '' K) ?_ (hKe.image T.continuous) ?_ ?_
  · rw [hKU, image_inter T.injective, hT]
  · exact isConnected_iff_connectedSpace.2 inferInstance
  · rintro _ ⟨x, hx, rfl⟩
    exact (hsign x (hK hx).1).1.2 (hpos x hx)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The width of a cut is admissible for the exchanged piece and the conjugate map. -/
theorem IsAdmissibleWidth.neg (hφ : P.IsSheet φ) (h : P.IsAdmissibleWidth φ ε) :
    P.neg.IsAdmissibleWidth (starRingEnd ℂ ∘ φ) ε := by
  have hheight : ∀ δ, P.neg.cutHeight (starRingEnd ℂ ∘ φ) δ = P.cutHeight φ δ := fun δ =>
    funext fun x => by simp only [cutHeight, cutGauge_conj]; rfl
  have hsign : ∀ x, P.neg.cutSign (starRingEnd ℂ ∘ φ) x = -P.cutSign φ x := fun x => by
    simp only [cutSign, cutGauge_conj, comp_apply, Complex.conj_im]
    rw [show P.neg.sign x = -P.sign x from rfl, show P.neg.height x = P.height x from rfl]
    ring
  refine ⟨h.1, fun δ hδ => ⟨hheight δ ▸ (h.2 δ hδ).1, fun x hx hs => ?_⟩⟩
  rw [hheight] at hx
  rw [hsign, neg_eq_zero] at hs
  rw [show (fun y => (P.neg.cutHeight (starRingEnd ℂ ∘ φ) δ y,
      P.neg.cutSign (starRingEnd ℂ ∘ φ) y)) = fun y => (P.cutHeight φ δ y, -P.cutSign φ y) from
    funext fun y => by rw [hheight, hsign]]
  exact surjective_mfderiv_clm_comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun v => ⟨(v.1, -v.2), Prod.ext rfl (neg_neg v.2)⟩)
    (((h.2 δ hδ).1.contMDiff.prodMk_space (P.contMDiff_cutSign hφ.contMDiff)
      x).mdifferentiableAt (by simp))
    ((h.2 δ hδ).2 x hx hs)

/-- A sphere component in a part of the edge of a child gives a circle of the rim off the sutures
that bounds a disc in the piece. -/
theorem IsChildOfWidth.exists_disc_of_not_sphereFree [SigmaCompactSpace N] (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hne : P.sutures.Nonempty) (hE : IsPreconnected P.edge)
    (hc : P.IsChildOfWidth φ ε P') (hs : ¬ (SphereFree P'.rPlus ∧ SphereFree P'.rMinus)) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
      InjOn f (Metric.sphere 0 1) ∧
      f '' Metric.sphere 0 1 ⊆ P.rim φ ∩ (P.edge \ P.sutures) := by
  have hoff : ∀ {A : Set N}, A ⊆ P.rim φ ∩ {x | P.sign x ≠ 0} →
      A ⊆ P.rim φ ∩ (P.edge \ P.sutures) := fun hA x hx =>
    ⟨(hA hx).1, (hA hx).1.1, fun h => (hA hx).2 h.2⟩
  rcases not_and_or.1 hs with hs | hs <;> simp only [SphereFree, not_forall, not_isEmpty_iff] at hs
    <;> obtain ⟨x, hx, ⟨e⟩⟩ := hs
  · obtain ⟨f, hf, hfs, hfi, hfr⟩ := hφ.exists_disc_of_sphere hm hne hE hc.1
      (fun y hy => by
        have := hc.rPlus_eq.le (connectedComponentIn_subset _ _ hy)
        exact ⟨(hc.edge_eq.le this.1).2, this.2⟩) e
    exact ⟨f, hf, hfs, hfi, hoff fun y hy => ⟨(hfr hy).1, (show 0 < P.sign y from (hfr hy).2).ne'⟩⟩
  · have hn : P.neg.MeetsEdge (starRingEnd ℂ ∘ φ) ∧ P.neg.rim (starRingEnd ℂ ∘ φ) = P.rim φ := by
      have hone : ∀ x, (starRingEnd ℂ ∘ φ) x = 1 ↔ φ x = 1 := fun x => by
        rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
      have hsheet : P.neg.sheet (starRingEnd ℂ ∘ φ) = P.sheet φ :=
        Set.ext fun x => and_congr Iff.rfl (hone x)
      refine ⟨fun x hx => ?_, Set.ext fun x => and_congr Iff.rfl (hone x)⟩
      rw [hsheet] at hx ⊢
      exact hm x hx
    have hsut : P.neg.sutures.Nonempty := hne.mono fun x hx => ⟨hx.1, neg_eq_zero.2 hx.2⟩
    obtain ⟨f, hf, hfs, hfi, hfr⟩ := hφ.neg.exists_disc_of_sphere hn.1 hsut
      (show IsPreconnected P.neg.edge from hE) (hc.1.neg hφ)
      (fun y hy => by
        have := hc.rMinus_eq.le (connectedComponentIn_subset _ _ hy)
        refine ⟨?_, ?_⟩
        · show cutGauge (starRingEnd ℂ ∘ φ) y * P.height y - ε = 0
          rw [cutGauge_conj]
          exact (hc.edge_eq.le this.1).2
        · show 0 ≤ cutGauge (starRingEnd ℂ ∘ φ) y * -P.sign y -
            P.height y * (starRingEnd ℂ (φ y)).im
          rw [cutGauge_conj, Complex.conj_im]
          have h2 : P.cutSign φ y ≤ 0 := this.2
          unfold cutSign at h2
          linarith) e
    exact ⟨f, hf, hfs, hfi, hoff fun y hy => ⟨hn.2 ▸ (hfr hy).1,
      (neg_pos.1 (show 0 < -P.sign y from (hfr hy).2)).ne⟩⟩

end Piece

end Canon.Sutured

end
