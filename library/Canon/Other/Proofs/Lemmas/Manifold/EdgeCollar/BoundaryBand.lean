import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Band
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BoundaryCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Lift

/-!
# Half bands along boundary edges

A boundary ideal arc has a band in the closed half plane: a smooth injective map with injective
differentials onto a one-sided neighbourhood inside any given one, whose line runs along the arc
and whose ends shrink to its ends. Along a boundary edge of a triangulation, after a reflection if
need be, it is a half band of the one side on the edge.

## Main results

* `Canon.IdealArc.exists_band_boundary`
* `Canon.IdealTriangulation.exists_halfBand`: every side of every face has a half band.
-/

noncomputable section

open Set Filter Topology Module TopologicalSpace Function
open scoped Manifold ContDiff

namespace Canon

/-- The sigmoid's bound tends to zero at both ends. -/
lemma tendsto_one_div_one_add_sq :
    Tendsto (fun s : ℝ => 1 / (1 + s ^ 2)) atBot (𝓝 0) ∧
      Tendsto (fun s : ℝ => 1 / (1 + s ^ 2)) atTop (𝓝 0) := by
  refine ⟨tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 ?_),
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1
      (tendsto_pow_atTop (by norm_num)))⟩
  simpa [Function.comp_def] using (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp
    tendsto_neg_atBot_atTop

namespace IdealArc

variable {S : MarkedSurface} (a : IdealArc S)

/-- A boundary ideal arc has a band in the closed half plane inside any neighbourhood of it. -/
theorem exists_band_boundary (ha : a.IsBoundary) {W₀ : Set S.carrier} (hW₀ : IsOpen W₀)
    (haW : a.inner ⊆ W₀) :
    ∃ b : ℝ × ℝ → S.carrier, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b {z | 0 ≤ z.2} ∧
      InjOn b {z | 0 ≤ z.2} ∧
      (∀ z : ℝ × ℝ, 0 ≤ z.2 →
        Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b {z | 0 ≤ z.2} z)) ∧
      (∀ A, IsOpen A → A ⊆ {z | 0 < z.2} → IsOpen (b '' A)) ∧
      (∀ s, b (s, 0) = a (Real.sigmoid s)) ∧
      (∀ z : ℝ × ℝ, 0 ≤ z.2 → b z ∈ W₀ ∧ b z ∉ S.marked) ∧
      (∀ z : ℝ × ℝ, 0 < z.2 → b z ∉ S.boundary) ∧
      Tendsto b (atBot ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 (a 0)) ∧
      Tendsto b (atTop ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 (a 1)) := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  let : MetricSpace S.carrier := TopologicalSpace.metrizableSpaceMetric S.carrier
  obtain ⟨W₁, Φ, hW₁, haW₁, hWm, hΦ₁, hedge₁, hval, hbij⟩ := a.exists_coordinates_boundary ha
  set W := W₁ ∩ W₀
  have hW : IsOpen W := hW₁.inter hW₀
  have hΦ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ W := hΦ₁.mono inter_subset_left
  have hedge : ∀ y ∈ W, 0 ≤ (Φ y).2 ∧ ((Φ y).2 = 0 ↔ y ∈ S.boundary) :=
    fun y hy => hedge₁ y hy.1
  set γ : ℝ → S.carrier := fun s => a (Real.sigmoid s) with hγ
  have hsig : ∀ s, Real.sigmoid s ∈ Ioo (0 : ℝ) 1 := fun s =>
    ⟨Real.sigmoid_pos s, Real.sigmoid_lt_one s⟩
  have hγΦ : ∀ s, Φ (γ s) = (s, 0) := fun s => by
    rw [hγ, hval _ (hsig s), arcLogit_sigmoid]
  have hγW : ∀ s, γ s ∈ W := fun s =>
    ⟨haW₁ (mem_image_of_mem _ (hsig s)), haW (mem_image_of_mem _ (hsig s))⟩
  choose U O g hU hUm hUW hO hUO hg hgΦ hΦg using fun s =>
    MarkedSurface.exists_localInverse_boundary hW hΦ hedge (hγW s)
      (ha (mem_image_of_mem _ (hsig s))) (hbij _ (hsig s))
  obtain ⟨V, hV, hVW, hVγ, hVinj, hVd, hVU⟩ := exists_isOpen_injOn_near_line
    a.continuous_sigmoid_comp hW hΦ.continuousOn hγΦ hU
    hUm hUW (fun s x hx y hy h => by rw [← hgΦ s x hx, ← hgΦ s y hy, h])
    (ε := fun s => 1 / (1 + s ^ 2))
    (continuous_const.div (continuous_const.add (continuous_pow 2)) fun s => by positivity)
    fun s => by positivity
  have : Nonempty S.carrier := ⟨γ 0⟩
  set H : Set (ℝ × ℝ) := {z | 0 ≤ z.2}
  set G := invFunOn Φ V with hG
  have hloc : ∀ x ∈ V, ∃ N : Set (ℝ × ℝ), IsOpen N ∧ Φ x ∈ N ∧ N ∩ H ⊆ Φ '' V ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G (N ∩ H) := by
    intro x hx
    obtain ⟨s, hxs⟩ := hVU x hx
    obtain ⟨M, hM, hMe⟩ := continuousOn_iff'.1 (hg s).continuousOn V hV
    have hMV : ∀ p ∈ O s ∩ M ∩ H, g s p ∈ V := fun p hp =>
      (hMe.superset ⟨hp.1.2, hp.1.1, hp.2⟩).1
    have hxM : Φ x ∈ M := (hMe.subset ⟨by rw [mem_preimage, hgΦ s x hxs]; exact hx,
      hUO s hxs, (hedge x (hVW hx)).1⟩).1
    refine ⟨O s ∩ M, (hO s).inter hM, ⟨hUO s hxs, hxM⟩, fun p hp =>
      ⟨g s p, hMV p hp, (hΦg s p ⟨hp.1.1, hp.2⟩).2⟩,
      ((hg s).mono fun p hp => ⟨hp.1.1, hp.2⟩).congr fun p hp => ?_⟩
    have h := invFunOn_pos (f := Φ) (s := V) ⟨g s p, hMV p hp, (hΦg s p ⟨hp.1.1, hp.2⟩).2⟩
    exact hVinj h.1 (hMV p hp) (h.2.trans (hΦg s p ⟨hp.1.1, hp.2⟩).2.symm)
  obtain ⟨δ, hδ, hδP⟩ := exists_contDiff_pos_of_local
    (P := fun s e => ∀ t, 0 ≤ t → t ≤ e → (s, t) ∈ Φ '' V)
    (fun s e e' _ hle h t h0 ht => h t h0 (ht.trans hle)) fun s => by
      obtain ⟨N, hN, hxN, hNV, -⟩ := hloc _ (hVγ s)
      rw [hγΦ s] at hxN
      obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 hN (s, 0) hxN
      refine ⟨r / 2, half_pos hr, ?_⟩
      filter_upwards [Metric.ball_mem_nhds s hr] with x hx t h0 ht
      refine hNV ⟨hrN ?_, h0⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hx, by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith⟩
  have hδ0 : ∀ s, 0 < δ s := fun s => (hδP s).1
  have hsq0 : ∀ z ∈ H, 0 ≤ (squeezeBand δ z).2 ∧ (0 < z.2 → 0 < (squeezeBand δ z).2) := by
    intro z hz
    have h0 := Real.sigmoid_monotone (show (0 : ℝ) ≤ z.2 from hz)
    rw [Real.sigmoid_zero] at h0
    refine ⟨mul_nonneg (hδ0 _).le (by linarith), fun h => mul_pos (hδ0 _) ?_⟩
    have h1 := Real.sigmoid_strictMono h
    rw [Real.sigmoid_zero] at h1
    linarith
  have hsq : ∀ z ∈ H, squeezeBand δ z ∈ Φ '' V := fun z hz =>
    (hδP _).2 _ (hsq0 z hz).1 ((le_abs_self _).trans (abs_squeezeBand_lt hδ0 z).le)
  set b : ℝ × ℝ → S.carrier := fun z => G (squeezeBand δ z) with hb
  have hbV : ∀ z ∈ H, b z ∈ V ∧ Φ (b z) = squeezeBand δ z := fun z hz => invFunOn_pos (hsq z hz)
  have hbs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b H := fun z hz => by
    obtain ⟨x, hx, hxz⟩ := hsq z hz
    obtain ⟨N, hN, hxN, -, hGN⟩ := hloc x hx
    rw [hxz] at hxN
    have hGH : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G H (squeezeBand δ z) :=
      (hGN _ ⟨hxN, (hsq0 z hz).1⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hxN)) self_mem_nhdsWithin)
    exact hGH.comp z (contDiff_squeezeBand hδ).contMDiff.contMDiffAt.contMDiffWithinAt
      fun w hw => (hsq0 w hw).1
  have hinv : ∀ z ∈ H, stretchBand δ (Φ (b z)) = z := fun z hz => by
    rw [(hbV z hz).2, stretchBand_squeezeBand hδ0]
  have hbinj : InjOn b H := fun z hz w hw h => by rw [← hinv z hz, h, hinv w hw]
  have hbase : ∀ s, b (s, 0) = γ s := fun s => by
    have h0 : ((s, 0) : ℝ × ℝ) ∈ H := le_refl (0 : ℝ)
    refine hVinj (hbV _ h0).1 (hVγ s) ?_
    rw [(hbV _ h0).2, hγΦ]
    simp [squeezeBand, Real.sigmoid_zero]
  have hsd : ∀ z, DifferentiableAt ℝ (squeezeBand δ) z := fun z =>
    (contDiff_squeezeBand hδ).differentiable (by simp) z
  have hdinj : ∀ z ∈ H, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b H z) := by
    intro z hz
    set B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b H z
    set P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (b z)
    have hu : UniqueDiffWithinAt ℝ H z := by
      rw [show H = univ ×ˢ Ici (0 : ℝ) by ext; simp [H]]
      exact uniqueDiffWithinAt_univ.prod (uniqueDiffOn_Ici 0 _ hz)
    have hBd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b H z B :=
      ((hbs z hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h1 : HasFDerivWithinAt (Φ ∘ b) (P.comp B) H z :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        (((hΦ.contMDiffAt (hW.mem_nhds (hVW (hbV z hz).1))).mdifferentiableAt
          (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z hBd)
    have h2 : HasFDerivWithinAt (Φ ∘ b) (fderiv ℝ (squeezeBand δ) z) H z :=
      (hsd z).hasFDerivAt.hasFDerivWithinAt.congr (fun w hw => (hbV w hw).2) (hbV z hz).2
    have h3 : fderiv ℝ (stretchBand δ ∘ squeezeBand δ) z =
        (fderiv ℝ (stretchBand δ) (squeezeBand δ z)).comp (fderiv ℝ (squeezeBand δ) z) :=
      fderiv_comp z ((contDiffAt_stretchBand hδ (abs_squeezeBand_lt hδ0 z)).differentiableAt
        (by simp)) (hsd z)
    rw [show stretchBand δ ∘ squeezeBand δ = id from funext (stretchBand_squeezeBand hδ0),
      fderiv_id, ← hu.eq h1 h2] at h3
    intro v w h
    have h4 := DFunLike.congr_fun h3 v
    have h5 := DFunLike.congr_fun h3 w
    exact h4.trans ((congrArg (fun u => fderiv ℝ (stretchBand δ) (squeezeBand δ z) (P u))
      (show B v = B w from h)).trans h5.symm)
  have hbo : ∀ A, IsOpen A → A ⊆ {z : ℝ × ℝ | 0 < z.2} → IsOpen (b '' A) := fun A hA hAU => by
    have hAH : ∀ z ∈ A, z ∈ H := fun z hz => (show (0 : ℝ) < z.2 from hAU hz).le
    have h : b '' A = V ∩ Φ ⁻¹' (squeezeBand δ '' A) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(hbV z (hAH z hz)).1, z, hz, (hbV z (hAH z hz)).2.symm⟩
      · rintro ⟨hx, z, hz, hzx⟩
        exact ⟨z, hz, hVinj (hbV z (hAH z hz)).1 hx ((hbV z (hAH z hz)).2.trans hzx)⟩
    rw [h]
    exact (hΦ.continuousOn.mono hVW).isOpen_inter_preimage hV
      (isOpenMap_squeezeBand hδ hδ0 A hA)
  have hd : ∀ z ∈ H, dist (b z) (γ z.1) < 1 / (1 + z.1 ^ 2) := fun z hz => by
    have h := hVd _ (hbV z hz).1
    rwa [(hbV z hz).2] at h
  have hend : ∀ {l : Filter ℝ} {x : S.carrier}, Tendsto γ l (𝓝 x) →
      Tendsto (fun s : ℝ => 1 / (1 + s ^ 2)) l (𝓝 0) →
      Tendsto b (l ×ˢ 𝓟 (Ici (0 : ℝ))) (𝓝 x) := by
    intro l x hx hl
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) (g := fun z : ℝ × ℝ => 1 / (1 + z.1 ^ 2) + dist (γ z.1) x) ?_ ?_)
    · filter_upwards [tendsto_snd.eventually (mem_principal_self (Ici (0 : ℝ)))] with z hz
      exact (dist_triangle _ (γ z.1) _).trans (add_le_add (hd z hz).le le_rfl)
    · simpa using (hl.comp tendsto_fst).add ((tendsto_iff_dist_tendsto_zero.1 hx).comp tendsto_fst)
  refine ⟨b, hbs, hbinj, hdinj, hbo, hbase,
    fun z hz => ⟨(hVW (hbV z hz).1).2, disjoint_left.1 hWm (hVW (hbV z hz).1).1⟩,
    fun z hz h => ?_, hend ?_ tendsto_one_div_one_add_sq.1,
    hend ?_ tendsto_one_div_one_add_sq.2⟩
  · have hzH : z ∈ H := hz.le
    have h0 := (hedge _ (hVW (hbV z hzH).1)).2.2 h
    rw [(hbV z hzH).2] at h0
    exact ((hsq0 z hzH).2 hz).ne' h0
  · exact (a.continuousOn 0 (left_mem_Icc.2 zero_le_one)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨Real.tendsto_sigmoid_atBot, .of_forall fun s => Ioo_subset_Icc_self (hsig s)⟩)
  · exact (a.continuousOn 1 (right_mem_Icc.2 zero_le_one)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨Real.tendsto_sigmoid_atTop, .of_forall fun s => Ioo_subset_Icc_self (hsig s)⟩)

end IdealArc

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A side on a boundary edge has a half band in any neighbourhood of the edge. -/
theorem exists_halfBand_boundary {p : Fin T.numFaces × Fin 3}
    (h : (T.edge (T.side p.1 p.2)).IsBoundary) {W : Set S.carrier} (hW : IsOpen W)
    (hsub : (T.edge (T.side p.1 p.2)).inner ⊆ W) :
    ∃ B : T.HalfBand p, ∀ z, 0 ≤ z.2 → B.toFun z ∈ W := by
  set e := T.edge (T.side p.1 p.2)
  obtain ⟨b, hbs, hbi, hbd, hbo, hbase, hbW, hbint, hb0, hb1⟩ :=
    e.exists_band_boundary h (hW.inter (T.isOpen_edgeStar (T.side p.1 p.2)))
      fun x hx => ⟨hsub hx, .inl hx⟩
  have honly : ∀ q : Fin T.numFaces × Fin 3, T.side q.1 q.2 = T.side p.1 p.2 → q = p :=
    fun q hq => by
      obtain ⟨r, hr⟩ := Set.ncard_eq_one.1 (T.ncard_boundary _ h)
      exact (hr.subset (show q ∈ _ from hq)).trans (hr.subset (show p ∈ _ from rfl)).symm
  have hup : ∀ z : ℝ × ℝ, 0 < z.2 → b z ∈ T.face p.1 '' stdTriangleSector p.2 := fun z hz => by
    have hstar := (hbW z hz.le).1.2
    simp only [edgeStar, mem_union, mem_iUnion] at hstar
    rcases hstar with he | ⟨q, hq, hx⟩
    · exact absurd (h he) (hbint z hz)
    · exact honly q hq ▸ hx
  set H : Set (ℝ × ℝ) := {z | 0 ≤ z.2}
  set U : Set (ℝ × ℝ) := {z | 0 < z.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hHn : ∀ z ∈ U, H ∈ 𝓝 z := fun z hz =>
    mem_of_superset (hU.mem_nhds hz) fun w hw => (show (0 : ℝ) < w.2 from hw).le
  have hUc : IsPreconnected U := (convex_halfSpace_gt (f := fun z : ℝ × ℝ => z.2)
    ⟨fun x y => rfl, fun c x => rfl⟩ 0).isPreconnected
  -- the reflected band
  set F : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hF : ∀ z, F z = (-z.1, z.2) := fun z => by simp [F]
  have hFH : MapsTo F H H := fun z hz => by
    show 0 ≤ (F z).2
    rw [hF]
    exact hz
  have hFi : ∀ z, F (F z) = z := fun z => by simp [hF]
  have hdU : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z) := fun z hz => by
    have h := hbd z (show (0 : ℝ) < z.2 from hz).le
    rwa [mfderivWithin_of_mem_nhds (hHn z hz)] at h
  have hbU : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b U :=
    hbs.mono fun z hz => (show (0 : ℝ) < z.2 from hz).le
  have hz₀ : ((0, 1) : ℝ × ℝ) ∈ U := show (0 : ℝ) < 1 from zero_lt_one
  set M : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b (0, 1)
  obtain ⟨κ, hκ, hiff⟩ := MarkedSurface.exists_isPositiveFrame_iff (b (0, 1))
  by_cases hpos : MarkedSurface.IsPositiveFrame (b (0, 1)) (M (1, 0)) (M (0, 1))
  · exact ⟨⟨b, hbs, hbi, hbd,
      MarkedSurface.isPositiveFrame_of_isPreconnected hU hUc hbU hdU hz₀ hpos, hbo,
      by simp only [hbase]; rw [IdealArc.inner, ← Real.range_sigmoid, ← range_comp]; rfl,
      ⟨_, e.zero_mem, hb0⟩, ⟨_, e.one_mem, hb1⟩, hup⟩, fun z hz => (hbW z hz).1.1⟩
  set c : ℝ × ℝ → S.carrier := b ∘ F
  have hFU : MapsTo F U U := fun z hz => by
    show 0 < (F z).2
    rw [hF]
    exact hz
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ c H :=
    hbs.comp F.contDiff.contMDiff.contMDiffOn hFH
  have hcd : ∀ z : ℝ × ℝ, 0 ≤ z.2 →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) c H z) := fun z hz => by
    set B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b H (F z)
    have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) c H z (B.comp F) :=
      ((hbs _ (hFH hz)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp z
        F.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hFH
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) H z := by
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt,
        show H = univ ×ˢ Ici (0 : ℝ) by ext; simp [H]]
      exact uniqueDiffWithinAt_univ.prod (uniqueDiffOn_Ici 0 _ hz)
    rw [hd.mfderivWithin hu]
    exact (hbd _ (hFH hz)).comp (Function.LeftInverse.injective hFi)
  have hcpos : MarkedSurface.IsPositiveFrame (c (0, 1))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) c (0, 1) (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) c (0, 1) (0, 1)) := by
    have hF0 : F (0, 1) = (0, 1) := by simp [hF]
    set N : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) c (0, 1)
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) c (0, 1) (M.comp F) := by
      refine HasMFDerivAt.comp (g := b) (f := F) (0, 1) ?_ F.hasFDerivAt.hasMFDerivAt
      rw [hF0]
      exact ((hbU.contMDiffAt (hU.mem_nhds hz₀)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hN : N = M.comp F := hd.mfderiv
    have hc0 : c (0, 1) = b (0, 1) := congrArg b hF0
    have hMi : Injective M := hdU _ hz₀
    show MarkedSurface.IsPositiveFrame (c (0, 1)) (N (1, 0)) (N (0, 1))
    rw [hc0, hiff, hN]
    have hn : ¬ 0 < κ * (M (1, 0) 0 * M (0, 1) 1 - M (0, 1) 0 * M (1, 0) 1) :=
      fun h => hpos ((hiff _ _).2 h)
    have hd0 : M (1, 0) 0 * M (0, 1) 1 - M (0, 1) 0 * M (1, 0) 1 ≠ 0 := fun h0 => by
      have k₁ : M ((M (0, 1) 1, -M (1, 0) 1) : ℝ × ℝ) = 0 := by
        rw [show ((M (0, 1) 1, -M (1, 0) 1) : ℝ × ℝ) =
          M (0, 1) 1 • (1, 0) + (-M (1, 0) 1) • (0, 1) by simp, map_add, map_smul, map_smul]
        refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;> linarith
      have k₂ : M ((M (0, 1) 0, -M (1, 0) 0) : ℝ × ℝ) = 0 := by
        rw [show ((M (0, 1) 0, -M (1, 0) 0) : ℝ × ℝ) =
          M (0, 1) 0 • (1, 0) + (-M (1, 0) 0) • (0, 1) by simp, map_add, map_smul, map_smul]
        refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;> linarith
      have e₁ := hMi (k₁.trans (map_zero M).symm)
      have e₂ := hMi (k₂.trans (map_zero M).symm)
      simp only [Prod.mk_eq_zero, neg_eq_zero] at e₁ e₂
      have : M (1, 0) = 0 := PiLp.ext (Fin.forall_fin_two.2 ⟨e₂.2, e₁.2⟩)
      simpa using hMi (this.trans (map_zero M).symm)
    simp only [ContinuousLinearMap.comp_apply, hF, neg_zero,
      show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by simp, map_neg, PiLp.neg_apply]
    rcases (mul_ne_zero hκ hd0).lt_or_gt with hlt | hgt
    · nlinarith
    · exact absurd hgt hn
  refine ⟨⟨c, hcs, hbi.comp (Function.LeftInverse.injective hFi).injOn hFH, hcd,
    MarkedSurface.isPositiveFrame_of_isPreconnected hU hUc
      (hcs.mono fun z hz => (show (0 : ℝ) < z.2 from hz).le) (fun z hz => ?_) hz₀ hcpos,
    fun A hA hAU => ?_, ?_, ⟨_, e.one_mem, hb1.comp ?_⟩, ⟨_, e.zero_mem, hb0.comp ?_⟩,
    fun z hz => hup _ (hFU hz)⟩, fun z hz => (hbW _ (hFH hz)).1.1⟩
  · have h := hcd z (show (0 : ℝ) < z.2 from hz).le
    rwa [mfderivWithin_of_mem_nhds (hHn z hz)] at h
  · have : F '' A = F ⁻¹' A := subset_antisymm (image_subset_iff.2 fun z hz => by simpa [hFi])
      fun z hz => ⟨F z, hz, hFi z⟩
    rw [image_comp, this]
    refine hbo _ (hA.preimage F.continuous) fun z hz => ?_
    simpa [hFi] using hFU (hAU hz)
  · simp only [c, comp_apply, hF, hbase]
    rw [IdealArc.inner, ← Real.range_sigmoid, ← range_comp]
    exact neg_surjective.range_comp (e.toFun ∘ Real.sigmoid)
  · rw [show (F : ℝ × ℝ → ℝ × ℝ) = Prod.map Neg.neg id from funext fun z => hF z]
    exact tendsto_neg_atBot_atTop.prodMap tendsto_id
  · rw [show (F : ℝ × ℝ → ℝ × ℝ) = Prod.map Neg.neg id from funext fun z => hF z]
    exact tendsto_neg_atTop_atBot.prodMap tendsto_id

/-- Every side of every face has a half band. -/
theorem exists_halfBand (p : Fin T.numFaces × Fin 3) : Nonempty (T.HalfBand p) := by
  rcases (T.edge (T.side p.1 p.2)).isInterior_or_isBoundary with h | h
  · exact ⟨(T.exists_sideBand h isOpen_univ (subset_univ _)).choose.toHalfBand⟩
  · exact ⟨(T.exists_halfBand_boundary h isOpen_univ (subset_univ _)).choose⟩

end IdealTriangulation

end Canon

end
