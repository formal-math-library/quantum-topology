import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Strip
import Canon.Other.Proofs.Lemmas.Manifold.EdgeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeStar

/-!
# Bands along the sides of the faces

An interior edge has, for each of the two sides of faces on it, a band whose upper half lies in
the face, along that side, and which runs along the edge in the direction of the side.

## Main declarations

* `Canon.IdealTriangulation.SideBand`
* `Canon.IdealTriangulation.exists_sideBand`: in any neighbourhood of the edge.
* `Canon.IdealTriangulation.SideBand.reverse`: the band of the other side.
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff

namespace Canon

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A band along a side of a face: a smooth positive open embedding of the plane whose middle line
runs along the edge from the first end of the side to the second, with the upper half in the
sector of the face along the side and the lower half in that of another side on the same edge, and
whose ends shrink to the ends of the edge. -/
structure SideBand (p : Fin T.numFaces × Fin 3) where
  /-- The band. -/
  toFun : ℝ × ℝ → S.carrier
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ toFun
  isOpenEmbedding : IsOpenEmbedding toFun
  isPositiveFrame : ∀ z, MarkedSurface.IsPositiveFrame (toFun z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) toFun z (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) toFun z (0, 1))
  mem_interior : ∀ z, toFun z ∈ S.interior
  notMem_marked : ∀ z, toFun z ∉ S.marked
  range_line : range (fun s => toFun (s, 0)) = (T.edge (T.side p.1 p.2)).inner
  tendsto_left :
    Tendsto toFun (atBot ×ˢ (⊤ : Filter ℝ)) (𝓝 (T.face p.1 (stdTriangleVertex p.2)))
  tendsto_right :
    Tendsto toFun (atTop ×ˢ (⊤ : Filter ℝ)) (𝓝 (T.face p.1 (stdTriangleVertex (p.2 + 1))))
  upper : ∀ z, 0 < z.2 → toFun z ∈ T.face p.1 '' stdTriangleSector p.2
  lower : ∀ z, z.2 < 0 → ∃ q, q ≠ p ∧ T.side q.1 q.2 = T.side p.1 p.2 ∧
    toFun z ∈ T.face q.1 '' stdTriangleSector q.2

/-- Two sides with a common point in their open sectors agree. -/
lemma eq_of_mem_image_sector {p q : Fin T.numFaces × Fin 3} {x : S.carrier}
    (hp : x ∈ T.face p.1 '' stdTriangleSector p.2)
    (hq : x ∈ T.face q.1 '' stdTriangleSector q.2) : p = q := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨w, hw, e⟩ := hq
  obtain ⟨hfg, hzw⟩ :=
    T.eq_of_face_eq_interior (stdTriangleInterior_subset hw.1) hz.1 e
  exact Prod.ext hfg.symm
    (stdTriangleSector_inj hz (stdTriangleSector_subset_closedSector _ (hzw ▸ hw)))

/-- A preconnected set in the star off the edge which meets the sector along a side lies in it. -/
lemma subset_image_sector {p : Fin T.numFaces × Fin 3} {C : Set S.carrier} (hC : IsPreconnected C)
    (hsub : C ⊆ T.edgeStar (T.side p.1 p.2))
    (hd : Disjoint C (T.edge (T.side p.1 p.2)).inner)
    (hne : (C ∩ T.face p.1 '' stdTriangleSector p.2).Nonempty) :
    C ⊆ T.face p.1 '' stdTriangleSector p.2 := by
  refine hC.subset_left_of_subset_union (T.isOpen_face_image_sector p.1 p.2)
    (isOpen_biUnion fun q (_ : q ∈ ({p}ᶜ : Set _)) => T.isOpen_face_image_sector q.1 q.2)
    (disjoint_iUnion₂_right.2 fun q hq => disjoint_left.2 fun x hx hxq =>
      hq (T.eq_of_mem_image_sector hxq hx)) (fun x hx => ?_) hne
  rcases hsub hx with h | h
  · exact (disjoint_left.1 hd hx h).elim
  · simp only [mem_iUnion] at h
    obtain ⟨q, -, hq⟩ := h
    rcases eq_or_ne q p with rfl | hqp
    · exact .inl hq
    · exact .inr (mem_biUnion hqp hq)

/-- Small half boxes at a point of a side lie in the sector along it. -/
lemma eventually_mapsTo_sideBox_sector (k : Fin 3) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), MapsTo (sideBox k s₀) (openHalfSquare a) (stdTriangleSector k) := by
  let N : Set (ℝ × ℝ) :=
    {v | stdTriangleCoord (k + 2) (sideBox k s₀ v) < stdTriangleCoord k (sideBox k s₀ v) ∧
      stdTriangleCoord (k + 2) (sideBox k s₀ v) < stdTriangleCoord (k + 1) (sideBox k s₀ v)}
  have hc : ∀ j, Continuous fun v => stdTriangleCoord j (sideBox k s₀ v) := fun j =>
    (continuous_stdTriangleCoord j).comp (contDiff_sideBox k s₀ (n := 0)).continuous
  have hN : IsOpen N := (isOpen_lt (hc _) (hc _)).inter (isOpen_lt (hc _) (hc _))
  have h0 : ((0, 0) : ℝ × ℝ) ∈ N := by
    obtain ⟨h₀, h₁⟩ := hs₀
    simp only [N, mem_ofPred_eq, sideBox_bottom, add_zero, stdTriangleCoord_sidePath]
    fin_cases k <;> simp [Fin.add_def] <;> exact ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 hN _ h0
  filter_upwards [eventually_mapsTo_sideBox k hs₀, Ioo_mem_nhdsGT hr] with a ha har v hv
  have h := hrN (show v ∈ Metric.ball ((0, 0) : ℝ × ℝ) r from by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff,
      abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hv.1.1, hv.1.2, hv.2.1, hv.2.2, har.1, har.2])
  exact ⟨ha.2.1 v (openHalfSquare_subset _ hv) hv.2.1, h.1, h.2⟩

/-- Which half of a band about an edge goes into the sector along a side: the upper one if the
parameter of the edge grows along the side, the lower one otherwise. -/
lemma exists_band_sign (p : Fin T.numFaces × Fin 3) {b : ℝ × ℝ → S.carrier}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b) (hbe : IsOpenEmbedding b)
    (hbp : ∀ z, MarkedSurface.IsPositiveFrame (b z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z (0, 1)))
    (hbase : ∀ s, b (s, 0) = T.edge (T.side p.1 p.2) (Real.sigmoid s))
    (hstar : range b ⊆ T.edgeStar (T.side p.1 p.2)) :
    ∃ τ : ℝ, (∀ z : ℝ × ℝ, 0 < τ * z.2 → b z ∈ T.face p.1 '' stdTriangleSector p.2) ∧
      (τ = 1 ∧ T.face p.1 (stdTriangleVertex p.2) = T.edge (T.side p.1 p.2) 0 ∧
          T.face p.1 (stdTriangleVertex (p.2 + 1)) = T.edge (T.side p.1 p.2) 1 ∨
        τ = -1 ∧ T.face p.1 (stdTriangleVertex p.2) = T.edge (T.side p.1 p.2) 1 ∧
          T.face p.1 (stdTriangleVertex (p.2 + 1)) = T.edge (T.side p.1 p.2) 0) := by
  set e := T.edge (T.side p.1 p.2)
  obtain ⟨φ, hφc, hφm, hφe, -, hφd⟩ := T.exists_side_parameter_monotone p.1 p.2
  have hs₀ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set t₀ := φ (1 / 2)
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := hφm hs₀
  set c := invFun b
  have hcb : ∀ z, c (b z) = z := leftInverse_invFun hbe.injective
  have hbc : ∀ x ∈ range b, b (c x) = x := fun x hx => invFun_eq hx
  have hcc : ContinuousOn c (range b) := by
    refine (continuousOn_open_iff hbe.isOpen_range).2 fun A hA => ?_
    have : range b ∩ c ⁻¹' A = b '' A := by
      ext x
      constructor
      · rintro ⟨hx, hxA⟩
        exact ⟨c x, hxA, hbc x hx⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨mem_range_self z, by rw [mem_preimage, hcb]; exact hz⟩
    rw [this]
    exact hbe.isOpenMap A hA
  set ψ : S.carrier → ℂ := fun x => ⟨Real.sigmoid (c x).1 - t₀, (c x).2⟩ with hψ
  have heq : ψ = fun x =>
      ((Real.sigmoid (c x).1 - t₀ : ℝ) : ℂ) + ((c x).2 : ℂ) * Complex.I :=
    funext fun x => Complex.ext (by simp [hψ]) (by simp [hψ])
  have hψc : ContinuousOn ψ (range b) := by
    rw [heq]
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((continuous_sigmoid.comp_continuousOn (continuous_fst.comp_continuousOn hcc)).sub
        continuousOn_const)).add ((Complex.continuous_ofReal.comp_continuousOn
        (continuous_snd.comp_continuousOn hcc)).mul continuousOn_const)
  have hψi : InjOn ψ (range b) := fun x hx y hy h => by
    rw [← hbc x hx, ← hbc y hy]
    congr 1
    refine Prod.ext (Real.sigmoid_strictMono.injective ?_) (congrArg Complex.im h :)
    simpa [hψ] using congrArg Complex.re h
  have hline : ∀ t ∈ Ioo (0 : ℝ) 1, b (arcLogit t, 0) = e t := fun t ht => by
    rw [hbase, sigmoid_arcLogit ht]
  have hyU : e t₀ ∈ range b := ⟨_, hline t₀ ht₀⟩
  have hψ0 : ψ (e t₀) = 0 := by
    rw [← hline t₀ ht₀]
    exact Complex.ext (by simp [hψ, hcb, sigmoid_arcLogit ht₀]) (by simp [hψ, hcb])
  have hψax : ∀ x ∈ range b, (ψ x).im = 0 ↔ x ∈ e.inner := by
    rintro _ ⟨z, rfl⟩
    simp only [hψ, hcb]
    constructor
    · intro h
      rw [show z = (z.1, 0) from Prod.ext rfl h, hbase]
      exact ⟨_, ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, rfl⟩
    · rintro ⟨t, ht, hte⟩
      rw [← hbe.injective ((hline t ht).trans hte)]
  have hψre : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∈ range b → (ψ (e t)).re = t - t₀ := fun t ht _ => by
    rw [← hline t ht]
    simp [hψ, hcb, sigmoid_arcLogit ht]
  have hψd : ∀ (G : ℝ × ℝ → S.carrier) (z : ℝ × ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) 1 G z → G z ∈ range b →
      MarkedSurface.IsPositiveFrame (G z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G z (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G z (0, 1)) →
      ∃ L : ℝ × ℝ →L[ℝ] ℂ, HasStrictFDerivAt (ψ ∘ G) L z ∧ 0 < (1 : ℝ) * planeDet L := by
    intro G z hG hGz hpos
    obtain ⟨u, hu⟩ := hGz
    obtain ⟨k, hk, hiff⟩ := MarkedSurface.exists_isPositiveFrame_iff (G z)
    set B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b u
    have hB : 0 < k * (B (1, 0) 0 * B (0, 1) 1 - B (0, 1) 0 * B (1, 0) 1) := by
      have h := hbp u
      rw [hu] at h
      exact (hiff _ _).1 h
    have hBi : Injective B := MarkedSurface.injective_of_isPositiveFrame (A := B.toLinearMap)
      (u := (1, 0)) (v := (0, 1)) (fun w => ⟨w.1, w.2, by simp⟩) (hbp u)
    have hcs : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ c (G z) := by
      rw [← hu]
      refine MarkedSurface.contMDiffAt_of_rightInverse (by simp) (hb u) hBi ?_ (hcb u) ?_
      · exact hcc.continuousAt (hbe.isOpen_range.mem_nhds (mem_range_self u))
      · exact eventually_of_mem (hbe.isOpen_range.mem_nhds (mem_range_self u)) hbc
    set K : ℝ × ℝ → ℝ × ℝ := c ∘ G with hK
    have hKz : K z = u := by rw [hK, comp_apply, ← hu, hcb]
    have hKs : ContDiffAt ℝ 1 K z := ((hcs.of_le (by simp)).comp z hG).contDiffAt
    have hbK : G =ᶠ[𝓝 z] b ∘ K := eventually_of_mem
      (hG.continuousAt.preimage_mem_nhds (hbe.isOpen_range.mem_nhds ⟨u, hu⟩))
      fun w hw => (hbc _ hw).symm
    set M : ℝ × ℝ →L[ℝ] ℝ × ℝ := fderiv ℝ K z
    have hM : HasFDerivAt K M z := (hKs.differentiableAt (by simp)).hasFDerivAt
    have hGd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G z (B.comp M) := by
      refine HasMFDerivAt.congr_of_eventuallyEq ?_ hbK
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b (K z) B :=
        hKz.symm ▸ ((hb u).mdifferentiableAt (by simp)).hasMFDerivAt
      exact h1.comp z hM.hasMFDerivAt
    have hdetM : 0 < (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2 := by
      have hpos' : MarkedSurface.IsPositiveFrame (G z) (B (M (1, 0))) (B (M (0, 1))) := by
        rw [hGd.mfderiv] at hpos
        exact hpos
      have h := (hiff _ _).1 hpos'
      have hv : ∀ v : ℝ × ℝ, B v = v.1 • B (1, 0) + v.2 • B (0, 1) := fun v => by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      simp only [hv (M (1, 0)), hv (M (0, 1)), PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      by_contra hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hB.le (not_lt.1 hle)]
    set σ' := deriv Real.sigmoid u.1
    have hσ' : 0 < σ' := by
      show 0 < deriv Real.sigmoid u.1
      rw [Real.deriv_sigmoid]
      exact mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))
    have hfun : ψ ∘ G = fun w =>
        ((Real.sigmoid (K w).1 - t₀ : ℝ) : ℂ) + ((K w).2 : ℂ) * Complex.I := by
      rw [heq]; rfl
    have h1 : HasFDerivAt (fun w => (K w).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp M) z :=
      hasFDerivAt_fst.comp z hM
    have h2 : HasFDerivAt (fun w => (K w).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp M) z :=
      hasFDerivAt_snd.comp z hM
    have hσd : HasDerivAt Real.sigmoid σ' ((fun w => (K w).1) z) := by
      simp only [hKz]
      exact (differentiable_sigmoid u.1).hasDerivAt
    have hd : HasFDerivAt (ψ ∘ G)
        ((Complex.ofRealCLM.comp (σ' • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp M)) +
          (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp M)).smulRight
            Complex.I) z := by
      rw [hfun]
      exact (Complex.ofRealCLM.hasFDerivAt.comp z ((hσd.comp_hasFDerivAt z h1).sub_const t₀)).add
        ((Complex.ofRealCLM.hasFDerivAt.comp z h2).mul_const' Complex.I)
    have hcd : ContDiffAt ℝ 1 (ψ ∘ G) z := by
      rw [hfun]
      exact ((Complex.ofRealCLM.contDiff.contDiffAt).comp z
        (((contDiff_sigmoid.of_le le_top).contDiffAt.comp z
          (contDiffAt_fst.comp z hKs)).sub contDiffAt_const)).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_snd.comp z hKs)).mul
          contDiffAt_const)
    refine ⟨_, hcd.hasStrictFDerivAt' hd (by simp), ?_⟩
    simp [planeDet, Complex.mul_im]
    nlinarith [mul_pos hσ' hdetM]
  have hφi : InjOn φ (Ioo 0 1) := hφd.elim (fun d => d.1.injOn) fun d => d.1.injOn
  obtain ⟨τ, hτ, hτm, hτa, hev⟩ := T.exists_halfDisc_beside p.1 p.2 hs₀ hφc hφm hφi hφe rfl
    hbe.isOpen_range hyU hψc hψi hψ0 hψax hψre hψd
  -- one point of the half is in the sector
  obtain ⟨a, ⟨-, hUa, r, hr, hd⟩, hsec⟩ :=
    (hev.and (eventually_mapsTo_sideBox_sector p.2 hs₀)).exists
  have hw : (⟨0, τ * (r / 2)⟩ : ℂ) ∈ Metric.ball 0 r ∩ {w | 0 < τ * w.im} := by
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · rw [Complex.norm_def, Complex.normSq_mk]
      rcases hτ with rfl | rfl <;> simp [Real.sqrt_mul_self (half_pos hr).le] <;> linarith
    · show 0 < τ * (τ * (r / 2))
      rcases hτ with rfl | rfl <;> linarith
  obtain ⟨v, hv, hve⟩ := hd hw
  refine ⟨τ, ?_, ?_⟩
  · have hhalf : IsPreconnected {z : ℝ × ℝ | 0 < τ * z.2} :=
      (convex_halfSpace_gt (𝕜 := ℝ) (f := fun z : ℝ × ℝ => τ * z.2)
        ⟨fun x y => by simp [mul_add], fun c x => by simp [mul_left_comm]⟩ 0).isPreconnected
    intro z hz
    refine T.subset_image_sector (hhalf.image b hb.continuous.continuousOn)
      ((image_subset_range b _).trans hstar) (disjoint_left.2 ?_) ?_ (mem_image_of_mem b hz)
    · rintro _ ⟨z, hz, rfl⟩ hin
      have h : (c (b z)).2 = 0 := (hψax _ (mem_range_self z)).2 hin
      rw [hcb] at h
      simp [h] at hz
    · refine ⟨_, ⟨c (T.face p.1 (sideBox p.2 (1 / 2) v)), ?_, hbc _ (hUa hv)⟩, _, hsec hv, rfl⟩
      have h : (c (T.face p.1 (sideBox p.2 (1 / 2) v))).2 = τ * (r / 2) := congrArg Complex.im hve
      show 0 < τ * (c (T.face p.1 (sideBox p.2 (1 / 2) v))).2
      rw [h]
      rcases hτ with rfl | rfl <;> linarith
  · have hnot : ∀ g : ℝ → ℝ, StrictMonoOn g (Ioo 0 1) → ¬StrictAntiOn g (Ioo 0 1) := fun g hm ha =>
      lt_irrefl _ ((hm (show (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) hs₀ (by norm_num)).trans
        (ha (show (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) hs₀ (by norm_num)))
    have hp0 : e (φ 0) = T.face p.1 (stdTriangleVertex p.2) := by
      rw [hφe 0 (left_mem_Icc.2 zero_le_one), sidePath]
      simp
    have hp1 : e (φ 1) = T.face p.1 (stdTriangleVertex (p.2 + 1)) := by
      rw [hφe 1 (right_mem_Icc.2 zero_le_one), sidePath]
      simp
    rcases hτ with rfl | rfl
    · obtain ⟨-, e₀, e₁⟩ := hφd.resolve_right fun d => hnot φ (hτm (by norm_num)) d.1
      exact .inl ⟨rfl, by rw [← hp0, e₀], by rw [← hp1, e₁]⟩
    · obtain ⟨-, e₀, e₁⟩ := hφd.resolve_left fun d => hnot φ d.1 (hτa (by norm_num))
      exact .inr ⟨rfl, by rw [← hp0, e₀], by rw [← hp1, e₁]⟩

/-- The band turned by a half turn is again smooth with positive frames. -/
lemma isPositiveFrame_comp_neg {b : ℝ × ℝ → S.carrier}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b)
    (hbp : ∀ z, MarkedSurface.IsPositiveFrame (b z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z (0, 1))) (z : ℝ × ℝ) :
    MarkedSurface.IsPositiveFrame (b (-z))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun w => b (-w)) z (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun w => b (-w)) z (0, 1)) := by
  set B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b (-z)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun w => b (-w)) z
      (B.comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) :=
    HasMFDerivAt.comp (g := b) (f := fun w : ℝ × ℝ => -w) z
      ((hb (-z)).mdifferentiableAt (by simp)).hasMFDerivAt (hasFDerivAt_id z).neg.hasMFDerivAt
  obtain ⟨k, -, hiff⟩ := MarkedSurface.exists_isPositiveFrame_iff (b (-z))
  have h0 := (hiff _ _).1 (hbp (-z))
  rw [h1.mfderiv]
  change MarkedSurface.IsPositiveFrame (b (-z)) (B (-(1, 0))) (B (-(0, 1)))
  rw [hiff]
  simp only [map_neg, PiLp.neg_apply, neg_mul_neg]
  exact h0

/-- There is a band along each side on an interior edge, in any neighbourhood of the edge. -/
theorem exists_sideBand {p : Fin T.numFaces × Fin 3}
    (h : (T.edge (T.side p.1 p.2)).IsInterior) {W : Set S.carrier} (hW : IsOpen W)
    (hsub : (T.edge (T.side p.1 p.2)).inner ⊆ W) : ∃ B : T.SideBand p, range B.toFun ⊆ W := by
  obtain ⟨b, hb, hbe, hbp, hbase, hbr, hbm, hb0, hb1⟩ :=
    (T.edge (T.side p.1 p.2)).exists_band h (hW.inter (T.isOpen_edgeStar (T.side p.1 p.2)))
      fun x hx => ⟨hsub hx, .inl hx⟩
  obtain ⟨q, hqp, hq⟩ : ∃ q, q ≠ p ∧ T.side q.1 q.2 = T.side p.1 p.2 := by
    have h2 := T.ncard_interior _ h
    obtain ⟨q, hq, hne⟩ := Set.exists_ne_of_one_lt_ncard (by rw [h2]; norm_num) p
    exact ⟨q, hne, hq⟩
  have hstar : range b ⊆ T.edgeStar (T.side p.1 p.2) := fun x hx => (hbr hx).1.2
  obtain ⟨τ, hτ, hends⟩ := T.exists_band_sign p hb hbe hbp hbase hstar
  obtain ⟨τ', hτ', hends'⟩ := T.exists_band_sign q hb hbe hbp (fun s => by rw [hbase, hq])
    (hq.symm ▸ hstar)
  have hsign : τ' = -τ := by
    have hne : τ' ≠ τ := fun e => hqp (T.eq_of_mem_image_sector
      (hτ' (0, τ) (by rcases hends with ⟨h, -⟩ | ⟨h, -⟩ <;> subst h <;> simp [e]))
      (hτ (0, τ) (by rcases hends with ⟨h, -⟩ | ⟨h, -⟩ <;> subst h <;> simp)))
    rcases hends with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases hends' with ⟨h', -⟩ | ⟨h', -⟩ <;> subst h h' <;>
      simp_all
  have hline : ∀ f : ℝ → ℝ, Surjective f →
      range (fun s => b (f s, 0)) = (T.edge (T.side p.1 p.2)).inner := fun f hf => by
    simp only [hbase]
    rw [IdealArc.inner, ← Real.range_sigmoid, ← range_comp]
    exact hf.range_comp ((T.edge (T.side p.1 p.2)).toFun ∘ Real.sigmoid)
  rcases hends with ⟨rfl, e0, e1⟩ | ⟨rfl, e0, e1⟩
  · exact ⟨⟨b, hb, hbe, hbp, fun z => (hbr (mem_range_self z)).2, hbm,
      hline id surjective_id, e0.symm ▸ hb0, e1.symm ▸ hb1,
      fun z hz => hτ z (by rwa [one_mul]),
      fun z hz => ⟨q, hqp, hq, hτ' z (by rw [hsign]; linarith)⟩⟩, fun x hx => (hbr hx).1.1⟩
  · refine ⟨⟨fun z => b (-z), hb.comp contDiff_neg.contMDiff,
      hbe.comp (Homeomorph.neg (ℝ × ℝ)).isOpenEmbedding, isPositiveFrame_comp_neg hb hbp,
      fun z => (hbr (mem_range_self _)).2, fun z => hbm _, ?_, ?_, ?_, fun z hz => ?_,
      fun z hz => ⟨q, hqp, hq, hτ' (-z) ?_⟩⟩, ?_⟩
    · simpa using hline (fun s => -s) neg_surjective
    · exact e0.symm ▸ hb1.comp
        (tendsto_neg_atBot_atTop.prodMap (tendsto_top (f := fun t : ℝ => -t)))
    · exact e1.symm ▸ hb0.comp
        (tendsto_neg_atTop_atBot.prodMap (tendsto_top (f := fun t : ℝ => -t)))
    · exact hτ (-z) (by simp; linarith)
    · rw [hsign]; simp; linarith
    · rintro _ ⟨z, rfl⟩
      exact (hbr (mem_range_self _)).1.1

variable {T}

namespace SideBand

variable {p : Fin T.numFaces × Fin 3} (B : T.SideBand p)

/-- The edge of a band is interior. -/
lemma isInterior (B : T.SideBand p) : (T.edge (T.side p.1 p.2)).IsInterior := by
  intro x hx
  rw [← B.range_line] at hx
  obtain ⟨s, rfl⟩ := hx
  exact B.mem_interior _

/-- The band lies in the star of its edge. -/
lemma range_subset_edgeStar : range B.toFun ⊆ T.edgeStar (T.side p.1 p.2) := by
  rintro _ ⟨⟨s, t⟩, rfl⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨q, -, hq, hmem⟩ := B.lower (s, t) ht
    exact .inr (mem_iUnion₂.2 ⟨q, hq, hmem⟩)
  · exact .inl (B.range_line ▸ mem_range_self s)
  · exact .inr (mem_iUnion₂.2 ⟨p, rfl, B.upper (s, t) ht⟩)

/-- The band of the other side on the edge: the half turn of the band. -/
def reverse {q : Fin T.numFaces × Fin 3} (hqp : q ≠ p)
    (hq : T.side q.1 q.2 = T.side p.1 p.2) : T.SideBand q where
  toFun z := B.toFun (-z)
  contMDiff := B.contMDiff.comp contDiff_neg.contMDiff
  isOpenEmbedding := B.isOpenEmbedding.comp (Homeomorph.neg (ℝ × ℝ)).isOpenEmbedding
  isPositiveFrame := isPositiveFrame_comp_neg B.contMDiff B.isPositiveFrame
  mem_interior z := B.mem_interior _
  notMem_marked z := B.notMem_marked _
  range_line := by
    rw [hq, ← B.range_line]
    simpa [Function.comp_def] using neg_surjective.range_comp fun s => B.toFun (s, 0)
  tendsto_left := by
    rw [T.face_vertex_eq_of_side_eq hqp hq]
    exact B.tendsto_right.comp
      (tendsto_neg_atBot_atTop.prodMap (tendsto_top (f := fun t : ℝ => -t)))
  tendsto_right := by
    rw [← T.face_vertex_eq_of_side_eq hqp.symm hq.symm]
    exact B.tendsto_left.comp
      (tendsto_neg_atTop_atBot.prodMap (tendsto_top (f := fun t : ℝ => -t)))
  upper z hz := by
    obtain ⟨r, hr, hr', hmem⟩ := B.lower (-z) (by simpa using hz)
    have hcard := (T.ncard_interior _ B.isInterior).le
    obtain rfl : r = q := by_contra fun hne => by
      have h3 : ({p, q, r} : Set (Fin T.numFaces × Fin 3)).ncard ≤ 2 :=
        le_trans (Set.ncard_le_ncard (by
          rintro x (rfl | rfl | rfl)
          exacts [rfl, hq, hr']) (Set.toFinite _)) hcard
      rw [Set.ncard_eq_three.2 ⟨p, q, r, hqp.symm, hr.symm, Ne.symm hne, rfl⟩] at h3
      omega
    exact hmem
  lower z hz := ⟨p, hqp.symm, hq.symm, B.upper (-z) (by simpa using hz)⟩

/-- A closed set of bounded height has closed image in the punctured surface. -/
lemma isClosed_image {A : Set (ℝ × ℝ)} (hA : IsClosed A) {c d : ℝ}
    (hAt : ∀ z ∈ A, z.2 ∈ Icc c d) :
    IsClosed (Subtype.val ⁻¹' (B.toFun '' A) : Set S.punctured) :=
  MarkedSurface.isClosed_preimage_image_of_tendsto B.contMDiff.continuous
    (T.face_vertex_mem_marked p.1 p.2) (T.face_vertex_mem_marked p.1 (p.2 + 1)) B.tendsto_left
    B.tendsto_right hA hAt

end SideBand

end IdealTriangulation

end Canon

end
