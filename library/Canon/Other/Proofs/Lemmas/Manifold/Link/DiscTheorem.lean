import Canon.Other.Proofs.Lemmas.Manifold.Interior.Window
import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# The disc theorem by motions fixed outside an open set

In a connected open set of interior points of an oriented three-manifold with boundary any
positively embedded small ball is carried to any other, parameter by parameter, by a motion that
fixes every point outside the set.
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]

omit [IsManifold J ∞ M] [T2Space M] in
/-- The inverse motion fixes what the motion fixes. -/
lemma LinkMotion.invFun_eq_of_toFun_eq (T : LinkMotion J M) {s : ℝ} {x : M}
    (h : T.toFun s x = x) : T.invFun s x = x := by
  conv_lhs => rw [← h]
  exact T.left_inv s x

omit [IsManifold J ∞ M] in
/-- A supported diffeotopy of space, read in an embedded copy, is a motion. -/
theorem exists_motion_of_isSupportedDiffeotopic {χ : V → M} (hχ : ContMDiff (𝓡 3) J ∞ χ)
    (hemb : Topology.IsOpenEmbedding χ) (hbij : ∀ q, Bijective (mfderiv (𝓡 3) J χ q))
    {G : V → V} (hG : IsSupportedDiffeotopic G) :
    ∃ T : LinkMotion J M, (∀ q, T.toFun 1 (χ q) = χ (G q)) ∧
      ∃ K ⊆ range χ, IsCompact K ∧ ∀ s x, x ∉ K → T.toFun s x = x := by
  obtain ⟨g, C, hC, hg, hgC, hg0, rfl, hgi, hgd⟩ := hG
  have hgt : ∀ t, ContDiff ℝ ∞ (g t) := fun t => hg.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ψ, hψ, hψg, hgψ⟩ := exists_inverse_family hg
    (fun t => ⟨hgi t, surjective_of_eq_id_outside (hgt t) (hgd t) hC (hgC t)⟩) hgd
  have hψC : ∀ s q, q ∉ C → ψ s q = q := fun s q hq => by
    conv_lhs => rw [← hgC s q hq, hψg]
  have hinv : ∀ {P Q : ℝ → V → V}, (∀ s q, P s (Q s q) = q) → ∀ s x,
      extendById χ (P s) (extendById χ (Q s) x) = x := fun {P Q} h s x => by
    by_cases hx : x ∈ range χ
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply hemb.injective, extendById_apply hemb.injective, h]
    · simp only [extendById, extend_apply' _ _ _ hx, id]
  refine ⟨{ toFun := fun s => extendById χ (g s)
            invFun := fun s => extendById χ (ψ s)
            contMDiff_toFun := contMDiff_extendById hχ hemb hbij hg hC hgC
            contMDiff_invFun := contMDiff_extendById hχ hemb hbij hψ hC hψC
            left_inv := hinv hψg
            right_inv := hinv hgψ
            zero := fun x => ?_
            boundary := fun s x hx => ?_ },
    fun q => extendById_apply hemb.injective _ q, χ '' C, image_subset_range _ _,
    hC.image hχ.continuous, fun s x hx => extendById_of_notMem hemb hgC hx⟩
  · by_cases hx : x ∈ range χ
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply hemb.injective, hg0]
    · exact extend_apply' _ _ _ hx
  · have hnot : x ∉ χ '' C := fun ⟨y, _, hy⟩ =>
      (J.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx (hy ▸
        (hχ.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
          (hbij y).surjective BoundarylessManifold.isInteriorPoint)
    filter_upwards [(hC.image hχ.continuous).isClosed.isOpen_compl.mem_nhds hnot] with y hy
    exact extendById_of_notMem hemb hgC hy

/-- In a connected open set of interior points any point is carried to any other by a motion that
fixes every point outside some compact part of the set. -/
theorem exists_motion_apply_eq {Ω : Set M} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hint : ∀ x ∈ Ω, J.IsInteriorPoint x) {x y : M} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ∃ T : LinkMotion J M,
      (∃ K ⊆ Ω, IsCompact K ∧ ∀ s z, z ∉ K → T.toFun s z = z) ∧ T.toFun 1 x = y := by
  refine hc.induction₂' (fun x y => ∃ T : LinkMotion J M,
      (∃ K ⊆ Ω, IsCompact K ∧ ∀ s z, z ∉ K → T.toFun s z = z) ∧ T.toFun 1 x = y)
    (fun z hz => ?_) (fun _ _ _ _ _ _ ⟨T, ⟨K, hK, hKc, hT⟩, hTx⟩ ⟨S, ⟨K', hK', hK'c, hS⟩, hSy⟩ =>
      ⟨T.trans S, ⟨K ∪ K', union_subset hK hK', hKc.union hK'c, fun s z hz => ?_⟩,
      show S.toFun 1 (T.toFun 1 _) = _ by rw [hTx, hSy]⟩) hx hy
  swap
  · show S.toFun s (T.toFun s z) = z
    rw [mem_union, not_or] at hz
    rw [hT s z hz.1, hS s z hz.2]
  have hw := exists_window (J := J) (hint z hz) (hΩ.mem_nhds hz)
  rw [finrank_euclideanSpace_fin] at hw
  obtain ⟨χ, hχ, hχe, hχb, hχ0, hφU, -⟩ := hw
  let g : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((g.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (g.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hnear : ∀ᶠ v in 𝓝 (0 : V), ∃ T : LinkMotion J M,
      (∃ K ⊆ Ω, IsCompact K ∧ ∀ s w, w ∉ K → T.toFun s w = w) ∧ T.toFun 1 z = χ v := by
    filter_upwards [closedBall_mem_nhds (0 : V) (show (0 : ℝ) < 1 / (2 * (C + 1)) by positivity)]
      with v hv
    rw [mem_closedBall_zero_iff] at hv
    have hG : IsSupportedDiffeotopic fun q => q + g q • v := by
      refine isSupportedDiffeotopic_add (g.contDiff.smul contDiff_const) (fun q => ?_)
        g.hasCompactSupport.smul_right
      rw [← NNReal.coe_le_coe, coe_nnnorm,
        fderiv_smul_const (g.contDiffAt (n := ⊤) |>.differentiableAt (by simp)),
        ContinuousLinearMap.norm_smulRight_apply]
      calc ‖fderiv ℝ g q‖ * ‖v‖ ≤ (C + 1) * (1 / (2 * (C + 1))) :=
            mul_le_mul ((hC q).trans (by linarith)) hv (norm_nonneg _) (by positivity)
        _ = ((1 / 2 : NNReal) : ℝ) := by push_cast; field_simp
    obtain ⟨T, hT, K, hK, hKc, hfix⟩ := exists_motion_of_isSupportedDiffeotopic hχ hχe hχb hG
    refine ⟨T, ⟨K, hK.trans hφU, hKc, hfix⟩, ?_⟩
    have h := hT 0
    rw [g.one_of_mem_closedBall (mem_closedBall_self zero_le_one), one_smul, zero_add] at h
    rwa [hχ0] at h
  refine nhdsWithin_le_nhds ?_
  rw [← hχ0, ← hχe.map_nhds_eq]
  refine mem_map.2 ?_
  filter_upwards [hnear] with v ⟨T, hT, hTz⟩
  rw [hχ0]
  obtain ⟨K, hK, hKc, hfix⟩ := hT
  exact ⟨⟨T, ⟨K, hK, hKc, hfix⟩, hTz⟩, T.symm,
    ⟨K, hK, hKc, fun s w hw => T.invFun_eq_of_toFun_eq (hfix s w hw)⟩,
    show T.invFun 1 (χ v) = z by rw [← hTz, T.left_inv]⟩

/-- Two positive embeddings of space are carried onto each other, near the origin, by a motion
that fixes every point outside a compact part of a connected open set of interior points about
their centres. -/
theorem exists_motion_germ {o : ManifoldOrientation J M} {φ ψ : V → M}
    (hφ : Skein.IsPositiveEmbedding o φ) (hψ : Skein.IsPositiveEmbedding o ψ) {Ω : Set M}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hint : ∀ x ∈ Ω, J.IsInteriorPoint x)
    (hφ0 : φ 0 ∈ Ω) (hψ0 : ψ 0 ∈ Ω) :
    ∃ (T : LinkMotion J M) (r : ℝ), 0 < r ∧
      (∃ K ⊆ Ω, IsCompact K ∧ ∀ s z, z ∉ K → T.toFun s z = z) ∧
      ∀ v ∈ ball (0 : V) r, T.toFun 1 (φ v) = ψ v := by
  obtain ⟨S, ⟨K₀, hK₀, hK₀c, hS⟩, hS0⟩ := exists_motion_apply_eq hΩ hc hint hφ0 hψ0
  -- a small positive window at the target
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (hΩ.preimage hψ.1.continuous) 0 hψ0
  set δ₀ := ρ / 9
  have hδ₀ : δ₀ ≠ 0 := by positivity
  set b : V → V := Skein.boxMap δ₀ δ₀
  set χ : V → M := ψ ∘ b with hχdef
  have hb0 : b 0 = 0 := by
    simp only [b]
    rw [Skein.boxMap_of_mem (by simp [Skein.modelBox])]
    ext i; fin_cases i <;> simp
  have hbs : ContDiff ℝ ∞ b := Skein.contDiff_boxMap _ _
  have hχ : ContMDiff (𝓡 3) J ∞ χ := hψ.2.1.comp hbs.contMDiff
  have hbe : Topology.IsOpenEmbedding b :=
    .of_continuous_injective_isOpenMap hbs.continuous (Skein.injective_boxMap hδ₀ hδ₀)
      (isOpenMap_of_bijective_mfderiv (I := 𝓡 3) (hbs.contMDiff.of_le (by simp)) fun q => by
        rw [mfderiv_eq_fderiv]; exact Skein.bijective_fderiv_boxMap hδ₀ hδ₀ q)
  have hχe : Topology.IsOpenEmbedding χ := hψ.1.comp hbe
  have hχb : ∀ q, Bijective (mfderiv (𝓡 3) J χ q) := fun q => by
    rw [hχdef, mfderiv_comp q (hψ.2.1.mdifferentiableAt (by simp))
      (hbs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hψ.bijective_mfderiv _).comp (Skein.bijective_fderiv_boxMap hδ₀ hδ₀ q)
  have hχΩ : range χ ⊆ Ω := by
    rintro _ ⟨q, rfl⟩
    refine hρsub (mem_ball_zero_iff.2 ?_)
    obtain ⟨h₀, h₁, h₂⟩ := Skein.abs_boxMap_lt hδ₀ hδ₀ q
    rw [abs_of_pos (show 0 < δ₀ by positivity)] at h₀ h₁ h₂
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hρ, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    calc _ < (3 * δ₀) ^ 2 + (3 * δ₀) ^ 2 + (3 * δ₀) ^ 2 := by gcongr
      _ ≤ ρ ^ 2 := by simp only [δ₀]; ring_nf; nlinarith [sq_nonneg ρ]
  have hχpos : PreservesOrientationAt (standardOrientation 3) o χ 0 := by
    refine PreservesOrientationAt.comp ?_
      (Skein.preservesOrientationAt_boxMap hδ₀ (show 0 < δ₀ by positivity))
      (hψ.2.1.mdifferentiableAt (by simp)) (hbs.contMDiff.mdifferentiableAt (by simp))
    exact hψ.isOrientationPreserving _
  -- every positive germ there is carried into the window
  have key : ∀ η : V → M, Skein.IsPositiveEmbedding o η → η 0 = ψ 0 →
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ T : LinkMotion J M,
        (∃ K ⊆ Ω, IsCompact K ∧ ∀ s z, z ∉ K → T.toFun s z = z) ∧
        ∀ x ∈ closedBall (0 : V) 1, T.toFun 1 (χ x) = η (d • x) := by
    intro η hη hη0
    have hU : IsOpen (η ⁻¹' range χ) := hχe.isOpen_range.preimage hη.1.continuous
    have h0U : (0 : V) ∈ η ⁻¹' range χ := ⟨0, by simp [hχdef, hb0, hη0]⟩
    set f : V → V := invFun χ ∘ η
    have hχf : ∀ v ∈ η ⁻¹' range χ, χ (f v) = η v := fun v hv => invFun_eq hv
    have hfs : ContDiffOn ℝ ∞ f (η ⁻¹' range χ) := fun v hv => by
      obtain ⟨q, hq⟩ := (hv : η v ∈ range χ)
      have hi : ContMDiffAt J (𝓡 3) ∞ (invFun χ) (η v) :=
        hq ▸ contMDiffAt_invFun hχ hχe (hχb q)
      exact (contMDiffAt_iff_contDiffAt.1 (hi.comp v (hη.2.1 v))).contDiffWithinAt
    have hf0 : f 0 = 0 := hχe.injective ((hχf 0 h0U).trans (by simp [hχdef, hb0, hη0]))
    have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) f 0 :=
      ((hfs.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).mdifferentiableAt
    have hev : η =ᶠ[𝓝 0] χ ∘ f := by
      filter_upwards [hU.mem_nhds h0U] with v hv using (hχf v hv).symm
    have hd : differential (𝓡 3) J η 0 = differential (𝓡 3) J (χ ∘ f) 0 := hev.mfderiv_eq
    have hbijf : Bijective (differential (𝓡 3) (𝓡 3) f 0) := by
      have hb := hη.bijective_mfderiv 0
      rw [hev.mfderiv_eq, mfderiv_comp 0 (hχ.mdifferentiableAt (by simp)) hfd] at hb
      exact (Function.Bijective.of_comp_iff' (hχb _) _).1 hb
    have hdet : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap := by
      rw [← Skein.Closure.differential_eq_fderiv, ← preservesOrientation_self_iff_det_pos]
      exact PreservesOrientationAt.of_comp_left (by rw [hf0]; exact hχpos)
        (PreservesOrientationAt.congr (hη.isOrientationPreserving 0) hev.symm)
        (hχ.mdifferentiableAt (by simp)) hfd
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0U
    filter_upwards [LocalDiffeotopy.exists_isSupportedDiffeotopic_germ hU h0U hfs hf0 hdet one_pos,
      Ioo_mem_nhdsGT hr] with d ⟨G, hG, hGe⟩ hd
    obtain ⟨T, hT, K, hK, hKc, hfix⟩ := exists_motion_of_isSupportedDiffeotopic hχ hχe hχb hG
    refine ⟨T, ⟨K, hK.trans hχΩ, hKc, hfix⟩, fun x hx => ?_⟩
    rw [hT, hGe x hx]
    refine hχf _ (hrU (mem_ball_zero_iff.2 ?_))
    rw [norm_smul, Real.norm_of_nonneg hd.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hd.1.le (mem_closedBall_zero_iff.1 hx)) hd.2
  obtain ⟨d, ⟨⟨T, ⟨K₁, hK₁, hK₁c, hT⟩, hTe⟩, ⟨R, ⟨K₂, hK₂, hK₂c, hR⟩, hRe⟩⟩, hd⟩ :=
    (((key _ (hφ.comp_motion S 1) hS0).and
    (key _ hψ rfl)).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨S.trans (T.symm.trans R), d, hd, ⟨K₀ ∪ (K₁ ∪ K₂), union_subset hK₀ (union_subset hK₁ hK₂),
    hK₀c.union (hK₁c.union hK₂c), fun s z hz => ?_⟩, fun v hv => ?_⟩
  · show R.toFun s (T.invFun s (S.toFun s z)) = z
    simp only [mem_union, not_or] at hz
    rw [hS s z hz.1, T.invFun_eq_of_toFun_eq (hT s z hz.2.1), hR s z hz.2.2]
  · show R.toFun 1 (T.invFun 1 (S.toFun 1 (φ v))) = ψ v
    have hx : d⁻¹ • v ∈ closedBall (0 : V) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt hd),
        inv_mul_le_one₀ hd]
      exact (mem_ball_zero_iff.1 hv).le
    have h1 : T.toFun 1 (χ (d⁻¹ • v)) = S.toFun 1 (φ v) := by
      simpa [smul_inv_smul₀ (ne_of_gt (show (0 : ℝ) < d from hd))] using hTe _ hx
    rw [← h1, T.left_inv]
    simpa [smul_inv_smul₀ (ne_of_gt (show (0 : ℝ) < d from hd))] using hRe _ hx

end Canon
