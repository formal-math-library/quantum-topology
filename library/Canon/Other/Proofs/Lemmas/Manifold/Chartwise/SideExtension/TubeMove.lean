import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Moves inside a product tube

A diffeomorphism of the coordinate space of a chart with compact support inside it extends to the
manifold. In the product of an annulus with an interval, a motion of the annulus done at one small
height, followed by a push down of that height to zero, is such a diffeomorphism.

## Main results

* `Canon.Chartwise.exists_diffeomorph_supported`: extension by the identity;
* `Canon.Chartwise.exists_tubeMove`: the move of the product.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

/-- A compactly supported diffeomorphism of the coordinates of a chart extends by the identity. -/
theorem exists_diffeomorph_supported {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type*} [TopologicalSpace N]
    [T2Space N] [ChartedSpace F N]
    (e : OpenPartialHomeomorph E N) (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e.symm e.target) (g : E ≃ₘ[ℝ] E) {C : Set E}
    (hC : IsCompact C) (hCe : C ⊆ e.source) (hg : ∀ p ∉ C, g p = p) :
    ∃ G : N ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ N,
      (∀ p ∈ e.source, G (e p) = e (g p)) ∧ ∀ y ∉ e '' C, G y = y := by
  classical
  let D : (E ≃ₘ[ℝ] E) → N → N := fun k y => if y ∈ e.target then e (k (e.symm y)) else y
  have hgi : ∀ p ∉ C, g.symm p = p := fun p hp => by
    conv_lhs => rw [← hg p hp]
    exact g.symm_apply_apply p
  have hkeep : ∀ k : E ≃ₘ[ℝ] E, (∀ p ∉ C, k p = p) → ∀ p ∈ e.source, k p ∈ e.source :=
    fun k hk p hp => by
      by_cases h : k p ∈ C
      · exact hCe h
      · rwa [show k p = p from k.injective (hk _ h)]
  have hclosed : IsClosed (e '' C) := (hC.image_of_continuousOn (e.continuousOn.mono hCe)).isClosed
  have hout : ∀ k : E ≃ₘ[ℝ] E, (∀ p ∉ C, k p = p) → ∀ y ∉ e '' C, D k y = y :=
    fun k hk y hy => by
      by_cases h : y ∈ e.target
      · simp only [D, if_pos h]
        rw [hk _ fun hc => hy ⟨_, hc, e.right_inv h⟩, e.right_inv h]
      · exact if_neg h
  have hin : ∀ k : E ≃ₘ[ℝ] E, ∀ p ∈ e.source, D k (e p) = e (k p) := fun k p hp => by
    simp only [D, if_pos (e.map_source hp), e.left_inv hp]
  have hsmooth : ∀ k : E ≃ₘ[ℝ] E, (∀ p ∉ C, k p = p) →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (D k) := fun k hk y => by
    by_cases h : y ∈ e.target
    · have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fun z => e (k (e.symm z))) y :=
        (he.contMDiffAt (e.open_source.mem_nhds (hkeep k hk _ (e.map_target h)))).comp y
          (k.contMDiff.contMDiffAt.comp y (he'.contMDiffAt (e.open_target.mem_nhds h)))
      exact h1.congr_of_eventuallyEq (eventually_of_mem (e.open_target.mem_nhds h) fun z hz =>
        if_pos hz)
    · refine contMDiffAt_id.congr_of_eventuallyEq (eventually_of_mem
        (hclosed.isOpen_compl.mem_nhds fun hy => h ?_) (hout k hk))
      obtain ⟨p, hp, rfl⟩ := hy
      exact e.map_source (hCe hp)
  have hinv : ∀ k k' : E ≃ₘ[ℝ] E, (∀ p ∉ C, k p = p) → (∀ p ∉ C, k' p = p) →
      (∀ p, k' (k p) = p) → ∀ y, D k' (D k y) = y := fun k k' hk hk' hkk y => by
    by_cases h : y ∈ e.target
    · rw [← e.right_inv h, hin k _ (e.map_target h),
        hin k' _ (hkeep k hk _ (e.map_target h)), hkk]
    · have hy : y ∉ e '' C := fun ⟨p, hp, hpy⟩ => h (hpy ▸ e.map_source (hCe hp))
      rw [hout k hk y hy, hout k' hk' y hy]
  exact ⟨⟨⟨D g, D g.symm, hinv g g.symm hg hgi g.symm_apply_apply,
      hinv g.symm g hgi hg g.apply_symm_apply⟩, hsmooth g hg, hsmooth g.symm hgi⟩,
    hin g, hout g hg⟩

/-- In the product of an annulus with an interval, at every small height a compactly supported
diffeomorphism undoes a given motion of the annulus at that height and pushes the height down to
zero near a given compact set, never pushing higher points to zero or below. How small the height
must be depends on the interval alone. -/
theorem exists_tubeMove {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ → ∀ {a b : ℝ} (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) {K Kz : Set ℂ},
      IsCompact K → K ⊆ {z | ‖z‖ ∈ Ioo a b} → IsCompact Kz → Kz ⊆ {z | ‖z‖ ∈ Ioo a b} →
      (∀ τ, ∀ x ∉ K, T.toFun τ x = x) →
      ∃ (g : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (C : Set (ℂ × ℝ)), IsCompact C ∧
        C ⊆ {p | ‖p.1‖ ∈ Ioo a b ∧ |p.2| < δ} ∧ (∀ p ∉ C, g p = p) ∧
        (∀ z ∈ Kz, g (z, ε) = (T.invFun 1 z, 0)) ∧
        (∀ z ∈ Kz, ∀ᶠ p in 𝓝 (z, ε), (g p).2 = p.2 - ε) ∧
        ∀ p : ℂ × ℝ, ε < p.2 → 0 < (g p).2 := by
  obtain ⟨μ, hμ, hμ1, hμc, hμs⟩ := exists_contDiff_bump (isCompact_Icc (a := -(δ / 2)) (b := δ / 2))
    isOpen_Ioo (Icc_subset_Ioo (a₂ := -(3 * δ / 4)) (by linarith)
      (show δ / 2 < 3 * δ / 4 by linarith))
  have hμ1' : ∀ t, |t| ≤ δ / 2 → μ t = 1 := fun t ht => hμ1.self_of_nhdsSet t (abs_le.1 ht)
  obtain ⟨M, hM⟩ := hμc.deriv.exists_bound_of_continuous (hμ.continuous_deriv (by simp))
  refine ⟨min (δ / 2) (1 / (|M| + 1)), by positivity,
    fun ε hε hεlt a b T K Kz hK hKab hKz hKzab hfix => ?_⟩
  have hinvfix : ∀ τ, ∀ x ∉ K, T.invFun τ x = x := fun τ x hx => by
    conv_lhs => rw [← hfix τ x hx]
    exact T.left_inv τ x
  have hK' : ∀ τ, ∀ x ∈ K, T.invFun τ x ∈ K := fun τ x hx => by
    by_contra h
    exact h (by rw [show T.invFun τ x = x by rw [← hfix τ _ h, T.right_inv]]; exact hx)
  have hopen : IsOpen {z : ℂ | ‖z‖ ∈ Ioo a b} := isOpen_Ioo.preimage continuous_norm
  obtain ⟨bump, hbump, hbump1, hbumpc, hbumps⟩ :=
    exists_contDiff_bump (hK.union hKz) hopen (union_subset hKab hKzab)
  set lam : ℂ → ℝ := Real.smoothTransition ∘ bump
  have hlam : ContDiff ℝ ∞ lam := Real.smoothTransition.contDiff.comp hbump
  have hlamc : HasCompactSupport lam := hbumpc.comp_left Real.smoothTransition.zero
  have hlams : tsupport lam ⊆ {z | ‖z‖ ∈ Ioo a b} :=
    (tsupport_comp_subset Real.smoothTransition.zero bump).trans hbumps
  have hlam1' : ∀ z ∈ K ∪ Kz, lam z = 1 := fun z hz => by
    simp [lam, hbump1.self_of_nhdsSet z hz]
  have hlame : ∀ z ∈ K ∪ Kz, ∀ᶠ y in 𝓝 z, lam y = 1 := fun z hz =>
    (hbump1.filter_mono (nhds_le_nhdsSet hz)).mono fun y hy => by simp [lam, hy]
  have hlam01 : ∀ z, |lam z| ≤ 1 := fun z => abs_le.2
    ⟨(neg_nonpos.2 zero_le_one).trans (Real.smoothTransition.nonneg _),
      Real.smoothTransition.le_one _⟩
  have hεδ : |ε| ≤ δ / 2 := by rw [abs_of_pos hε]; exact (hεlt.trans_le (min_le_left _ _)).le
  have hsmall : ∀ z t, |ε * lam z * deriv μ t| < 1 := fun z t => by
    have h1 : ε * (1 * (|M| + 1)) < 1 := by
      have := mul_lt_mul_of_pos_right (hεlt.trans_le (min_le_right _ _))
        (show 0 < |M| + 1 by positivity)
      rwa [one_div, inv_mul_cancel₀ (by positivity), ← one_mul (|M| + 1)] at this
    rw [abs_mul, abs_mul, abs_of_pos hε, mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hε.le) h1
    refine mul_le_mul (hlam01 z) ?_ (abs_nonneg _) zero_le_one
    exact ((Real.norm_eq_abs _).symm.le.trans (hM t)).trans (by linarith [le_abs_self M])
  -- the push down along the fibres
  let f : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, p.2 - ε * lam p.1 * μ p.2)
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk
    (contDiff_snd.sub ((contDiff_const.mul (hlam.comp contDiff_fst)).mul (hμ.comp contDiff_snd)))
  have hfib : ∀ z t, HasDerivAt (fun u => u - ε * lam z * μ u) (1 - ε * lam z * deriv μ t) t :=
    fun z t => (hasDerivAt_id' t).sub ((hμ.differentiable (by simp) t).hasDerivAt.const_mul _)
  have hfpos : ∀ z t, 0 < 1 - ε * lam z * deriv μ t := fun z t => by
    linarith [(abs_lt.1 (hsmall z t)).2]
  have hfmono : ∀ z, StrictMono fun u => u - ε * lam z * μ u := fun z =>
    strictMono_of_hasDerivAt_pos (hfib z) (hfpos z)
  have hμout : ∀ t, t ∉ Ioo (-(3 * δ / 4)) (3 * δ / 4) → μ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hμs h)
  have hfbij : Bijective f := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
      simp only [f] at h1 h2
      exact Prod.ext h1 ((hfmono q.1).injective (by simpa only [h1] using h2))
    · set r := |q.2| + 3 * δ / 4
      have hr : 3 * δ / 4 ≤ r := le_add_of_nonneg_left (abs_nonneg _)
      have hq : q.2 ∈ Icc (-r - ε * lam q.1 * μ (-r)) (r - ε * lam q.1 * μ r) := by
        rw [hμout r fun h => h.2.not_ge hr, hμout (-r) fun h => h.1.not_ge (neg_le_neg hr),
          mul_zero, sub_zero, sub_zero]
        have hrq : |q.2| ≤ r := le_add_of_nonneg_right (by linarith)
        constructor <;> linarith [neg_abs_le q.2, le_abs_self q.2]
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := -r) (b := r) (by linarith)
        (f := fun u => u - ε * lam q.1 * μ u) (continuous_id.sub
          (continuous_const.mul hμ.continuous)).continuousOn hq
      exact ⟨(q.1, t), Prod.ext rfl ht⟩
  have hfloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ f := fun p => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hf.contMDiff.contMDiffOn
      (mem_univ p) ?_
    rw [mfderiv_eq_fderiv]
    have hd := (hf.differentiable (by simp) p).hasFDerivAt
    have hi : Injective (fderiv ℝ f p) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : v.1 = 0 := by
        have : fderiv ℝ f p v = 0 := hv
        have h := congrArg Prod.fst this
        have h' := (((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt (x := f p)).comp p hd).fderiv
        rw [show (ContinuousLinearMap.fst ℝ ℂ ℝ ∘ f) = Prod.fst from funext fun q => rfl,
          fderiv_fst] at h'
        exact (DFunLike.congr_fun h' v).trans h
      have h2 : HasDerivAt (fun u => (f (p.1, u)).2) ((fderiv ℝ f p (0, 1)).2) p.2 := by
        have hline : HasDerivAt (fun u : ℝ => (p.1, u)) ((0 : ℂ), (1 : ℝ)) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
        exact ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt p.2
          (hd.comp_hasDerivAt p.2 hline))
      have h3 : (fderiv ℝ f p (0, 1)).2 = 1 - ε * lam p.1 * deriv μ p.2 := h2.unique (hfib _ _)
      have hv' : v = v.2 • ((0 : ℂ), (1 : ℝ)) := Prod.ext (by simp [h1]) (by simp)
      rw [hv', map_smul] at hv
      have h4 := congrArg Prod.snd hv
      simp only [Prod.smul_snd, h3, smul_eq_mul, Prod.snd_zero] at h4
      rw [hv', (mul_eq_zero.1 h4).resolve_right (hfpos _ _).ne', zero_smul]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ f p).toLinearMap)).1 hi⟩
  let τ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := hfloc.diffeomorphOfBijective hfbij
  have hτ : ∀ p, τ p = f p := fun p => rfl
  -- the motion at the height
  obtain ⟨χ, hχ, hχ1, hχc, hχs⟩ := exists_contDiff_bump (isCompact_singleton (x := ε))
    isOpen_Ioo (singleton_subset_iff.2 (show ε ∈ Ioo 0 δ from
      ⟨hε, by linarith [abs_le.1 hεδ]⟩))
  have hT : ContDiff ℝ ∞ fun q : ℝ × ℂ => T.invFun q.1 q.2 := contMDiff_iff_contDiff.1 (by
    have := T.contMDiff_invFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this)
  have hT' : ContDiff ℝ ∞ fun q : ℝ × ℂ => T.toFun q.1 q.2 := contMDiff_iff_contDiff.1 (by
    have := T.contMDiff_toFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this)
  let m : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    { toFun := fun p => (T.invFun (χ p.2) p.1, p.2)
      invFun := fun p => (T.toFun (χ p.2) p.1, p.2)
      left_inv := fun p => Prod.ext (T.right_inv _ _) rfl
      right_inv := fun p => Prod.ext (T.left_inv _ _) rfl
      contMDiff_toFun := ((hT.comp ((hχ.comp contDiff_snd).prodMk contDiff_fst)).prodMk
        contDiff_snd).contMDiff
      contMDiff_invFun := ((hT'.comp ((hχ.comp contDiff_snd).prodMk contDiff_fst)).prodMk
        contDiff_snd).contMDiff }
  have hm : ∀ p : ℂ × ℝ, m p = (T.invFun (χ p.2) p.1, p.2) := fun p => rfl
  refine ⟨m.trans τ, tsupport lam ×ˢ Icc (-(3 * δ / 4)) (3 * δ / 4) ∪ K ×ˢ tsupport χ,
    (hlamc.isCompact.prod isCompact_Icc).union (hK.prod hχc.isCompact), ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨z, t⟩ (⟨hz, ht⟩ | ⟨hz, ht⟩)
    · exact ⟨hlams hz, abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · exact ⟨hKab hz, abs_lt.2 ⟨by linarith [(hχs ht).1], (hχs ht).2⟩⟩
  · intro p hp
    simp only [mem_union, mem_prod, not_or, not_and] at hp
    have hmp : m p = p := by
      rw [hm]
      refine Prod.ext ?_ rfl
      by_cases h : p.1 ∈ K
      · rw [image_eq_zero_of_notMem_tsupport (hp.2 h)]
        conv_lhs => rw [← T.zero p.1]
        exact T.left_inv 0 p.1
      · exact hinvfix _ _ h
    change τ (m p) = p
    rw [hmp, hτ]
    refine Prod.ext rfl ?_
    change p.2 - ε * lam p.1 * μ p.2 = p.2
    by_cases h : p.1 ∈ tsupport lam
    · rw [hμout _ fun hh => hp.1 h (Ioo_subset_Icc_self hh)]; ring
    · rw [image_eq_zero_of_notMem_tsupport h]; ring
  · intro z hz
    change τ (m (z, ε)) = _
    have hz' : lam (T.invFun 1 z) = 1 := hlam1' _ (by
      by_cases h : z ∈ K
      · exact Or.inl (hK' 1 z h)
      · rw [hinvfix 1 z h]; exact Or.inr hz)
    rw [hm, hτ, hχ1.self_of_nhdsSet ε rfl]
    refine Prod.ext rfl ?_
    change ε - ε * lam (T.invFun 1 z) * μ ε = 0
    rw [hz', hμ1' ε hεδ]; ring
  · intro z hz
    have hTε : T.invFun (χ ε) z ∈ K ∪ Kz := by
      by_cases h : z ∈ K
      · exact Or.inl (hK' _ z h)
      · rw [hinvfix _ z h]; exact Or.inr hz
    have h1 : Continuous fun p : ℂ × ℝ => T.invFun (χ p.2) p.1 :=
      hT.continuous.comp ((hχ.continuous.comp continuous_snd).prodMk continuous_fst)
    have h2 : ∀ᶠ p : ℂ × ℝ in 𝓝 (z, ε), |p.2| < δ / 2 := by
      refine continuous_snd.abs.tendsto (z, ε) |>.eventually_lt_const ?_
      rw [abs_of_pos hε]
      exact hεlt.trans_le (min_le_left _ _)
    filter_upwards [(h1.tendsto (z, ε)).eventually (hlame _ hTε), h2] with p hp1 hp2
    change p.2 - ε * lam (T.invFun (χ p.2) p.1) * μ p.2 = _
    rw [hp1, hμ1' _ hp2.le]; ring
  · intro p hp
    change 0 < p.2 - ε * lam (T.invFun (χ p.2) p.1) * μ p.2
    set w := T.invFun (χ p.2) p.1
    have hμε : μ ε = 1 := hμ1' ε hεδ
    have hle : lam w ≤ 1 := Real.smoothTransition.le_one _
    have := hfmono w hp
    simp only [hμε] at this
    nlinarith

end Canon.Chartwise
