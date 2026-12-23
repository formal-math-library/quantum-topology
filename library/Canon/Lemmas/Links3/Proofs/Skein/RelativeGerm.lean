import Canon.Lemmas.Skein.RelFibred.CollarShadow
import Canon.Lemmas.Skein.RelFibred.Curves
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.GermTube
import Canon.Lemmas.MixedLemmas.Skein.SectionFraming
import Canon.Skein.NLink

/-!
# Relative band germs and relative framed links

A relative band germ is a family of annuli and of rectangles of which only the centre lines have to
be embedded. The theorems of this file say that this is the same as a family all of whose thin bands
are framed links, in each of the three forms in which the library has framed links with ends.

## Main results

* `isRelBandGerm_iff_isBandSystem`: a relative band germ is a family of bands whose thin bands are
  pairwise disjoint embedded annuli and rectangles, the rectangles meeting the boundary exactly in
  their ends.
* `isRelBandGerm_iff_isRelLinkParam`: its thin bands are relative framed links.
* `isRelBandGerm_iff_isNLinkParam`: if the ends lie in the marking `N`, in its direction, then its
  thin bands are `N`-links.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.RelFibred Skein.KRel

namespace Published3.Links.RelativeGerm

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {p : W → F} {s : F → W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

omit [T2Space W] [IsManifold I ∞ W] in
/-- A point of a collar band lies on the boundary exactly if its depth is `0`. -/
theorem mem_boundary_collarBand_iff (hps : Fibred.IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (i : Fin k) {σ t : ℝ} (hσ : σ ≤ 1) (ht : |t| ≤ 1) :
    collarBand s (χ i) (σ, t) ∈ I.boundary W ↔ σ ≤ 0 := by
  rw [← hst.isBoundaryPoint_symm_halfPoint_iff i hσ ht]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi => ?_
    exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 h (hps.isInteriorPoint_section hi)
  · refine (I.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi => ?_
    have h1 := hps.isInteriorPoint_proj hi
    rw [proj_collarBand hps.proj_section] at h1
    exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 h h1

/-- The thin bands of a relative band germ are a system of bands. -/
theorem exists_isBandSystem_thinBand (hps : Fibred.IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (h : IsRelBandGerm I s χ δ b a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε → IsBandSystem I (thinBand w b) (thinBand w a) := by
  set D : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hD
  have hDu : UniqueDiffOn ℝ D :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hDc : Convex ℝ D := (convex_Icc 0 1).prod (convex_Icc (-1) 1)
  have hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b i q.2 := fun i =>
    (h.isBandGerm.1 i).comp contDiff_snd.contMDiff
  have ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a j q.2) (univ ×ˢ D) :=
    fun j => (h.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  obtain ⟨hδ, hδ', hcol⟩ := h.isCollared
  -- the centre lines
  set K₀ : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) with hK₀
  have hK₀c : IsCompact K₀ := isCompact_Icc.prod isCompact_singleton
  have hK₀D : K₀ ⊆ D := fun q hq => ⟨hq.1, by rw [show q.2 = 0 from hq.2]; norm_num⟩
  have hdist : ∀ q : ℝ × ℝ, dist q (q.1, 0) = |q.2| := fun q => by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg _)]
  -- the widths
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ => b) hb
    fun _ _ => h.isBandGerm
  have h2 : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ D, |q.2| < ε →
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) D q) := fun j => by
    obtain ⟨ε, hε, hi⟩ := exists_pos_forall_injective_mfderivWithin_slice_prod hDu (ha j)
      (K₀ := {0} ×ˢ K₀) (isCompact_singleton.prod hK₀c) (fun q hq => ⟨mem_univ _, hK₀D hq.2⟩)
      (fun q hq => by
        have h0 := h.injective_mfderivWithin j q.2.1 hq.2.1
        rwa [show (q.2.1, (0 : ℝ)) = q.2 from Prod.ext rfl (show q.2.2 = 0 from hq.2.2).symm] at h0)
    refine ⟨ε, hε, fun q hq hqε => hi (0, q) ⟨?_, mem_univ _, hq⟩⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨(0, (q.1, 0)), ⟨rfl, hq.1, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, hdist, max_eq_right (abs_nonneg _)]
    exact hqε
  choose ε₂ hε₂ h2 using h2
  obtain ⟨ε₂', hε₂', hle₂⟩ := NormalBand.exists_pos_forall_le ε₂ hε₂
  obtain ⟨ε₃, hε₃, h3⟩ := exists_pos_forall_eq_slice_prod hDu hDc ha (K := {0} ×ˢ D)
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)) (fun q hq => ⟨mem_univ _, hq.2⟩)
    (h := fun q => |q.2.2|) (by fun_prop)
    (by
      rintro i j ⟨u, σ, t⟩ ⟨hu, hσ, -⟩ ⟨u', σ', t'⟩ ⟨hu', hσ', -⟩ ht ht' hne heq
      obtain rfl : t = 0 := abs_nonpos_iff.1 ht
      obtain rfl : t' = 0 := abs_nonpos_iff.1 ht'
      obtain rfl : u = u' := hne
      obtain ⟨hij, rfl⟩ := h.core_injective i j σ hσ σ' hσ' heq
      exact ⟨hij, rfl⟩)
    (by
      rintro j ⟨u, σ, t⟩ ⟨hu, hσ, -⟩ ht
      obtain rfl : t = 0 := abs_nonpos_iff.1 ht
      exact h.injective_mfderivWithin j σ hσ)
  have h4 : ∀ q : Fin n × Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ σ t, |t| ≤ ε → ∀ r ∈ D, |r.2| < ε →
      b q.1 (σ, t) ≠ a q.2 r := fun q => by
    obtain ⟨ε, hε, hi⟩ := exists_pos_forall_strip_ne_rect (f := fun _ => b q.1)
      (g := fun _ => a q.2) (hb q.1).continuous (fun _ _ => h.isBandGerm.2.1 q.1)
      (ha q.2).continuousOn hK₀c hK₀D (fun _ _ σ r hr => by
        have h0 := h.core_ne q.1 q.2 σ r.1 hr.1
        rwa [show (r.1, (0 : ℝ)) = r from Prod.ext rfl (show r.2 = 0 from hr.2).symm] at h0)
    exact ⟨ε, hε, fun σ t ht r hr hrε => hi 0 (by simp) σ t ht r hr (r.1, 0) ⟨hr.1, rfl⟩
      ((hdist r).trans_lt hrε)⟩
  choose ε₄ hε₄ h4 using h4
  obtain ⟨ε₄', hε₄', hle₄⟩ := NormalBand.exists_pos_forall_le ε₄ hε₄
  have h5 : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ D, δ ≤ q.1 → q.1 ≤ 1 - δ → |q.2| < ε →
      a j q ∈ I.interior W := fun j => by
    obtain ⟨ε, hε, hi⟩ := exists_pos_forall_rect_mem (g := fun _ => a j) (ha j).continuousOn
      (I.isOpen_interior (n := ∞) (by simp)) (K₀ := Icc δ (1 - δ) ×ˢ ({0} : Set ℝ))
      (isCompact_Icc.prod isCompact_singleton)
      (fun q hq => hK₀D ⟨⟨hδ.le.trans hq.1.1, hq.1.2.trans (by linarith)⟩, hq.2⟩)
      (fun _ _ q hq => by
        have h0 := h.isInteriorPoint j q.1 ⟨hδ.trans_le hq.1.1, hq.1.2.trans_lt (by linarith)⟩
        rwa [show (q.1, (0 : ℝ)) = q from Prod.ext rfl (show q.2 = 0 from hq.2).symm] at h0)
    exact ⟨ε, hε, fun q hq h1 h2 hqε => hi 0 (by simp) q hq (q.1, 0) ⟨⟨h1, h2⟩, rfl⟩
      ((hdist q).trans_lt hqε)⟩
  choose ε₅ hε₅ h5 using h5
  obtain ⟨ε₅', hε₅', hle₅⟩ := NormalBand.exists_pos_forall_le ε₅ hε₅
  obtain ⟨ε, hε, hεi⟩ := NormalBand.exists_pos_forall_le ![1, ε₁, ε₂' / 2, ε₃, ε₄' / 2, ε₅' / 2] (by
    intro i
    fin_cases i <;> simp <;> linarith)
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  have hw1 : w ≤ 1 := hwε.trans (hεi 0)
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |w * t| ≤ ε := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le (abs_le.2 ht)).trans hwε
  have hmaps : MapsTo (widthAffine 0 w) D D := fun q hq => by
    rw [← Prod.mk.eta (p := q), widthAffine_apply, zero_add]
    exact ⟨hq.1, abs_le.1 ((habs q.2 hq.2).trans (hεi 0))⟩
  have hthin : ∀ q ∈ D, |(widthAffine 0 w q).2| ≤ ε := fun q hq => by
    rw [← Prod.mk.eta (p := q), widthAffine_apply, zero_add]
    exact habs q.2 hq.2
  have e2 : ε ≤ ε₂' / 2 := hεi 2
  have e4 : ε ≤ ε₄' / 2 := hεi 4
  have e5 : ε ≤ ε₅' / 2 := hεi 5
  refine ⟨h1 0 (by simp) w hw (hwε.trans (hεi 1)), fun j => ?_, fun j q hq => ?_,
    fun j j' q hq q' hq' heq => ?_, fun j q hq => ?_, disjoint_left.2 ?_⟩
  · exact (h.contMDiffOn j).comp (contDiff_widthAffine 0 w).contMDiff.contMDiffOn hmaps
  · refine injective_mfderivWithin_comp (h.contMDiffOn j) hDu hmaps hq
      (hasFDerivAt_widthAffine 0 w q).differentiableAt ?_ (h2 j _ (hmaps hq) ?_)
    · rw [(hasFDerivAt_widthAffine 0 w q).fderiv]
      exact injective_fderiv_widthAffine hw.ne'
    · exact (hthin q hq).trans_lt (by linarith [hle₂ j])
  · obtain ⟨hij, hqq⟩ := h3 j j' (0, widthAffine 0 w q) ⟨rfl, hmaps hq⟩ (0, widthAffine 0 w q')
      ⟨rfl, hmaps hq'⟩ ((hthin q hq).trans (hεi 3)) ((hthin q' hq').trans (hεi 3)) rfl heq
    refine ⟨hij, ?_⟩
    have h6 : q.1 = q'.1 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hqq
    have h7 : 0 + w * q.2 = 0 + w * q'.2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hqq
    exact Prod.ext h6 (mul_left_cancel₀ hw.ne' (add_left_cancel h7))
  · obtain ⟨σ, t⟩ := q
    rw [thinBand_apply]
    have ht : w * t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((habs t hq.2).trans (hεi 0))
    obtain ⟨i, i', hii⟩ := hcol j
    rcases le_total σ δ with hσ | hσ
    · rw [(hii σ ⟨hq.1.1, hσ⟩ _ ht).1,
        mem_boundary_collarBand_iff hps hst i hq.1.2 (by rw [abs_neg]; exact abs_le.2 ht)]
      refine ⟨fun h0 => Or.inl (le_antisymm h0 hq.1.1), fun h0 => ?_⟩
      rcases h0 with h0 | h0
      · exact h0.le
      · exact absurd (show σ = 1 from h0) (by linarith)
    rcases le_total σ (1 - δ) with hσ' | hσ'
    · have hi : a j (σ, w * t) ∈ I.interior W := h5 j (σ, w * t) ⟨hq.1, ht⟩ hσ hσ'
        ((habs t hq.2).trans_lt (by linarith [hle₅ j]))
      refine ⟨fun hbd => ?_, fun h0 => ?_⟩
      · exact absurd hi ((I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hbd)
      · rcases h0 with h0 | h0
        · exact absurd (show σ = 0 from h0) (by linarith)
        · exact absurd (show σ = 1 from h0) (by linarith)
    · have h6 := (hii (1 - σ) ⟨by linarith [hq.1.2], by linarith⟩ _ ht).2
      rw [sub_sub_cancel] at h6
      rw [h6, mem_boundary_collarBand_iff hps hst i' (by linarith [hq.1.1]) (abs_le.2 ht)]
      refine ⟨fun h0 => Or.inr (le_antisymm hq.1.2 (by linarith)), fun h0 => ?_⟩
      rcases h0 with h0 | h0
      · exact absurd (show σ = 0 from h0) (by linarith)
      · exact (sub_eq_zero.2 (show σ = 1 from h0).symm).le
  · rintro _ ⟨i, σ, t, ht, rfl⟩ hx
    obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hx
    refine h4 (i, j) σ (w * t) ?_ _ (hmaps hq) ?_ ?_
    · exact (habs t (abs_le.1 ht)).trans (by linarith [hle₄ (i, j)])
    · exact (hthin q hq).trans_lt (by linarith [hle₄ (i, j)])
    · rw [← thinBand_apply w b]
      exact he.symm

omit [T2Space W] [IsManifold I ∞ W] in
/-- The differential of a thin band. -/
theorem mfderivWithin_comp_widthAffine {f : ℝ × ℝ → W} {D : Set (ℝ × ℝ)} {w : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f D) (hD : UniqueDiffOn ℝ D)
    (hmaps : MapsTo (widthAffine 0 w) D D) {x : ℝ × ℝ} (hx : x ∈ D) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (f ∘ widthAffine 0 w) D x =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f D (widthAffine 0 w x)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  have hρ := hasFDerivAt_widthAffine 0 w x
  rw [mfderivWithin_comp x ((hf _ (hmaps hx)).mdifferentiableWithinAt (by simp))
    hρ.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hmaps
    (hD x hx).uniqueMDiffWithinAt, mfderivWithin_eq_fderivWithin,
    hρ.hasFDerivWithinAt.fderivWithin (hD x hx)]
  rfl

omit [T2Space W] [IsManifold I ∞ W] in
/-- If a thin band is immersed at a point, then the band is immersed at the same point. -/
theorem injective_of_comp_widthAffine {f : ℝ × ℝ → W} {D : Set (ℝ × ℝ)} {w : ℝ} (hw : w ≠ 0)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f D) (hD : UniqueDiffOn ℝ D)
    (hmaps : MapsTo (widthAffine 0 w) D D) {x : ℝ × ℝ} (hx : x ∈ D)
    (h : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (f ∘ widthAffine 0 w) D x)) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f D (widthAffine 0 w x)) := by
  rw [mfderivWithin_comp_widthAffine hf hD hmaps hx] at h
  refine Function.Injective.of_comp_right h fun v => ⟨(v.1, w⁻¹ * v.2), ?_⟩
  exact Prod.ext rfl (mul_inv_cancel_left₀ hw v.2)

/-- **Relative band germs agree with systems of bands.** Let smooth maps `b i`, of period `1`, and
rectangles `a j` be given which are collared at the charts `χ`, each chart carrying an end. They
form a relative band germ exactly if their thin bands are a system of pairwise disjoint embedded
annuli in the interior and of embedded rectangles which meet the boundary exactly in their ends. -/
theorem isRelBandGerm_iff_isBandSystem (hps : Fibred.IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (hper : ∀ i σ t, b i (σ + 1, t) = b i (σ, t))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hc : IsCollared s χ δ a) (hχ : ∀ i, ∃ j, a j (0, 0) = collarBand s (χ i) (0, 0) ∨
      a j (1, 0) = collarBand s (χ i) (0, 0)) :
    IsRelBandGerm I s χ δ b a ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      IsBandSystem I (thinBand w b) (thinBand w a) := by
  refine ⟨exists_isBandSystem_thinBand hps hst, fun ⟨ε, hε, h⟩ => ?_⟩
  set w := min ε 1 with hw
  have hw0 : 0 < w := lt_min hε one_pos
  obtain ⟨hB, hsm, hder, hinj, hbd, hdisj⟩ := h w hw0 (min_le_left _ _)
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hmaps : MapsTo (widthAffine 0 w) (Icc 0 1 ×ˢ Icc (-1) 1) (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro ⟨σ, t⟩ ⟨hσ, ht⟩
    refine ⟨hσ, abs_le.1 ?_⟩
    rw [widthAffine_apply, zero_add, abs_mul, abs_of_pos hw0]
    exact mul_le_one₀ (min_le_right _ _) (abs_nonneg t) (abs_le.2 ht)
  have hDu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hcb : ∀ i σ, thinBand w b i (σ, 0) = b i (σ, 0) := fun i σ => by
    rw [thinBand_apply, mul_zero]
  have hca : ∀ j σ, thinBand w a j (σ, 0) = a j (σ, 0) := fun j σ => by
    rw [thinBand_apply, mul_zero]
  have hfix : ∀ σ : ℝ, widthAffine 0 w (σ, 0) = (σ, 0) := fun σ => by simp
  refine ⟨⟨hb, hper, fun i σ => ?_, fun i i' σ σ' heq => ?_, fun i σ => ?_⟩, ha, fun j σ hσ => ?_,
    fun j j' σ hσ σ' hσ' heq => ?_, fun i j t σ hσ heq => ?_, fun j σ hσ => ?_, hc, hχ⟩
  · have h1 := hB.2.2.1 i σ 0 (by simp)
    rw [← mfderivWithin_univ] at h1 ⊢
    have h2 := injective_of_comp_widthAffine hw0.ne' (hb i).contMDiffOn uniqueDiffOn_univ
      (mapsTo_univ _ _) (mem_univ _) h1
    rwa [hfix] at h2
  · rw [← hcb, ← hcb] at heq
    obtain ⟨h1, -, h2⟩ := hB.2.2.2.1 i i' σ 0 σ' 0 (by simp) (by simp) heq
    exact ⟨h1, h2⟩
  · rw [← hcb]
    exact hB.2.2.2.2 i σ 0 (by simp)
  · have h2 := injective_of_comp_widthAffine hw0.ne' (ha j) hDu hmaps ⟨hσ, h00⟩
      (hder j (σ, 0) ⟨hσ, h00⟩)
    rwa [hfix] at h2
  · rw [← hca, ← hca] at heq
    obtain ⟨h1, h2⟩ := hinj j j' (σ, 0) ⟨hσ, h00⟩ (σ', 0) ⟨hσ', h00⟩ heq
    exact ⟨h1, congrArg Prod.fst h2⟩
  · rw [← hcb, ← hca] at heq
    exact disjoint_left.1 hdisj ⟨i, t, 0, by simp, rfl⟩
      (mem_iUnion.2 ⟨j, (σ, 0), ⟨hσ, h00⟩, heq.symm⟩)
  · refine (I.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h1 => ?_
    rw [← hca] at h1
    rcases (hbd j (σ, 0) ⟨Ioo_subset_Icc_self hσ, h00⟩).1 h1 with h2 | h2
    · exact hσ.1.ne' h2
    · exact hσ.2.ne h2

/-- **Relative band germs agree with relative framed links.** Let smooth maps `b i`, of period `1`,
and rectangles `a j` be given which are collared at the charts `χ`, each chart carrying an end. They
form a relative band germ exactly if their thin bands are a relative framed link whose framed points
are the thin edges of the collar bands. -/
theorem isRelBandGerm_iff_isRelLinkParam (hps : Fibred.IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (hper : ∀ i σ t, b i (σ + 1, t) = b i (σ, t))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hc : IsCollared s χ δ a) (hχ : ∀ i, ∃ j, a j (0, 0) = collarBand s (χ i) (0, 0) ∨
      a j (1, 0) = collarBand s (χ i) (0, 0)) :
    IsRelBandGerm I s χ δ b a ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      IsRelLinkParam I univ (fun i t => collarBand s (χ i) (0, w * t)) (thinBand w b)
        (thinBand w a) := by
  rw [isRelBandGerm_iff_isBandSystem hps hst hb hper ha hc hχ]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨min ε 1, lt_min hε one_pos, fun w hw hwε => ?_⟩
    refine (h w hw (hwε.trans (min_le_left _ _))).isRelLinkParam_univ (fun j => ?_) fun i => ?_
    · obtain ⟨i, i', hii⟩ := hc.2.2 j
      refine ⟨i, i', fun t ht => ?_⟩
      have hwt : w * t ∈ Icc (-1 : ℝ) 1 := abs_le.1 <| by
        rw [abs_mul, abs_of_pos hw]
        exact mul_le_one₀ (hwε.trans (min_le_right _ _)) (abs_nonneg t) (abs_le.2 ht)
      obtain ⟨h1, h2⟩ := hii 0 ⟨le_rfl, hc.1.le⟩ _ hwt
      rw [sub_zero] at h2
      rw [thinBand_apply, thinBand_apply, h1, h2, mul_neg]
      exact ⟨rfl, rfl⟩
    · obtain ⟨j, hj⟩ := hχ i
      refine ⟨j, ?_⟩
      rw [thinBand_apply, thinBand_apply, mul_zero]
      exact hj
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun w hw hwε => (h w hw hwε).isBandSystem⟩

end General

/-- **Relative band germs agree with `N`-links.** Let smooth maps `b i`, of period `1`, and
rectangles `a j` in a marked 3-manifold `(M, N)` be given which are collared at the charts `χ`, each
chart carrying an end, and whose ends are segments of `N`, run through in the positive direction.
They form a relative band germ exactly if their thin bands are an `N`-link. -/
theorem isRelBandGerm_iff_isNLinkParam {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {N : Set M} (S : MarkedThreeManifold M N) {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {p : M → F} {s : F → M} {k n m : ℕ} {ξ : Fin k → ℝ → M}
    {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ}
    {b : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M} (hps : Fibred.IsSectioned (𝓡∂ 3) (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ (b i))
    (hper : ∀ i σ t, b i (σ + 1, t) = b i (σ, t))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ (a j) bandRect)
    (hc : IsCollared s χ δ a) (hχ : ∀ i, ∃ j, a j (0, 0) = collarBand s (χ i) (0, 0) ∨
      a j (1, 0) = collarBand s (χ i) (0, 0))
    (hN : ∀ j, ∀ σ ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1, ∃ h : a j (σ, t) ∈ N,
      ∃ hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (a j) bandRect (σ, t) ((0, 1) : ℝ × ℝ) ≠ 0,
        S.direction ⟨a j (σ, t), h⟩ = rayOfNeZero ℝ _ hv) :
    IsRelBandGerm (𝓡∂ 3) s χ δ b a ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      IsNLinkParam S (thinBand w b) (thinBand w a) := by
  rw [isRelBandGerm_iff_isBandSystem hps hst hb hper ha hc hχ]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨min ε 1, lt_min hε one_pos, fun w hw hwε => ⟨h w hw (hwε.trans (min_le_left _ _)), ?_⟩⟩
    have hwt : ∀ t ∈ Icc (-1 : ℝ) 1, 0 + w * t ∈ Icc (-1 : ℝ) 1 := fun t ht => abs_le.1 <| by
      rw [zero_add, abs_mul, abs_of_pos hw]
      exact mul_le_one₀ (hwε.trans (min_le_right _ _)) (abs_nonneg t) (abs_le.2 ht)
    have hDu : UniqueDiffOn ℝ bandRect :=
      (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
    intro j σ hσ t ht
    have hσ' : σ ∈ Icc (0 : ℝ) 1 := by rcases hσ with rfl | rfl <;> simp
    obtain ⟨h1, hv, hr⟩ := hN j σ hσ _ (hwt t ht)
    have hder : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (thinBand w a j) bandRect (σ, t)
        ((0, 1) : ℝ × ℝ) = w • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (a j) bandRect (σ, 0 + w * t)
          ((0, 1) : ℝ × ℝ) := by
      refine (DFunLike.congr_fun (mfderivWithin_comp_widthAffine (ha j) hDu
        (fun q hq => ⟨hq.1, hwt q.2 hq.2⟩) ⟨hσ', ht⟩) ((0, 1) : ℝ × ℝ)).trans ?_
      have key : ∀ L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
          L ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1)) =
            w • L (0, 1) := fun L => by
        rw [← L.map_smul]
        simp
      exact key _
    have hv' := hder.trans_ne (smul_ne_zero hw.ne' hv)
    refine ⟨h1, hv', hr.trans ((ray_eq_iff hv hv').2 ?_)⟩
    rw [hder]
    exact SameRay.sameRay_pos_smul_right _ hw
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun w hw hwε => (h w hw hwε).1⟩

end Published3.Links.RelativeGerm
