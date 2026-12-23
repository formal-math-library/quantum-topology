import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapChain
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The parts of the edge pushed into the piece

In a slab of the edge extend the sign constantly along the fibres and add a quadratic in a great
multiple of the height. Its zeros in the piece are the roots: with a positive linear coefficient
there is one over `R₋` and none over the rest of `R₊`, and where the coefficient is negative there
are two over a chosen part of `R₊`. So the part is pushed in and `R₋` together with the part is
pushed in further, and they form a competitor unless a component is a sphere. For the empty part
this is `R₋` pushed in, and with the sign reversed `R₊`.

## Main results

* `Canon.Sutured.Piece.exists_isCompetitor_swap_subset`,
  `Canon.Sutured.Piece.exists_isCompetitor_swap`
* `Canon.Sutured.Piece.surjective_mfderiv_prod_of_eqOn`
* `Canon.Sutured.Piece.exists_isCompetitor_rPlus`
* `Canon.Sutured.Piece.exists_isCompetitor_rMinus`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- In a chart a smooth function has a smooth representative. -/
private theorem contDiffAt_chart {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {x y : N}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source) :
    ContDiffAt ℝ ∞ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) x).symm)
      (chartAt (EuclideanSpace ℝ (Fin 3)) x y) :=
  (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x)))).contDiffAt
    ((chartAt (EuclideanSpace ℝ (Fin 3)) x).open_target.mem_nhds
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source hy))

/-- Near a regular point of `h` a quadratic in a great multiple of `h` is regular at a simple
root. -/
private theorem eventually_mfderiv_quadratic_ne_zero {f p h : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {x : N} (hx : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (U : ℝ) :
    ∃ D, ∀ᶠ y in 𝓝 x, ∀ K, |K * h y| ≤ U → 0 < |K * (2 * (K * h y) + p y)| →
      D ≤ |K * (2 * (K * h y) + p y)| →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => f z + (K * h z) ^ 2 + p z * (K * h z)) y ≠ 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  set F := f ∘ e.symm
  set H := h ∘ e.symm
  set R := p ∘ e.symm
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ H (e x) v ≠ 0 := by
    by_contra! hall
    exact hx (ContinuousLinearMap.ext fun v =>
      (Chartwise.mfderiv_eq_fderiv_chartAt ((hh x).mdifferentiableAt (by simp)) v).trans (hall v))
  have hcont : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContinuousAt (fun y => fderiv ℝ (f ∘ e.symm) (e y) v) x := fun hf =>
    (((contDiffAt_chart hf hxe).fderiv_right (m := 0) (by simp)).continuousAt.comp
      (e.continuousAt hxe)).clm_apply continuousAt_const
  refine ⟨2 * (|fderiv ℝ F (e x) v| + 1 + |U| * (|fderiv ℝ R (e x) v| + 1)) /
    |fderiv ℝ H (e x) v|, ?_⟩
  filter_upwards [(hcont hh).abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.2 hv))),
    (hcont hf).abs.eventually (gt_mem_nhds (lt_add_one _)),
    (hcont hp).abs.eventually (gt_mem_nhds (lt_add_one _)), e.open_source.mem_nhds hxe]
    with y hyH hyF hyR hye K hKU hpos hk h0
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      HasFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e y)) (e y) := fun hf =>
    ((contDiffAt_chart hf hye).differentiableAt (by simp)).hasFDerivAt
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => f z + (K * h z) ^ 2 + p z * (K * h z) :=
    (hf.add ((contMDiff_const.mul hh).pow 2)).add (hp.mul (contMDiff_const.mul hh))
  have h1 : fderiv ℝ ((fun z => f z + (K * h z) ^ 2 + p z * (K * h z)) ∘ e.symm) (e y) = 0 := by
    have hm := mfderiv_comp (e y)
      (by rw [e.left_inv hye]; exact (hg y).mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => f z + (K * h z) ^ 2 + p z * (K * h z))
          (e.symm (e y)))
      (((mdifferentiable_chart x).symm).mdifferentiableAt (e.map_source hye))
    rw [mfderiv_eq_fderiv, e.left_inv hye, h0] at hm
    exact hm.trans (ContinuousLinearMap.zero_comp _)
  have hsum : HasFDerivAt ((fun z => f z + (K * h z) ^ 2 + p z * (K * h z)) ∘ e.symm) _ (e y) :=
    ((hd hf).add (((hd hh).const_mul K).pow 2)).add ((hd hp).mul ((hd hh).const_mul K))
  rw [hsum.fderiv] at h1
  have h2 : fderiv ℝ F (e y) v + K * h y * fderiv ℝ R (e y) v +
      K * (2 * (K * h y) + p y) * fderiv ℝ H (e y) v = 0 := by
    have := DFunLike.congr_fun h1 v
    simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul, comp_apply,
      e.left_inv hye, nsmul_eq_mul] at this
    simp only [F, R, H]
    push_cast at this
    linear_combination this
  have h3 : |K * (2 * (K * h y) + p y)| * |fderiv ℝ H (e y) v| ≤
      |fderiv ℝ F (e y) v| + |U| * |fderiv ℝ R (e y) v| := by
    rw [← abs_mul, eq_neg_of_add_eq_zero_right h2, abs_neg]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hKU.trans (le_abs_self U)) (abs_nonneg _)
  rw [div_le_iff₀ (abs_pos.2 hv)] at hk
  nlinarith [mul_lt_mul_of_pos_left hyH hpos,
    mul_le_mul_of_nonneg_left hyR.le (abs_nonneg U)]

/-- Functions that agree on the zeros of `h` near a point are transversal to them alike. -/
theorem surjective_mfderiv_prod_of_eqOn {f g h : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {x : N} (hx : h x = 0)
    (he : ∀ y, h y = 0 → g y = f y)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, f y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) x) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  rw [surjective_mfderiv_iff x hxe ((hh.prodMk_space hf x).mdifferentiableAt (by simp))] at hs
  rw [surjective_mfderiv_iff x hxe ((hh.prodMk_space hg x).mdifferentiableAt (by simp))]
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      HasStrictFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e x)) (e x) := fun hf =>
    (contDiffAt_chart hf hxe).hasStrictFDerivAt (by simp)
  have hpair : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      fderiv ℝ ((fun y => (h y, f y)) ∘ e.symm) (e x) =
        (fderiv ℝ (h ∘ e.symm) (e x)).prod (fderiv ℝ (f ∘ e.symm) (e x)) := fun hf =>
    ((hd hh).hasFDerivAt.prodMk (hd hf).hasFDerivAt).fderiv
  rw [hpair hf] at hs
  rw [hpair hg]
  -- the difference vanishes on the zeros, so its differential is a multiple of that of `h`
  have hex : IsLocalExtrOn (fun z => g (e.symm z) - f (e.symm z))
      {z | (h ∘ e.symm) z = (h ∘ e.symm) (e x)} (e x) := by
    refine .inl ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : h (e.symm z) = h (e.symm (e x)))
    rw [e.left_inv hxe, hx] at hz
    simp [he _ hz, he _ hx, e.left_inv hxe]
  obtain ⟨a, b, hab, hab'⟩ :=
    hex.exists_multipliers_of_hasStrictFDerivAt_1d (hd hh) ((hd hg).fun_sub (hd hf))
  rintro ⟨u, v⟩
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp⟩ := hs (1, 0)
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp
    have := DFunLike.congr_fun hab' p
    simp [hp.1] at this
    exact hab (by simp [this])
  obtain ⟨p, hp⟩ := hs (u, v + a / b * u)
  simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp
  refine ⟨p, Prod.ext hp.1 ?_⟩
  have := DFunLike.congr_fun hab' p
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul,
    _root_.zero_apply, hp.1, hp.2] at this
  show fderiv ℝ (g ∘ e.symm) (e x) p = v
  refine mul_left_cancel₀ hb ?_
  linear_combination this + u * mul_div_cancel₀ a hb

variable [T2Space N] [SigmaCompactSpace N] (P : Piece N)

/-- A part of one half of the edge pushed in, and the other half together with that part pushed
in further, form a competitor, which may be taken inside any open set round the edge. -/
theorem exists_isCompetitor_swap_subset {a : ℝ} (ha : |a| = 1) {O : Set N} (hO : IsOpen O)
    (hOe : P.edge ⊆ O) {E : Set N} (hEc : IsClosed E)
    (hE : E ⊆ {x | P.height x = 0 ∧ 0 ≤ a * P.sign x})
    (hEo : IsClosed ({x | P.height x = 0 ∧ 0 ≤ a * P.sign x} \ E)) (hs₁ : SphereFree E)
    (hs₂ : SphereFree ({x | P.height x = 0 ∧ a * P.sign x ≤ 0} ∪ E)) :
    ∃ (g : N → ℝ) (Z₁ Z₂ : Set N), P.IsCompetitor g ∧ P.side ∩ g ⁻¹' {0} ⊆ O ∧
      IsClosed Z₁ ∧ IsClosed Z₂ ∧
      Disjoint Z₁ Z₂ ∧ Z₁ ∪ Z₂ = P.side ∩ g ⁻¹' {0} ∧ Nonempty (Z₁ ≃ₜ E) ∧
      Nonempty (Z₂ ≃ₜ ↥({x | P.height x = 0 ∧ a * P.sign x ≤ 0} ∪ E)) := by
  have hh := P.isCompactSide
  obtain ⟨ε, r, c, hε, hc, hr, hrc, hmid⟩ := hh.exists_slab_retraction
  have : CompactSpace {x | P.height x = 0} := isCompact_iff_compactSpace.1 hh.isCompact_zeros
  -- functions carried along the middle half of the slab
  set V := c '' {p | (p.2 : ℝ) ∈ Ioo (-1/2 : ℝ) (1/2)}
  have hV : IsOpen V := hc.isOpenMap _ (isOpen_Ioo.preimage (by fun_prop))
  have hcl : IsClosed (c '' {p | (p.2 : ℝ) ∈ Icc (-1/2 : ℝ) (1/2)}) := by
    refine ((?_ : IsCompact _).image hc.continuous).isClosed
    have : {p : {x | P.height x = 0} × Ioo (-1 : ℝ) 1 | (p.2 : ℝ) ∈ Icc (-1/2 : ℝ) (1/2)} =
        univ ×ˢ (Subtype.val ⁻¹' Icc (-1/2 : ℝ) (1/2)) := by ext; simp
    rw [this]
    refine isCompact_univ.prod (Subtype.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe, inter_eq_right.2
      (Icc_subset_Ioo (by norm_num) (by norm_num))]
    exact isCompact_Icc
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    hc.isOpen_range.isClosed_compl hcl
    (disjoint_left.2 fun y hy hy' => hy (image_subset_range c _ hy'))
  have hext : ∀ p : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p → ∃ σ : N → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ ∧
      ∀ s (t : Ioo (-1 : ℝ) 1), (t : ℝ) ∈ Ioo (-1/2 : ℝ) (1/2) → σ (c (s, t)) = p s := by
    intro p hp
    let χ : N → ℝ := fun y => Real.smoothTransition (2 * f y - 1)
    refine ⟨fun y => χ y * (p (r y) - p y) + p y, ?_, fun s t ht => ?_⟩
    · refine (contMDiff_of_contMDiffOn_union_of_isOpen (s := range c) (t := {y | f y < 1 / 2})
        (f := fun y => χ y * (p (r y) - p y)) ?_ ?_ ?_ hc.isOpen_range
        (isOpen_lt f.contMDiff.continuous continuous_const)).add hp
      · exact ((Real.smoothTransition.contDiff.comp (by fun_prop :
            ContDiff ℝ ∞ fun s : ℝ => 2 * s - 1)).contMDiff.comp f.contMDiff).contMDiffOn.mul
          ((hp.comp_contMDiffOn hr).sub hp.contMDiffOn)
      · exact contMDiffOn_const (c := (0 : ℝ)).congr fun y (hy : f y < 1 / 2) => by
          simp [χ, Real.smoothTransition.zero_of_nonpos (show 2 * f y - 1 ≤ 0 by linarith)]
      · refine eq_univ_of_forall fun y => ?_
        by_cases hy : y ∈ range c
        · exact .inl hy
        · exact .inr (show f y < 1 / 2 by rw [hf0 hy]; norm_num)
    · have : f (c (s, t)) = 1 := hf1 ⟨(s, t), Ioo_subset_Icc_self ht, rfl⟩
      simp [χ, this, (hrc s t).1, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 1 by
        norm_num)]
  -- the coefficients
  set R := {x | P.height x = 0 ∧ 0 ≤ a * P.sign x}
  set R' := {x | P.height x = 0 ∧ a * P.sign x ≤ 0}
  set T := R' ∪ E
  obtain ⟨B, hB⟩ := P.isCompact_edge.exists_bound_of_continuousOn
    (f := fun y => a * P.sign y) (continuous_const.mul P.continuous_sign).continuousOn
  set L := 2 * |B| + 2
  obtain ⟨μ, hμ0, hμ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤) hEc hEo
    disjoint_sdiff_right
  obtain ⟨σ, hσ, hσc⟩ := hext (fun y => a * P.sign y) (contMDiff_const.mul P.contMDiff_sign)
  obtain ⟨C, hC, hCc⟩ := hext (fun y => -L + (1 + L) * μ y)
    (contMDiff_const.add (contMDiff_const.mul μ.contMDiff))
  have hedgeV : ∀ y, P.height y = 0 →
      y ∈ V ∧ σ y = a * P.sign y ∧ C y = -L + (1 + L) * μ y := fun y hy => by
    have hy' : c (⟨y, hy⟩, ⟨0, by norm_num⟩) = y := hmid ⟨y, hy⟩
    have ht : (0 : ℝ) ∈ Ioo (-1/2 : ℝ) (1/2) := by norm_num
    refine ⟨⟨_, ht, hy'⟩, ?_, ?_⟩
    · have h0 := hσc ⟨y, hy⟩ ⟨0, by norm_num⟩ ht
      rwa [hy'] at h0
    · have h0 := hCc ⟨y, hy⟩ ⟨0, by norm_num⟩ ht
      rwa [hy'] at h0
  have hCE : ∀ y ∈ E, C y = -L := fun y hy => by
    rw [(hedgeV y (hE hy).1).2.2, hμ0 hy]; simp
  have hC1 : ∀ y ∈ R, y ∉ E → C y = 1 := fun y hy hyE => by
    rw [(hedgeV y hy.1).2.2, hμ1 ⟨hy, hyE⟩]; simp
  have hsL : ∀ y, P.height y = 0 → 4 * (a * P.sign y) < L ^ 2 := fun y hy => by
    have := (le_abs_self _).trans ((hB y hy).trans (le_abs_self B))
    have h2 := sq_nonneg B
    nlinarith [abs_nonneg B]
  -- over `T` the roots are simple, over the rest of the edge there are none
  have hTc : IsCompact T := P.isCompact_edge.of_isClosed_subset
    ((isClosed_eq hh.contMDiff.continuous continuous_const).inter
      (isClosed_le (continuous_const.mul P.continuous_sign) continuous_const) |>.union hEc)
    (union_subset (fun y hy => hy.1) fun y hy => (hE hy).1)
  have hTh : ∀ y ∈ T, P.height y = 0 := fun y hy => hy.elim (fun h => h.1) fun h => (hE h).1
  have hTD : ∀ y ∈ T, 0 < C y ^ 2 - 4 * σ y := fun y hy => by
    rw [(hedgeV y (hTh y hy)).2.1]
    by_cases hyE : y ∈ E
    · rw [hCE y hyE, neg_sq]
      linarith [hsL y (hTh y hy)]
    · obtain ⟨h0, h⟩ := hy.resolve_right hyE
      rcases h.lt_or_eq with h | h
      · nlinarith [sq_nonneg (C y)]
      · rw [h, hC1 y ⟨h0, h.ge⟩ hyE]; norm_num
  obtain ⟨κ, hκ, hκT⟩ := hTc.exists_forall_le'
    ((hC.continuous.pow 2).sub (continuous_const.mul hσ.continuous)).continuousOn hTD
  -- a height below which the side lies in the slab and has regular levels
  obtain ⟨m, hm, hlevel⟩ := hh.exists_pos_sub
    ((hV.inter (isOpen_interior (s := {y | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y ≠ 0}))).inter hO)
    (fun y hy => ⟨⟨(hedgeV y hy).1, mem_interior_iff_mem_nhds.2
      (eventually_mfderiv_ne_zero hh.contMDiff (hh.regular y hy))⟩, hOe hy⟩)
  have hlow : ∀ y, 0 ≤ P.height y → P.height y ≤ m →
      y ∈ V ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y ≠ 0 := fun y h0 h1 =>
    ⟨((hlevel m hm.le le_rfl).2 ⟨h0, h1⟩).1.1, interior_subset
      ((hlevel m hm.le le_rfl).2 ⟨h0, h1⟩).1.2⟩
  obtain ⟨Bσ, hBσ⟩ := hh.isCompact.exists_bound_of_continuousOn hσ.continuous.continuousOn
  obtain ⟨BC, hBC⟩ := hh.isCompact.exists_bound_of_continuousOn hC.continuous.continuousOn
  set U := |BC| + |Bσ| + L + 1
  obtain ⟨D, hD⟩ : ∃ D, ∀ y ∈ {y | 0 ≤ P.height y} ∩ {y | P.height y ≤ m}, ∀ K,
      |K * P.height y| ≤ U → 0 < |K * (2 * (K * P.height y) + C y)| →
      D ≤ |K * (2 * (K * P.height y) + C y)| → mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
        (fun z => σ z + (K * P.height z) ^ 2 + C z * (K * P.height z)) y ≠ 0 := by
    refine IsCompact.induction_on (p := fun s => ∃ D, ∀ y ∈ s, ∀ K,
      |K * P.height y| ≤ U → 0 < |K * (2 * (K * P.height y) + C y)| →
      D ≤ |K * (2 * (K * P.height y) + C y)| → mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
        (fun z => σ z + (K * P.height z) ^ 2 + C z * (K * P.height z)) y ≠ 0)
      (hh.isCompact.inter_right (isClosed_le hh.contMDiff.continuous continuous_const))
      ⟨0, fun y hy => absurd hy (notMem_empty y)⟩
      (fun s t hst ⟨D, hD⟩ => ⟨D, fun y hy => hD y (hst hy)⟩)
      (fun s t ⟨D, hD⟩ ⟨D', hD'⟩ => ⟨max D D', fun y hy K h1 h2 h3 => hy.elim
        (fun hy => hD y hy K h1 h2 ((le_max_left _ _).trans h3))
        (fun hy => hD' y hy K h1 h2 ((le_max_right _ _).trans h3))⟩)
      fun y hy => ?_
    obtain ⟨D, hD⟩ := eventually_mfderiv_quadratic_ne_zero hσ hC hh.contMDiff
      (hlow y hy.1 hy.2).2 U
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hD, D, fun z hz => hz⟩
  set K := max (|D| / min 1 κ + 1) (max (U / m) (3 * U / ε))
  have hκ1 : 0 < min 1 κ := lt_min one_pos hκ
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hKD : |D| ≤ K * min 1 κ :=
    (div_le_iff₀ hκ1).1 ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
  have hKm : U ≤ K * m := (div_le_iff₀ hm).1 ((le_max_left _ _).trans (le_max_right _ _))
  have hKε : 3 * U ≤ K * ε :=
    (div_le_iff₀ hε).1 ((le_max_right _ _).trans (le_max_right _ _))
  have ha' : a * a = 1 := by rw [← abs_mul_abs_self, ha, one_mul]
  let q : N → ℝ := fun y => σ y + (K * P.height y) ^ 2 + C y * (K * P.height y)
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q :=
    (hσ.add ((contMDiff_const.mul hh.contMDiff).pow 2)).add
      (hC.mul (contMDiff_const.mul hh.contMDiff))
  let g : N → ℝ := fun y => a * q y
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := contMDiff_const.mul hq
  have ha0 : a ≠ 0 := fun e => by simp [e] at ha
  have hg0 : ∀ y, P.height y = 0 → g y = P.sign y := fun y hy => by
    simp only [g, q, hy, (hedgeV y hy).2.1, mul_zero]
    linear_combination P.sign y * ha'
  -- a zero lies over `T`
  have hzero : ∀ y, 0 ≤ P.height y → g y = 0 → P.height y ≤ m ∧ K * P.height y ≤ U ∧
      ∃ s : {x | P.height x = 0}, ∃ t, c (s, t) = y ∧ 0 ≤ (t : ℝ) ∧ σ y = a * P.sign s ∧
        C y = C s ∧ (s : N) ∈ T ∧
        (2 * (K * P.height y) + C y) ^ 2 = C s ^ 2 - 4 * σ s := by
    intro y hy0 hgy
    have hy : q y = 0 := (mul_eq_zero.1 hgy).resolve_left ha0
    set u := K * P.height y with hu
    have hu0 : 0 ≤ u := mul_nonneg hK.le hy0
    have hyσ : |σ y| ≤ |Bσ| :=
      ((Real.norm_eq_abs _).symm.trans_le (hBσ y hy0)).trans (le_abs_self _)
    have hyC : |C y| ≤ |BC| :=
      ((Real.norm_eq_abs _).symm.trans_le (hBC y hy0)).trans (le_abs_self _)
    have huU : u ≤ U := by
      by_contra hlt
      have h1 : 1 + |BC| + |Bσ| ≤ u := by linarith [not_le.1 hlt, abs_nonneg B]
      have h2 : 0 = σ y + u ^ 2 + C y * u := hy.symm
      nlinarith [abs_le.1 hyσ, abs_le.1 hyC, mul_le_mul_of_nonneg_right h1 hu0,
        mul_le_mul_of_nonneg_right (abs_le.1 hyC).1 hu0,
        mul_le_mul_of_nonneg_left (show 1 ≤ u by linarith [abs_nonneg BC, abs_nonneg Bσ])
          (abs_nonneg Bσ)]
    have hym : P.height y ≤ m := le_of_not_gt fun hlt => by
      nlinarith [mul_lt_mul_of_pos_left hlt hK]
    refine ⟨hym, huU, ?_⟩
    obtain ⟨⟨s, t⟩, ht, rfl⟩ := (hlow y hy0 hym).1
    have hσs : σ (c (s, t)) = a * P.sign s := hσc s t ht
    have hCs : C (c (s, t)) = C s := by rw [hCc s t ht, (hedgeV s s.2).2.2]
    have heq : σ (c (s, t)) + u ^ 2 + C (c (s, t)) * u = 0 := hy
    refine ⟨s, t, rfl, nonneg_of_mul_nonneg_right ((hrc s t).2 ▸ hy0) hε, hσs, hCs,
      by_contra fun hT => ?_, ?_⟩
    · simp only [T, R', mem_union, mem_ofPred_eq, not_or, not_and, not_le] at hT
      have hpos := hT.1 s.2
      rw [hσs, hCs, hC1 s ⟨s.2, hpos.le⟩ hT.2] at heq
      nlinarith
    · rw [(hedgeV s s.2).2.1, ← hσs, ← hCs]
      linear_combination 4 * heq
  set Z := P.side ∩ g ⁻¹' {0}
  have hZc : IsCompact Z := hh.isCompact.inter_right
    (isClosed_singleton.preimage hg.continuous)
  set W : ℝ → Set N := fun δ => Z ∩ {y | 0 ≤ δ * (2 * (K * P.height y) + C y)}
  have hWc : ∀ δ, IsCompact (W δ) := fun δ => hZc.inter_right (isClosed_le continuous_const
    (continuous_const.mul ((continuous_const.mul (continuous_const.mul hh.contMDiff.continuous)).add
      hC.continuous)))
  have hrZ : ContinuousOn r Z := hr.continuousOn.mono fun y hy =>
    image_subset_range c _ (hlow y hy.1 (hzero y hy.1 hy.2).1).1
  have hbij : ∀ δ : ℝ, δ ^ 2 = 1 → ∀ T' ⊆ T, MapsTo r (W δ) T' →
      (∀ s ∈ T', C s ≤ δ * √(C s ^ 2 - 4 * σ s)) → BijOn r (W δ) T' := by
    refine fun δ hδ T' hT' hmaps hroot => ⟨hmaps, fun y hy y' hy' he => ?_, fun x hx => ?_⟩
    · obtain ⟨-, -, s, t, rfl, -, -, hCy, -, hsq⟩ := hzero y hy.1.1 hy.1.2
      obtain ⟨-, -, s', t', rfl, -, -, hCy', -, hsq'⟩ := hzero y' hy'.1.1 hy'.1.2
      rw [(hrc s t).1, (hrc s' t').1] at he
      obtain rfl := Subtype.ext he
      have h := congrArg Real.sqrt (show (δ * (2 * (K * P.height (c (s, t))) + C (c (s, t)))) ^ 2 =
        (δ * (2 * (K * P.height (c (s, t'))) + C (c (s, t')))) ^ 2 by
          rw [mul_pow, mul_pow, hsq, hsq'])
      rw [Real.sqrt_sq hy.2, Real.sqrt_sq hy'.2] at h
      have h' := mul_left_cancel₀ (show δ ≠ 0 by rintro rfl; norm_num at hδ) h
      rw [hCy, hCy', add_left_inj, (hrc s t).2, (hrc s t').2] at h'
      rw [Subtype.ext (mul_left_cancel₀ hε.ne'
        (mul_left_cancel₀ hK.ne' (mul_left_cancel₀ two_ne_zero h')))]
    · have hx0 := hTh x (hT' hx)
      set D₀ := C x ^ 2 - 4 * σ x with hD₀
      have hsq : √D₀ ^ 2 = D₀ := Real.sq_sqrt (hTD x (hT' hx)).le
      set u := (-C x + δ * √D₀) / 2 with hu
      have hu0 : 0 ≤ u := by rw [hu]; linarith [hroot x hx]
      have hxσ : |σ x| ≤ |Bσ| :=
        ((Real.norm_eq_abs _).symm.trans_le (hBσ x hx0.ge)).trans (le_abs_self _)
      have hxC : |C x| ≤ |BC| :=
        ((Real.norm_eq_abs _).symm.trans_le (hBC x hx0.ge)).trans (le_abs_self _)
      have heq : σ x + u ^ 2 + C x * u = 0 := by
        rw [hu]
        linear_combination (δ ^ 2 / 4) * hsq + ((D₀) / 4) * hδ + (1 / 4) * hD₀
      have huU : u ≤ U := by
        by_contra hlt
        have h1 : 1 + |BC| + |Bσ| ≤ u := by linarith [not_le.1 hlt, abs_nonneg B]
        nlinarith [abs_le.1 hxσ, abs_le.1 hxC, mul_le_mul_of_nonneg_right h1 hu0,
          mul_le_mul_of_nonneg_right (abs_le.1 hxC).1 hu0,
          mul_le_mul_of_nonneg_left (show 1 ≤ u by linarith [abs_nonneg BC, abs_nonneg Bσ])
            (abs_nonneg Bσ)]
      set t := u / (K * ε) with htdef
      have ht0 : 0 ≤ t := div_nonneg hu0 (by positivity)
      have hU : 0 < U := by positivity
      have ht : t < 1 / 2 := by
        rw [htdef, div_lt_iff₀ (by positivity)]
        linarith
      have htm : (⟨t, by constructor <;> linarith⟩ : Ioo (-1 : ℝ) 1).1 ∈
          Ioo (-1/2 : ℝ) (1/2) := ⟨by linarith, ht⟩
      set y := c (⟨x, hx0⟩, (⟨t, by constructor <;> linarith⟩ : Ioo (-1 : ℝ) 1)) with hydef
      have hCy : C y = C x := by rw [hydef, hCc _ _ htm, (hedgeV x hx0).2.2]
      have hσy : σ y = σ x := by rw [hydef, hσc _ _ htm, (hedgeV x hx0).2.1]
      have hKy : K * P.height y = u := by
        rw [hydef, (hrc _ _).2]
        show K * (ε * t) = u
        rw [htdef]
        field_simp
      refine ⟨y, ⟨⟨?_, ?_⟩, ?_⟩, (hrc _ _).1⟩
      · show 0 ≤ P.height y
        rw [hydef, (hrc _ _).2]
        exact mul_nonneg hε.le ht0
      · show a * (σ y + (K * P.height y) ^ 2 + C y * (K * P.height y)) = 0
        rw [hKy, hCy, hσy, heq, mul_zero]
      · show 0 ≤ δ * (2 * (K * P.height y) + C y)
        rw [hKy, hCy, show δ * (2 * u + C x) = δ ^ 2 * √D₀ by rw [hu]; ring, hδ, one_mul]
        exact Real.sqrt_nonneg _
  have hmem : ∀ y ∈ Z, r y ∈ T := fun y hy => by
    obtain ⟨-, -, s, t, rfl, -, -, -, hsT, -⟩ := hzero y hy.1 hy.2
    rwa [(hrc s t).1]
  have hb₂ : BijOn r (W 1) T := hbij 1 (one_pow 2) T subset_rfl (fun y hy => hmem y hy.1)
    fun s hs => by
      rw [one_mul]
      rcases hs with hs | hs
      · refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
        rw [(hedgeV s hs.1).2.1]
        linarith [hs.2]
      · rw [hCE s hs]
        linarith [Real.sqrt_nonneg ((-L) ^ 2 - 4 * σ s), abs_nonneg B]
  have hb₁ : BijOn r (W (-1)) E := hbij (-1) (by norm_num) E subset_union_right
    (fun y hy => by
      obtain ⟨-, -, s, t, rfl, ht0, hσy, hCy, hsT, hsq⟩ := hzero y hy.1.1 hy.1.2
      rw [(hrc s t).1]
      by_contra hsE
      obtain ⟨-, hs'⟩ := hsT.resolve_right hsE
      set u := K * P.height (c (s, t))
      have hu0 : 0 ≤ u := mul_nonneg hK.le hy.1.1
      have hsgn : 2 * u + C s ≤ 0 := by
        have := hy.2
        rw [mem_ofPred_eq, hCy] at this
        linarith
      rw [hCy, (hedgeV s s.2).2.1] at hsq
      have hzero' : a * P.sign s = 0 := le_antisymm hs' (by nlinarith [mul_nonneg hu0 hu0])
      rw [hC1 s ⟨s.2, hzero'.ge⟩ hsE] at hsgn
      linarith)
    fun s hs => by
      rw [hCE s hs, neg_one_mul, neg_le_neg_iff, neg_sq,
        Real.sqrt_le_left (by positivity), (hedgeV s (hE hs).1).2.1]
      linarith [(hE hs).2]
  have hdis : Disjoint (W (-1)) (W 1) := disjoint_left.2 fun y hy hy' => by
    obtain ⟨-, -, s, t, -, -, -, -, hsT, hsq⟩ := hzero y hy.1.1 hy.1.2
    have h0 : 2 * (K * P.height y) + C y = 0 := by
      have h1 := hy.2
      have h2 := hy'.2
      simp only [mem_ofPred_eq] at h1 h2
      linarith
    rw [h0] at hsq
    linarith [hTD _ hsT, show (0 : ℝ) ^ 2 = 0 by norm_num]
  have hcover : W (-1) ∪ W 1 = Z :=
    Subset.antisymm (union_subset inter_subset_left inter_subset_left)
      fun y hy => (le_total (2 * (K * P.height y) + C y) 0).imp
        (fun h => ⟨hy, by rw [mem_ofPred_eq]; linarith⟩)
        fun h => ⟨hy, by rw [mem_ofPred_eq]; linarith⟩
  have hcomp : ∀ {δ : ℝ} {T' : Set N}, BijOn r (W δ) T' → SphereFree T' → ∀ y ∈ W δ,
      connectedComponentIn Z y ⊆ W δ →
      IsEmpty (connectedComponentIn Z y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    intro δ T' hb hsf y hy hsub
    have heq : connectedComponentIn Z y = connectedComponentIn (W δ) y :=
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy.1) hsub).antisymm
        (connectedComponentIn_mono y inter_subset_left)
    obtain ⟨e⟩ := Chartwise.nonempty_homeomorph_connectedComponentIn (hWc δ)
      (hrZ.mono inter_subset_left) hb hy
    exact ⟨fun E' => (hsf (r y) (hb.mapsTo hy)).false
      (e.symm.trans ((Homeomorph.setCongr heq.symm).trans E'))⟩
  have hhom : ∀ {δ : ℝ} {T' : Set N}, BijOn r (W δ) T' → Nonempty (W δ ≃ₜ T') := by
    intro δ T' hb
    have : CompactSpace (W δ) := isCompact_iff_compactSpace.1 (hWc δ)
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := hb.equiv r)
      (((hrZ.mono inter_subset_left).domRestrict.subtype_mk fun y => hb.mapsTo y.2) :
        Continuous _)⟩
  refine ⟨g, W (-1), W 1, ⟨hg, fun y hy0 hy => ?_, fun y hy hgy => ?_,
    fun y hy => by rw [hg0 y hy], fun y hy => by rw [hg0 y hy], fun y hy => ?_⟩,
    fun y hy => ((hlevel m hm.le le_rfl).2 ⟨hy.1, (hzero y hy.1 hy.2).1⟩).2,
    (hWc _).isClosed, (hWc _).isClosed, hdis, hcover, hhom hb₁, hhom hb₂⟩
  · obtain ⟨hym, huU, s, t, -, -, -, -, hsT, hsq⟩ := hzero y hy0 hy
    have hlowb : min 1 κ ≤ |2 * (K * P.height y) + C y| := by
      by_contra hlt
      rw [not_le, lt_min_iff] at hlt
      have := hκT _ hsT
      simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply] at this
      rw [← hsq, ← sq_abs] at this
      nlinarith [abs_nonneg (2 * (K * P.height y) + C y)]
    have hne := hD y ⟨hy0, hym⟩ K (by rw [abs_of_nonneg (mul_nonneg hK.le hy0)]; exact huU)
      (by rw [abs_mul, abs_of_pos hK]; exact mul_pos hK (hκ1.trans_le hlowb))
      (by
        rw [abs_mul, abs_of_pos hK]
        exact (le_abs_self D).trans (hKD.trans (mul_le_mul_of_nonneg_left hlowb hK.le)))
    intro h0
    refine hne ?_
    have := const_smul_mfderiv ((hq y).mdifferentiableAt (by simp)) a
    rw [show a • q = g from rfl, h0] at this
    exact (smul_eq_zero.1 this.symm).resolve_left ha0
  · exact surjective_mfderiv_prod_of_eqOn P.contMDiff_sign hg hh.contMDiff hy hg0
      (P.transverse y hy (by rw [← hg0 y hy, hgy, abs_zero]; exact zero_le_one))
  · rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_connectedComponentIn (x := y) (F := Z)) _ _ (hWc (-1)).isClosed
      (hWc 1).isClosed (hcover ▸ connectedComponentIn_subset _ _)
      (by rw [hdis.inter_eq, inter_empty]) with h | h
    · exact hcomp hb₁ hs₁ y (h (mem_connectedComponentIn hy)) h
    · exact hcomp hb₂ hs₂ y (h (mem_connectedComponentIn hy)) h

/-- A part of one half of the edge pushed in, and the other half together with that part pushed
in further, form a competitor. -/
theorem exists_isCompetitor_swap {a : ℝ} (ha : |a| = 1) {E : Set N} (hEc : IsClosed E)
    (hE : E ⊆ {x | P.height x = 0 ∧ 0 ≤ a * P.sign x})
    (hEo : IsClosed ({x | P.height x = 0 ∧ 0 ≤ a * P.sign x} \ E)) (hs₁ : SphereFree E)
    (hs₂ : SphereFree ({x | P.height x = 0 ∧ a * P.sign x ≤ 0} ∪ E)) :
    ∃ (g : N → ℝ) (Z₁ Z₂ : Set N), P.IsCompetitor g ∧ IsClosed Z₁ ∧ IsClosed Z₂ ∧
      Disjoint Z₁ Z₂ ∧ Z₁ ∪ Z₂ = P.side ∩ g ⁻¹' {0} ∧ Nonempty (Z₁ ≃ₜ E) ∧
      Nonempty (Z₂ ≃ₜ ↥({x | P.height x = 0 ∧ a * P.sign x ≤ 0} ∪ E)) :=
  have ⟨g, Z₁, Z₂, hg, _, h⟩ :=
    P.exists_isCompetitor_swap_subset ha isOpen_univ (subset_univ _) hEc hE hEo hs₁ hs₂
  ⟨g, Z₁, Z₂, hg, h⟩

/-- A half of the edge pushed into the piece is a competitor homeomorphic to it. -/
theorem exists_isCompetitor_part {a : ℝ} (ha : |a| = 1) {R : Set N}
    (hR : {x | P.height x = 0 ∧ a * P.sign x ≤ 0} = R) (hs : SphereFree R) :
    ∃ g, P.IsCompetitor g ∧ Nonempty (↥(P.side ∩ g ⁻¹' {0}) ≃ₜ R) := by
  obtain ⟨g, Z₁, Z₂, hg, -, -, -, hZ, ⟨e₁⟩, ⟨e₂⟩⟩ := P.exists_isCompetitor_swap ha isClosed_empty
    (empty_subset _) (by
      rw [sdiff_empty]
      exact (isClosed_eq P.isCompactSide.contMDiff.continuous continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul P.continuous_sign)))
    (fun _ hx => absurd hx (notMem_empty _)) (by rwa [union_empty, hR])
  have hZ₁ : Z₁ = ∅ := eq_empty_of_forall_notMem fun y hy => (e₁ ⟨y, hy⟩).2
  rw [hZ₁, empty_union] at hZ
  exact ⟨g, hg, ⟨(Homeomorph.setCongr hZ.symm).trans (e₂.trans (Homeomorph.setCongr
    (by rw [union_empty, hR])))⟩⟩

/-- `R₊` pushed into the piece is a competitor. -/
theorem exists_isCompetitor_rPlus (hs : SphereFree P.rPlus) :
    ∃ g, P.IsCompetitor g ∧
      eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) = eulerCharacteristic P.rPlus := by
  obtain ⟨g, hg, ⟨e⟩⟩ := P.exists_isCompetitor_part (a := -1) (by simp)
    (R := P.rPlus) (by ext; simp [rPlus]) hs
  exact ⟨g, hg, eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv⟩

/-- `R₋` pushed into the piece is a competitor. -/
theorem exists_isCompetitor_rMinus (hs : SphereFree P.rMinus) :
    ∃ g, P.IsCompetitor g ∧
      eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) = eulerCharacteristic P.rMinus := by
  obtain ⟨g, hg, ⟨e⟩⟩ := P.exists_isCompetitor_part (a := 1) abs_one
    (R := P.rMinus) (by ext; simp [rMinus]) hs
  exact ⟨g, hg, eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv⟩

end Canon.Sutured.Piece

end
