/-
A change of parameters of the rectangle near its upper side.
-/
import Canon.Lemmas.Skein.Relative.SubBand
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.RogerYang.Classical.End

/-!
# A change of parameters near the upper side

A change of parameters of the rectangle that keeps its ends maps its upper side onto itself and
has there a triangular derivative with positive diagonal.  So on a thin strip along the upper side
all convex combinations of the change and the identity are embeddings of the strip that keep the
ends, and a link read in them is a link.

## Main statements

* `Skein.IsRectReparam.snd_apply_top`: the upper side is kept.
* `Skein.IsRectReparam.exists_strip`: the strip.
* `Skein.RogerYang.IsLinkParam.comp_rect`: a rectangle read in a smaller one.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

/-- The rectangle has unique derivatives. -/
theorem uniqueDiffOn_rect : UniqueDiffOn ℝ bandRect :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))

namespace IsRectReparam

variable {Ψ : ℝ × ℝ → ℝ × ℝ}

/-- The derivative of a change of parameters within the rectangle. -/
theorem hasFDerivWithinAt (hΨ : IsRectReparam Ψ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ bandRect p) bandRect p :=
  ((hΨ.contDiffOn p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt

/-- A point of the upper side goes to the upper or the lower side. -/
theorem snd_apply_top_or (hΨ : IsRectReparam Ψ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (Ψ (t, 1)).2 = 1 ∨ (Ψ (t, 1)).2 = -1 := by
  by_contra hne
  rw [not_or] at hne
  have hp : ((t, 1) : ℝ × ℝ) ∈ bandRect := ⟨Ioo_subset_Icc_self ht, by norm_num, le_rfl⟩
  set p : ℝ × ℝ := (t, 1)
  set L := fderivWithin ℝ Ψ bandRect p
  obtain ⟨K, hK, hKL⟩ := LinearMap.exists_antilipschitzWith (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
    (LinearMap.ker_eq_bot.2 (hΨ.injective_fderivWithin p hp))
  -- the image is an interior point
  have hq : bandRect ∈ 𝓝 (Ψ p) := by
    obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hΨ.mapsTo hp
    have hend := hΨ.end_iff p hp
    have ht' : ¬ ((Ψ p).1 = 0 ∨ (Ψ p).1 = 1) := fun h =>
      (hend.1 h).elim ht.1.ne' ht.2.ne
    rw [not_or] at ht'
    exact prod_mem_nhds (Icc_mem_nhds (lt_of_le_of_ne h₀ (Ne.symm ht'.1)) (lt_of_le_of_ne h₁ ht'.2))
      (Icc_mem_nhds (lt_of_le_of_ne h₂ (Ne.symm hne.2)) (lt_of_le_of_ne h₃ hne.1))
  -- the preimages of the points in the direction of the outer normal
  set w := L (0, 1)
  have hline : Tendsto (fun e : ℝ => Ψ p + e • w) (𝓝[>] 0) (𝓝 (Ψ p)) := by
    have h : Continuous fun e : ℝ => Ψ p + e • w := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ x ∈ bandRect, Ψ x = Ψ p + e • w :=
    (hline.eventually hq).mono fun e he => hΨ.surjOn he
  choose! x hx hxe using fun (e : ℝ) (he : ∃ x ∈ bandRect, Ψ x = Ψ p + e • w) => he
  have hxt : Tendsto x (𝓝[>] 0) (𝓝[bandRect] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono hx⟩
    refine tendsto_iff_forall_eventually_mem.2 fun U hU => ?_
    obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.1 hU
    have hcl : IsClosed (Ψ '' (bandRect \ O)) :=
      (((isCompact_Icc.prod isCompact_Icc).diff hO).image_of_continuousOn
        (hΨ.contDiffOn.continuousOn.mono sdiff_subset)).isClosed
    have hnot : Ψ p ∉ Ψ '' (bandRect \ O) := by
      rintro ⟨y, hy, e⟩
      exact hy.2 (hΨ.injOn hy.1 hp e ▸ hpO)
    filter_upwards [hev, hline.eventually (hcl.isOpen_compl.mem_nhds hnot)] with e he he'
    by_contra hno
    exact he' ⟨x e, ⟨hx e he, fun h => hno (hOU h)⟩, hxe e he⟩
  have hpos : 0 < (4 * (K : ℝ) + 1)⁻¹ := by positivity
  have ho := hxt.eventually
    ((hasFDerivWithinAt_iff_isLittleO.1 (hΨ.hasFDerivWithinAt hp)).def hpos)
  obtain ⟨e, ⟨he, he0⟩, he'⟩ := ((hev.and self_mem_nhdsWithin).and ho).exists
  have hd : ‖e • ((0, 1) : ℝ × ℝ) - (x e - p)‖ ≤ ‖x e - p‖ / 4 := by
    have h1 := hKL.le_mul_dist (e • ((0, 1) : ℝ × ℝ)) (x e - p)
    rw [dist_eq_norm, dist_eq_norm] at h1
    change ‖e • ((0, 1) : ℝ × ℝ) - (x e - p)‖ ≤
      K * ‖L (e • ((0, 1) : ℝ × ℝ)) - L (x e - p)‖ at h1
    rw [hxe e he, add_sub_cancel_left, ← map_smul] at he'
    have hK' : (K : ℝ) * (4 * (K : ℝ) + 1)⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    calc ‖e • ((0, 1) : ℝ × ℝ) - (x e - p)‖
        ≤ K * ((4 * (K : ℝ) + 1)⁻¹ * ‖x e - p‖) :=
          h1.trans (mul_le_mul_of_nonneg_left he' K.coe_nonneg)
      _ = K * (4 * (K : ℝ) + 1)⁻¹ * ‖x e - p‖ := (mul_assoc _ _ _).symm
      _ ≤ 1 / 4 * ‖x e - p‖ := mul_le_mul_of_nonneg_right hK' (norm_nonneg _)
      _ = ‖x e - p‖ / 4 := by ring
  set d := x e - p
  have h2 : d.2 ≤ 0 := sub_nonpos.2 (hx e he).2.2
  have he0' : (0 : ℝ) < e := he0
  have hbig : e ≤ ‖e • ((0, 1) : ℝ × ℝ) - d‖ := by
    refine le_trans ?_ (norm_snd_le _)
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.snd_sub, Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)
  have hnorm : ‖e • ((0, 1) : ℝ × ℝ)‖ = e := by simp [Prod.norm_def, he0'.le]
  linarith [norm_le_norm_add_norm_sub' d (e • ((0, 1) : ℝ × ℝ)),
    norm_sub_rev d (e • ((0, 1) : ℝ × ℝ))]

/-- The upper side is kept, as the second coordinate increases along the ends. -/
theorem snd_apply_top (hΨ : IsRectReparam Ψ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Ψ (t, 1)).2 = 1 := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 1) : ℝ × ℝ) ∈ bandRect := fun t ht =>
    ⟨ht, by norm_num, le_rfl⟩
  have hc : ContinuousOn (fun t => (Ψ (t, 1)).2) (Icc (0 : ℝ) 1) :=
    continuous_snd.comp_continuousOn (hΨ.contDiffOn.continuousOn.comp
      (Continuous.continuousOn (f := fun t : ℝ => ((t, 1) : ℝ × ℝ)) (by fun_prop)) hmem)
  have hgt : ∀ t ∈ ({0, 1} : Set ℝ), (-1 : ℝ) < (Ψ (t, 1)).2 := fun t ht =>
    ((hΨ.mapsTo (RogerYang.end_mem_bandRect ht (left_mem_Icc.2 (by norm_num)))).2.1).trans_lt
      (hΨ.strictMonoOn t ht (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
        (by norm_num))
  -- the set of the points sent above `-1`
  set T := Icc (0 : ℝ) 1 ∩ (fun t => (Ψ (t, 1)).2) ⁻¹' {1}
  have hT : IsClosed T := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hioo : ∀ t ∈ Ioo (0 : ℝ) 1, (Ψ (t, 1)).2 = 1 := by
    intro t ht
    refine (hΨ.snd_apply_top_or ht).resolve_right fun hneg => ?_
    have hconst : ∀ u ∈ Ioo (0 : ℝ) 1, (Ψ (u, 1)).2 = -1 := fun u hu =>
      (isPreconnected_Ioo.constant_of_mapsTo (f := fun t => (Ψ (t, 1)).2) (T := {1, -1})
        (Set.toFinite _).isDiscrete (hc.mono Ioo_subset_Icc_self)
        (fun u hu => hΨ.snd_apply_top_or hu) hu ht).trans hneg
    have h := IsClosed.closure_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (-1 : ℝ))))
    have h0 : (0 : ℝ) ∈ closure (Icc (0 : ℝ) 1 ∩ (fun t => (Ψ (t, 1)).2) ⁻¹' {-1}) :=
      closure_mono (show Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ∩ (fun t => (Ψ (t, 1)).2) ⁻¹' {-1} from
          fun u hu => ⟨Ioo_subset_Icc_self hu, hconst u hu⟩)
        (by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one)
    exact (hgt 0 (Or.inl rfl)).ne' (h h0).2
  have h : Icc (0 : ℝ) 1 ⊆ T := by
    rw [← closure_Ioo zero_ne_one]
    exact hT.closure_subset_iff.2 fun u hu => ⟨Ioo_subset_Icc_self hu, hioo u hu⟩
  exact (h ht).2

/-- The other end is kept as well. -/
theorem fst_apply_one (hΨ : IsRectReparam Ψ) (h₀ : (Ψ (0, 0)).1 = 0) : (Ψ (1, 0)).1 = 1 := by
  obtain ⟨⟨a, b⟩, hq, e⟩ := hΨ.surjOn (show ((1, 0) : ℝ × ℝ) ∈ bandRect from
    ⟨right_mem_Icc.2 zero_le_one, by norm_num⟩)
  have ha := (hΨ.end_iff _ hq).1 (Or.inr (by rw [e]))
  have h := hΨ.end_fst a ha b hq.2
  rw [e] at h
  rcases ha with rfl | rfl
  · rw [h₀] at h
    norm_num at h
  · exact h.symm

/-- An end goes to itself. -/
theorem fst_apply_of_keep (hΨ : IsRectReparam Ψ) (h₀ : (Ψ (0, 0)).1 = 0) {t s : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) (hs : s ∈ Icc (-1 : ℝ) 1) : (Ψ (t, s)).1 = t := by
  rw [hΨ.end_fst t ht s hs]
  rcases ht with rfl | rfl
  exacts [h₀, hΨ.fst_apply_one h₀]

/-- On the upper side the derivative is triangular with positive diagonal. -/
theorem fderivWithin_top (hΨ : IsRectReparam Ψ) (h₀ : (Ψ (0, 0)).1 = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (fderivWithin ℝ Ψ bandRect (t, 1) (1, 0)).2 = 0 ∧
      0 < (fderivWithin ℝ Ψ bandRect (t, 1) (1, 0)).1 ∧
      0 < (fderivWithin ℝ Ψ bandRect (t, 1) (0, 1)).2 := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 1) : ℝ × ℝ) ∈ bandRect := fun t ht =>
    ⟨ht, by norm_num, le_rfl⟩
  set D : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun t => fderivWithin ℝ Ψ bandRect (t, 1)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => Ψ (u, 1)) (D t (1, 0)) (Icc 0 1) t := fun t ht =>
    (hΨ.hasFDerivWithinAt (hmem t ht)).comp_hasDerivWithinAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (1 : ℝ))).hasDerivWithinAt fun u hu => hmem u hu
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, (D t (1, 0)).2 = 0 := fun t ht => by
    refine (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
      (hasFDerivAt_snd.comp_hasDerivWithinAt t (hd t ht)) ?_
    exact (hasDerivWithinAt_const t _ (1 : ℝ)).congr (fun u hu => hΨ.snd_apply_top hu)
      (hΨ.snd_apply_top ht)
  have hlin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ, D t v = 0 → v = 0 := fun t ht v hv =>
    hΨ.injective_fderivWithin _ (hmem t ht) (hv.trans (map_zero (D t)).symm)
  have hsplit : ∀ t a b, D t (a, b) = a • D t (1, 0) + b • D t (0, 1) := fun t a b => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (D t (1, 0)).1 ≠ 0 ∧ (D t (0, 1)).2 ≠ 0 := fun t ht => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact one_ne_zero (congrArg Prod.fst (hlin t ht (1, 0) (Prod.ext h (h2 t ht))))
    · have e := hlin t ht ((D t (0, 1)).1, -(D t (1, 0)).1) ?_
      · exact one_ne_zero (congrArg Prod.fst
          (hlin t ht (1, 0) (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd e)) (h2 t ht))))
      · rw [hsplit]
        refine Prod.ext ?_ ?_
        · simp
          ring
        · simp [h, h2 t ht]
  have hcD : ∀ v, ContinuousOn (fun t => D t v) (Icc 0 1) := fun v =>
    ((hΨ.contDiffOn.continuousOn_fderivWithin uniqueDiffOn_rect (by simp)).comp
      (Continuous.continuousOn (f := fun t : ℝ => ((t, 1) : ℝ × ℝ)) (by fun_prop)) hmem).clm_apply
      continuousOn_const
  have hkey : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) →
      (∃ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u) → ∀ t ∈ Icc (0 : ℝ) 1, 0 < f t := by
    intro f hf hf0 ⟨u, hu, hu0⟩ t ht
    by_contra hle
    obtain ⟨z, hz, hz0⟩ := isPreconnected_Icc.intermediate_value ht hu hf
      (show (0 : ℝ) ∈ Icc (f t) (f u) from ⟨not_lt.1 hle, hu0⟩)
    exact hf0 z hz hz0
  refine ⟨h2 t ht, hkey _ (continuous_fst.comp_continuousOn (hcD _)) (fun t ht => (hne t ht).1)
    ?_ t ht, hkey _ (continuous_snd.comp_continuousOn (hcD _)) (fun t ht => (hne t ht).2) ?_ t ht⟩
  · obtain ⟨z, hz', hz⟩ := domain_mvt (f := fun u => (Ψ (u, 1)).1)
      (f' := fun u => ContinuousLinearMap.toSpanSingleton ℝ (D u (1, 0)).1)
      (fun u hu => ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
        (hd u hu)).hasFDerivWithinAt)
      (convex_Icc (0 : ℝ) 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hzm : z ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1).segment_subset
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hz'
    refine ⟨z, hzm, ?_⟩
    rw [hΨ.fst_apply_of_keep h₀ (Or.inr rfl) (right_mem_Icc.2 (by norm_num)),
      hΨ.fst_apply_of_keep h₀ (Or.inl rfl) (right_mem_Icc.2 (by norm_num))] at hz
    simp at hz
    show (0 : ℝ) ≤ (D z (1, 0)).1
    rw [← hz]
    exact zero_le_one
  · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
    have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
    have hs : HasDerivWithinAt (fun s => (Ψ (0, s)).2) (D 0 (0, 1)).2 (Icc (-1) 1) 1 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (1 : ℝ)
        ((hΨ.hasFDerivWithinAt (hmem 0 (left_mem_Icc.2 zero_le_one))).comp_hasDerivWithinAt 1
          ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 1)).hasDerivWithinAt
          fun s hs => RogerYang.end_mem_bandRect (Or.inl rfl) hs)
    refine hs.nonneg_of_monotoneOn ?_ (hΨ.strictMonoOn 0 (Or.inl rfl)).monotoneOn
    exact isPreconnected_Icc.preperfect_of_nontrivial ⟨-1, left_mem_Icc.2 (by norm_num), 1, h1,
      by norm_num⟩ 1 h1

/-- **The strip along the upper side.**  On a thin strip along the upper side every convex
combination of the change of parameters and the identity has an injective derivative and is
injective. -/
theorem exists_strip (hΨ : IsRectReparam Ψ) (h₀ : (Ψ (0, 0)).1 = 0) :
    ∃ c δ : ℝ, 0 < δ ∧ -1 ≤ c - δ ∧ c + δ ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      InjOn (fun p => (1 - u) • p + u • Ψ p) (Icc (0 : ℝ) 1 ×ˢ Icc (c - δ) (c + δ)) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (c - δ) (c + δ), ∀ v : ℝ × ℝ,
        (1 - u) • v + u • fderivWithin ℝ Ψ bandRect p v = 0 → v = 0 := by
  set D := fun p => fderivWithin ℝ Ψ bandRect p
  have hcD : ∀ v, ContinuousOn (fun p => D p v) bandRect := fun v =>
    (hΨ.contDiffOn.continuousOn_fderivWithin uniqueDiffOn_rect (by simp)).clm_apply
      continuousOn_const
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  -- lower bounds of the diagonal and an upper bound of the upper entry on the upper side
  have htop : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 1) : ℝ × ℝ) ∈ bandRect := fun t ht =>
    ⟨ht, by norm_num, le_rfl⟩
  have hcT : ∀ v, ContinuousOn (fun t => D (t, 1) v) (Icc 0 1) := fun v =>
    (hcD v).comp (Continuous.continuousOn (f := fun t : ℝ => ((t, 1) : ℝ × ℝ)) (by fun_prop)) htop
  obtain ⟨t₁, ht₁, hmin⟩ := hK.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuous_min.comp_continuousOn
      ((continuous_fst.comp_continuousOn (hcT (1, 0))).prodMk
        (continuous_snd.comp_continuousOn (hcT (0, 1)))))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).exists_bound_of_continuousOn
    (hcD (0, 1))
  set m := min (D (t₁, 1) (1, 0)).1 (D (t₁, 1) (0, 1)).2 / 2
  have hm : 0 < m := by
    obtain ⟨-, h1, h2⟩ := hΨ.fderivWithin_top h₀ ht₁
    exact half_pos (lt_min h1 h2)
  set C' := max C 1
  set ε := m * m / (2 * C')
  have hC' : 0 < C' := lt_max_of_lt_right one_pos
  have hε : 0 < ε := div_pos (mul_pos hm hm) (mul_pos two_pos hC')
  -- the strip
  let good : ℝ × ℝ → Prop := fun p =>
    m < (D p (1, 0)).1 ∧ m < (D p (0, 1)).2 ∧ |(D p (1, 0)).2| < ε
  have hgood : ∀ t ∈ Icc (0 : ℝ) 1, good (t, 1) := fun t ht => by
    have h : min (D (t₁, 1) (1, 0)).1 (D (t₁, 1) (0, 1)).2 ≤
        min (D (t, 1) (1, 0)).1 (D (t, 1) (0, 1)).2 := hmin ht
    have h2 : m * 2 = min (D (t₁, 1) (1, 0)).1 (D (t₁, 1) (0, 1)).2 := div_mul_cancel₀ _ two_ne_zero
    exact ⟨by linarith [min_le_left (D (t, 1) (1, 0)).1 (D (t, 1) (0, 1)).2],
      by linarith [min_le_right (D (t, 1) (1, 0)).1 (D (t, 1) (0, 1)).2],
      by rw [(hΨ.fderivWithin_top h₀ ht).1, abs_zero]; exact hε⟩
  have hopen : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (1, t),
      (z.2, z.1) ∈ bandRect → good (z.2, z.1) := by
    intro t ht
    have hg : ∀ᶠ p in 𝓝[bandRect] ((t, 1) : ℝ × ℝ), good p := by
      obtain ⟨h1, h2, h3⟩ := hgood t ht
      exact ((continuous_fst.comp_continuousOn (hcD (1, 0)) _ (htop t ht)).eventually
        (eventually_gt_nhds h1)).and
          (((continuous_snd.comp_continuousOn (hcD (0, 1)) _ (htop t ht)).eventually
            (eventually_gt_nhds h2)).and
            ((((continuous_snd.comp_continuousOn (hcD (1, 0))).abs) _ (htop t ht)).eventually
              (eventually_lt_nhds h3)))
    exact (continuous_swap.tendsto ((1 : ℝ), t)).eventually (eventually_nhdsWithin_iff.1 hg)
  obtain ⟨η, hη, hηgood⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (x₀ := (1 : ℝ))
      (P := fun s t => (t, s) ∈ bandRect → good (t, s)) hopen)
  refine ⟨1 - min (η / 4) (1 / 2), min (η / 4) (1 / 2), by positivity, ?_, by linarith, ?_⟩
  · linarith [min_le_right (η / 4) (1 / 2)]
  intro u hu
  set R := Icc (0 : ℝ) 1 ×ˢ Icc (1 - min (η / 4) (1 / 2) - min (η / 4) (1 / 2))
    (1 - min (η / 4) (1 / 2) + min (η / 4) (1 / 2))
  have hRsub : R ⊆ bandRect := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1, min_le_right (η / 4) (1 / 2)], by linarith [hp.2.2]⟩
  have hR : ∀ p ∈ R, good p ∧ |(D p (0, 1)).1| ≤ C' := fun p hp => by
    refine ⟨hηgood (y := p.2) ?_ p.1 hp.1 (hRsub hp), ?_⟩
    · rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hp.2.1, hp.2.2, min_le_left (η / 4) (1 / 2)]
    · exact ((norm_fst_le _).trans (hC p (hRsub hp))).trans (le_max_left _ _)
  set M : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun p =>
    (1 - u) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + u • D p
  -- two rows of good matrices have trivial kernel
  have hker : ∀ p ∈ R, ∀ q ∈ R, ∀ v : ℝ × ℝ, (M p v).1 = 0 → (M q v).2 = 0 → v = 0 := by
    intro p hp q hq v h1 h2
    obtain ⟨⟨pa, -, -⟩, pb⟩ := hR p hp
    obtain ⟨⟨-, qd, qc⟩, -⟩ := hR q hq
    have hD : ∀ r, D r v = v.1 • D r (1, 0) + v.2 • D r (0, 1) := fun r => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    simp only [M, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, hD, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h1 h2
    set a := (1 - u) + u * (D p (1, 0)).1
    set d := (1 - u) + u * (D q (0, 1)).2
    have ea : v.1 * a = -(v.2 * (u * (D p (0, 1)).1)) := by simp only [a]; linarith
    have ed : v.2 * d = -(v.1 * (u * (D q (1, 0)).2)) := by simp only [d]; linarith
    have ha : u * m ≤ a ∧ 0 < a := by
      rcases hu.1.eq_or_lt with rfl | h0
      · simp [a]
      · exact ⟨by simp only [a]; nlinarith [hu.2, mul_lt_mul_of_pos_left pa h0],
          by simp only [a]; nlinarith [hu.2, mul_pos h0 (hm.trans pa)]⟩
    have hd : u * m ≤ d ∧ 0 < d := by
      rcases hu.1.eq_or_lt with rfl | h0
      · simp [d]
      · exact ⟨by simp only [d]; nlinarith [hu.2, mul_lt_mul_of_pos_left qd h0],
          by simp only [d]; nlinarith [hu.2, mul_pos h0 (hm.trans qd)]⟩
    have hdet : 0 < a * d - u * (D p (0, 1)).1 * (u * (D q (1, 0)).2) := by
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using mul_pos ha.2 hd.2
      · have hbc : (D p (0, 1)).1 * (D q (1, 0)).2 ≤ C' * ε :=
          (le_abs_self _).trans ((abs_mul _ _).le.trans
            (mul_le_mul pb qc.le (abs_nonneg _) hC'.le))
        have hCε : C' * ε = m * m / 2 := by
          simp only [ε]
          field_simp
        nlinarith [mul_le_mul ha.1 hd.1 (mul_nonneg h0.le hm.le) ha.2.le, mul_pos h0 h0,
          mul_pos hm hm, mul_le_mul_of_nonneg_left hbc (mul_nonneg h0.le h0.le)]
    have hv1 : v.1 = 0 := by
      have h : v.1 * (a * d - u * (D p (0, 1)).1 * (u * (D q (1, 0)).2)) = 0 := by
        linear_combination d * ea - (u * (D p (0, 1)).1) * ed
      exact (mul_eq_zero.1 h).resolve_right hdet.ne'
    rw [hv1, zero_mul, neg_zero] at ed
    exact Prod.ext hv1 ((mul_eq_zero.1 ed).resolve_right hd.2.ne')
  refine ⟨fun p hp q hq e => ?_, fun p hp v hv => hker p hp p hp v (congrArg Prod.fst hv)
    (congrArg Prod.snd hv)⟩
  have hconv : Convex ℝ R := (convex_Icc _ _).prod (convex_Icc _ _)
  have hf : ∀ r ∈ R, HasFDerivWithinAt (fun p => (1 - u) • p + u • Ψ p) (M r) R r := fun r hr =>
    ((hasFDerivWithinAt_id r R).const_smul (1 - u)).add
      (((hΨ.hasFDerivWithinAt (hRsub hr)).mono hRsub).const_smul u)
  obtain ⟨z₁, hz₁, e₁⟩ := domain_mvt (fun r hr => (hf r hr).fst) hconv hp hq
  obtain ⟨z₂, hz₂, e₂⟩ := domain_mvt (fun r hr => (hf r hr).snd) hconv hp hq
  simp only at e
  rw [e, sub_self] at e₁ e₂
  exact (sub_eq_zero.1 (hker z₁ (hconv.segment_subset hp hq hz₁) z₂
    (hconv.segment_subset hp hq hz₂) (q - p) e₁.symm e₂.symm)).symm

end IsRectReparam

namespace RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar}

/-- **A rectangle read in a smaller one.**  An arc read through an embedding of the rectangle
into itself that keeps the two ends and increases along them is an arc. -/
theorem IsLinkParam.comp_rect {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : IsLinkParam V Fin.elim0 (fun _ : Fin 1 => β)) {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiffOn ℝ ∞ g bandRect) (hmaps : MapsTo g bandRect bandRect)
    (hinj : InjOn g bandRect)
    (himm : ∀ p ∈ bandRect, Function.Injective (fderivWithin ℝ g bandRect p))
    (hiff : ∀ p ∈ bandRect, ((g p).1 = 0 ↔ p.1 = 0) ∧ ((g p).1 = 1 ↔ p.1 = 1))
    (hmono : ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (g (t, s)).2) (Icc (-1) 1)) :
    IsLinkParam V Fin.elim0 (fun _ : Fin 1 => β ∘ g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hβ
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, g (t, s) = (t, (g (t, s)).2) :=
    fun t ht s hs => by
    refine Prod.ext ?_ rfl
    rcases ht with rfl | rfl
    · exact ((hiff _ (end_mem_bandRect (Or.inl rfl) hs)).1).2 rfl
    · exact ((hiff _ (end_mem_bandRect (Or.inr rfl) hs)).2).2 rfl
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨h1, h2, fun _ => (h3 0).comp (contMDiffOn_iff_contDiffOn.2 hg) hmaps, fun _ p hp =>
    KRel.injective_mfderivWithin_comp_of_within (h3 0) uniqueDiffOn_rect hmaps hp
      ((hg p hp).differentiableWithinAt (by simp)) (himm p hp) (h4 0 _ (hmaps hp)),
    fun i i' p hp p' hp' e => ⟨Subsingleton.elim i i',
      hinj hp hp' (h5 0 0 _ (hmaps hp) _ (hmaps hp') e).2⟩,
    fun _ p hp => (h6 0 _ (hmaps hp)).trans (or_congr (hiff p hp).1 (hiff p hp).2),
    fun _ t ht s hs => ?_, fun _ t ht => ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [hend t ht s hs, hend t ht 0 h0]
    exact (h7 0 t ht _ (hmaps (end_mem_bandRect ht hs)).2).trans
      (h7 0 t ht _ (hmaps (end_mem_bandRect ht h0)).2).symm
  · intro s hs s' hs' hlt
    simp only [Function.comp_apply]
    rw [hend t ht s hs, hend t ht s' hs']
    exact h8 0 t ht (hmaps (end_mem_bandRect ht hs)).2 (hmaps (end_mem_bandRect ht hs')).2
      (hmono t ht hs hs' hlt)
  · refine disjoint_left.2 ?_
    rintro p ⟨i, -⟩
    exact i.elim0

end RogerYang

end Skein
