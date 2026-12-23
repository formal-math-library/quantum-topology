/-
The degree of the dual map of an annulus along a curve that crosses its core once.
-/
import Canon.Lemmas.Surface.AnnulusDualMap
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.CircleMissesPoint
import Canon.Lemmas.Surface.TwistTransvection.Crossing.Core

/-!
# The dual map along crossing and disjoint curves

The dual map of an embedded annulus takes the value `-1` exactly on the core.  So its degree is
zero along a closed curve off the core, and odd along a closed curve that crosses the core once:
a map of the circle which passes once through `-1`, from one side to the other, has odd degree.

## Main results

* `Surface.degree_dualMap_eq_zero`, `Surface.odd_degree_dualMap`: along a disjoint curve and
  along a curve crossing once.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface.AnnulusTwist

/-- The profile is one half exactly at the middle height, below it underneath and above it over
it. -/
theorem profile_sub_half_pos_iff {t : ℝ} :
    (profile t < 1 / 2 ↔ t < 1 / 2) ∧ (1 / 2 < profile t ↔ 1 / 2 < t) := by
  have key : ∀ x : ℝ, (Real.smoothTransition x < 1 / 2 ↔ x < 1 / 2) ∧
      (1 / 2 < Real.smoothTransition x ↔ 1 / 2 < x) := by
    intro x
    rcases le_or_gt x 0 with h0 | h0
    · rw [Real.smoothTransition.zero_of_nonpos h0]
      refine ⟨iff_of_true (by norm_num) (h0.trans_lt (by norm_num)), iff_of_false (by norm_num)
          ((h0.trans (by norm_num)).not_gt)⟩
    rcases le_or_gt 1 x with h1 | h1
    · rw [Real.smoothTransition.one_of_one_le h1]
      refine ⟨iff_of_false (by norm_num) ((le_trans (by norm_num) h1).not_gt), iff_of_true
          (by norm_num) (by linarith)⟩
    have hA : expNegInvGlue x = Real.exp (-x⁻¹) := if_neg h0.not_ge
    have hB : expNegInvGlue (1 - x) = Real.exp (-(1 - x)⁻¹) := if_neg ((sub_pos.2 h1).not_ge)
    have hs : 0 < expNegInvGlue x + expNegInvGlue (1 - x) := Real.smoothTransition.pos_denom x
    have h1x : 0 < 1 - x := sub_pos.2 h1
    have e1 : expNegInvGlue x < expNegInvGlue (1 - x) ↔ x < 1 / 2 := by
      rw [hA, hB, Real.exp_lt_exp, neg_lt_neg_iff, inv_lt_inv₀ h1x h0]
      constructor <;> intro <;> linarith
    have e2 : expNegInvGlue (1 - x) < expNegInvGlue x ↔ 1 / 2 < x := by
      rw [hA, hB, Real.exp_lt_exp, neg_lt_neg_iff, inv_lt_inv₀ h0 h1x]
      constructor <;> intro <;> linarith
    rw [← e1, ← e2]
    unfold Real.smoothTransition
    rw [div_lt_iff₀ hs, lt_div_iff₀ hs]
    constructor <;> constructor <;> intro <;> linarith
  obtain ⟨k1, k2⟩ := key (3 * t - 1)
  unfold profile
  rw [k1, k2]
  constructor <;> constructor <;> intro <;> linarith

end Surface.AnnulusTwist

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

open AnnulusTwist

omit [T2Space S] in
/-- The dual map is `-1` exactly on the core. -/
theorem dualMap_eq_neg_one_iff {e : C(Circle × Icc (0 : ℝ) 1, S)} {d : C(S, Circle)}
    (hd : ∀ p, d (e p) = Circle.exp (2 * Real.pi * profile p.2))
    (hdo : ∀ x, x ∉ range e → d x = 1) {x : S} : d x = -1 ↔ x ∈ range (core e) := by
  have h1 : (1 : Circle) ≠ -1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  constructor
  · intro h
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [hd] at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_neg_one_iff.1 h
      have hp0 : 0 ≤ profile p.2 := Real.smoothTransition.nonneg _
      have hp1 : profile p.2 ≤ 1 := Real.smoothTransition.le_one _
      have hm' : 2 * profile p.2 = 1 + 2 * (m : ℝ) := by
        have := Real.pi_pos
        nlinarith
      have hm0 : m = 0 := by
        have a : (-1 : ℝ) < m := by linarith
        have b : (m : ℝ) < 1 := by linarith
        have a' : (-1 : ℤ) < m := by exact_mod_cast a
        have b' : m < 1 := by exact_mod_cast b
        omega
      rw [hm0, Int.cast_zero] at hm'
      have ht : (p.2 : ℝ) = 1 / 2 := by
        rcases lt_trichotomy (p.2 : ℝ) (1 / 2) with h | h | h
        · have := profile_sub_half_pos_iff.1.2 h
          linarith
        · exact h
        · have := profile_sub_half_pos_iff.2.2 h
          linarith
      exact ⟨p.1, congrArg e (Prod.ext rfl (Subtype.ext ht.symm))⟩
    · exact absurd ((hdo x hx).symm.trans h) h1
  · rintro ⟨z, rfl⟩
    change d (e (z, _)) = -1
    rw [hd]
    have : profile (1 / 2 : ℝ) = 1 / 2 := by
      rcases lt_trichotomy (profile (1 / 2 : ℝ)) (1 / 2) with h | h | h
      · exact absurd (profile_sub_half_pos_iff.1.1 h) (lt_irrefl _)
      · exact h
      · exact absurd (profile_sub_half_pos_iff.2.1 h) (lt_irrefl _)
    rw [this, Circle.exp_eq_neg_one_iff]
    exact ⟨0, by push_cast; ring⟩

omit [T2Space S] in
/-- Along a closed curve off the core the dual map has degree zero. -/
theorem degree_dualMap_eq_zero {e : C(Circle × Icc (0 : ℝ) 1, S)} {d : C(S, Circle)}
    (hd : ∀ p, d (e p) = Circle.exp (2 * Real.pi * profile p.2))
    (hdo : ∀ x, x ∉ range e → d x = 1) (γ : C(Circle, S))
    (hdisj : Disjoint (range (core e)) (range γ)) : Circle.degree (d.comp γ) = 0 :=
  Circle.degree_eq_zero_of_ne_neg_one fun z hz =>
    Set.disjoint_left.1 hdisj ((dualMap_eq_neg_one_iff hd hdo).1 hz) ⟨z, rfl⟩

/-- Along a closed curve which crosses the core once the dual map has odd degree. -/
theorem odd_degree_dualMap {e : C(Circle × Icc (0 : ℝ) 1, S)} (he : IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    {d : C(S, Circle)} (hd : ∀ p, d (e p) = Circle.exp (2 * Real.pi * profile p.2))
    (hdo : ∀ x, x ∉ range e → d x = 1) (γ : C(Circle, S)) (hγ : Function.Injective γ)
    (hcross : CrossOnce (range γ) (range (core e))) : Odd (Circle.degree (d.comp γ)) := by
  set W : Set (Circle × Icc (0 : ℝ) 1) := {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hU : IsOpen (e '' W) := isOpen_image_annulus_band hsm hbij hW
    fun p hp => ⟨by linarith [hp.1], hp.2.trans_le (by norm_num)⟩
  have hsub : range γ ∩ range (core e) ⊆ e '' W := by
    rintro _ ⟨-, z, rfl⟩
    exact ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨φ, hφ, hab, ha, hb, hrange⟩ := hcross.exists_chart_subset hU hsub
  -- the height of the chart points over the core
  have hre : ∀ p, φ p ∈ range e := fun p => image_subset_range e W (hrange ⟨p, rfl⟩)
  let pre : ℝ × ℝ → Circle × Icc (0 : ℝ) 1 :=
    fun p => he.toHomeomorph.symm ⟨φ p, hre p⟩
  have hpre : ∀ p, e (pre p) = φ p := fun p =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨φ p, hre p⟩)
  have hprec : Continuous pre :=
    he.toHomeomorph.symm.continuous.comp (hφ.continuous.subtype_mk _)
  let σ : ℝ × ℝ → ℝ := fun p => ((pre p).2 : ℝ) - 1 / 2
  have hσc : Continuous σ :=
    (continuous_subtype_val.comp (continuous_snd.comp hprec)).sub continuous_const
  have hcore : ∀ q : Circle × Icc (0 : ℝ) 1, e q ∈ range (core e) ↔ (q.2 : ℝ) = 1 / 2 := by
    intro q
    constructor
    · rintro ⟨z, hz⟩
      exact congrArg (fun r => (r.2 : ℝ)) (he.injective hz).symm
    · exact fun h => ⟨q.1, congrArg e (Prod.ext rfl (Subtype.ext h.symm))⟩
  have hσ0 : ∀ p, σ p = 0 ↔ p.1 = 0 := fun p => by
    change ((pre p).2 : ℝ) - 1 / 2 = 0 ↔ p ∈ {p : ℝ × ℝ | p.1 = 0}
    rw [← hb, mem_preimage, ← hpre p, hcore, sub_eq_zero]
  have hW' : ∀ p, pre p ∈ W := fun p => by
    obtain ⟨q, hq, hqe⟩ := hrange ⟨p, rfl⟩
    rwa [← he.injective (hqe.trans (hpre p).symm)]
  have him : ∀ p, 0 ≠ σ p → (0 < (d (φ p) : ℂ).im ↔ σ p < 0) := by
    intro p hp
    rw [← hpre p, hd, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hprof : 0 < profile (pre p).2 ∧ profile (pre p).2 < 1 := by
      unfold profile
      exact ⟨Real.smoothTransition.pos_of_pos (by linarith [(hW' p).1]),
        Real.smoothTransition.lt_one_of_lt_one (by linarith [(hW' p).2])⟩
    have hπ := Real.pi_pos
    rcases lt_trichotomy ((pre p).2 : ℝ) (1 / 2) with h | h | h
    · refine iff_of_true (Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos zero_lt_two hπ) hprof.1)
        ?_) ?_
      · nlinarith [profile_sub_half_pos_iff.1.2 h]
      · change ((pre p).2 : ℝ) - 1 / 2 < 0
        exact sub_neg.2 h
    · exact absurd (sub_eq_zero.2 h).symm hp
    · refine iff_of_false ?_ ?_
      · rw [not_lt, ← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [hprof.2])
          (by nlinarith [profile_sub_half_pos_iff.2.2 h])
      · change ¬ ((pre p).2 : ℝ) - 1 / 2 < 0
        exact (sub_nonneg.2 h.le).not_gt
  have hne : ∀ p, σ p ≠ 0 → (d (φ p) : ℂ).im ≠ 0 := by
    intro p hp h0
    have h1 : d (φ p) = 1 ∨ d (φ p) = -1 := by
      have h2 := Circle.normSq_coe (d (φ p))
      rw [Complex.normSq_apply, h0, mul_zero, add_zero, mul_self_eq_one_iff] at h2
      rcases h2 with h2 | h2
      · exact Or.inl (Circle.ext (Complex.ext (by simpa using h2) (by simpa using h0)))
      · exact Or.inr (Circle.ext (Complex.ext (by simpa using h2) (by simpa using h0)))
    rcases h1 with h1 | h1
    · rw [← hpre p, hd, ← Circle.exp_zero, Circle.exp_eq_exp] at h1
      obtain ⟨m, hm⟩ := h1
      have hprof : 0 < profile (pre p).2 ∧ profile (pre p).2 < 1 := by
        unfold profile
        exact ⟨Real.smoothTransition.pos_of_pos (by linarith [(hW' p).1]),
          Real.smoothTransition.lt_one_of_lt_one (by linarith [(hW' p).2])⟩
      have hπ := Real.pi_pos
      have a : (0 : ℝ) < m := by nlinarith
      have b : (m : ℝ) < 1 := by nlinarith
      have a' : (0 : ℤ) < m := by exact_mod_cast a
      have b' : m < 1 := by exact_mod_cast b
      omega
    · exact hp ((hσ0 p).2 (show p ∈ {p : ℝ × ℝ | p.1 = 0} from
        hb ▸ (dualMap_eq_neg_one_iff hd hdo).1 h1))
  -- the height keeps one sign on each half plane
  have hsign : ∀ p q : ℝ × ℝ, 0 < p.1 * q.1 → σ p < 0 → σ q < 0 := by
    intro p q hpq hp
    by_contra hq
    push Not at hq
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
      ((hσc.comp (AffineMap.lineMap_continuous (p := p) (q := q))).continuousOn)
      (show (0 : ℝ) ∈ Icc (σ (AffineMap.lineMap p q (0 : ℝ))) (σ (AffineMap.lineMap p q (1 : ℝ)))
        from by simpa using ⟨hp.le, hq⟩)
    have h1 := (hσ0 _).1 ht0
    rw [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
      smul_eq_mul, smul_eq_mul] at h1
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hpq.ne') with h | h
    · have hq' : q.1 < 0 := by nlinarith
      rcases ht.1.lt_or_eq with h' | h'
      · nlinarith [mul_neg_of_pos_of_neg h' hq',
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) h.le]
      · rw [← h'] at h1
        linarith
    · have hq' : 0 < q.1 := by nlinarith
      rcases ht.1.lt_or_eq with h' | h'
      · nlinarith [mul_pos h' hq', mul_nonneg (sub_nonneg.2 ht.2) h.le]
      · rw [← h'] at h1
        linarith
  -- both signs occur near the crossing
  have h00 : σ (0, 0) = 0 := (hσ0 (0, 0)).2 rfl
  have hboth : (∃ p, σ p < 0) ∧ ∃ p, 0 < σ p := by
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ),
        e ((pre (0, 0)).1, projIcc 0 1 zero_le_one (1 / 2 + s)) ∈ range φ := by
      refine (Continuous.continuousAt ?_).preimage_mem_nhds
        (hφ.isOpen_range.mem_nhds ⟨(0, 0), ?_⟩)
      · exact e.continuous.comp (continuous_const.prodMk
          (continuous_projIcc.comp (continuous_const.add continuous_id)))
      · rw [← hpre (0, 0)]
        refine congrArg e (Prod.ext rfl (Subtype.ext ?_))
        rw [add_zero, coe_projIcc]
        have : ((pre (0, 0)).2 : ℝ) = 1 / 2 := sub_eq_zero.1 h00
        rw [this]
        norm_num
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    have hkey : ∀ s : ℝ, |s| < δ → |s| < 1 / 2 → ∃ p, σ p = s := by
      intro s hs hs'
      obtain ⟨hs1, hs2⟩ := abs_lt.1 hs'
      obtain ⟨p, hp⟩ := hδ' (show dist s 0 < δ by simpa using hs)
      refine ⟨p, ?_⟩
      have := he.injective ((hpre p).trans hp)
      change ((pre p).2 : ℝ) - 1 / 2 = s
      rw [this, projIcc_of_mem _
          ⟨neg_le_iff_add_nonneg'.1 hs1.le, le_sub_iff_add_le'.1 (hs2.le.trans (by norm_num))⟩]
      exact add_sub_cancel_left _ _
    have hm : 0 < min δ (1 / 2) / 2 ∧ min δ (1 / 2) / 2 < δ ∧ min δ (1 / 2) / 2 < 1 / 2 := by
      have h1 := min_le_left δ (1 / 2)
      have h2 := min_le_right δ (1 / 2)
      have h3 : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
      exact ⟨div_pos h3 zero_lt_two, by linarith, div_lt_div_of_pos_right
          (h2.trans_lt (by norm_num))
          zero_lt_two⟩
    constructor
    · obtain ⟨p, hp⟩ := hkey (-(min δ (1 / 2) / 2))
        (by rw [abs_neg, abs_of_pos hm.1]; exact hm.2.1)
        (by rw [abs_neg, abs_of_pos hm.1]; exact hm.2.2)
      exact ⟨p, by rw [hp]; exact neg_lt_zero.2 hm.1⟩
    · obtain ⟨p, hp⟩ := hkey (min δ (1 / 2) / 2) (by rw [abs_of_pos hm.1]; exact hm.2.1)
        (by rw [abs_of_pos hm.1]; exact hm.2.2)
      exact ⟨p, by rw [hp]; exact hm.1⟩
  obtain ⟨⟨pn, hpn⟩, ⟨pp, hpp⟩⟩ := hboth
  have hpn0 : pn.1 ≠ 0 := fun h => hpn.ne ((hσ0 _).2 h)
  have hpp0 : pp.1 ≠ 0 := fun h => hpp.ne' ((hσ0 _).2 h)
  obtain ⟨z₀, hz₀⟩ : φ (0, 0) ∈ range γ := by
    have : ((0, 0) : ℝ × ℝ) ∈ φ ⁻¹' range γ := by rw [ha]; rfl
    exact this
  have hev : ∀ U ∈ 𝓝 z₀, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∃ z ∈ U, γ z = φ (s, 0) := by
    intro U hU
    obtain ⟨O, hOU, hO, hzO⟩ := mem_nhds_iff.1 hU
    obtain ⟨O', hO', hO'e⟩ := (γ.continuous.isClosedEmbedding hγ).isInducing.isOpen_iff.1 hO
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, φ (s, 0) ∈ O' := by
      refine ContinuousAt.preimage_mem_nhds
        (Continuous.continuousAt (by fun_prop (disch := exact hφ.continuous)))
        (hO'.mem_nhds ?_)
      show φ (0, 0) ∈ O'
      rw [← hz₀]
      exact hO'e.symm.subset hzO
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨δ, hδ, fun s hs => ?_⟩
    obtain ⟨z, hz⟩ : φ (s, 0) ∈ range γ := by
      have : ((s, 0) : ℝ × ℝ) ∈ φ ⁻¹' range γ := by rw [ha]; rfl
      exact this
    exact ⟨z, hOU (hO'e.subset (show γ z ∈ O' from hz ▸ hδ' (by simpa using hs))), hz⟩
  refine Circle.odd_degree_of_unique_crossing (z₀ := z₀)
    ((dualMap_eq_neg_one_iff hd hdo).2 ?_) (fun z hz => hγ ?_) ?_ ?_
  · show γ z₀ ∈ range (core e)
    rw [hz₀, ← mem_preimage, hb]
    rfl
  · have h1 : γ z ∈ range γ ∩ range (core e) :=
      ⟨mem_range_self z, (dualMap_eq_neg_one_iff hd hdo).1 hz⟩
    rw [hab, mem_singleton_iff] at h1
    rw [h1, hz₀]
  · intro U hU
    obtain ⟨δ, hδ, hδ'⟩ := hev U hU
    obtain ⟨z, hzU, hz⟩ := hδ' (pn.1 / |pn.1| * (δ / 2)) (by
      rw [abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.2 hpn0), one_mul,
        abs_of_pos (div_pos hδ zero_lt_two)]
      exact half_lt_self hδ)
    have hσn : σ (pn.1 / |pn.1| * (δ / 2), 0) < 0 := hsign pn _ (by
      change 0 < pn.1 * (pn.1 / |pn.1| * (δ / 2))
      have : pn.1 * (pn.1 / |pn.1| * (δ / 2)) = |pn.1| * (δ / 2) := by
        field_simp
        rw [sq_abs]
      rw [this]
      exact mul_pos (abs_pos.2 hpn0) (div_pos hδ zero_lt_two)) hpn
    exact ⟨z, hzU, by rw [ContinuousMap.comp_apply, hz]; exact (him _ hσn.ne').2 hσn⟩
  · intro U hU
    obtain ⟨δ, hδ, hδ'⟩ := hev U hU
    obtain ⟨z, hzU, hz⟩ := hδ' (pp.1 / |pp.1| * (δ / 2)) (by
      rw [abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.2 hpp0), one_mul,
        abs_of_pos (div_pos hδ zero_lt_two)]
      exact half_lt_self hδ)
    have hne0 : (pp.1 / |pp.1| * (δ / 2)) ≠ 0 :=
      mul_ne_zero (div_ne_zero hpp0 (abs_ne_zero.2 hpp0)) ((div_pos hδ zero_lt_two).ne')
    have hσp : σ (pp.1 / |pp.1| * (δ / 2), 0) ≠ 0 := fun h => hne0 ((hσ0 _).1 h)
    have hnot : ¬ σ (pp.1 / |pp.1| * (δ / 2), 0) < 0 := fun h => hpp.not_gt (hsign _ pp (by
      change 0 < pp.1 / |pp.1| * (δ / 2) * pp.1
      have : pp.1 / |pp.1| * (δ / 2) * pp.1 = |pp.1| * (δ / 2) := by
        field_simp
        rw [sq_abs]
      rw [this]
      exact mul_pos (abs_pos.2 hpp0) (div_pos hδ zero_lt_two)) h)
    refine ⟨z, hzU, ?_⟩
    rw [ContinuousMap.comp_apply, hz]
    rcases lt_or_gt_of_ne (hne _ hσp) with h | h
    · exact h
    · exact absurd ((him _ hσp.symm).1 h) hnot

end Surface
