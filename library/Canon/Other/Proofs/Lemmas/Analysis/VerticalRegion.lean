import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.Topology.WindingGap
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Homotopies of arcs in a region between two graphs

The points of the plane over an interval between two continuous graphs have coordinates in the
whole plane about each compact part, joined to the identity by injective maps. So two arcs with
common germs at their ends are joined by a smooth homotopy in the region, resting near the ends,
and by one that avoids a given point if they have no winding gap about it.

## Main definitions

* `Canon.verticalRegion`

## Main results

* `Canon.exists_homotopy_verticalRegion`, `Canon.exists_homotopy_verticalRegion_avoiding`.
-/

noncomputable section

open Set Function Complex Filter
open scoped ContDiff Topology

namespace Canon

/-- The points over `(l, r)` between the graphs of `f` and `g`. -/
def verticalRegion (l r : ℝ) (f g : ℝ → ℝ) : Set ℂ :=
  {q | q.re ∈ Ioo l r ∧ q.im ∈ Ioo (f q.re) (g q.re)}

variable {l r : ℝ} {f g : ℝ → ℝ}

theorem isOpen_verticalRegion (hf : ContinuousOn f (Ioo l r)) (hg : ContinuousOn g (Ioo l r)) :
    IsOpen (verticalRegion l r f g) := by
  have hO : IsOpen (re ⁻¹' Ioo l r) := isOpen_Ioo.preimage continuous_re
  have h1 : ContinuousOn (fun q : ℂ ↦ q.im - f q.re) (re ⁻¹' Ioo l r) :=
    continuous_im.continuousOn.sub (hf.comp continuous_re.continuousOn fun q hq ↦ hq)
  have h2 : ContinuousOn (fun q : ℂ ↦ g q.re - q.im) (re ⁻¹' Ioo l r) :=
    (hg.comp continuous_re.continuousOn fun q hq ↦ hq).sub continuous_im.continuousOn
  have e : verticalRegion l r f g =
      re ⁻¹' Ioo l r ∩ (fun q : ℂ ↦ q.im - f q.re) ⁻¹' Ioi 0 ∩
        (re ⁻¹' Ioo l r ∩ (fun q : ℂ ↦ g q.re - q.im) ⁻¹' Ioi 0) := by
    ext q
    simp only [verticalRegion, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo,
      sub_pos]
    tauto
  rw [e]
  exact (h1.isOpen_inter_preimage hO isOpen_Ioi).inter (h2.isOpen_inter_preimage hO isOpen_Ioi)

/-- About a compact part of the region there are coordinates in the whole plane: an injective
smooth map of the plane into the region, with a smooth inverse on an open set about the part,
joined to the identity there by injective maps. -/
theorem exists_plane_coordinates (hlr : l < r) (hf : ContinuousOn f (Ioo l r))
    (hg : ContinuousOn g (Ioo l r)) (hfg : ∀ x ∈ Ioo l r, f x < g x) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ verticalRegion l r f g) :
    ∃ (V : Set ℂ) (S : ℂ → ℂ) (T : ℝ → ℂ → ℂ), IsOpen V ∧ K ⊆ V ∧
      V ⊆ verticalRegion l r f g ∧ ContDiff ℝ ∞ S ∧ (∀ w, S w ∈ V) ∧
      (∀ q ∈ V, S (T 1 q) = q) ∧ (∀ w, T 1 (S w) = w) ∧ ContDiffOn ℝ ∞ (T 1) V ∧
      (∀ q, T 0 q = q) ∧ ContinuousOn (uncurry T) (Icc 0 1 ×ˢ V) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, InjOn (T u) V := by
  -- a closed span of abscissae about the part, and a margin
  obtain ⟨a, b, hla, hab, hbr, hKab⟩ : ∃ a b, l < a ∧ a < b ∧ b < r ∧
      ∀ q ∈ K, q.re ∈ Ioo a b := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨l + (r - l) / 3, r - (r - l) / 3, by linarith, by linarith, by linarith, by simp⟩
    obtain ⟨p, hp, hpmin⟩ := hK.exists_isMinOn hne continuous_re.continuousOn
    obtain ⟨p', hp', hpmax⟩ := hK.exists_isMaxOn hne continuous_re.continuousOn
    have h1 := (hKU hp).1.1
    have h2 := (hKU hp').1.2
    have h3 : p.re ≤ p'.re := hpmin hp'
    exact ⟨(l + p.re) / 2, (p'.re + r) / 2, by linarith, by linarith, by linarith, fun q hq ↦
      ⟨lt_of_lt_of_le (by linarith) (hpmin hq), lt_of_le_of_lt (hpmax hq) (by linarith)⟩⟩
  have hsub : Icc a b ⊆ Ioo l r := fun x hx ↦ ⟨hla.trans_le hx.1, hx.2.trans_lt hbr⟩
  obtain ⟨δ, hδ, hδfg, hδK⟩ : ∃ δ > 0, (∀ x ∈ Icc a b, 2 * δ ≤ g x - f x) ∧
      ∀ q ∈ K, f q.re + δ ≤ q.im ∧ q.im + δ ≤ g q.re := by
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), (∀ x ∈ Icc a b, 2 * δ ≤ g x - f x) ∧
        ∀ q ∈ K, f q.re + δ ≤ q.im ∧ q.im + δ ≤ g q.re := by
      obtain ⟨c, hc, hcm⟩ : ∃ c > 0, ∀ x ∈ Icc a b, c ≤ g x - f x := by
        obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le)
          ((hg.mono hsub).sub (hf.mono hsub))
        exact ⟨_, sub_pos.2 (hfg x (hsub hx)), fun y hy ↦ hm hy⟩
      obtain ⟨c', hc', hcm'⟩ : ∃ c' > 0, ∀ q ∈ K, f q.re + c' ≤ q.im ∧ q.im + c' ≤ g q.re := by
        rcases K.eq_empty_or_nonempty with rfl | hne
        · exact ⟨1, one_pos, by simp⟩
        have hcc : ContinuousOn (fun q : ℂ ↦ min (q.im - f q.re) (g q.re - q.im)) K :=
          (continuous_im.continuousOn.sub (hf.comp continuous_re.continuousOn fun q hq ↦
              (hKU hq).1)).inf
            ((hg.comp continuous_re.continuousOn fun q hq ↦ (hKU hq).1).sub
              continuous_im.continuousOn)
        obtain ⟨q, hq, hm⟩ := hK.exists_isMinOn hne hcc
        refine ⟨_, lt_min (sub_pos.2 (hKU hq).2.1) (sub_pos.2 (hKU hq).2.2), fun p hp ↦ ?_⟩
        have h : min (q.im - f q.re) (g q.re - q.im) ≤ p.im - f p.re ∧
            min (q.im - f q.re) (g q.re - q.im) ≤ g p.re - p.im := le_min_iff.1 (hm hp)
        constructor <;> linarith [h.1, h.2]
      filter_upwards [Iio_mem_nhds (half_pos hc), Iio_mem_nhds hc'] with δ h1 h2
      simp only [mem_Iio] at h1 h2
      exact ⟨fun x hx ↦ by linarith [hcm x hx],
        fun q hq ↦ ⟨by linarith [(hcm' q hq).1], by linarith [(hcm' q hq).2]⟩⟩
    obtain ⟨δ, hδ, hδ0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨δ, hδ0, hδ.1, hδ.2⟩
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b (fun x ↦ f x + δ / 2)
    ((hf.mono hsub).add continuousOn_const) (δ / 4) (by linarith)
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn a b (fun x ↦ g x - δ / 2)
    ((hg.mono hsub).sub continuousOn_const) (δ / 4) (by linarith)
  set lo : ℝ → ℝ := fun x ↦ P.eval x with hlo
  set hi : ℝ → ℝ := fun x ↦ Q.eval x with hhi
  have hlod : ContDiff ℝ ∞ lo := by
    rw [hlo]
    simp_rw [← Polynomial.coe_aeval_eq_eval]
    exact Polynomial.contDiff_aeval (R := ℝ) P ∞
  have hhid : ContDiff ℝ ∞ hi := by
    rw [hhi]
    simp_rw [← Polynomial.coe_aeval_eq_eval]
    exact Polynomial.contDiff_aeval (R := ℝ) Q ∞
  have hbd : ∀ x ∈ Icc a b, f x < lo x ∧ lo x < f x + δ ∧ g x - δ < hi x ∧ hi x < g x ∧
      lo x < hi x := fun x hx ↦ by
    have h1 := abs_lt.1 (hP x hx)
    have h2 := abs_lt.1 (hQ x hx)
    have h3 := hδfg x hx
    simp only [hlo, hhi]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  set V : Set ℂ := verticalRegion a b lo hi
  have hV : IsOpen V :=
    isOpen_verticalRegion hlod.continuous.continuousOn hhid.continuous.continuousOn
  have hVU : V ⊆ verticalRegion l r f g := fun q hq ↦ by
    have h := hbd q.re (Ioo_subset_Icc_self hq.1)
    exact ⟨hsub (Ioo_subset_Icc_self hq.1), h.1.trans hq.2.1, hq.2.2.trans h.2.2.2.1⟩
  -- the coordinates
  let logit : ℝ → ℝ := fun x ↦ Real.log (x / (1 - x))
  have hsl : ∀ x ∈ Ioo (0 : ℝ) 1, Real.sigmoid (logit x) = x := fun x hx ↦ by
    have h1 : 0 < 1 - x := by linarith [hx.2]
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hx.1 h1), inv_div,
      one_add_div hx.1.ne',
      inv_div, add_sub_cancel, div_one]
  have hls : ∀ x, logit (Real.sigmoid x) = x := fun x ↦
    Real.sigmoid_injective (hsl _ ⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩)
  have hsd : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  let S : ℂ → ℂ := fun w ↦ ⟨a + (b - a) * Real.sigmoid w.re,
    lo (a + (b - a) * Real.sigmoid w.re) +
      (hi (a + (b - a) * Real.sigmoid w.re) - lo (a + (b - a) * Real.sigmoid w.re)) *
        Real.sigmoid w.im⟩
  let A : ℂ → ℝ := fun q ↦ logit ((q.re - a) / (b - a))
  let B : ℂ → ℝ := fun q ↦ logit ((q.im - lo q.re) / (hi q.re - lo q.re))
  let T : ℝ → ℂ → ℂ := fun u q ↦ ⟨(1 - u) * q.re + u * A q, (1 - u) * q.im + u * B q⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have hgap : ∀ q ∈ V, 0 < hi q.re - lo q.re := fun q hq ↦
    sub_pos.2 (hbd _ (Ioo_subset_Icc_self hq.1)).2.2.2.2
  have hA : ∀ q ∈ V, (q.re - a) / (b - a) ∈ Ioo (0 : ℝ) 1 := fun q hq ↦
    ⟨div_pos (by linarith [hq.1.1]) hba, (div_lt_one hba).2 (by linarith [hq.1.2])⟩
  have hB : ∀ q ∈ V, (q.im - lo q.re) / (hi q.re - lo q.re) ∈ Ioo (0 : ℝ) 1 := fun q hq ↦
    ⟨div_pos (by linarith [hq.2.1]) (hgap q hq),
      (div_lt_one (hgap q hq)).2 (by linarith [hq.2.2])⟩
  have hSV : ∀ w, S w ∈ V := fun w ↦ by
    have h1 : a + (b - a) * Real.sigmoid w.re ∈ Ioo a b :=
      ⟨lt_add_of_pos_right a (mul_pos hba (Real.sigmoid_pos _)), by
        have := mul_lt_mul_of_pos_left (Real.sigmoid_lt_one w.re) hba
        linarith⟩
    have h2 := sub_pos.2 (hbd _ (Ioo_subset_Icc_self h1)).2.2.2.2
    refine ⟨h1, lt_add_of_pos_right _ (mul_pos h2 (Real.sigmoid_pos _)), ?_⟩
    have := mul_lt_mul_of_pos_left (Real.sigmoid_lt_one w.im) h2
    show lo _ + _ < hi _
    linarith
  have hlogit : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, x < y → logit x < logit y :=
    fun x hx y hy hxy ↦ Real.sigmoid_lt_iff.1 (by rwa [hsl x hx, hsl y hy])
  refine ⟨V, S, T, hV, fun q hq ↦ ?_, hVU, ?_, hSV, fun q hq ↦ ?_, fun w ↦ ?_, ?_,
    fun q ↦ Complex.ext (by simp [T]) (by simp [T]), ?_, fun u hu p hp q hq e ↦ ?_⟩
  · have h := hbd q.re (Ioo_subset_Icc_self (hKab q hq))
    exact ⟨hKab q hq, h.2.1.trans_le (hδK q hq).1, by linarith [h.2.2.1, (hδK q hq).2]⟩
  · have h1 : ContDiff ℝ ∞ fun w : ℂ ↦ a + (b - a) * Real.sigmoid w.re :=
      contDiff_const.add (contDiff_const.mul (hsd.comp reCLM.contDiff))
    have h2 : ContDiff ℝ ∞ fun w : ℂ ↦ lo (a + (b - a) * Real.sigmoid w.re) +
        (hi (a + (b - a) * Real.sigmoid w.re) - lo (a + (b - a) * Real.sigmoid w.re)) *
          Real.sigmoid w.im :=
      (hlod.comp h1).add (((hhid.comp h1).sub (hlod.comp h1)).mul (hsd.comp imCLM.contDiff))
    exact Complex.equivRealProdCLM.symm.contDiff.comp (h1.prodMk h2)
  · have h1 : a + (b - a) * Real.sigmoid (A q) = q.re := by
      rw [hsl _ (hA q hq), mul_div_cancel₀ _ hba.ne']; ring
    refine Complex.ext ?_ ?_
    · simp [S, T, h1]
    · simp only [S, T, sub_self, zero_mul, one_mul, zero_add, h1, B, hsl _ (hB q hq),
        mul_div_cancel₀ _ (hgap q hq).ne']
      ring
  · have hw := hSV w
    have h1 : ((S w).re - a) / (b - a) = Real.sigmoid w.re := by
      simp only [S]; field_simp; ring
    have h2 : ((S w).im - lo (S w).re) / (hi (S w).re - lo (S w).re) = Real.sigmoid w.im := by
      rw [div_eq_iff (hgap _ hw).ne']; simp only [S]; ring
    refine Complex.ext ?_ ?_
    · simp only [T, A, sub_self, zero_mul, one_mul, zero_add, h1, hls]
    · simp only [T, B, sub_self, zero_mul, one_mul, zero_add, h2, hls]
  · have hlog : ContDiffOn ℝ ∞ logit (Ioo 0 1) := fun x hx ↦
      ((Real.contDiffAt_log.2 (div_pos hx.1 (by linarith [hx.2] : (0 : ℝ) < 1 - x)).ne').comp x
        (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id)
          (by linarith [hx.2] : (0 : ℝ) < 1 - x).ne')).contDiffWithinAt
    have h1 : ContDiffOn ℝ ∞ A V := hlog.comp
      ((reCLM.contDiff.sub contDiff_const).div_const _).contDiffOn hA
    have h2 : ContDiffOn ℝ ∞ B V := hlog.comp
      (((imCLM.contDiff.sub (hlod.comp reCLM.contDiff)).contDiffOn).div
        ((hhid.comp reCLM.contDiff).sub (hlod.comp reCLM.contDiff)).contDiffOn
        fun q hq ↦ (hgap q hq).ne') hB
    refine (Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (h1.prodMk h2)).congr
      fun q _ ↦ ?_
    exact Complex.ext (by simp [T]) (by simp [T])
  · have hlog : ContinuousOn logit (Ioo 0 1) := fun x hx ↦
      ((continuousAt_id.div (continuousAt_const.sub continuousAt_id)
        (by linarith [hx.2] : (0 : ℝ) < 1 - x).ne').log
          (div_pos hx.1 (by linarith [hx.2] : (0 : ℝ) < 1 - x)).ne').continuousWithinAt
    have h1 : ContinuousOn A V := hlog.comp
      ((continuous_re.sub continuous_const).div_const _).continuousOn hA
    have h2 : ContinuousOn B V := hlog.comp
      (((continuous_im.sub (hlod.continuous.comp continuous_re)).continuousOn).div
        ((hhid.continuous.comp continuous_re).sub (hlod.continuous.comp continuous_re)).continuousOn
        fun q hq ↦ (hgap q hq).ne') hB
    have hsnd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ V, p.2 ∈ V := fun p hp ↦ hp.2
    refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (((((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul
        (continuous_re.comp continuous_snd)).continuousOn.add
        (continuousOn_fst.mul (h1.comp continuousOn_snd hsnd))).prodMk
      ((((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul
        (continuous_im.comp continuous_snd)).continuousOn.add
        (continuousOn_fst.mul (h2.comp continuousOn_snd hsnd)))) |>.congr fun p _ ↦ ?_
    exact Complex.ext (by simp [T, uncurry]) (by simp [T, uncurry])
  · -- both coordinates are increasing, the second at a fixed abscissa
    have hmono : ∀ {x y p q : ℝ}, x < y → p < q → (1 - u) * x + u * p < (1 - u) * y + u * q :=
      fun hxy hpq ↦ by
      rcases hu.1.eq_or_lt with rfl | h
      · simpa using hxy
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (by linarith [hu.2]))
          (mul_lt_mul_of_pos_left hpq h)
    have e1 := congrArg re e
    have e2 := congrArg im e
    simp only [T] at e1 e2
    have hre : p.re = q.re := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · exact (hmono h (hlogit _ (hA p hp) _ (hA q hq)
          (div_lt_div_of_pos_right (by linarith) hba))).ne e1
      · exact (hmono h (hlogit _ (hA q hq) _ (hA p hp)
          (div_lt_div_of_pos_right (by linarith) hba))).ne' e1
    refine Complex.ext hre ?_
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · refine (hmono h (hlogit _ (hB p hp) _ (hB q hq) ?_)).ne e2
      rw [hre]
      exact div_lt_div_of_pos_right (by linarith) (hgap q hq)
    · refine (hmono h (hlogit _ (hB q hq) _ (hB p hp) ?_)).ne' e2
      rw [hre]
      exact div_lt_div_of_pos_right (by linarith) (hgap q hq)

/-- A family of paths over `(L/2, 1 - L/2)` that rests outside `[L, 1 - L]` continues by the
path at rest. -/
private theorem exists_rested_extension {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) {L : ℝ}
    (hL : L ∈ Ioo (0 : ℝ) (1 / 2)) {Φ : ℝ × ℝ → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ Ioo (L / 2) (1 - L / 2)))
    (hrest : ∀ s, ∀ t ∈ Ioo (L / 2) (1 - L / 2), t ∉ Ioo L (1 - L) → Φ (s, t) = γ t) :
    ∃ Γ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ Γ ∧ (∀ s, ∀ t ∈ Ioo (L / 2) (1 - L / 2), Γ (s, t) = Φ (s, t)) ∧
      ∀ s t, t ∉ Ioo L (1 - L) → Γ (s, t) = γ t := by
  obtain ⟨hL0, hL1⟩ := hL
  classical
  let Γ : ℝ × ℝ → ℂ := fun p ↦ if p.2 ∈ Icc L (1 - L) then Φ p else γ p.2
  have hmid : ∀ p : ℝ × ℝ, p.2 ∈ Ioo (L / 2) (1 - L / 2) → Γ p = Φ p := fun p hp ↦ by
    show ite _ _ _ = _
    split_ifs with h
    · rfl
    · exact (hrest p.1 p.2 hp fun h' ↦ h (Ioo_subset_Icc_self h')).symm
  refine ⟨Γ, contDiff_iff_contDiffAt.2 fun p ↦ ?_, fun s t ht ↦ hmid (s, t) ht,
    fun s t ht ↦ ?_⟩
  · by_cases hp : p.2 ∈ Ioo (L / 2) (1 - L / 2)
    · have hO : IsOpen ((univ : Set ℝ) ×ˢ Ioo (L / 2) (1 - L / 2)) :=
        isOpen_univ.prod isOpen_Ioo
      exact (hΦ.contDiffAt (hO.mem_nhds ⟨mem_univ _, hp⟩)).congr_of_eventuallyEq
        (eventually_of_mem (hO.mem_nhds ⟨mem_univ _, hp⟩) fun q hq ↦ hmid q hq.2)
    · have hO : IsOpen {q : ℝ × ℝ | q.2 ∉ Icc L (1 - L)} :=
        isClosed_Icc.isOpen_compl.preimage continuous_snd
      have hpO : p ∈ {q : ℝ × ℝ | q.2 ∉ Icc L (1 - L)} := fun h ↦
        hp ⟨by linarith [h.1], by linarith [h.2]⟩
      exact (hγ.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (hO.mem_nhds hpO) fun q hq ↦ if_neg hq)
  · show ite _ _ _ = _
    split_ifs with h
    · exact hrest s t ⟨by linarith [h.1], by linarith [h.2]⟩ ht
    · rfl

section Homotopy

variable {γ γ' : ℝ → ℂ} {L : ℝ}

/-- Two paths of the region that agree near their ends are joined in it by a smooth homotopy that
rests there. -/
theorem exists_homotopy_verticalRegion (hlr : l < r) (hf : ContinuousOn f (Ioo l r))
    (hg : ContinuousOn g (Ioo l r)) (hfg : ∀ x ∈ Ioo l r, f x < g x) (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (hL : L ∈ Ioo (0 : ℝ) (1 / 2))
    (heq : EqOn γ' γ (Icc (L / 2) L ∪ Icc (1 - L) (1 - L / 2)))
    (hmem : ∀ t ∈ Icc (L / 2) (1 - L / 2),
      γ t ∈ verticalRegion l r f g ∧ γ' t ∈ verticalRegion l r f g) :
    ∃ Γ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ Γ ∧ (∀ t, Γ (0, t) = γ t) ∧
      (∀ t ∈ Icc L (1 - L), Γ (1, t) = γ' t) ∧ (∀ s t, t ∉ Ioo L (1 - L) → Γ (s, t) = γ t) ∧
      ∀ s, ∀ t ∈ Icc L (1 - L), Γ (s, t) ∈ verticalRegion l r f g := by
  obtain ⟨V, S, T, -, hKV, hVU, hS, hSV, hST, -, hT, -, -, -⟩ :=
    exists_plane_coordinates hlr hf hg hfg (K := γ '' Icc (L / 2) (1 - L / 2) ∪
      γ' '' Icc (L / 2) (1 - L / 2))
      ((isCompact_Icc.image hγ.continuous).union (isCompact_Icc.image hγ'.continuous))
      (union_subset (image_subset_iff.2 fun t ht ↦ (hmem t ht).1)
        (image_subset_iff.2 fun t ht ↦ (hmem t ht).2))
  obtain ⟨hL0, hL1⟩ := hL
  have hVt : ∀ t ∈ Ioo (L / 2) (1 - L / 2), γ t ∈ V ∧ γ' t ∈ V := fun t ht ↦
    ⟨hKV (Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩), hKV (Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)⟩
  have hrest : ∀ s : ℝ, ∀ t ∈ Ioo (L / 2) (1 - L / 2), t ∉ Ioo L (1 - L) →
      S ((1 - (s : ℂ)) * T 1 (γ t) + (s : ℂ) * T 1 (γ' t)) = γ t := fun s t ht hnt ↦ by
    have e : γ' t = γ t := heq (by
      rcases le_or_gt t L with h | h
      · exact Or.inl ⟨ht.1.le, h⟩
      · exact Or.inr ⟨not_lt.1 fun h' ↦ hnt ⟨h, h'⟩, ht.2.le⟩)
    rw [e, ← add_mul, sub_add_cancel, one_mul, hST _ (hVt t ht).1]
  have hm : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo (L / 2) (1 - L / 2), γ p.2 ∈ V ∧ γ' p.2 ∈ V :=
    fun p hp ↦ hVt p.2 hp.2
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ (p.1 : ℂ) := ofRealCLM.contDiff.comp contDiff_fst
  obtain ⟨Γ, hΓ, hΓm, hΓr⟩ := exists_rested_extension hγ ⟨hL0, hL1⟩ (Φ := fun p ↦
      S ((1 - (p.1 : ℂ)) * T 1 (γ p.2) + (p.1 : ℂ) * T 1 (γ' p.2)))
    (hS.comp_contDiffOn (((contDiff_const.sub hc).contDiffOn.mul
      (hT.comp (hγ.comp contDiff_snd).contDiffOn fun p hp ↦ (hm p hp).1)).add
        (hc.contDiffOn.mul (hT.comp (hγ'.comp contDiff_snd).contDiffOn fun p hp ↦ (hm p hp).2))))
    fun s t ht hnt ↦ hrest s t ht hnt
  have hin : ∀ t ∈ Icc L (1 - L), t ∈ Ioo (L / 2) (1 - L / 2) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨Γ, hΓ, fun t ↦ ?_, fun t ht ↦ ?_, hΓr, fun s t ht ↦ ?_⟩
  · by_cases ht : t ∈ Ioo L (1 - L)
    · rw [hΓm 0 t (hin t (Ioo_subset_Icc_self ht))]
      simp [hST _ (hVt t (hin t (Ioo_subset_Icc_self ht))).1]
    · exact hΓr 0 t ht
  · rw [hΓm 1 t (hin t ht)]
    simp [hST _ (hVt t (hin t ht)).2]
  · rw [hΓm s t (hin t ht)]
    exact hVU (hSV _)

/-- If moreover the paths have no winding gap about a point of the region off them, the homotopy
avoids the point. -/
theorem exists_homotopy_verticalRegion_avoiding (hlr : l < r) (hf : ContinuousOn f (Ioo l r))
    (hg : ContinuousOn g (Ioo l r)) (hfg : ∀ x ∈ Ioo l r, f x < g x) (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (hL : L ∈ Ioo (0 : ℝ) (1 / 2))
    (heq : EqOn γ' γ (Icc (L / 2) L ∪ Icc (1 - L) (1 - L / 2)))
    (hmem : ∀ t ∈ Icc (L / 2) (1 - L / 2),
      γ t ∈ verticalRegion l r f g ∧ γ' t ∈ verticalRegion l r f g)
    {p : ℂ} (hp : p ∈ verticalRegion l r f g)
    (hne : ∀ t ∈ Icc (L / 2) (1 - L / 2), γ t ≠ p ∧ γ' t ≠ p)
    (hgap : HasWindingGap (fun t ↦ γ t - p) (fun t ↦ γ' t - p) L (1 - L) 0) :
    ∃ Γ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ Γ ∧ (∀ t, Γ (0, t) = γ t) ∧
      (∀ t ∈ Icc L (1 - L), Γ (1, t) = γ' t) ∧ (∀ s t, t ∉ Ioo L (1 - L) → Γ (s, t) = γ t) ∧
      ∀ s, ∀ t ∈ Icc L (1 - L), Γ (s, t) ∈ verticalRegion l r f g ∧ Γ (s, t) ≠ p := by
  obtain ⟨V, S, T, -, hKV, hVU, hS, hSV, hST, hTS, hT, hT0, hTc, hTi⟩ :=
    exists_plane_coordinates hlr hf hg hfg (K := γ '' Icc (L / 2) (1 - L / 2) ∪
      γ' '' Icc (L / 2) (1 - L / 2) ∪ {p})
      (((isCompact_Icc.image hγ.continuous).union (isCompact_Icc.image hγ'.continuous)).union
        isCompact_singleton)
      (union_subset (union_subset (image_subset_iff.2 fun t ht ↦ (hmem t ht).1)
        (image_subset_iff.2 fun t ht ↦ (hmem t ht).2)) (singleton_subset_iff.2 hp))
  obtain ⟨hL0, hL1⟩ := hL
  have hVt : ∀ t ∈ Icc (L / 2) (1 - L / 2), γ t ∈ V ∧ γ' t ∈ V := fun t ht ↦
    ⟨hKV (Or.inl (Or.inl ⟨t, ht, rfl⟩)), hKV (Or.inl (Or.inr ⟨t, ht, rfl⟩))⟩
  have hpV : p ∈ V := hKV (Or.inr rfl)
  have hin : ∀ t ∈ Icc L (1 - L), t ∈ Icc (L / 2) (1 - L / 2) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hagree : ∀ t ∈ Icc (L / 2) (1 - L / 2), t ∉ Ioo L (1 - L) → γ' t = γ t := fun t ht hnt ↦
    heq (by
      rcases le_or_gt t L with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨not_lt.1 fun h' ↦ hnt ⟨h, h'⟩, ht.2⟩)
  -- the gap is the same in the coordinates
  set D : (ℝ → ℂ) → ℝ → ℝ → ℂ := fun c u t ↦ T u (c t) - T u p with hD
  have hDne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (L / 2) (1 - L / 2),
      D γ u t ≠ 0 ∧ D γ' u t ≠ 0 := fun u hu t ht ↦
    ⟨sub_ne_zero.2 fun h ↦ (hne t ht).1 (hTi u hu (hVt t ht).1 hpV h),
      sub_ne_zero.2 fun h ↦ (hne t ht).2 (hTi u hu (hVt t ht).2 hpV h)⟩
  have hDc : ∀ c : ℝ → ℂ, Continuous c → (∀ t ∈ Icc (L / 2) (1 - L / 2), c t ∈ V) →
      ContinuousOn (uncurry (D c)) (Icc 0 1 ×ˢ Icc L (1 - L)) := fun c hc hcV ↦
    (hTc.comp ((continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn)
      fun q hq ↦ ⟨hq.1, hcV _ (hin _ hq.2)⟩).sub
      (hTc.comp ((continuous_fst.prodMk continuous_const).continuousOn)
        fun q hq ↦ ⟨hq.1, hpV⟩)
  have hgap1 : HasWindingGap (D γ 1) (D γ' 1) L (1 - L) 0 := by
    have hL' : L ≤ 1 - L := by linarith
    have hend : ∀ t, (t = L ∨ t = 1 - L) → γ' t = γ t := fun t ht ↦
      hagree t (hin t (by rcases ht with rfl | rfl <;> simp [hL'])) fun h ↦ by
        rcases ht with rfl | rfl
        exacts [lt_irrefl _ h.1, lt_irrefl _ h.2]
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    obtain ⟨n, hn⟩ := exists_hasWindingGap hL' (f := D γ 1) (g := D γ' 1)
      ((hDc γ hγ.continuous fun t ht ↦ (hVt t ht).1).comp (f := fun t ↦ ((1 : ℝ), t))
        (by fun_prop) fun t ht ↦ ⟨h1I, ht⟩)
      ((hDc γ' hγ'.continuous fun t ht ↦ (hVt t ht).2).comp (f := fun t ↦ ((1 : ℝ), t))
        (by fun_prop) fun t ht ↦ ⟨h1I, ht⟩)
      (fun t ht ↦ (hDne 1 h1I t (hin t ht)).1) (fun t ht ↦ (hDne 1 h1I t (hin t ht)).2)
      (by simp [hD, hend L (Or.inl rfl)]) (by simp [hD, hend (1 - L) (Or.inr rfl)])
    have e := hasWindingGap_square (F := uncurry (D γ)) (G := uncurry (D γ')) zero_le_one hL'
      (hDc γ hγ.continuous fun t ht ↦ (hVt t ht).1) (hDc γ' hγ'.continuous fun t ht ↦ (hVt t ht).2)
      (fun q hq ↦ (hDne _ hq.1 _ (hin _ hq.2)).1) (fun q hq ↦ (hDne _ hq.1 _ (hin _ hq.2)).2)
      (nB := 0) (nT := 0) (nL := 0) (nR := n)
      (HasWindingGap.refl.congr (fun s _ ↦ rfl) fun s _ ↦ by simp [hD, hend L (Or.inl rfl)])
      (HasWindingGap.refl.congr (fun s _ ↦ rfl) fun s _ ↦ by simp [hD, hend (1 - L) (Or.inr rfl)])
      (hgap.congr (fun t _ ↦ by simp [hD, hT0]) fun t _ ↦ by simp [hD, hT0])
      (hn.congr (fun t _ ↦ rfl) fun t _ ↦ rfl)
    simp at e
    rwa [e] at hn
  obtain ⟨ℓ₀, hℓ₀, heℓ₀, hℓa, hℓb⟩ := hgap1
  -- continued by zero, it is smooth on the larger interval
  let ℓ : ℝ → ℂ := fun t ↦ ℓ₀ (max L (min (1 - L) t))
  have hL' : L ≤ 1 - L := by linarith
  have hℓc : Continuous ℓ := hℓ₀.comp_continuous (by fun_prop)
    fun t ↦ ⟨le_max_left _ _, max_le hL' (min_le_left _ _)⟩
  have hℓ0 : ∀ t, t ∉ Ioo L (1 - L) → ℓ t = 0 := fun t ht ↦ by
    show ℓ₀ _ = 0
    rcases le_or_gt t L with h | h
    · rw [min_eq_right (h.trans hL'), max_eq_left h, hℓa]
    · rw [min_eq_left (not_lt.1 fun h' ↦ ht ⟨h, h'⟩), max_eq_right hL', hℓb]
      simp
  have hℓe : ∀ t ∈ Icc (L / 2) (1 - L / 2), exp (ℓ t) * D γ 1 t = D γ' 1 t := fun t ht ↦ by
    by_cases h : t ∈ Ioo L (1 - L)
    · rw [show ℓ t = ℓ₀ t by simp [ℓ, h.1.le, h.2.le]]
      exact heℓ₀ t (Ioo_subset_Icc_self h)
    · rw [hℓ0 t h, exp_zero, one_mul]
      simp [hD, hagree t ht h]
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set J := Ioo (L / 2) (1 - L / 2)
  have hDd : ∀ c : ℝ → ℂ, ContDiff ℝ ∞ c → (∀ t ∈ J, c t ∈ V) → ContDiffOn ℝ ∞ (D c 1) J :=
    fun c hc hcV ↦ (hT.comp hc.contDiffOn hcV).sub contDiffOn_const
  have hℓd : ContDiffOn ℝ ∞ ℓ J := contDiffOn_of_exp_eq (f := fun t ↦ D γ' 1 t * (D γ 1 t)⁻¹)
    hℓc.continuousOn ((hDd γ' hγ' fun t ht ↦ (hVt t (Ioo_subset_Icc_self ht)).2).mul
      ((hDd γ hγ fun t ht ↦ (hVt t (Ioo_subset_Icc_self ht)).1).inv
        fun t ht ↦ (hDne 1 h1I t (Ioo_subset_Icc_self ht)).1))
    fun t ht ↦ (eq_mul_inv_iff_mul_eq₀ (hDne 1 h1I t (Ioo_subset_Icc_self ht)).1).2
      (hℓe t (Ioo_subset_Icc_self ht))
  have hrest : ∀ s : ℝ, ∀ t ∈ J, t ∉ Ioo L (1 - L) →
      S (T 1 p + exp ((s : ℂ) * ℓ t) * D γ 1 t) = γ t := fun s t ht hnt ↦ by
    rw [hℓ0 t hnt, mul_zero, exp_zero, one_mul, hD]
    simp [hST _ (hVt t (Ioo_subset_Icc_self ht)).1]
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ (q.1 : ℂ) := ofRealCLM.contDiff.comp contDiff_fst
  obtain ⟨Γ, hΓ, hΓm, hΓr⟩ := exists_rested_extension hγ ⟨hL0, hL1⟩ (Φ := fun q ↦
      S (T 1 p + exp ((q.1 : ℂ) * ℓ q.2) * D γ 1 q.2))
    (hS.comp_contDiffOn (contDiffOn_const.add ((hc.contDiffOn.mul
      (hℓd.comp contDiffOn_snd fun q hq ↦ hq.2)).cexp.mul
        ((hDd γ hγ fun t ht ↦ (hVt t (Ioo_subset_Icc_self ht)).1).comp contDiffOn_snd
          fun q hq ↦ hq.2))))
    fun s t ht hnt ↦ hrest s t ht hnt
  have hin' : ∀ t ∈ Icc L (1 - L), t ∈ J := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨Γ, hΓ, fun t ↦ ?_, fun t ht ↦ ?_, hΓr, fun s t ht ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · by_cases ht : t ∈ Ioo L (1 - L)
    · rw [hΓm 0 t (hin' t (Ioo_subset_Icc_self ht))]
      simp [hD, hST _ (hVt t (hin t (Ioo_subset_Icc_self ht))).1]
    · exact hΓr 0 t ht
  · rw [hΓm 1 t (hin' t ht), ofReal_one, one_mul, hℓe t (hin t ht), hD]
    simp [hST _ (hVt t (hin t ht)).2]
  · rw [hΓm s t (hin' t ht)]
    exact hVU (hSV _)
  · rw [hΓm s t (hin' t ht)] at h
    have := congrArg (T 1) h
    rw [hTS, add_eq_left] at this
    exact mul_ne_zero (exp_ne_zero _) (hDne 1 h1I t (hin t ht)).1 this

end Homotopy

end Canon

end
