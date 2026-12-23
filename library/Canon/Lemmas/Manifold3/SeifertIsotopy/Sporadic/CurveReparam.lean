/-
Curves reparametrised and homotopies of their parts.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RadialEnd
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Bypass

/-!
# Curves on a fixed interval

A regular arc over any interval is reparametrised over `[-1, 3]`, at unit speed near both ends,
and extended to a regular curve on the whole line. Paths over one interval are compared by
homotopies with fixed ends within a set.

## Main definitions

* `Manifold3.SeifertIsotopy.HomotopicWithin`

## Main results

* `Manifold3.SeifertIsotopy.IsLevelCurve.exists_reparam`
* `Manifold3.SeifertIsotopy.HomotopicWithin.of_reparam`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- An increasing function which is the identity up to `b` and stays below `b + μ`. -/
theorem exists_squeeze (b : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ r, 0 < deriv φ r) ∧ (∀ r ≤ b, φ r = r) ∧
      ∀ r, φ r < b + μ := by
  set g : ℝ → ℝ := fun r => b + μ - μ ^ 2 / 4 / (r - b + μ / 2)
  set σ : ℝ → ℝ := fun r => Real.smoothTransition ((r - b) / (μ / 4))
  set φ : ℝ → ℝ := fun r => if r ≤ b then r else (1 - σ r) * r + σ r * g r
  have hσ0 : ∀ r ≤ b, σ r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hσs : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hden : ∀ r, b - μ / 4 < r → 0 < r - b + μ / 2 := fun r hr => by linarith
  have hgs : ∀ r, b - μ / 4 < r → HasDerivAt g (μ ^ 2 / 4 / (r - b + μ / 2) ^ 2) r ∧
      ContDiffAt ℝ ∞ g r := fun r hr => by
    refine ⟨?_, contDiffAt_const.sub (contDiffAt_const.div
      ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const) (hden r hr).ne')⟩
    have h1 : HasDerivAt (fun x : ℝ => x - b + μ / 2) 1 r :=
      ((hasDerivAt_id' r).sub_const b).add_const _
    exact (((hasDerivAt_const r (μ ^ 2 / 4)).div h1 (hden r hr).ne').const_sub (b + μ)).congr_deriv
      (by ring)
  have heq : ∀ r, φ r = if r ≤ b then r else (1 - σ r) * r + σ r * g r := fun r => rfl
  have hloc : ∀ r, b - μ / 4 < r → φ =ᶠ[𝓝 r] fun x => (1 - σ x) * x + σ x * g x := fun r hr => by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [heq x]
    split_ifs with h'
    · simp [hσ0 x h']
    · rfl
  have hlow : ∀ r, r < b → φ =ᶠ[𝓝 r] id := fun r hr => by
    filter_upwards [Iio_mem_nhds hr] with x hx
    simp [heq x, le_of_lt (mem_Iio.1 hx)]
  refine ⟨φ, contDiff_iff_contDiffAt.2 fun r => ?_, fun r => ?_, fun r hr => if_pos hr, fun r => ?_⟩
  · rcases lt_or_ge r b with h' | h'
    · exact contDiffAt_id.congr_of_eventuallyEq (hlow r h')
    · exact (((contDiffAt_const.sub hσs.contDiffAt).mul contDiffAt_id).add
        (hσs.contDiffAt.mul (hgs r (by linarith)).2)).congr_of_eventuallyEq (hloc r (by linarith))
  · rcases lt_or_ge r b with h' | h'
    · rw [(hlow r h').deriv_eq, deriv_id]
      exact one_pos
    · obtain ⟨hg, -⟩ := hgs r (by linarith)
      have hs := ((hσs.differentiable (by simp)) r).hasDerivAt
      have hd : HasDerivAt (fun x => (1 - σ x) * x + σ x * g x)
          (1 - σ r + σ r * (μ ^ 2 / 4 / (r - b + μ / 2) ^ 2) + deriv σ r * (g r - r)) r :=
        (((hs.const_sub 1).mul (hasDerivAt_id' r)).add (hs.mul hg)).congr_deriv (by ring)
      rw [(hloc r (by linarith)).deriv_eq, hd.deriv]
      have hpos : 0 < μ ^ 2 / 4 / (r - b + μ / 2) ^ 2 := by
        have := hden r (by linarith)
        positivity
      have hσ1 : 0 ≤ σ r ∧ σ r ≤ 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have hσd : 0 ≤ deriv σ r * (g r - r) := by
        rcases le_or_gt r (b + μ / 4) with h'' | h''
        · refine mul_nonneg (Monotone.deriv_nonneg fun x y hxy =>
            Real.smoothTransition.monotone (by gcongr)) ?_
          have : μ ^ 2 / 4 / (r - b + μ / 2) ≤ μ / 2 := by
            rw [div_le_iff₀ (hden r (by linarith))]
            nlinarith
          simp only [g]
          linarith
        · rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const, zero_mul]
          filter_upwards [Ioi_mem_nhds h''] with x hx
          exact Real.smoothTransition.one_of_one_le (by
            rw [le_div_iff₀ (by linarith)]
            linarith [mem_Ioi.1 hx])
      rcases hσ1.1.eq_or_lt with h0 | h0
      · rw [← h0] at *
        linarith
      · nlinarith [mul_pos h0 hpos]
  · rw [heq r]
    split_ifs with h'
    · linarith
    · have hσ1 : 0 ≤ σ r ∧ σ r ≤ 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have hpos : 0 < μ ^ 2 / 4 / (r - b + μ / 2) :=
        div_pos (by positivity) (hden r (by linarith [not_le.1 h']))
      have hg : g r < b + μ := by simp only [g]; linarith
      rcases hσ1.2.eq_or_lt with h1 | h1
      · rw [h1]
        linarith
      · have hr : r < b + μ / 4 := by
          by_contra h''
          refine h1.ne (Real.smoothTransition.one_of_one_le ?_)
          rw [le_div_iff₀ (by linarith)]
          linarith
        nlinarith [mul_pos (sub_pos.2 h1) (by linarith : 0 < b + μ - r),
          mul_nonneg hσ1.1 (sub_nonneg.2 hg.le)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {T : ℝ} {A : ℝ → M} {J : Set ℝ}

/-- **An arc over `[-1, 3]`.** The arc of the curve over `[c₀, c₁]` is run over `[-1, 3]`, at unit
speed near both ends, by a regular curve of the level defined on the whole line. -/
theorem IsLevelCurve.exists_reparam (hA : IsLevelCurve h T A J) {c₀ c₁ : ℝ} (hc : c₀ < c₁)
    (hJ : Icc c₀ c₁ ⊆ J) :
    ∃ (D : ℝ → M) (χ : ℝ → ℝ) (η : ℝ), ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D ∧ (∀ r, h (D r) = T) ∧
      (∀ r, curveVelocity D r ≠ 0) ∧ InjOn D (Icc (-1) 3) ∧ Continuous χ ∧ StrictMono χ ∧
      χ (-1) = c₀ ∧ χ 3 = c₁ ∧ 0 < η ∧ (∀ r ∈ Icc (-1 : ℝ) 3, D r = A (χ r)) ∧
      (∀ r ∈ Icc (-1 : ℝ) (-1 + η), χ r = c₀ + (r + 1)) ∧
      ∀ r ∈ Icc (3 - η) 3, χ r = c₁ - (3 - r) := by
  set η := min ((c₁ - c₀) / 8) (1 / 2)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη' : η ≤ (c₁ - c₀) / 8 ∧ η ≤ 1 / 2 := ⟨min_le_left _ _, min_le_right _ _⟩
  set ℓ : ℝ → ℝ := fun r => Real.smoothTransition ((r - (-1 + 3 * η)) / (4 - 6 * η))
  have hℓ0 : ∀ r, r ≤ -1 + 3 * η → ℓ r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hη'.2]))
  have hℓ1 : ∀ r, 3 - 3 * η ≤ r → ℓ r = 1 := fun r hr => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by linarith [hη'.2])]
    linarith)
  set f : ℝ → ℝ := fun r =>
    (c₀ + c₁) / 2 - ((1 - ℓ r) * (c₀ + (r + 1)) + ℓ r * (c₁ - (3 - r)))
  have hℓs : ContDiff ℝ ∞ ℓ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hfs : ContDiff ℝ ∞ f := by fun_prop
  have hf0 : ∀ r, r < -1 + 3 * η → deriv f r = -1 := fun r hr => by
    rw [EventuallyEq.deriv_eq (f := fun x => (c₀ + c₁) / 2 - (c₀ + (x + 1)))]
    · simp
    · filter_upwards [Iio_mem_nhds hr] with x hx
      simp [f, hℓ0 x (le_of_lt hx)]
  have hf1 : ∀ r, 3 - 3 * η < r → deriv f r = -1 := fun r hr => by
    rw [EventuallyEq.deriv_eq (f := fun x => (c₀ + c₁) / 2 - (c₁ - (3 - x)))]
    · simp [deriv_const_sub]
    · filter_upwards [Ioi_mem_nhds hr] with x hx
      simp [f, hℓ1 x (le_of_lt hx)]
  obtain ⟨Ψ, hΨ, hΨeq, hΨd⟩ := exists_descent hfs (u₁ := -1 + η) (p := -1 + 2 * η)
    (q := 3 - 2 * η) (u₂ := 3 - η) (by linarith) (by linarith [hη'.2]) (by linarith)
    (fun u hu => by rw [hf0 u (by linarith [hu.2])]; norm_num)
    (fun u hu => by rw [hf1 u (by linarith [hu.1])]; norm_num)
    (by simp [f, hℓ0 (-1 + 2 * η) (by linarith)]; linarith [hη'.1])
    (by simp [f, hℓ1 (3 - 2 * η) (by linarith)]; linarith [hη'.1])
  set χ : ℝ → ℝ := fun r => (c₀ + c₁) / 2 - Ψ r
  have hχs : ContDiff ℝ ∞ χ := contDiff_const.sub hΨ
  have hout0 : ∀ r ≤ -1 + η, χ r = c₀ + (r + 1) := fun r hr => by
    simp [χ, hΨeq r (Or.inl hr), f, hℓ0 r (by linarith)]
  have hout1 : ∀ r, 3 - η ≤ r → χ r = c₁ - (3 - r) := fun r hr => by
    simp [χ, hΨeq r (Or.inr hr), f, hℓ1 r (by linarith)]
  have hχd : ∀ r, 0 < deriv χ r := fun r => by
    rcases lt_or_ge r (-1 + η) with h1 | h1
    · rw [EventuallyEq.deriv_eq (f := fun x => c₀ + (x + 1))]
      · simp
      · filter_upwards [Iio_mem_nhds h1] with x hx using hout0 x (le_of_lt hx)
    rcases le_or_gt r (3 - η) with h2 | h2
    · simp only [χ]
      rw [deriv_const_sub]
      exact neg_pos.2 (hΨd r ⟨h1, h2⟩)
    · rw [EventuallyEq.deriv_eq (f := fun x => c₁ - (3 - x))]
      · simp [deriv_const_sub]
      · filter_upwards [Ioi_mem_nhds h2] with x hx using hout1 x (le_of_lt hx)
  have hχm : StrictMono χ := strictMono_of_deriv_pos hχd
  -- the times stay in the interval of definition
  obtain ⟨μ, hμ, hμJ⟩ : ∃ μ > 0, Icc (c₀ - μ) (c₁ + μ) ⊆ J := by
    obtain ⟨ε, hε, hεJ⟩ := isCompact_Icc.exists_cthickening_subset_open hA.isOpen hJ
    refine ⟨ε, hε, fun u hu => hεJ ?_⟩
    refine Metric.mem_cthickening_of_dist_le u (max c₀ (min c₁ u)) ε _
      ⟨le_max_left _ _, max_le hc.le (min_le_left _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    rcases le_or_gt u c₀ with h1 | h1
    · rw [min_eq_right (h1.trans hc.le), max_eq_left h1]
      constructor <;> linarith [hu.1]
    rcases le_or_gt u c₁ with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1.le]
      constructor <;> linarith
    · rw [min_eq_left h2.le, max_eq_right hc.le]
      constructor <;> linarith [hu.2]
  obtain ⟨φ, hφs, hφd, hφid, hφlt⟩ := exists_squeeze c₁ hμ
  obtain ⟨ψ, hψs, hψd, hψid, hψlt⟩ := exists_squeeze (-c₀) hμ
  set S : ℝ → ℝ := fun r => φ (-ψ (-(χ r)))
  have hSJ : ∀ r, S r ∈ J := fun r => hμJ ⟨by
    have h1 : c₀ - μ < -ψ (-(χ r)) := by linarith [hψlt (-(χ r))]
    rcases le_or_gt (-ψ (-(χ r))) c₁ with h2 | h2
    · simp only [S, hφid _ h2]
      exact h1.le
    · have h3 : φ c₁ ≤ φ (-ψ (-(χ r))) := (strictMono_of_deriv_pos hφd).monotone h2.le
      rw [hφid c₁ le_rfl] at h3
      simp only [S]
      linarith, (hφlt _).le⟩
  have hSχ : ∀ r ∈ Icc (-1 : ℝ) 3, S r = χ r := fun r hr => by
    have h1 : c₀ ≤ χ r := by
      have := hχm.monotone hr.1
      rwa [hout0 (-1) (by linarith), neg_add_cancel, add_zero] at this
    have h2 : χ r ≤ c₁ := by
      have := hχm.monotone hr.2
      rwa [hout1 3 (by linarith), sub_self, sub_zero] at this
    simp only [S]
    rw [hψid _ (by linarith), neg_neg, hφid _ h2]
  have hSs : ContDiff ℝ ∞ S := hφs.comp ((hψs.comp hχs.neg).neg)
  have hSd : ∀ r, HasDerivAt S (deriv φ (-ψ (-(χ r))) * (deriv ψ (-(χ r)) * deriv χ r)) r :=
    fun r => by
    have h1 := ((hψs.differentiable (by simp) (-(χ r))).hasDerivAt.comp r
      ((hχs.differentiable (by simp) r).hasDerivAt.neg)).neg
    exact ((hφs.differentiable (by simp) (-ψ (-(χ r)))).hasDerivAt.comp r h1).congr_deriv (by ring)
  refine ⟨A ∘ S, χ, η, hA.smooth.comp_contMDiff hSs.contMDiff hSJ, fun r => hA.level _ (hSJ r),
    fun r => ?_, ?_, hχs.continuous, hχm, ?_, ?_, hη, fun r hr => by simp [hSχ r hr],
    fun r hr => hout0 r hr.2, fun r hr => hout1 r hr.1⟩
  · have hv : deriv φ (-ψ (-(χ r))) * (deriv ψ (-(χ r)) * deriv χ r) ≠ 0 :=
      (mul_pos (hφd _) (mul_pos (hψd _) (hχd r))).ne'
    rw [comp_def, curveVelocity_comp ((hA.smooth.contMDiffAt (hA.isOpen.mem_nhds (hSJ r))).mdifferentiableAt
      (by simp)) (hSd r), show deriv φ (-ψ (-(χ r))) * (deriv ψ (-(χ r)) * deriv χ r) =
      (deriv φ (-ψ (-(χ r))) * (deriv ψ (-(χ r)) * deriv χ r)) • (1 : ℝ) by simp]
    exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero hv (hA.velocity _ (hSJ r)))
  · intro r hr s hs he
    simp only [comp_apply, hSχ r hr, hSχ s hs] at he
    exact hχm.injective (hA.injOn (hSχ r hr ▸ hSJ r) (hSχ s hs ▸ hSJ s) he)
  · simp [hout0 (-1) (by linarith)]
  · simp [hout1 3 (by linarith)]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The paths over `[a, b]` are homotopic with fixed ends within the set. -/
def HomotopicWithin (S : Set M) (a b : ℝ) (f g : ℝ → M) : Prop :=
  ∃ H : ℝ × ℝ → M, ContinuousOn H (Icc 0 1 ×ˢ Icc a b) ∧ MapsTo H (Icc 0 1 ×ˢ Icc a b) S ∧
    (∀ r ∈ Icc a b, H (0, r) = f r) ∧ (∀ r ∈ Icc a b, H (1, r) = g r) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, H (s, a) = f a ∧ H (s, b) = f b

namespace HomotopicWithin

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {S : Set M} {a b c d : ℝ} {f f' g k : ℝ → M}

theorem congr_right (h : HomotopicWithin S a b f g) (he : EqOn g k (Icc a b)) :
    HomotopicWithin S a b f k :=
  h.elim fun H ⟨hc, hm, h0, h1, hend⟩ => ⟨H, hc, hm, h0, fun r hr => (h1 r hr).trans (he hr), hend⟩

theorem trans (h : HomotopicWithin S a b f g) (h' : HomotopicWithin S a b g k) (hab : a ≤ b) :
    HomotopicWithin S a b f k := by
  classical
  obtain ⟨H, hc, hm, h0, h1, hend⟩ := h
  obtain ⟨H', hc', hm', h0', h1', hend'⟩ := h'
  set F : ℝ × ℝ → M := fun z => if z.1 ≤ 1 / 2 then H (2 * z.1, z.2) else H' (2 * z.1 - 1, z.2)
  have hpre : ∀ z ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc a b, (2 * z.1, z.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b :=
    fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have hpre' : ∀ z ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc a b,
      (2 * z.1 - 1, z.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b :=
    fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have hF' : EqOn F (fun z => H' (2 * z.1 - 1, z.2)) (Icc (1 / 2 : ℝ) 1 ×ˢ Icc a b) := fun z hz => by
    rcases hz.1.1.eq_or_lt with he | he
    · simp only [F, ← he, le_refl, if_true]
      norm_num
      rw [h1 _ hz.2, h0' _ hz.2]
    · simp only [F, not_le.2 he, if_false]
  have hF : EqOn F (fun z => H (2 * z.1, z.2)) (Icc (0 : ℝ) (1 / 2) ×ˢ Icc a b) := fun z hz => by
    simp only [F, hz.1.2, if_true]
  have hU : Icc (0 : ℝ) 1 ×ˢ Icc a b =
      Icc (0 : ℝ) (1 / 2) ×ˢ Icc a b ∪ Icc (1 / 2 : ℝ) 1 ×ˢ Icc a b := by
    rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  refine ⟨F, ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun s hs => ?_⟩
  · rw [hU]
    exact ContinuousOn.union_of_isClosed
      ((hc.comp (by fun_prop) hpre).congr hF) ((hc'.comp (by fun_prop) hpre').congr hF')
      (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
  · rw [hU]
    rintro z (hz | hz)
    · rw [hF hz]
      exact hm (hpre z hz)
    · rw [hF' hz]
      exact hm' (hpre' z hz)
  · simp [F, h0 r hr]
  · norm_num [F]
    exact h1' r hr
  · have hga : g a = f a ∧ g b = f b := by
      have e := hend 1 (right_mem_Icc.2 zero_le_one)
      exact ⟨(h1 a (left_mem_Icc.2 hab)).symm.trans e.1,
        (h1 b (right_mem_Icc.2 hab)).symm.trans e.2⟩
    simp only [F]
    split_ifs with h2
    · exact hend _ ⟨by linarith [hs.1], by linarith⟩
    · have := hend' (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
      exact ⟨this.1.trans hga.1, this.2.trans hga.2⟩

/-- Two runs through one path with the same ends are homotopic. -/
theorem of_reparam {χ χ' : ℝ → ℝ} (hf : ContinuousOn f (Icc c d)) (hfS : MapsTo f (Icc c d) S)
    (hχ : ContinuousOn χ (Icc a b)) (hχ' : ContinuousOn χ' (Icc a b))
    (hm : MapsTo χ (Icc a b) (Icc c d)) (hm' : MapsTo χ' (Icc a b) (Icc c d)) (ha : χ a = χ' a)
    (hb : χ b = χ' b) : HomotopicWithin S a b (f ∘ χ) (f ∘ χ') := by
  set m : ℝ × ℝ → ℝ := fun z => (1 - z.1) * χ z.2 + z.1 * χ' z.2
  have hmem : MapsTo m (Icc 0 1 ×ˢ Icc a b) (Icc c d) := fun z hz =>
    convex_Icc c d (hm hz.2) (hm' hz.2) (by linarith [hz.1.2]) hz.1.1 (by ring)
  have hmc : ContinuousOn m (Icc 0 1 ×ˢ Icc a b) :=
    ((continuousOn_const.sub continuous_fst.continuousOn).mul
      (hχ.comp continuous_snd.continuousOn fun z hz => hz.2)).add
      (continuous_fst.continuousOn.mul (hχ'.comp continuous_snd.continuousOn fun z hz => hz.2))
  refine ⟨f ∘ m, hf.comp hmc hmem, hfS.comp hmem, fun r _ => by simp [m], fun r _ => by simp [m],
    fun s _ => ⟨?_, ?_⟩⟩
  · simp only [comp_apply, m, ← ha]
    ring_nf
  · simp only [comp_apply, m, ← hb]
    ring_nf

end HomotopicWithin

end Manifold3.SeifertIsotopy
