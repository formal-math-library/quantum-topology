/-
Families of radial stretches of the half-plane.
-/
import Canon.Lemmas.Manifold.SmoothRoot
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfSpace
import Canon.Lemmas.StatementNotions.OpenModuli.EmbeddingFamilies

/-!
# Radial stretches of the half-plane

For an increasing function `σ ≥ 0` that vanishes near `0` the maps `x ↦ (1 + q² σ |x|) x` are
diffeomorphisms of the half-plane, smooth in `q`.

## Main results

* `StatementNotions.OpenModuli.exists_radialFamily`
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- The increasing functions `r ↦ r (1 + q² σ r)` have an inverse that is smooth in `q` and the
value. -/
theorem exists_radialInverse {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hm : Monotone σ)
    (h0 : ∀ r ≤ 0, σ r = 0) : ∃ R : ℝ × ℝ → ℝ, ContDiff ℝ ∞ R ∧
      (∀ q r, R (q, r * (1 + q ^ 2 * σ r)) = r) ∧
        ∀ p : ℝ × ℝ, R p * (1 + p.1 ^ 2 * σ (R p)) = p.2 := by
  have hpos : ∀ r, 0 ≤ σ r := fun r => (le_total r 0).elim (fun h => (h0 r h).ge)
    fun h => (h0 0 le_rfl).ge.trans (hm h)
  have hrm : Monotone fun r => r * σ r := fun r s h => by
    rcases le_total r 0 with hr | hr
    · rcases le_total s 0 with hs | hs
      · simp only [h0 r hr, h0 s hs, mul_zero, le_refl]
      · simpa only [h0 r hr, mul_zero] using mul_nonneg hs (hpos s)
    · exact mul_le_mul h (hm h) (hpos r) (hr.trans h)
  have hlip : ∀ q r s, |r - s| ≤ |r * (1 + q ^ 2 * σ r) - s * (1 + q ^ 2 * σ s)| := fun q r s => by
    wlog h : s ≤ r
    · rw [abs_sub_comm, abs_sub_comm (r * _)]
      exact this hσ hm h0 hpos hrm q s r (le_of_not_ge h)
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_left (hrm h) (sq_nonneg q)]
  have hc : Continuous fun p : ℝ × ℝ => p.2 * (1 + p.1 ^ 2 * σ p.2) := by
    have := hσ.continuous
    fun_prop
  have hs : ∀ q, Surjective fun r => r * (1 + q ^ 2 * σ r) := fun q => by
    refine (hc.comp (Continuous.prodMk_right q)).surjective ?_ ?_
    · refine tendsto_atTop_mono' _ ?_ tendsto_id
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact le_mul_of_one_le_right hr (le_add_of_nonneg_right (mul_nonneg (sq_nonneg q) (hpos r)))
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
      simp [h0 r hr]
  choose R hR using fun p : ℝ × ℝ => hs p.1 p.2
  replace hR : ∀ p, R p * (1 + p.1 ^ 2 * σ (R p)) = p.2 := hR
  have hR' : ∀ q r, R (q, r * (1 + q ^ 2 * σ r)) = r := fun q r => by
    have h := hlip q (R (q, r * (1 + q ^ 2 * σ r))) r
    rw [hR (q, r * (1 + q ^ 2 * σ r)), sub_self, abs_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have hRc : ∀ p, ContinuousAt R p := fun p => by
    have h1 : Tendsto (fun p' : ℝ × ℝ => |p'.2 - R p * (1 + p'.1 ^ 2 * σ (R p))|) (𝓝 p) (𝓝 0) := by
      have h2 : Continuous fun p' : ℝ × ℝ => |p'.2 - R p * (1 + p'.1 ^ 2 * σ (R p))| := by fun_prop
      have h3 := h2.tendsto p
      rwa [hR, sub_self, abs_zero] at h3
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun p' => ?_) h1)
    have h := hlip p'.1 (R p') (R p)
    rwa [hR p'] at h
  refine ⟨R, contMDiff_iff_contDiff.1 fun p => ?_, hR', hR⟩
  have hσp := hσ.differentiable (by simp) (R p)
  have hd := (hasDerivAt_id (R p)).mul ((hσp.hasDerivAt.const_mul (p.1 ^ 2)).const_add 1)
  have hd1 : 0 ≤ deriv (id * σ) (R p) := Monotone.deriv_nonneg hrm
  rw [((hasDerivAt_id (R p)).mul hσp.hasDerivAt).deriv] at hd1
  refine contMDiffAt_root (F := fun t y => t * (1 + y.1 ^ 2 * σ t) - y.2) ?_
    (hd.sub_const p.2) ?_ (hRc p) (Eventually.of_forall fun y => sub_eq_zero.2 (hR y))
  · have h : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => q.1 * (1 + q.2.1 ^ 2 * σ q.1) - q.2.2 := by
      fun_prop
    have h' := h.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'
    exact h' _
  · simp only [id_eq, one_mul] at hd1 ⊢
    nlinarith [mul_nonneg (sq_nonneg p.1) hd1]

/-- A function of a parameter and the norm that is constant for small norms is smooth. -/
theorem contDiff_comp_norm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a c : ℝ} (ha : 0 < a)
    (h : ∀ q, ∀ r ∈ Icc 0 a, f (q, r) = c) : ContDiff ℝ ∞ fun p : ℝ × Plane => f (p.1, ‖p.2‖) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p.2 = 0
  · refine contDiffAt_const (c := c) |>.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ p' : ℝ × Plane in 𝓝 p, ‖p'.2‖ < a :=
      continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by simpa [hp] using ha)
    filter_upwards [h1] with p' hp'
    exact h _ _ ⟨norm_nonneg _, hp'.le⟩
  · exact hf.contDiffAt.comp p
      (contDiffAt_fst.prodMk ((contDiffAt_norm ℝ hp).comp p contDiffAt_snd))

/-- **Radial stretches.**  The maps `x ↦ (1 + q² σ |x|) x` are diffeomorphisms of the half-plane,
smooth in the parameter. -/
theorem exists_radialFamily {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hm : Monotone σ) {a : ℝ} (ha : 0 < a)
    (h0 : ∀ r ≤ a, σ r = 0) {n : ℕ} {q : ExtendedSimplex n → ℝ}
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q) :
    ∃ G : ExtendedSimplex n → EuclideanHalfSpace 2 → EuclideanHalfSpace 2, IsEmbeddingFamily G ∧
      (∀ b, Surjective (G b)) ∧ ∀ b x, (G b x).1 = (1 + q b ^ 2 * σ ‖x.1‖) • x.1 := by
  obtain ⟨R, hR, hR1, hR2⟩ := exists_radialInverse hσ hm fun r hr => h0 r (hr.trans ha.le)
  have hpos : ∀ t r, 0 < 1 + t ^ 2 * σ r := fun t r => by
    have h : 0 ≤ σ r := (h0 _ (min_le_right r a)).ge.trans (hm (min_le_left r a))
    positivity
  let G : ExtendedSimplex n → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun b x =>
    ⟨(1 + q b ^ 2 * σ ‖x.1‖) • x.1, mul_nonneg (hpos _ _).le x.2⟩
  let F : ExtendedSimplex n → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun b y =>
    ⟨(1 + q b ^ 2 * σ (R (q b, ‖y.1‖)))⁻¹ • y.1, mul_nonneg (inv_nonneg.2 (hpos _ _).le) y.2⟩
  have hGF : ∀ b y, G b (F b y) = y := fun b y => Subtype.ext <| by
    have h1 := hpos (q b) (R (q b, ‖y.1‖))
    have h2 : ‖(F b y).1‖ = R (q b, ‖y.1‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le), inv_mul_eq_iff_eq_mul₀ h1.ne',
        mul_comm]
      exact (hR2 (q b, ‖y.1‖)).symm
    show (1 + q b ^ 2 * σ ‖(F b y).1‖) • (F b y).1 = y.1
    rw [h2]
    exact smul_inv_smul₀ h1.ne' _
  have hFG : ∀ b x, F b (G b x) = x := fun b x => Subtype.ext <| by
    have h1 := hpos (q b) ‖x.1‖
    have h2 : R (q b, ‖(G b x).1‖) = ‖x.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg h1.le, mul_comm]
      exact hR1 _ _
    show (1 + q b ^ 2 * σ (R (q b, ‖(G b x).1‖)))⁻¹ • (G b x).1 = x.1
    rw [h2]
    exact inv_smul_smul₀ h1.ne' _
  have hv : ContMDiff ((𝓡 n).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × Plane) ∞
      fun p : ExtendedSimplex n × EuclideanHalfSpace 2 => (q p.1, p.2.1) :=
    (hq.comp contMDiff_fst).prodMk_space ((𝓡∂ 2).contMDiff.comp contMDiff_snd)
  have h1 : ContDiff ℝ ∞ fun p : ℝ × Plane => (1 + p.1 ^ 2 * σ ‖p.2‖) • p.2 :=
    (contDiff_const.add ((contDiff_fst.pow 2).mul (contDiff_comp_norm (f := fun p => σ p.2)
      (by fun_prop) ha fun _ r hr => h0 r hr.2))).smul contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × Plane => (1 + p.1 ^ 2 * σ (R (p.1, ‖p.2‖)))⁻¹ • p.2 := by
    have h := contDiff_comp_norm (f := fun p => σ (R p)) (c := 0) (by fun_prop) ha fun t r hr => by
      have h := hR1 t r
      rw [h0 r hr.2, mul_zero, add_zero, mul_one] at h
      rw [h, h0 r hr.2]
    exact ((contDiff_const.add ((contDiff_fst.pow 2).mul h)).inv fun p => (hpos _ _).ne').smul
      contDiff_snd
  let Φ : Diffeomorph ((𝓡 n).prod (𝓡∂ 2)) ((𝓡 n).prod (𝓡∂ 2))
      (ExtendedSimplex n × EuclideanHalfSpace 2) (ExtendedSimplex n × EuclideanHalfSpace 2) ∞ :=
    { toFun := fun p => (p.1, G p.1 p.2)
      invFun := fun p => (p.1, F p.1 p.2)
      left_inv := fun p => Prod.ext rfl (hFG _ _)
      right_inv := fun p => Prod.ext rfl (hGF _ _)
      contMDiff_toFun := contMDiff_fst.prodMk
        (FurtherNotions.RelativeHandlebody.isSmoothDomain_halfSpace.contMDiff_of_comp
          (h1.contMDiff.comp hv))
      contMDiff_invFun := contMDiff_fst.prodMk
        (FurtherNotions.RelativeHandlebody.isSmoothDomain_halfSpace.contMDiff_of_comp
          (h2.contMDiff.comp hv)) }
  exact ⟨G, ⟨fun b => LeftInverse.injective (hFG b), Φ.isLocalDiffeomorph⟩,
    fun b y => ⟨_, hGF b y⟩, fun _ _ => rfl⟩

end StatementNotions.OpenModuli

end
