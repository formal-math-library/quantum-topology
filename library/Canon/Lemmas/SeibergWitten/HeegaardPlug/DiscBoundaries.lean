/-
Discs without zeros at their boundary in a manifold with a plug.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.FlatTuples
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelRoots
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# Discs without zeros at their boundary

We look at solutions that leave a generator of a Heegaard diagram. For each complex time there is a
disc of points below a given height. The spinors are not small at its boundary if the complex time
is not given by a root of a polynomial, and each such disc is joined to one without zeros.

## Main result

* `SeibergWitten.HeegaardPlug.IsLevelSequence.exists_forall_boundary_notMem`
-/

open Complex Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily Manifold Metric Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ} {P : PathSequence o}
  {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} {ε : ℝ} {x : SymmetricProductSpace S g} {k : ℕ}
  {δ : ℝ} {η : ℂ → ℂ} {k₀ : ℂ} {f : ℂ → Polynomial ℂ}

/-- Far up there are no zeros near the short orbit where the polynomials do not vanish. -/
theorem IsLevelSequence.eventually_notMem_short (h : IsLevelSequence F A D P ε x k)
    (hL : HasLimit P (F 0) N B E) (hf : HasPolynomials (F 0) B E k δ η k₀ f) {p : ℝ × M}
    (hp : 0 < p.1) (hpx : p.2 ∈ (F 0).short.image ((F 0).short.radius / 2))
    (hp0 : ∀ X : ℂ, ‖X‖ = Real.exp (-(2 * π * p.1)) →
      (f X).eval (exp (2 * π * p.1 / T) * (F 0).winding p.2) ≠ 0) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 ∉ P.smallSet z.1 := by
  obtain ⟨q, hq, hqp, hE⟩ := hf.exists_tubeMap_eq hp hpx hp0
  have hq' := hq.trans (half_lt_self (F 0).short.radius_pos)
  have hv : ((F 0).tubeMap q).2 ∈ (F 0).visible := by
    obtain ⟨w, hw, hwp⟩ := hpx
    rw [hqp]
    exact Or.inr ⟨w, lt_trans hw (half_lt_self (F 0).short.radius_pos), hwp⟩
  have h1 := h.toIsPlugSequence
  rw [show p = (F 0).tubeMap q from hqp.symm]
  exact ((hL.short q hq').eq_zero_iff (h1.isSteadyAt hv) (h1.isBoxAt_tubeMap hq').map_nhds).1 hE

/-- **Discs without zeros at their boundary**, for complex times near one that is not given by a
root of the polynomial at the origin, are joined to a disc without zeros. -/
theorem IsLevelSequence.exists_forall_boundary_notMem (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hf : HasPolynomials (F 0) B E k δ η k₀ f) {σ₀ : ℂ} (h₀ : σ₀.im ∈ Ioo 2 (T + 1))
    (h₀f : (f 0).eval (exp (2 * π * σ₀ / T)) ≠ 0) :
    ∃ Q ∈ 𝓝 σ₀, IsCompact Q ∧ IsPreconnected Q ∧ Q ⊆ im ⁻¹' Ioo 2 (T + 1) ∧
      ∀ᶠ S₀ : ℝ in atTop, ∀ᶠ n in atTop,
        (∀ σ ∈ Q, ∀ x, exp (2 * π * S₀ / T) * (F 0).winding x = exp (2 * π * σ / T) →
          (S₀, x) ∉ P.smallSet n) ∧
        ∃ σ ∈ Q, ∀ s ≤ S₀, ∀ x, exp (2 * π * s / T) * (F 0).winding x = exp (2 * π * σ / T) →
          (s, x) ∉ P.smallSet n := by
  have hT : 0 < T := by linarith [hD.lt]
  have hW := (F 0).contMDiff_winding.continuous
  have hε := h.isFine.pos
  have hexp (s : ℝ) (σ : ℂ) (y : M)
      (hy : exp (2 * π * s / T) * (F 0).winding y = exp (2 * π * σ / T)) :
      ‖(F 0).winding y‖ = Real.exp (2 * π * (σ.re - s) / T) := by
    have h1 : (F 0).winding y = exp (2 * π * (σ - s) / T) := by
      rw [mul_sub, sub_div, exp_sub, ← hy, mul_div_cancel_left₀ _ (exp_ne_zero _)]
    rw [h1, norm_exp]
    congr 1
    rw [show 2 * (π : ℂ) * (σ - s) / T = ((2 * π / T : ℝ) : ℂ) * (σ - s) by push_cast; ring,
      re_ofReal_mul, sub_re, ofReal_re]
    ring
  -- a page without zeros far up
  obtain ⟨R, hR⟩ := hf.exists_forall_eval_ne_zero (isCompact_closedBall (0 : ℂ) (1 / 2))
    (closedBall_subset_ball (by norm_num))
  obtain ⟨C, hC⟩ := (F 0).exists_norm_winding_le
  have hlim : Tendsto (fun s : ℝ => Real.exp (2 * π * s / T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop (by positivity)).atTop_div_const hT)
  obtain ⟨S₁, hS₁, hS₁C⟩ : ∃ S₁ : ℝ, R ≤ Real.exp (2 * π * S₁ / T) ∧
      C < Real.exp (2 * π * (S₁ - 1) / T) :=
    ((hlim.eventually_ge_atTop R).and
      ((hlim.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).eventually_gt_atTop C)).exists
  set σ₁ : ℂ := S₁ + 3 * I with hσ₁
  have hσ₁r : σ₁.re = S₁ := by simp [σ₁]
  have hσ₁i : σ₁.im = 3 := by simp [σ₁]
  have hσ₁n : ‖exp (2 * π * σ₁ / T)‖ = Real.exp (2 * π * S₁ / T) := by
    rw [norm_exp, ← hσ₁r]
    congr 1
    rw [show 2 * (π : ℂ) * σ₁ / T = ((2 * π / T : ℝ) : ℂ) * σ₁ by push_cast; ring, re_ofReal_mul]
    ring
  obtain ⟨Q, hQc, hQp, hQ₀, hQ₁, hQ⟩ := exists_isPreconnected_eval_ne_zero
    (hf.monic 0 (mem_ball_self one_pos)).1.ne_zero hT (a := 2) (b := T + 1) (by linarith) h₀
      (by rw [hσ₁i]; constructor <;> linarith [hD.lt]) h₀f
        (hR 0 (mem_closedBall_self (by norm_num)) _ (hS₁.trans_eq hσ₁n.symm))
  refine ⟨Q, hQ₀, hQc, hQp, fun σ hσ => (hQ σ hσ).1, ?_⟩
  set V : Set ℂ := (fun σ : ℂ => exp (2 * π * σ / T)) '' Q
  have hVc : IsCompact V := hQc.image (by fun_prop)
  obtain ⟨δ', hδ', hV⟩ := Metric.nhds_basis_ball.eventually_iff.1
    (hf.eventually_eval_ne_zero hVc (forall_mem_image.2 fun σ hσ => (hQ σ hσ).2))
  obtain ⟨r, hr⟩ := (hQc.image continuous_re).bddAbove
  have hlim' {t : ℝ} (ht : 0 < t) (r : ℝ) :
      Tendsto (fun s : ℝ => Real.exp (2 * π * (r - s) / t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => r - s) atTop atBot := by
      simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left _ r tendsto_neg_atTop_atBot
    exact Real.tendsto_exp_atBot.comp ((h1.const_mul_atBot (by positivity)).atBot_div_const ht)
  obtain ⟨ρ, hρ, hn⟩ := h.exists_isNearLabel
  filter_upwards [(hlim' one_pos 0).eventually_lt_const hδ', (hlim' hT r).eventually_le_const hε,
    eventually_gt_atTop 0] with S₀ h1 h2 h3
  refine .and ?_ (Eventually.mono (p := fun n => ∀ s ≤ S₀, ∀ x, exp (2 * π * s / T) *
    (F 0).winding x = exp (2 * π * σ₁ / T) → (s, x) ∉ P.smallSet n) ?_ fun n hn => ⟨σ₁, hQ₁, hn⟩)
  · -- the discs end where there are no zeros
    have hK : IsCompact ({S₀} ×ˢ {y | exp (2 * π * S₀ / T) * (F 0).winding y ∈ V}) :=
      isCompact_singleton.prod (hVc.isClosed.preimage (by fun_prop)).isCompact
    refine (P.eventually_forall_notMem hK fun p hp => ?_).mono fun n hn σ hσ y hy =>
      hn (S₀, y) ⟨rfl, σ, hσ, hy.symm⟩
    obtain ⟨s, y⟩ := p
    obtain ⟨rfl, hy⟩ := hp
    obtain ⟨σ, hσ, hσy⟩ := id hy
    refine h.eventually_notMem_short hL hf h3 ?_ fun X hX => hV ?_ _ hy
    · have h4 : ‖(F 0).winding y‖ ≤ ε := by
        rw [hexp s σ y hσy.symm]
        refine le_trans ?_ h2
        have := hr ⟨σ, hσ, rfl⟩
        gcongr
      have := (F 0).short.radius_pos
      obtain ⟨w, hw, hwy⟩ := h.isFine.mem_short y h4
      exact ⟨w, lt_trans (b := (F 0).short.radius / 4) hw (by linarith), hwy⟩
    · rw [mem_ball_zero_iff, hX]
      simpa using h1
  · -- the page far up
    have hs (s : ℝ) (y : M)
        (hy : exp (2 * π * s / T) * (F 0).winding y = exp (2 * π * σ₁ / T)) : 1 < s := by
      have h4 := (hexp s σ₁ y hy).symm.trans_lt ((hC y).trans_lt hS₁C)
      rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right hT, mul_lt_mul_iff_right₀ (by positivity),
        hσ₁r] at h4
      linarith
    have hK : IsCompact {p : ℝ × M | p.1 ∈ Icc 1 S₀ ∧
        exp (2 * π * p.1 / T) * (F 0).winding p.2 = exp (2 * π * σ₁ / T) ∧
          ‖(F 0).winding p.2‖ ≤ ε} := by
      have h4 : IsClosed {p : ℝ × M | exp (2 * π * p.1 / T) * (F 0).winding p.2 =
        exp (2 * π * σ₁ / T)} := isClosed_eq (by fun_prop) (by fun_prop)
      have h5 : IsClosed {p : ℝ × M | ‖(F 0).winding p.2‖ ≤ ε} :=
        isClosed_le (by fun_prop) (by fun_prop)
      exact (isCompact_Icc.prod isCompact_univ).of_isClosed_subset
        ((isClosed_Icc.preimage continuous_fst).inter (h4.inter h5)) fun p hp =>
          ⟨hp.1, mem_univ p.2⟩
    have hK' : ∀ᶠ n in atTop, ∀ p ∈ _, p ∉ P.smallSet n :=
      P.eventually_forall_notMem hK fun p hp => by
        refine h.eventually_notMem_short hL hf (one_pos.trans_le hp.1.1) ?_ fun X hX => ?_
        · have := (F 0).short.radius_pos
          obtain ⟨w, hw, hwy⟩ := h.isFine.mem_short p.2 hp.2.2
          exact ⟨w, lt_trans (b := (F 0).short.radius / 4) hw (by linarith), hwy⟩
        · rw [hp.2.1]
          refine hR X (mem_closedBall_zero_iff.2 ?_) _ (hS₁.trans_eq hσ₁n.symm)
          rw [hX, Real.exp_neg, one_div]
          have h4 := Real.add_one_le_exp (2 * π * p.1)
          have h5 : 1 ≤ 2 * π * p.1 :=
            one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hp.1.1
          exact inv_anti₀ two_pos (by linarith)
    filter_upwards [hK', hn, hρ.eventually_gt_atTop S₀] with n h4 h5 h6 s hs₀ y hy
    have hs₁ := hs s y hy
    have hσy : (F 0).winding y = exp (2 * π * (σ₁ - s) / T) := by
      rw [mul_sub, sub_div, exp_sub, ← hy, mul_div_cancel_left₀ _ (exp_ne_zero _)]
    by_cases hy' : ‖(F 0).winding y‖ ≤ ε
    · exact h4 (s, y) ⟨⟨hs₁.le, hs₀⟩, hy, hy'⟩
    · refine (h5 s ⟨by linarith, by linarith⟩).notMem s (by simp) y ?_ (not_le.1 hy').le ?_
      · refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨3, by norm_num, Real.exp (2 * π * (S₁ - s) / T),
          Real.exp_nonneg _, ?_⟩))
        rw [hσy, ofReal_exp, ← exp_add]
        congr 1
        simp only [σ₁]
        push_cast
        ring
      · rintro p hp q hq t ht rfl
        have hpc : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b :=
          ⟨GenericCurves.mem_circleSet_of_mem_torus h.mem_torus.1 hp,
            GenericCurves.mem_circleSet_of_mem_torus h.mem_torus.2 hp⟩
        have hqc : q ≠ c.symm 0 := by
          rintro rfl
          refine disjoint_left.1 (h.isFine.disjoint_basepoint p hpc) (image_mono
            (ball_subset_ball (by linarith)) hq) ⟨0, mem_closedBall_self zero_le_one, rfl⟩
        have hqt : (q, t) ∈ (F 0).page.source := by
          rw [(F 0).page_source]
          exact ⟨hqc, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd ht.1 (not_lt.2 h),
            fun h => absurd ht.2 (not_lt.2 h)⟩
        have hi : ((F 0).height q + t * I : ℂ).im = t := by simp
        have hi' : (σ₁ - s).im = 3 := by simp [hσ₁i]
        have h7 : σ₁ - s = (F 0).height q + t * I := injOn_exp_div hT (a := 0) (b := T) (by simp)
          (mem_preimage.2 (by rw [hi']; constructor <;> linarith [hD.lt]))
          (mem_preimage.2 (by rw [hi]; constructor <;> linarith [hD.lt, ht.1, ht.2])) (by
            beta_reduce
            rw [← hσy, (F 0).winding_page _ hqt]
            congr 1
            ring)
        rw [h7, hi] at hi'
        linarith [ht.2]

end SeibergWitten.HeegaardPlug
