/-
A flat event is a crossing change.
-/
import Canon.Lemmas.Skein.Transparency.FlatGerm
import Canon.Lemmas.Skein.Transparency.GermThread
import Canon.Lemmas.Skein.ChebyshevFrobenius.SkewTransparency
import Canon.Lemmas.Skein.Mirror

/-!
# A flat event is a crossing change

Shortly before and shortly after a flat event the bands are isotopic to the two families
`Skein.eventBands` with opposite bumps, which form a crossing and its change in a small
coordinate cube about the common point.  So a polynomial which commutes with the generator of the
once-punctured torus up to a scalar `s` with `s * s = 1` passes through the moving band up to
that scalar.

## Main results

* `Skein.IsFlatEvent.exists_pos_forall_isBandFamily`: the two crossings are families of bands.
* `Skein.IsFlatEvent.exists_pos_germThread_eq_smul`: the scalar of a flat event.
-/

open scoped Manifold ContDiff Topology
open Polynomial Set Filter

noncomputable section

namespace Skein

open StripSurgery (gap)
open KauffmanSphere (windowHill)

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {B : ℝ → Fin n → ℝ × ℝ → M} {χ : E3 → M} {i₁ i₂ : Fin n} {s₁ s₂ δ r ρ : ℝ}

namespace IsFlatEvent

omit [IsManifold I ∞ M] in
/-- Without bumps the pushed bands are the bands of the time `c` near the cores. -/
theorem eventBands_zero (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) {ε c t : ℝ} (i : Fin n) (s : ℝ)
    (ht : |t| ≤ 3 * r / 4) :
    eventBands B χ i₁ i₂ s₁ s₂ r ε 0 c 0 i (s, t) = B c i (s, t) := by
  by_cases hi₂ : i = i₂
  · subst hi₂
    simp [eventBands_moving]
  by_cases hi₁ : i = i₁
  · subst hi₁
    rw [eventBands_fixed _ _ _ _ _ _ _ _ _ h.ne, h.fixed_apply c]
    simp only [zero_mul]
    rw [eventSquash_of_abs_le h.radius_pos ht]
    split_ifs with hs
    · exact (h.fixed_eq hs.le (by linarith [h.radius_pos])).symm
    · rfl
  rw [eventBands_of_ne B χ s₁ s₂ r ε 0 c 0 hi₁ hi₂, h.fixed c i hi₂]

omit [IsManifold I ∞ M] in
/-- Away from the time of the event the bands form a germ. -/
theorem isBandGerm_time (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) {v : ℝ} (hv : v ∈ Icc (-δ) δ)
    (hv0 : v ≠ 0) : IsBandGerm I (B v) := by
  refine ⟨fun i => (h.smooth i).comp
    (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)),
    h.periodic v, h.immersed v hv, fun i j s s' heq => ?_, h.interior v hv⟩
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, h.embedded v hv i s s' heq⟩
  by_cases hi₂ : i = i₂
  · subst hi₂
    exact absurd (h.unique v hv j (Ne.symm hij) s s' heq).1 hv0
  by_cases hj₂ : j = i₂
  · subst hj₂
    exact absurd (h.unique v hv i hij s' s heq.symm).1 hv0
  rw [h.fixed v i hi₂, h.fixed v j hj₂] at heq
  exact absurd heq (h.disjoint i j hi₂ hj₂ hij s s')

variable [T2Space M]

/-- **The crossings.**  For small `ε` and bumps `a`, `b` of opposite signs and size at most `ε`,
the pushed bands of half-width `ε / 4` form a family of bands. -/
theorem exists_pos_forall_isBandFamily (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (hbox : IsEventBox B χ i₁ i₂ s₁ s₂ r ρ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ 3 * ε₀ ≤ ρ ∧ ∀ ε a b : ℝ, 0 < ε → ε ≤ ε₀ → |a| ≤ ε → |b| ≤ ε → a * b < 0 →
      IsBandFamily I (thinBand (ε / 4) (eventBands B χ i₁ i₂ s₁ s₂ r ε a 0 b)) := by
  have hρ := hbox.pos
  have hρr : ρ < r := by linarith [hbox.le, h.radius_pos]
  -- a fixed germ which agrees with all of them away from the box
  have hfix : IsBandGerm I (eventBands B χ i₁ i₂ s₁ s₂ r ρ ρ 0 0) :=
    h.isBandGerm_eventBands hbox hρ le_rfl (by simp [abs_of_pos hρ]) (by simpa using hρ.le)
      (by simp [hρ.ne'])
  obtain ⟨w₀, hw₀, hfam⟩ := hfix.exists_pos_thinBand
  have hfam₀ := hfam w₀ ⟨hw₀, le_rfl⟩
  refine ⟨min (ρ / 3) w₀, lt_min (by positivity) hw₀,
    by linarith [min_le_left (ρ / 3) w₀], fun ε a b hε hεle ha hb hab => ?_⟩
  have hερ : ε ≤ ρ := by linarith [hεle.trans (min_le_left _ _)]
  have hεw : ε ≤ w₀ := hεle.trans (min_le_right _ _)
  have hεr : ε < r := hερ.trans_lt hρr
  have hac : |(0 : ℝ)| + |a| ≤ r := by simp; linarith
  have hε' := h.box_lt hbox hερ
  -- the width
  have hwid : ∀ t : ℝ, |t| ≤ 1 → |ε / 4 * t| ≤ ε / 4 := fun t ht => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < ε / 4)]
    exact mul_le_of_le_one_right (by positivity) ht
  have hwid₀ : ∀ t : ℝ, |t| ≤ 1 → ∃ t₀, |t₀| ≤ 1 ∧ ε / 4 * t = w₀ * t₀ := fun t ht => by
    refine ⟨ε / 4 * t / w₀, ?_, (mul_div_cancel₀ _ hw₀.ne').symm⟩
    rw [abs_div, abs_of_pos hw₀, div_le_one hw₀]
    linarith [hwid t ht]
  -- away from the box the bands are those of the fixed germ
  have hout : ∀ {i : Fin n} {s a' : ℝ}, IsEventApart i₁ i₂ s₁ s₂ ρ i s → |a'| ≤ ε / 4 →
      eventBands B χ i₁ i₂ s₁ s₂ r ε a 0 b i (s, a') = B 0 i (s, a') ∧
        eventBands B χ i₁ i₂ s₁ s₂ r ρ ρ 0 0 i (s, a') = B 0 i (s, a') := fun {i s a'} hi ha' => by
    have ht : |a'| ≤ 3 * r / 4 := by linarith
    exact ⟨h.eventBands_eq_of_isEventApart hε ⟨fun e => hερ.trans (hi.1 e),
      fun e => hερ.trans (hi.2 e)⟩ ht, h.eventBands_eq_of_isEventApart hρ hi ht⟩
  refine ⟨fun i => (h.contMDiff_eventBands_slice hbox hε hερ i).comp
      (contDiff_widthAffine 0 _).contMDiff,
    fun i s t => by rw [thinBand_apply, thinBand_apply]; exact h.eventBands_periodic i s _,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_, fun i s t ht => ?_⟩
  · -- immersion
    refine injective_mfderiv_comp_widthAffine (h.contMDiff_eventBands_slice hbox hε hερ i) 0
      (by positivity : (ε / 4) ≠ 0) (s, t) ?_
    rw [widthAffine_apply, zero_add]
    have hlt : |ε / 4 * t| < 3 * r / 4 := by linarith [hwid t ht]
    by_cases hi₁ : i = i₁ ∧ gap (s - s₁) < r
    · obtain ⟨rfl, hs⟩ := hi₁
      exact h.injective_mfderiv_eventBands_fixed hε hε' hs hlt
    by_cases hi₂ : i = i₂ ∧ gap (s - s₂) < r
    · obtain ⟨rfl, hs⟩ := hi₂
      exact h.injective_mfderiv_eventBands_moving hε hε' hac hs
        (by linarith [hwid t ht])
    simp only [not_and, not_lt] at hi₁ hi₂
    rw [(h.eventBands_eventuallyEq hε (fun e => hεr.trans_le (hi₁ e))
      (fun e => hεr.trans_le (hi₂ e)) hlt).mfderiv_eq,
      ← (h.eventBands_eventuallyEq (a := ρ) (b := 0) hρ (fun e => hρr.trans_le (hi₁ e))
        (fun e => hρr.trans_le (hi₂ e)) hlt).mfderiv_eq]
    obtain ⟨t₀, ht₀, hteq⟩ := hwid₀ t ht
    have hder := hfam₀.2.2.1 i s t₀ ht₀
    have hcomp := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) (s, t₀)
      ((hfix.1 i).mdifferentiableAt (by simp) :
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I _ (widthAffine 0 w₀ (s, t₀)))
      ((contDiff_widthAffine 0 w₀).contMDiff.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, (hasFDerivAt_widthAffine 0 w₀ (s, t₀)).fderiv] at hcomp
    have hbij : Function.Surjective
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      (LinearMap.injective_iff_surjective (f := ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (w₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap)).1
        (injective_fderiv_widthAffine hw₀.ne')
    have e : widthAffine 0 w₀ (s, t₀) = (s, ε / 4 * t) := by
      rw [widthAffine_apply, zero_add, hteq]
    rw [show thinBand w₀ (eventBands B χ i₁ i₂ s₁ s₂ r ρ ρ 0 0) i =
      eventBands B χ i₁ i₂ s₁ s₂ r ρ ρ 0 0 i ∘ widthAffine 0 w₀ from rfl, hcomp, e] at hder
    exact fun x y hxy => by
      obtain ⟨x', rfl⟩ := hbij x
      obtain ⟨y', rfl⟩ := hbij y
      exact congrArg _ (hder hxy)
  · -- the bands are embedded and disjoint
    rw [thinBand_apply, thinBand_apply] at heq
    have hta := hwid t ht
    have hta' := hwid t' ht'
    suffices hsuff : i = j ∧ ε / 4 * t = ε / 4 * t' ∧ ∃ k : ℤ, s' = s + k from
      ⟨hsuff.1, mul_left_cancel₀ (by positivity) hsuff.2.1, hsuff.2.2⟩
    -- a point in the box
    have hmiss : ∀ {i j : Fin n} {s s' u u' : ℝ}, |u| ≤ ε / 4 → |u'| ≤ ε / 4 →
        ¬ IsEventApart i₁ i₂ s₁ s₂ ρ i s →
        eventBands B χ i₁ i₂ s₁ s₂ r ε a 0 b i (s, u) =
          eventBands B χ i₁ i₂ s₁ s₂ r ε a 0 b j (s', u') →
        i = j ∧ u = u' ∧ ∃ k : ℤ, s' = s + k := by
      intro i j s s' u u' hu hu' hi heq
      have hu3 : |u| ≤ 3 * r / 4 := by linarith
      have hu3' : |u'| ≤ 3 * r / 4 := by linarith
      have hval : ∀ e t₀ x : ℝ, |e| ≤ ε → |e * windowHill t₀ ε x| ≤ ρ := fun e t₀ x he => by
        rw [abs_mul]
        exact ((mul_le_of_le_one_right (abs_nonneg _) (abs_windowHill_le ..)).trans he).trans hερ
      by_cases hj : IsEventApart i₁ i₂ s₁ s₂ r j s'
      · have hjv := (hout (a' := u') (⟨fun e => hρr.le.trans (hj.1 e),
          fun e => hρr.le.trans (hj.2 e)⟩ : IsEventApart i₁ i₂ s₁ s₂ ρ j s') hu').1
        rw [hjv] at heq
        simp only [IsEventApart, not_and_or, Classical.not_imp, not_le] at hi
        rcases hi with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
        · rw [h.eventBands_fixed_eq (hs.trans hρr) hu3] at heq
          exact absurd heq.symm (hbox.miss j s' hj 0 u' _ (by simpa using hρ.le) (by linarith)
            (forall_abs_vec3_le (by linarith) (by rw [abs_eventOffset]; exact hs.le) (hval b _ _ hb)))
        · rw [h.eventBands_moving_eq hac (hs.trans hρr).le (by linarith)] at heq
          exact absurd heq.symm (hbox.miss j s' hj 0 u' _ (by simpa using hρ.le) (by linarith)
            (forall_abs_vec3_le (by rw [abs_eventOffset]; exact hs.le) (by linarith)
              (by rw [zero_add]; exact hval a _ _ ha)))
      have hpos : ∀ x : ℝ, |x| ≤ ε / 4 → 0 < hill (x / ε) := fun x hx => by
        rw [hill_pos_iff, abs_div, abs_of_pos hε, div_lt_one hε]
        linarith
      -- the moving and the fixed band on the flat pieces
      have hcross : ∀ {x y p q : ℝ}, |p| ≤ ε / 4 → |q| ≤ ε / 4 → gap (x - s₂) ≤ r →
          gap (y - s₁) < r →
          eventBands B χ i₁ i₂ s₁ s₂ r ε a 0 b i₂ (x, p) ≠
            eventBands B χ i₁ i₂ s₁ s₂ r ε a 0 b i₁ (y, q) := fun {x y p q} hp hq hx hy hxy => by
        rw [h.eventBands_moving_eq hac hx (by linarith),
          h.eventBands_fixed_eq hy (by linarith)] at hxy
        obtain ⟨h0, h1, h2⟩ := vec3_eq_vec3_iff.1 (h.chart_injective hxy)
        rw [zero_add, windowHill_eq, windowHill_eq, h0, ← h1] at h2
        nlinarith [hpos q hq, hpos p hp, mul_self_nonneg b,
          mul_neg_of_neg_of_pos hab (hpos q hq), congrArg (fun z => b * z) h2]
      simp only [IsEventApart, not_and_or, Classical.not_imp, not_le] at hi hj
      rcases hi with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;> rcases hj with ⟨rfl, hs'⟩ | ⟨rfl, hs'⟩
      · rw [h.eventBands_fixed_eq (hs.trans hρr) hu3, h.eventBands_fixed_eq hs' hu3'] at heq
        obtain ⟨h0, h1, -⟩ := vec3_eq_vec3_iff.1 (h.chart_injective heq)
        exact ⟨rfl, h0, exists_int_of_eventOffset_eq h1⟩
      · exact absurd heq.symm (hcross hu' hu hs'.le (hs.trans hρr))
      · exact absurd heq (hcross hu hu' (hs.trans hρr).le hs')
      · rw [h.eventBands_moving_eq hac (hs.trans hρr).le (by linarith),
          h.eventBands_moving_eq hac hs'.le (by linarith)] at heq
        obtain ⟨h0, h1, -⟩ := vec3_eq_vec3_iff.1 (h.chart_injective heq)
        exact ⟨rfl, h1, exists_int_of_eventOffset_eq h0⟩
    by_cases hi : IsEventApart i₁ i₂ s₁ s₂ ρ i s
    · by_cases hj : IsEventApart i₁ i₂ s₁ s₂ ρ j s'
      · obtain ⟨t₀, ht₀, hteq⟩ := hwid₀ t ht
        obtain ⟨t₀', ht₀', hteq'⟩ := hwid₀ t' ht'
        rw [(hout hi hta).1, ← (hout hi hta).2, (hout hj hta').1, ← (hout hj hta').2, hteq,
          hteq', ← thinBand_apply w₀ (eventBands B χ i₁ i₂ s₁ s₂ r ρ ρ 0 0) i s t₀,
          ← thinBand_apply w₀ (eventBands B χ i₁ i₂ s₁ s₂ r ρ ρ 0 0) j s' t₀'] at heq
        obtain ⟨hij, htt, hk⟩ := hfam₀.2.2.2.1 i j s t₀ s' t₀' ht₀ ht₀' heq
        exact ⟨hij, by rw [hteq, hteq', htt], hk⟩
      · obtain ⟨hij, htt, k, hk⟩ := hmiss hta' hta hj heq.symm
        exact ⟨hij.symm, htt.symm, -k, by push_cast; linarith⟩
    · exact hmiss hta hta' hi heq
  · -- interior
    rw [thinBand_apply]
    have hu := hwid t ht
    by_cases hi₁ : i = i₁ ∧ gap (s - s₁) < r
    · obtain ⟨rfl, hs⟩ := hi₁
      rw [h.eventBands_fixed_eq hs (by linarith)]
      exact h.isInteriorPoint_chart _
    by_cases hi₂ : i = i₂ ∧ gap (s - s₂) < r
    · obtain ⟨rfl, hs⟩ := hi₂
      rw [h.eventBands_moving_eq hac hs.le (by linarith)]
      exact h.isInteriorPoint_chart _
    simp only [not_and, not_lt] at hi₁ hi₂
    obtain ⟨t₀, ht₀, hteq⟩ := hwid₀ t ht
    have hap : IsEventApart i₁ i₂ s₁ s₂ ρ i s :=
      ⟨fun e => hρr.le.trans (hi₁ e), fun e => hρr.le.trans (hi₂ e)⟩
    rw [(hout hap hu).1, ← (hout hap hu).2, hteq,
      ← thinBand_apply w₀ (eventBands B χ i₁ i₂ s₁ s₂ r ρ ρ 0 0)]
    exact hfam₀.2.2.2.2 i s t₀ ht₀

omit [T2Space M] in
/-- The coordinate cube of the crossing, up to a reflection, is an oriented ball. -/
theorem exists_isOrientedBall_scale (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (o : Manifold.Orientation I M) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, (α = 1 ∨ α = -1) ∧
      IsOrientedBall o fun q : E3 => χ !₂[ε * q 1, α * ε * q 0, ε * q 2] := by
  obtain ⟨L, hL⟩ : ∃ L : E3 → E3, L = fun q => !₂[ε * q 1, ε * q 0, ε * q 2] := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : E3 → E3, L' = fun q => !₂[q 1 / ε, q 0 / ε, q 2 / ε] := ⟨_, rfl⟩
  have hLL' : ∀ q, L' (L q) = q := fun q => by
    rw [hL, hL']
    ext k
    fin_cases k <;> simp [hε.ne']
  have hL'L : ∀ q, L (L' q) = q := fun q => by
    rw [hL, hL']
    ext k
    fin_cases k <;> simp <;> field_simp
  have hLs : ContDiff ℝ ∞ L := by
    rw [hL]
    exact contDiff_iff_contDiffAt.2 fun q => contDiffAt_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  have hL's : ContDiff ℝ ∞ L' := by
    rw [hL']
    exact contDiff_iff_contDiffAt.2 fun q => contDiffAt_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  have hLbij : ∀ q, Function.Bijective (fderiv ℝ L q) := fun q => by
    have h1 : (fderiv ℝ L' (L q)).comp (fderiv ℝ L q) = ContinuousLinearMap.id ℝ E3 := by
      rw [← fderiv_comp q (hL's.differentiable (by simp) _) (hLs.differentiable (by simp) _),
        show L' ∘ L = id from funext hLL', fderiv_id]
    have hinj : Function.Injective (fderiv ℝ L q) := fun x y hxy => by
      have hx := congrArg (fun T : E3 →L[ℝ] E3 => T x) h1
      have hy := congrArg (fun T : E3 →L[ℝ] E3 => T y) h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [← hx, ← hy, hxy]
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hφs : ContMDiff 𝓘(ℝ, E3) I ∞ (χ ∘ L) := h.chart_smooth.comp hLs.contMDiff
  have hφi : Function.Injective (χ ∘ L) := h.chart_injective.comp fun x y hxy => by
    rw [← hLL' x, hxy, hLL' y]
  have hbij : ∀ q, Function.Bijective (mfderiv 𝓘(ℝ, E3) I (χ ∘ L) q) := fun q => by
    rw [mfderiv_comp q (h.chart_smooth.mdifferentiableAt (by simp))
      (hLs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (h.chart_bijective (L q)).comp (hLbij q)
  have hφ1 : ContMDiffOn 𝓘(ℝ, E3) I 1 (χ ∘ L) univ := (hφs.of_le (by simp)).contMDiffOn
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o
    (hbij 0) with h0 | h0
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hb : IsOrientedBall o (χ ∘ L) := ⟨hφs, fun p =>
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ hφ1 (fun q _ => hbij q) (mem_univ 0) h0 (mem_univ p), hφi.injOn⟩
    simpa [hL, Function.comp_def] using hb
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hb : IsOrientedBall o ((χ ∘ L) ∘ crossingMirror) :=
      IsOrientedBall.comp_crossingMirror ⟨hφs, fun p =>
        Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
          isPreconnected_univ hφ1 (fun q _ => hbij q) (mem_univ 0) h0 (mem_univ p), hφi.injOn⟩
    simpa [hL, Function.comp_def, crossingMirror_apply] using hb

variable {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-- **The crossing change of a flat event.**  For small `ε` the pushed bands with opposite bumps
of size `ε` are a crossing of the fixed band over the moving one and its change. -/
theorem exists_isCrossing (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (hbox : IsEventBox B χ i₁ i₂ s₁ s₂ r ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧ ∃ (φ : E3 → M) (c₁ e₂ : ℝ),
      KCF.IsCrossing o φ (thinBand (ε / 4) (eventBands B χ i₁ i₂ s₁ s₂ r ε (-ε) 0 ε)) i₁ i₂
        s₁ c₁ 1 s₂ ε e₂ ∧
      KCF.IsCrossingChange (I := I) φ
        (thinBand (ε / 4) (eventBands B χ i₁ i₂ s₁ s₂ r ε (-ε) 0 ε))
        (thinBand (ε / 4) (eventBands B χ i₁ i₂ s₁ s₂ r ε ε 0 (-ε))) i₁ i₂ s₁ c₁ 1 s₂ ε e₂ := by
  obtain ⟨ε, hε, h3ε, hfam⟩ := h.exists_pos_forall_isBandFamily hbox
  obtain ⟨α, hα, hball⟩ := h.exists_isOrientedBall_scale o hε
  have hρr : ρ < r := by linarith [hbox.le, h.radius_pos]
  have hαabs : |α| = 1 := by rcases hα with rfl | rfl <;> simp
  have hαα : α * α = 1 := by rcases hα with rfl | rfl <;> simp
  have hε2 : -ε * ε < 0 := by nlinarith
  have hbp := hfam ε (-ε) ε hε le_rfl (by simp [abs_of_pos hε]) (by simp [abs_of_pos hε]) hε2
  have hbm := hfam ε ε (-ε) hε le_rfl (by simp [abs_of_pos hε]) (by simp [abs_of_pos hε])
    (by nlinarith)
  have hac : ∀ e : ℝ, |e| ≤ ε → |(0 : ℝ)| + |e| ≤ r := fun e he => by simp; linarith
  have hw : ∀ v : ℝ, |v| ≤ 1 → |ε / 4 * v| ≤ ε / 4 := fun v hv => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < ε / 4)]
    exact mul_le_of_le_one_right (by positivity) hv
  have habs3 : ∀ x : ℝ, x ∈ Icc (-3 : ℝ) 3 → |ε * x| ≤ 3 * ε := fun x hx => by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [abs_le.2 hx, hx.1, hx.2]
  have hhill : ∀ x : ℝ, hill (α * x) = hill x := fun x => by
    rcases hα with rfl | rfl <;> simp [hill_neg]
  -- the pieces of the two bands in the window
  have hup : ∀ (a b : ℝ) (x : ℝ), x ∈ Icc (-3 : ℝ) 3 → ∀ v ∈ Icc (-1 : ℝ) 1,
      thinBand (ε / 4) (eventBands B χ i₁ i₂ s₁ s₂ r ε a 0 b) i₁ (s₁ + α * ε * x, 1 * v) =
        χ !₂[ε * (v / 4), α * ε * x, b * hill x] := fun a b x hx v hv => by
    have hx' : |α * ε * x| < 1 / 2 := by
      rw [mul_assoc, abs_mul, hαabs, one_mul]
      linarith [habs3 x hx, hbox.le, h.radius_lt]
    have hoff : eventOffset s₁ (s₁ + α * ε * x) = α * ε * x := by
      simpa using eventOffset_apply s₁ hx' 0
    rw [one_mul, thinBand_apply, h.eventBands_fixed_eq, windowHill_eq, hoff]
    · congr 1
      rw [vec3_eq_vec3_iff]
      refine ⟨by ring, rfl, ?_⟩
      rw [show α * ε * x / ε = α * x by field_simp, hhill]
    · rw [← abs_eventOffset, hoff, mul_assoc, abs_mul, hαabs, one_mul]
      linarith [habs3 x hx]
    · linarith [hw v (abs_le.2 hv)]
  have hlow : ∀ (a b : ℝ), |a| ≤ ε → ∀ y ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-1 : ℝ) 1,
      thinBand (ε / 4) (eventBands B χ i₁ i₂ s₁ s₂ r ε a 0 b) i₂ (s₂ + ε * y, α * v) =
        χ !₂[ε * y, α * ε * (v / 4), a * hill y] := fun a b ha y hy v hv => by
    have hy' : |ε * y| < 1 / 2 := by linarith [habs3 y hy, hbox.le, h.radius_lt]
    have hoff : eventOffset s₂ (s₂ + ε * y) = ε * y := by simpa using eventOffset_apply s₂ hy' 0
    rw [thinBand_apply, h.eventBands_moving_eq (hac a ha), windowHill_eq, hoff]
    · congr 1
      rw [vec3_eq_vec3_iff]
      refine ⟨rfl, by ring, ?_⟩
      rw [zero_add, show ε * y / ε = y by field_simp]
    · rw [← abs_eventOffset, hoff]
      linarith [habs3 y hy]
    · have := hw v (abs_le.2 hv)
      rw [abs_mul] at this
      rw [abs_mul, abs_mul, hαabs, one_mul]
      linarith
  have hcoord : ∀ {q : E3}, q ∈ standardBall → ∀ k,
      |(!₂[ε * q 1, α * ε * q 0, ε * q 2] : E3) k| ≤ 3 * ε := fun {q} hq => by
    refine forall_abs_vec3_le ?_ ?_ ?_
    · exact habs3 _ (abs_le.1 (hq 1))
    · rw [mul_assoc, abs_mul, hαabs, one_mul]
      exact habs3 _ (abs_le.1 (hq 0))
    · exact habs3 _ (abs_le.1 (hq 2))
  refine ⟨ε, hε, by linarith, _, α * ε, α, ⟨hball, hbp, ?_, hε.ne', abs_one, hαabs, ?_, ?_, ?_⟩,
    ⟨hbm, ?_, ?_, ?_⟩⟩
  · rcases hα with rfl | rfl <;> simp [hε.ne']
  · intro x hx v hv
    rw [hup (-ε) ε x hx v hv]
    congr 1
  · intro y hy v hv
    rw [hlow (-ε) ε (by simp [abs_of_pos hε]) y hy v hv]
    congr 1
    rw [vec3_eq_vec3_iff]
    simp [underStrip]
  · -- the bands in the cube
    ext x
    constructor
    · rintro ⟨⟨i, s, t, ht, rfl⟩, q, hq, hqx⟩
      refine ⟨q, ⟨?_, hq⟩, hqx⟩
      rw [thinBand_apply] at hqx
      have hta := hw t ht
      have hfixed : gap (s - s₁) < r → i = i₁ → q ∈ crossingTangle := fun hs e => by
        subst e
        rw [h.eventBands_fixed_eq hs (by linarith)] at hqx
        obtain ⟨h0, h1, h2⟩ := vec3_eq_vec3_iff.1 (h.chart_injective hqx)
        refine Or.inl ⟨?_, ?_⟩
        · have : |ε * q 1| ≤ ε / 4 := by rw [h0]; exact hta
          rw [abs_mul, abs_of_pos hε] at this
          nlinarith
        · rw [windowHill_eq, ← h1, show α * ε * q 0 / ε = α * q 0 by field_simp, hhill] at h2
          exact mul_left_cancel₀ hε.ne' h2
      have hmov : gap (s - s₂) < r → i = i₂ → q ∈ crossingTangle := fun hs e => by
        subst e
        rw [h.eventBands_moving_eq (hac _ (by simp [abs_of_pos hε])) hs.le (by linarith)] at hqx
        obtain ⟨h0, h1, h2⟩ := vec3_eq_vec3_iff.1 (h.chart_injective hqx)
        refine Or.inr ⟨?_, ?_⟩
        · have : |α * ε * q 0| ≤ ε / 4 := by rw [h1]; exact hta
          rw [mul_assoc, abs_mul, hαabs, one_mul, abs_mul, abs_of_pos hε] at this
          nlinarith
        · rw [windowHill_eq, zero_add, ← h0, show ε * q 1 / ε = q 1 by field_simp] at h2
          exact mul_left_cancel₀ hε.ne' (by rw [h2]; ring)
      by_cases hi : IsEventApart i₁ i₂ s₁ s₂ r i s
      · rw [h.eventBands_eq_of_isEventApart hε ⟨fun e => le_trans (by linarith) (hi.1 e),
          fun e => le_trans (by linarith) (hi.2 e)⟩ (by linarith)] at hqx
        exact absurd hqx.symm (hbox.miss i s hi 0 _ _ (by simpa using hbox.pos.le)
          (by linarith) fun k => (hcoord hq k).trans h3ε)
      · simp only [IsEventApart, not_and_or, Classical.not_imp, not_le] at hi
        rcases hi with ⟨e, hs⟩ | ⟨e, hs⟩
        · exact hfixed hs e
        · exact hmov hs e
    · rintro ⟨q, ⟨hqT, hq⟩, rfl⟩
      refine ⟨?_, q, hq, rfl⟩
      rcases hqT with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨i₁, s₁ + α * ε * q 0, 1 * (4 * q 1), ?_, ?_⟩
        · rw [one_mul, abs_mul]; norm_num; linarith
        · rw [hup (-ε) ε (q 0) (abs_le.1 (hq 0)) (4 * q 1)
            (abs_le.1 (by rw [abs_mul]; norm_num; linarith))]
          congr 1
          rw [vec3_eq_vec3_iff, h2]
          exact ⟨by ring, rfl, rfl⟩
      · refine ⟨i₂, s₂ + ε * q 1, α * (4 * q 0), ?_, ?_⟩
        · rw [abs_mul, hαabs, one_mul, abs_mul]; norm_num; linarith
        · rw [hlow (-ε) ε (by simp [abs_of_pos hε]) (q 1) (abs_le.1 (hq 1)) (4 * q 0)
            (abs_le.1 (by rw [abs_mul]; norm_num; linarith))]
          congr 1
          rw [vec3_eq_vec3_iff, h2]
          exact ⟨rfl, by ring, by ring⟩
  · intro x hx v hv
    rw [hup ε (-ε) x hx v hv]
    congr 1
    rw [vec3_eq_vec3_iff]
    simp [KCF.overStripBar]
  · intro y hy v hv
    rw [hlow ε (-ε) (by simp [abs_of_pos hε]) y hy v hv]
    congr 1
  · intro i s u hu hmem
    rw [thinBand_apply] at hmem ⊢
    rw [thinBand_apply]
    have hua := hw u hu
    by_cases hi : IsEventApart i₁ i₂ s₁ s₂ ε i s
    · rw [h.eventBands_eq_of_isEventApart hε hi (by linarith),
        h.eventBands_eq_of_isEventApart hε hi (by linarith)]
    · -- near the centre the point is in the cube
      exfalso
      apply hmem
      simp only [IsEventApart, not_and_or, Classical.not_imp, not_le] at hi
      have hdiv : ∀ x : ℝ, |x| ≤ ε → |x / ε| ≤ 3 := fun x hx => by
        rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
        linarith
      rcases hi with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
      · rw [h.eventBands_fixed_eq (by linarith) (by linarith)]
        refine ⟨!₂[eventOffset s₁ s / (α * ε), ε / 4 * u / ε,
          ε * windowHill s₁ ε s / ε], ?_, ?_⟩
        · refine forall_abs_vec3_le ?_ (hdiv _ (by linarith)) (hdiv _ ?_)
          · rw [abs_div, abs_mul, hαabs, one_mul, abs_eventOffset, abs_of_pos hε, div_le_iff₀ hε]
            linarith
          · rw [abs_mul, abs_of_pos hε]
            exact mul_le_of_le_one_right hε.le (abs_windowHill_le ..)
        · have hα0 : α ≠ 0 := by rcases hα with rfl | rfl <;> norm_num
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          congr 1
          rw [vec3_eq_vec3_iff]
          refine ⟨?_, ?_, ?_⟩ <;> field_simp
      · rw [h.eventBands_moving_eq (hac _ (by simp [abs_of_pos hε])) (by linarith) (by linarith)]
        refine ⟨!₂[ε / 4 * u / (α * ε), eventOffset s₂ s / ε,
          (0 + -ε * windowHill s₂ ε s) / ε], ?_, ?_⟩
        · refine forall_abs_vec3_le ?_ (hdiv _ (by rw [abs_eventOffset]; linarith)) (hdiv _ ?_)
          · rw [abs_div, abs_mul (α), hαabs, one_mul, abs_of_pos hε, div_le_iff₀ hε]
            linarith
          · rw [zero_add, abs_mul, abs_neg, abs_of_pos hε]
            exact mul_le_of_le_one_right hε.le (abs_windowHill_le ..)
        · have hα0 : α ≠ 0 := by rcases hα with rfl | rfl <;> norm_num
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          congr 1
          rw [vec3_eq_vec3_iff]
          refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **The scalar of a flat event.**  In a flat event thread the variable along the moving band
and along the fixed band a polynomial `P₀` with `P₀(x₁₀) x₀₁ = s x₀₁ P₀(x₁₀)` in the skein algebra
of the once-punctured torus, where `s * s = 1`.  Then for all small `v > 0` the threadings at
the times `v` and `-v` differ by the factor `s`. -/
theorem exists_pos_germThread_eq_smul (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) {P₀ : R[X]} {s : R}
    (hP₀ : aeval (Punctured.slopeClass KCF.torusOr R A (1, 0)) P₀ *
        Punctured.slopeClass KCF.torusOr R A (0, 1) =
      s • (Punctured.slopeClass KCF.torusOr R A (0, 1) *
        aeval (Punctured.slopeClass KCF.torusOr R A (1, 0)) P₀)) (hs : s * s = 1)
    (P : Fin n → R[X]) (hP₁ : P i₁ = P₀) (hP₂ : P i₂ = X) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ ∀ v ∈ Ioc 0 d,
      germThread o A P (B v) = s • germThread o A P (B (-v)) := by
  obtain ⟨ρ, hρ, hρle, hmiss⟩ := h.exists_box
  have hbox : IsEventBox B χ i₁ i₂ s₁ s₂ r ρ := ⟨hρ, hρle, hmiss⟩
  obtain ⟨ε, hε, hερ, φ, c₁, e₂, hcr, hch⟩ := h.exists_isCrossing o hbox
  have hρδ : ρ ≤ δ := by linarith [h.radius_le, h.radius_pos]
  refine ⟨ρ, hρ, hρδ, fun v hv => ?_⟩
  have key := KCF.thread_update_eq_smul_of_isCrossingChange o A hP₀ hcr h.ne hch P hP₂
  rw [Function.update_eq_self_iff.2 hP₁.symm] at key
  -- each crossing is the family of a time
  have hpath : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → germThread o A P (B (σ * v)) =
      threadFamily o A P
        (thinBand (ε / 4) (eventBands B χ i₁ i₂ s₁ s₂ r ε (σ * ε) 0 (-(σ * ε)))) := by
    intro σ hσ
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have habs : |σ * ε| = ε := by rw [abs_mul, hσabs, one_mul, abs_of_pos hε]
    have hfam : IsBandFamily I
        (thinBand (ε / 4) (eventBands B χ i₁ i₂ s₁ s₂ r ε (σ * ε) 0 (-(σ * ε)))) := by
      rcases hσ with rfl | rfl
      · simpa using hch.bands
      · simpa using hcr.bands
    have hg : IsBandGerm I (eventBands B χ i₁ i₂ s₁ s₂ r ε (σ * ε) 0 (-(σ * ε))) := by
      refine h.isBandGerm_eventBands hbox hε hερ ?_ ?_ ?_
      · simp [habs, hερ]
      · rw [abs_neg, habs]; exact hερ
      · simp only [zero_add, ne_eq]
        intro e
        have : σ * ε = 0 := by linarith
        simp [hσ0, hε.ne'] at this
    rw [← hg.germThread_eq o A (by positivity) hfam P]
    -- lower the fixed band
    have e1 := germThread_eq_of_family o A
      (Φ := fun u => eventBands B χ i₁ i₂ s₁ s₂ r ε (σ * ε) 0 (-((1 - u) * (σ * ε))))
      (fun i => h.contMDiff_eventBands hbox hε hερ (fa := fun _ => σ * ε) (fc := fun _ => 0)
        (fb := fun u => -((1 - u) * (σ * ε))) contDiff_const contDiff_const (by fun_prop) i)
      (fun u hu => by
        refine h.isBandGerm_eventBands hbox hε hερ (by simp [habs, hερ]) ?_ ?_
        · rw [abs_neg, abs_mul, habs, abs_of_nonneg (by linarith [hu.2])]
          exact (mul_le_of_le_one_left hε.le (by linarith [hu.1])).trans hερ
        · intro e
          have : (2 - u) * (σ * ε) = 0 := by linarith
          rcases mul_eq_zero.1 this with h' | h'
          · linarith [hu.2]
          · simp [hσ0, hε.ne'] at h') P
    -- change the time
    have e2 := germThread_eq_of_family o A
      (Φ := fun u => eventBands B χ i₁ i₂ s₁ s₂ r ε ((1 - u) * (σ * ε)) (u * (σ * v)) 0)
      (fun i => h.contMDiff_eventBands hbox hε hερ (fa := fun u => (1 - u) * (σ * ε))
        (fc := fun u => u * (σ * v)) (fb := fun _ => 0) (by fun_prop) (by fun_prop)
        contDiff_const i)
      (fun u hu => by
        refine h.isBandGerm_eventBands hbox hε hερ ?_ (by simpa using hρ.le) ?_
        · rw [abs_mul, abs_mul, abs_mul, abs_mul, hσabs, abs_of_nonneg hu.1,
            abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u), abs_of_pos hv.1, abs_of_pos hε]
          nlinarith [hu.1, hu.2, hv.2]
        · intro e
          have e' : σ * (u * v + (1 - u) * ε) = 0 := by linarith
          have e'' : u * v + (1 - u) * ε = 0 := (mul_eq_zero.1 e').resolve_left hσ0
          rcases hu.1.eq_or_lt with hu0 | hu0
          · rw [← hu0] at e''
            linarith
          · nlinarith [mul_pos hu0 hv.1, mul_nonneg (by linarith [hu.2] : (0:ℝ) ≤ 1 - u) hε.le]) P
    simp only [sub_zero, one_mul, sub_self, zero_mul, neg_zero] at e1 e2
    rw [e1, e2]
    have hv' : σ * v ∈ Icc (-δ) δ := abs_le.1 (by
      rw [abs_mul, hσabs, one_mul, abs_of_pos hv.1]
      exact hv.2.trans hρδ)
    have hvg := h.isBandGerm_time hv' (mul_ne_zero hσ0 hv.1.ne')
    refine germThread_congr o A hvg ?_ (δ := r / 2) (by linarith [h.radius_pos])
      (fun i s t ht => (h.eventBands_zero i s (by linarith [h.radius_pos])).symm) P
    refine h.isBandGerm_eventBands hbox hε hερ ?_ (by simpa using hρ.le) ?_
    · rw [abs_zero, add_zero, abs_mul, hσabs, one_mul, abs_of_pos hv.1]
      exact hv.2
    · simpa using mul_ne_zero hσ0 hv.1.ne'
  have hp := hpath 1 (Or.inl rfl)
  have hm := hpath (-1) (Or.inr rfl)
  simp only [one_mul, neg_mul, neg_neg] at hp hm
  rw [hp, hm, key, smul_smul, hs, one_smul]

end IsFlatEvent

end Skein
