import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening a sheet across the sutures

Near the sutures slide each point along the flow of the band towards them, fully in a narrower band.
The sheet map composed with this slide is constant on the fibres of the narrower band. It is the
old one times the exponential of a small function, and is still a sheet: on the sutures the sheet is
transversal along them, and so it is for every small slide.

## Main results

* `Canon.Sutured.Piece.exists_isStraight`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Where a function is transversal to the height and the suture function, so is it after every
small slide by a function of the two. -/
private theorem eventually_surjective_slide {h σ F : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) {Φ : ℝ → N → N}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × N => Φ p.1 p.2)
    (h0 : ∀ y, Φ 0 y = y) {x : N}
    (hx : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, σ y, F y)) x)) :
    ∀ᶠ p : ℝ × N in 𝓝 (0, x), ∀ a : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a → a (h p.2, σ p.2) = p.1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun z => (h z, σ z, F (Φ (a (h z, σ z)) z))) p.2) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hesymm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
  set T : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := univ ×ˢ e.target
  have hT : IsOpen T := isOpen_univ.prod e.open_target
  set G : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p => F (Φ p.1 (e.symm p.2))
  have hG : ContDiffOn ℝ ∞ G T := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (hF.comp hΦ).comp_contMDiffOn ((contDiff_fst.contMDiff).contMDiffOn.prodMk
      (hesymm.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  have hchart : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := fun hf =>
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hesymm)
  set H := h ∘ e.symm
  set S := σ ∘ e.symm
  set L : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ := fun p =>
    (fderiv ℝ H p.2).prod ((fderiv ℝ S p.2).prod
      ((fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))))
  have hp₀ : ((0 : ℝ), e x) ∈ T := ⟨mem_univ _, e.map_source hxe⟩
  have hLc : ContinuousAt L (0, e x) := by
    have hc : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiffOn ℝ ∞ f e.target →
        ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => fderiv ℝ f p.2) (0, e x) :=
      fun hf => ((hf.continuousOn_fderiv_of_isOpen e.open_target (by simp)).continuousAt
        (e.open_target.mem_nhds (e.map_source hxe))).comp_of_eq continuousAt_snd rfl
    refine continuousAt_clm_apply.2 fun v => ?_
    exact ((hc (hchart hh)).clm_apply continuousAt_const).prodMk
      (((hc (hchart hσ)).clm_apply continuousAt_const).prodMk
        (((hG.continuousOn_fderiv_of_isOpen hT (by simp)).continuousAt
          (hT.mem_nhds hp₀)).clm_apply continuousAt_const))
  have hd : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiffOn ℝ ∞ f e.target →
      ∀ {z}, z ∈ e.target → HasFDerivAt f (fderiv ℝ f z) z := fun hf _ hz =>
    ((hf.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hGd : ∀ {p}, p ∈ T → HasFDerivAt G (fderiv ℝ G p) p := fun hp =>
    ((hG.contDiffAt (hT.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hL0 : Surjective (L (0, e x)) := by
    rw [surjective_mfderiv_iff x hxe
      ((hh.prodMk_space (hσ.prodMk_space hF) x).mdifferentiableAt (by simp))] at hx
    have hF0 : F ∘ e.symm = fun z => G (0, z) := funext fun z => by simp [G, h0]
    have hd0 : HasFDerivAt ((fun y => (h y, σ y, F y)) ∘ e.symm) (L (0, e x)) (e x) := by
      refine (hd (hchart hh) (e.map_source hxe)).prodMk
        ((hd (hchart hσ) (e.map_source hxe)).prodMk ?_)
      show HasFDerivAt (F ∘ e.symm) _ (e x)
      rw [hF0]
      exact (hGd hp₀).comp (e x) ((hasFDerivAt_const (0 : ℝ) (e x)).prodMk (hasFDerivAt_id (e x)))
    rwa [hd0.fderiv] at hx
  have hmem : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (0, e x), Surjective (L p) := by
    have hinj : Injective (L (0, e x)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (L (0, e x)).toLinearMap)
        (by simp)).2 hL0
    have h := hLc.eventually (ContinuousLinearEquiv.isOpen.mem_nhds
      (⟨ContinuousLinearEquiv.ofBijective (L (0, e x)) (LinearMap.ker_eq_bot.2 hinj)
        (LinearMap.range_eq_top.2 hL0), rfl⟩ : L (0, e x) ∈ range _))
    exact h.mono fun p ⟨l, hl⟩ => show Surjective (L p) by rw [← hl]; exact l.surjective
  have hc : ContinuousAt (fun p : ℝ × N => (p.1, e p.2)) (0, x) :=
    continuousAt_fst.prodMk ((e.continuousAt hxe).comp_of_eq continuousAt_snd rfl)
  filter_upwards [hc.eventually hmem,
    continuousAt_snd.eventually (p := fun y => y ∈ e.source) (e.open_source.mem_nhds hxe)]
    with ⟨t, y⟩ hLy hye a ha hat
  dsimp only at hat hLy ⊢
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => a (h z, σ z) :=
    ha.contMDiff.comp (hh.prodMk_space hσ)
  refine (surjective_mfderiv_iff x hye (F := fun z => (h z, σ z, F (Φ (a (h z, σ z)) z)))
    ((hh.prodMk_space (hσ.prodMk_space
      (hF.comp (hΦ.comp (hs.prodMk contMDiff_id)))) y).mdifferentiableAt (by simp))).2 ?_
  have hye' : e y ∈ e.target := e.map_source hye
  have hp : ((t, e y) : ℝ × EuclideanSpace ℝ (Fin 3)) ∈ T := ⟨mem_univ _, hye'⟩
  set a' := fderiv ℝ a (h y, σ y)
  have hin : HasFDerivAt (fun z => (a (H z, S z), z))
      ((a'.comp ((fderiv ℝ H (e y)).prod (fderiv ℝ S (e y)))).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) (e y) := by
    refine HasFDerivAt.prodMk ?_ (hasFDerivAt_id (e y))
    refine HasFDerivAt.comp (e y) ?_ ((hd (hchart hh) hye').prodMk (hd (hchart hσ) hye'))
    simp only [H, S, comp_apply, e.left_inv hye]
    exact (ha.differentiable (by simp) _).hasFDerivAt
  have hval : (fun z => (a (H z, S z), z)) (e y) = (t, e y) := by
    simp [H, S, e.left_inv hye, hat]
  have hout := HasFDerivAt.comp (e y) (f := fun z => (a (H z, S z), z))
    (show HasFDerivAt G (fderiv ℝ G (t, e y)) ((fun z => (a (H z, S z), z)) (e y)) by
      rw [hval]; exact hGd hp) hin
  have hall : HasFDerivAt ((fun z => (h z, σ z, F (Φ (a (h z, σ z)) z))) ∘ e.symm) _ (e y) :=
    (hd (hchart hh) hye').prodMk ((hd (hchart hσ) hye').prodMk hout)
  rw [hall.fderiv]
  rintro ⟨p, q, r⟩
  obtain ⟨v, hv⟩ := hLy (p, q, r - fderiv ℝ G (t, e y) (a' (p, q), 0))
  simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, Prod.mk.injEq] at hv
  refine ⟨v, Prod.ext hv.1 (Prod.ext hv.2.1 ?_)⟩
  show fderiv ℝ G (t, e y) (a' (fderiv ℝ H (e y) v, fderiv ℝ S (e y) v), v) = r
  rw [hv.1, hv.2.1, show ((a' (p, q), v) : ℝ × EuclideanSpace ℝ (Fin 3)) =
    (a' (p, q), 0) + (0, v) by simp, map_add, hv.2.2]
  ring

variable [T2Space N] {P : Piece N} {φ₀ : N → ℂ}

/-- A sheet is moved by a small function, supported near the sutures, to one that is constant on
the fibres of a band. -/
theorem exists_isStraight (h₀ : P.IsSheet φ₀) :
    ∃ φ₁ δ, P.IsSheet φ₁ ∧ P.IsStraight φ₁ δ ∧
      ∃ d : N → ℝ, ContinuousOn d P.side ∧
        (∀ x ∈ P.side, φ₁ x = φ₀ x * (Circle.exp (2 * π * d x) : ℂ)) ∧
        ∀ x ∈ P.edge, (P.sign x = 0 ∨ 1 ≤ |P.sign x|) → d x = 0 := by
  obtain ⟨Φ, V, h0, hadd, hΦ, hV, hBV, hlin⟩ := P.exists_bandFlow
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hφ := h₀.contMDiff
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ₀ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ
  -- slides along which the flow is linear and the sheet stays transversal
  set W : Set (ℝ × N) := interior {p | Φ p.1 p.2 ∈ V} ∩
    interior {p | φ₀ (Φ p.1 p.2) = 1 → ∀ a : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a →
      a (P.height p.2, P.sign p.2) = p.1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun z => (P.height z, P.sign z, (φ₀ (Φ (a (P.height z, P.sign z)) z)).im)) p.2)}
  have hW : {(0 : ℝ)} ×ˢ P.sutures ⊆ W := by
    rintro ⟨t, x⟩ ⟨rfl, hx⟩
    refine ⟨mem_interior_iff_mem_nhds.2 ((hV.preimage hΦ.continuous).mem_nhds ?_),
      mem_interior_iff_mem_nhds.2 ?_⟩
    · show Φ 0 x ∈ V
      rw [h0]
      exact hBV ⟨hx.1, by rw [hx.2, abs_zero]; exact zero_le_one⟩
    by_cases h1 : φ₀ x = 1
    · filter_upwards [eventually_surjective_slide hh hσ hF hΦ h0
        (h₀.transverse_sutures x hx.1 hx.2 h1)] with p hp _ using hp
    · filter_upwards [((hφ.continuous.comp hΦ.continuous).continuousAt (x := (0, x))
        ).eventually_ne (by simpa [h0] using h1)] with p hp h' using absurd h' hp
  obtain ⟨I, O, hI, hO, h0I, hsO, hIO⟩ := generalized_tube_lemma isCompact_singleton
    P.isCompact_sutures (isOpen_interior.inter isOpen_interior) hW
  obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.1 hI 0 (singleton_subset_iff.1 h0I)
  -- the slides are small on the piece
  obtain ⟨r', hr', hnear⟩ : ∃ r' > (0 : ℝ), ∀ t, |t| < r' → ∀ y ∈ P.side,
      ‖φ₀ (Φ t y) - φ₀ y‖ < 1 := by
    obtain ⟨r', hr', h⟩ := Metric.eventually_nhds_iff.1
      (P.isCompact_side.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun t y => ‖φ₀ (Φ t y) - φ₀ y‖ < 1) fun y _ =>
        (((hφ.continuous.comp hΦ.continuous).sub (hφ.continuous.comp continuous_snd)).norm
          ).continuousAt.eventually (gt_mem_nhds (show ‖φ₀ (Φ 0 y) - φ₀ y‖ < 1 by simp [h0])))
    exact ⟨r', hr', fun t ht y hy => h (by rwa [Real.dist_eq, sub_zero]) y hy⟩
  -- the narrow band
  obtain ⟨m, hm, hmO⟩ : ∃ m > (0 : ℝ), ∀ y ∈ P.side, P.height y < m → |P.sign y| < m → y ∈ O := by
    rcases (P.side \ O).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy _ _ => by_contra fun h => (he.le ⟨hy, h⟩ : y ∈ (∅ : Set N))⟩
    obtain ⟨z, hz, hmin⟩ := (P.isCompact_side.diff hO).exists_isMinOn hne
      (P.continuous_height.max P.continuous_sign.abs).continuousOn
    refine ⟨max (P.height z) |P.sign z|, lt_of_not_ge fun h => hz.2 (hsO ?_), fun y hy h1 h2 =>
      by_contra fun h => (hmin ⟨hy, h⟩).not_gt (max_lt h1 h2)⟩
    exact ⟨le_antisymm ((le_max_left _ _).trans h) hz.1,
      abs_nonpos_iff.1 ((le_max_right _ _).trans h)⟩
  set δ := min (min (1 / 2) (m / 3)) (min (r / 3) (r' / 3))
  have hδ : 0 < δ := lt_min (lt_min one_half_pos (by linarith)) (lt_min (by linarith) (by linarith))
  have hδ₁ : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδm : δ ≤ m / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : δ ≤ r / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδr' : δ ≤ r' / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hline : ∀ y, y ∈ O → ∀ b, |b| ≤ 2 * δ → P.height (Φ b y) = P.height y ∧
      P.sign (Φ b y) = P.sign y + b := fun y hy b hb => by
    refine hlin y (-(2 * δ)) (2 * δ) ⟨by linarith, by linarith⟩ (fun t ht _ => ?_) b (abs_le.1 hb)
    exact (interior_subset (hIO ⟨hrI (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.2 ht).trans_lt (by linarith)), hy⟩).1 : (t, y) ∈ {p : ℝ × N | Φ p.1 p.2 ∈ V})
  -- the slide
  let β : ℝ → ℝ := fun t => Real.smoothTransition (2 - (t / δ) ^ 2)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hβ1 : ∀ {t}, |t| ≤ δ → β t = 1 := fun {t} ht =>
    Real.smoothTransition.one_of_one_le (by
      have : (t / δ) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hδ, div_le_one hδ]
        exact ht
      linarith)
  have hβ0 : ∀ {t}, 2 * δ ≤ |t| → β t = 0 := fun {t} ht =>
    Real.smoothTransition.zero_of_nonpos (by
      have : (2 : ℝ) ≤ |t / δ| := by rwa [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
      nlinarith [sq_abs (t / δ)])
  let a : ℝ × ℝ → ℝ := fun p => -p.2 * β p.2 * β p.1
  have ha : ContDiff ℝ ∞ a := by fun_prop
  set s : N → ℝ := fun y => a (P.height y, P.sign y)
  have ha0 : ∀ y, s y ≠ 0 → |P.height y| < 2 * δ ∧ |P.sign y| < 2 * δ := fun y hy =>
    ⟨lt_of_not_ge fun h => hy (by simp [s, a, hβ0 h]),
      lt_of_not_ge fun h => hy (by simp [s, a, hβ0 h])⟩
  have hale : ∀ y, |s y| ≤ 2 * δ := fun y => by
    by_cases hy : s y = 0
    · rw [hy, abs_zero]; linarith
    have hb : ∀ t, |β t| ≤ 1 := fun t => by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    calc |s y| = |P.sign y| * |β (P.sign y)| * |β (P.height y)| := by simp [s, a, abs_mul]
      _ ≤ (2 * δ) * 1 * 1 := by
        gcongr
        exacts [(ha0 y hy).2.le, hb _, hb _]
      _ = 2 * δ := by ring
  have hyO : ∀ y ∈ P.side, |P.height y| < 3 * δ → |P.sign y| < 3 * δ → y ∈ O := fun y hy h1 h2 =>
    hmO y hy (lt_of_le_of_lt (le_abs_self _) (by linarith)) (by linarith)
  set φ₁ : N → ℂ := fun y => φ₀ (Φ (s y) y)
  have hφ₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ₁ :=
    hφ.comp (hΦ.comp ((ha.contMDiff.comp (hh.prodMk_space hσ)).prodMk contMDiff_id))
  have hside : ∀ y ∈ P.side, 0 ≤ P.height (Φ (s y) y) := fun y hy => by
    by_cases h : s y = 0
    · rw [h, h0]; exact hy
    obtain ⟨h1, h2⟩ := ha0 y h
    rw [(hline y (hyO y hy (by linarith) (by linarith)) _ (hale y)).1]
    exact hy
  -- where the map changes the sheet is transversal to the height and the suture function
  have hkey : ∀ y, 0 ≤ P.height y → φ₁ y = 1 → φ₁ =ᶠ[𝓝 y] φ₀ ∨
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun z => (P.height z, P.sign z, (φ₁ z).im)) y) := fun y hy h1 => by
    by_cases hfar : 3 * δ ≤ |P.height y| ∨ 3 * δ ≤ |P.sign y|
    · left
      have hz : ∀ᶠ z in 𝓝 y, 2 * δ ≤ |P.height z| ∨ 2 * δ ≤ |P.sign z| := by
        rcases hfar with h | h
        · filter_upwards [P.continuous_height.abs.continuousAt.eventually
            (lt_mem_nhds (show 2 * δ < |P.height y| by linarith))] with z hz using .inl hz.le
        · filter_upwards [P.continuous_sign.abs.continuousAt.eventually
            (lt_mem_nhds (show 2 * δ < |P.sign y| by linarith))] with z hz using .inr hz.le
      filter_upwards [hz] with z hz
      have : s z = 0 := by rcases hz with h | h <;> simp [s, a, hβ0 h]
      simp [φ₁, this, h0]
    · simp only [not_or, not_le] at hfar
      right
      exact (interior_subset (hIO ⟨hrI (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact (hale y).trans_lt (by linarith)), hyO y hy hfar.1 hfar.2⟩).2 :
        (s y, y) ∈ _) h1 a ha rfl
  have hcomp : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (L : ℝ × ℝ × ℝ →L[ℝ] V), Surjective L → ∀ y, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun z => (P.height z, P.sign z, (φ₁ z).im)) y) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V)
        (fun z => L (P.height z, P.sign z, (φ₁ z).im)) y) := fun L hL y hy => by
    rw [show (fun z => L (P.height z, P.sign z, (φ₁ z).im)) =
      L ∘ fun z => (P.height z, P.sign z, (φ₁ z).im) from rfl,
      mfderiv_comp y (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) L.differentiableAt.mdifferentiableAt
        ((show ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun z => (P.height z, P.sign z, (φ₁ z).im) from
          hh.prodMk_space (hσ.prodMk_space (Complex.imCLM.contDiff.contMDiff.comp hφ₁))) y
          |>.mdifferentiableAt (by simp)), L.mfderiv_eq]
    exact hL.comp hy
  have hne : ∀ x ∈ P.filled, s x = 0 := fun x hx => by
    simp [s, a, show P.sign x = 0 from (P.filled_subset hx).2]
  have hsheet : P.IsSheet φ₁ := by
    refine ⟨hφ₁, fun y hy => h₀.norm_eq_one _ (hside y hy), fun y hy h1 => ?_, fun y hy h1 => ?_,
      fun y hy hs h1 => ?_, fun x hx => ?_⟩
    · rcases hkey y hy h1 with he | he
      · rw [(show (fun z => (φ₁ z).im) =ᶠ[𝓝 y] fun z => (φ₀ z).im from
          he.mono fun z hz => by simp [hz]).mfderiv_eq]
        exact h₀.regular y hy (he.eq_of_nhds ▸ h1)
      · intro hd
        have : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ₁ z).im) y) :=
          hcomp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
            (fun c => ⟨(0, 0, c), rfl⟩) y he
        obtain ⟨v, hv⟩ := this (1 : ℝ)
        rw [hd] at hv
        exact zero_ne_one (α := ℝ) hv
    · rcases hkey y hy.ge h1 with he | he
      · have he' : (fun z => (P.height z, (φ₁ z).im)) =ᶠ[𝓝 y]
            fun z => (P.height z, (φ₀ z).im) := he.mono fun z hz => by simp [hz]
        rw [he'.mfderiv_eq]
        exact h₀.transverse y hy (he.eq_of_nhds ▸ h1)
      · exact hcomp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
          (fun c => ⟨(c.1, 0, c.2), rfl⟩) y he
    · rcases hkey y hy.ge h1 with he | he
      · have he' : (fun z => (P.height z, P.sign z, (φ₁ z).im)) =ᶠ[𝓝 y]
            fun z => (P.height z, P.sign z, (φ₀ z).im) := he.mono fun z hz => by simp [hz]
        rw [he'.mfderiv_eq]
        exact h₀.transverse_sutures y hy hs (he.eq_of_nhds ▸ h1)
      · exact he
    · simp only [φ₁, hne x hx, h0]
      exact h₀.ne_one_of_filled x hx
  have hband : ∀ y, P.height y = 0 → |P.sign y| ≤ δ → y ∈ O := fun y h1 h2 =>
    hyO y h1.ge (by rw [h1, abs_zero]; linarith) (by linarith)
  refine ⟨φ₁, δ, hsheet, ⟨hδ, by linarith, univ, fun p => Φ p.2 p.1, isOpen_univ, subset_univ _,
    (hΦ.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffOn, ⟨?_, ?_, ?_⟩, fun x hx t ht => ?_⟩,
    fun y => Complex.arg (φ₁ y / φ₀ y) / (2 * π), ?_, fun x hx => ?_, fun x hx hs => ?_⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨e1, e2⟩ := hline x (hsO hx) t ((abs_le.2 ht).trans (by linarith))
    exact ⟨e1.trans hx.1, by rw [e2, hx.2, zero_add]; exact abs_le.2 ht⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ (he : Φ t x = Φ t' x')
    have e1 := (hline x (hsO hx) t ((abs_le.2 ht).trans (by linarith))).2
    have e2 := (hline x' (hsO hx') t' ((abs_le.2 ht').trans (by linarith))).2
    rw [he, e2, hx.2, hx'.2, zero_add, zero_add] at e1
    subst e1
    have := congrArg (Φ (-t')) he
    rw [← hadd, ← hadd, neg_add_cancel, h0, h0] at this
    rw [this]
  · rintro y ⟨h1, h2⟩
    obtain ⟨e1, e2⟩ := hline y (hband y h1 h2) (-P.sign y) (by rw [abs_neg]; linarith)
    refine ⟨(Φ (-P.sign y) y, P.sign y),
      ⟨⟨e1.trans h1, by rw [e2, add_neg_cancel]⟩, abs_le.1 h2⟩, ?_⟩
    show Φ (P.sign y) (Φ (-P.sign y) y) = y
    rw [← hadd, add_neg_cancel, h0]
  · obtain ⟨e1, e2⟩ := hline x (hsO hx) t ((abs_le.2 ht).trans (by linarith))
    rw [hx.2, zero_add] at e2
    refine ⟨e2, ?_⟩
    have h1 : s (Φ t x) = -t := by
      simp [s, a, e2, e1.trans hx.1, hβ1 (abs_le.2 ht), hβ1 (t := 0) (by simp [hδ.le])]
    have h2 : s x = 0 := by simp [s, a, hx.2]
    show φ₀ (Φ (s (Φ t x)) (Φ t x)) = φ₀ (Φ (s x) x)
    rw [h1, h2, ← hadd, neg_add_cancel]
  all_goals
    have hslit : ∀ y ∈ P.side, φ₁ y / φ₀ y ∈ Complex.slitPlane ∧ ‖φ₁ y / φ₀ y‖ = 1 := fun y hy => by
      have h1 := h₀.norm_eq_one y hy
      refine ⟨.inl ?_, by rw [norm_div, h₀.norm_eq_one _ (hside y hy), h1, div_one]⟩
      have h2 : ‖φ₁ y / φ₀ y - 1‖ < 1 := by
        have hne : φ₀ y ≠ 0 := fun h => by simp [h] at h1
        rw [div_sub_one hne, norm_div, h1, div_one]
        exact hnear _ ((hale y).trans_lt (by linarith)) y hy
      have := (Complex.abs_re_le_norm _).trans_lt h2
      rw [Complex.sub_re, Complex.one_re] at this
      linarith [(abs_lt.1 this).1]
  · intro y hy
    have hne : φ₀ y ≠ 0 := fun h => by simpa [h] using h₀.norm_eq_one y hy
    exact (((Complex.continuousAt_arg (hslit y hy).1).comp (f := fun z => φ₁ z / φ₀ z)
      (hφ₁.continuous.continuousAt.div hφ.continuous.continuousAt hne)).div_const _
      ).continuousWithinAt
  · have hne : φ₀ x ≠ 0 := fun h => by simpa [h] using h₀.norm_eq_one x hx
    have h2 := Complex.norm_mul_exp_arg_mul_I (φ₁ x / φ₀ x)
    rw [(hslit x hx).2, Complex.ofReal_one, one_mul] at h2
    rw [Circle.coe_exp, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), h2,
      mul_div_cancel₀ _ hne]
  · have h1 : s x = 0 := by
      rcases hs with h | h
      · simp [s, a, h]
      · simp [s, a, hβ0 (show 2 * δ ≤ |P.sign x| by linarith)]
    have hne : φ₀ x ≠ 0 := fun h => by simpa [h] using h₀.norm_eq_one x hx.ge
    simp [φ₁, h1, h0, div_self hne]

end Canon.Sutured.Piece

end
