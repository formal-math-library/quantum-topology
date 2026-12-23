/-
Smoothness in time and space of a family that satisfies an equation of second order.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Regularity in time from regularity in space

For a family `f : ℝ → E → F` the condition “every iterated space derivative is `C^N` in time and
space together” is stable under pairing, differentiation in space and composition with smooth
maps.  Consequently a family, smooth in space, all whose space derivatives are continuous and
satisfy the differentiated equation `∂f = Φ(f, Df, D²f)` with `Φ` smooth, is smooth in time and
space together.

## Main results

* `SmoothLimit.contDiffOn_iteratedFDeriv_comp`: stability under composition with a smooth map.
* `SmoothLimit.hasFDerivWithinAt_uncurry`: the differential from a time derivative at the point
  and a space derivative continuous there.
* `SmoothLimit.contDiffOn_uncurry_of_eq`: the regularity of solutions.
-/

open Set Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 4

namespace SmoothLimit

section Closure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {U : Set E} {N : ℕ∞}

/-- Pairs of families with `C^N` space derivatives have `C^N` space derivatives. -/
theorem contDiffOn_iteratedFDeriv_prodMk {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hU : IsOpen U) {f : ℝ → E → F} {g : ℝ → E → G}
    (hf : ∀ t ∈ I, ContDiffOn ℝ ∞ (f t) U) (hg : ∀ t ∈ I, ContDiffOn ℝ ∞ (g t) U)
    (hf' : ∀ l, ContDiffOn ℝ N (fun p : ℝ × E => iteratedFDeriv ℝ l (f p.1) p.2) (I ×ˢ U))
    (hg' : ∀ l, ContDiffOn ℝ N (fun p : ℝ × E => iteratedFDeriv ℝ l (g p.1) p.2) (I ×ˢ U))
    (l : ℕ) :
    ContDiffOn ℝ N (fun p : ℝ × E => iteratedFDeriv ℝ l (fun z => (f p.1 z, g p.1 z)) p.2)
      (I ×ˢ U) :=
  ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin l => E) F G).toContinuousLinearEquiv.contDiff
    |>.comp_contDiffOn ((hf' l).prodMk (hg' l))).congr fun p hp =>
      iteratedFDeriv_prodMk ((hf p.1 hp.1).contDiffAt (hU.mem_nhds hp.2))
        ((hg p.1 hp.1).contDiffAt (hU.mem_nhds hp.2)) (WithTop.coe_le_coe.2 le_top)

/-- The space derivative of a family with `C^N` space derivatives has `C^N` space derivatives. -/
theorem contDiffOn_iteratedFDeriv_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E → F}
    (hf : ∀ l, ContDiffOn ℝ N (fun p : ℝ × E => iteratedFDeriv ℝ l (f p.1) p.2) (I ×ˢ U))
    (l : ℕ) :
    ContDiffOn ℝ N (fun p : ℝ × E => iteratedFDeriv ℝ l (fderiv ℝ (f p.1)) p.2) (I ×ˢ U) :=
  ((continuousMultilinearCurryRightEquiv' ℝ l E F).toContinuousLinearEquiv.contDiff
    |>.comp_contDiffOn (hf (l + 1))).congr fun p _ => by
      simp [iteratedFDeriv_succ_eq_comp_right]

/-- Composition with a smooth map preserves `C^N` space derivatives. -/
theorem contDiffOn_iteratedFDeriv_comp (hU : IsOpen U) (l : ℕ) :
    ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] {W : Set F} {Φ : F → G} {f : ℝ → E → F}, IsOpen W → ContDiffOn ℝ ∞ Φ W →
      (∀ t ∈ I, ContDiffOn ℝ ∞ (f t) U) → (∀ t ∈ I, MapsTo (f t) U W) →
      (∀ l, ContDiffOn ℝ N (fun p : ℝ × E => iteratedFDeriv ℝ l (f p.1) p.2) (I ×ˢ U)) →
      ContDiffOn ℝ N (fun p : ℝ × E => iteratedFDeriv ℝ l (fun z => Φ (f p.1 z)) p.2)
        (I ×ˢ U) := by
  induction l with
  | zero =>
    intro F G _ _ _ _ W Φ f _ hΦ _ hm hf'
    have hval : ContDiffOn ℝ N (fun p : ℝ × E => f p.1 p.2) (I ×ˢ U) :=
      ((continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (hf' 0)).congr fun p _ => by simp
    exact ((continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn ((hΦ.of_le (by exact_mod_cast le_top)).comp hval
        fun p hp => hm p.1 hp.1 hp.2)).congr fun p _ => rfl
  | succ l ih =>
    intro F G _ _ _ _ W Φ f hW hΦ hf hm hf'
    have hDΦ : ContDiffOn ℝ ∞ (fun q : F × (E →L[ℝ] F) => (fderiv ℝ Φ q.1).comp q.2)
        (W ×ˢ univ) :=
      ((hΦ.fderiv_of_isOpen hW (by simp)).comp contDiffOn_fst fun _ hq => hq.1).clm_comp
        contDiffOn_snd
    have hfd : ∀ t ∈ I, ContDiffOn ℝ ∞ (fderiv ℝ (f t)) U := fun t ht =>
      (hf t ht).fderiv_of_isOpen hU (by simp)
    have h := ih (f := fun t z => (f t z, fderiv ℝ (f t) z)) (hW.prod isOpen_univ) hDΦ
      (fun t ht => (hf t ht).prodMk (hfd t ht)) (fun t ht z hz => ⟨hm t ht hz, mem_univ _⟩)
      (contDiffOn_iteratedFDeriv_prodMk hU hf hfd hf' (contDiffOn_iteratedFDeriv_fderiv hf'))
    refine ((continuousMultilinearCurryRightEquiv' ℝ l E G).symm.toContinuousLinearEquiv.contDiff
      |>.comp_contDiffOn h).congr fun p hp => ?_
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    refine congrArg _ ((EqOn.eventuallyEq_of_mem (fun z hz => ?_)
      (hU.mem_nhds hp.2)).iteratedFDeriv ℝ l).eq_of_nhds
    exact fderiv_comp z ((hΦ.contDiffAt (hW.mem_nhds (hm p.1 hp.1 hz))).differentiableAt (by simp))
      (((hf p.1 hp.1).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))

end Closure

/-- A map of time and space with a time derivative at a point and a space derivative continuous
there is differentiable there. -/
theorem hasFDerivWithinAt_uncurry {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {h : ℝ → E → G} {h₂ : ℝ → E → E →L[ℝ] G}
    {I : Set ℝ} {U : Set E} (hU : IsOpen U) {t : ℝ} {y : E} (hy : y ∈ U) {c : G}
    (hc : HasDerivWithinAt (fun s => h s y) c I t)
    (hd : ∀ s ∈ I, ∀ z ∈ U, HasFDerivAt (h s) (h₂ s z) z)
    (hcont : ContinuousWithinAt (fun p : ℝ × E => h₂ p.1 p.2) (I ×ˢ U) (t, y)) :
    HasFDerivWithinAt (fun p : ℝ × E => h p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight c +
        (h₂ t y).comp (ContinuousLinearMap.snd ℝ ℝ E)) (I ×ˢ U) (t, y) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((hasDerivWithinAt_iff_isLittleO.1 hc).bound (half_pos hε)))
  obtain ⟨δ₂, hδ₂, h₂'⟩ := Metric.continuousWithinAt_iff.1 hcont (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hy)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ (min δ₂ r), lt_min hδ₁ (lt_min hδ₂ hr), ?_⟩
  rintro ⟨s, z⟩ hq ⟨hs, -⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  set ρ := min δ₂ r
  have hρ : min δ₁ ρ ≤ ρ := min_le_right _ _
  have htime : ‖h s y - h t y - (s - t) • c‖ ≤ ε / 2 * ‖s - t‖ :=
    h₁ (hq.1.trans_le (min_le_left _ _)) hs
  have hspace : ‖h s z - h s y - h₂ t y (z - y)‖ ≤ ε / 2 * ‖z - y‖ := by
    refine (convex_ball y ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun w hw => (hd s hs w (hball ((Metric.mem_ball.1 hw).trans_le (min_le_right _ _))))
        |>.hasFDerivWithinAt) (fun w hw => ?_) (Metric.mem_ball_self (lt_min hδ₂ hr))
      (hq.2.trans_le hρ)
    have hmem : dist ((s, w) : ℝ × E) (t, y) < δ₂ := by
      rw [Prod.dist_eq]
      exact max_lt (hq.1.trans_le (hρ.trans (min_le_left _ _)))
        ((Metric.mem_ball.1 hw).trans_le (min_le_left _ _))
    have hclose := h₂' (show (s, w) ∈ I ×ˢ U from
      ⟨hs, hball ((Metric.mem_ball.1 hw).trans_le (min_le_right _ _))⟩) hmem
    rw [dist_eq_norm] at hclose
    exact hclose.le
  have hn1 : ‖s - t‖ ≤ ‖((s, z) : ℝ × E) - (t, y)‖ := le_max_left _ _
  have hn2 : ‖z - y‖ ≤ ‖((s, z) : ℝ × E) - (t, y)‖ := le_max_right _ _
  have e : h s z - h t y - ((ContinuousLinearMap.fst ℝ ℝ E).smulRight c +
      (h₂ t y).comp (ContinuousLinearMap.snd ℝ ℝ E)) ((s, z) - (t, y)) =
      (h s z - h s y - h₂ t y (z - y)) + (h s y - h t y - (s - t) • c) := by
    simp only [Prod.mk_sub_mk, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_snd']
    abel
  rw [e]
  calc _ ≤ ε / 2 * ‖z - y‖ + ε / 2 * ‖s - t‖ := (norm_add_le _ _).trans (add_le_add hspace htime)
    _ ≤ ε / 2 * ‖((s, z) : ℝ × E) - (t, y)‖ + ε / 2 * ‖((s, z) : ℝ × E) - (t, y)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hn2 (half_pos hε).le)
          (mul_le_mul_of_nonneg_left hn1 (half_pos hε).le)
    _ = _ := by ring

/-- **Smoothness in time and space.**  A family smooth in space, whose space derivatives are
continuous and satisfy the differentiated equation `∂f = Φ(f, Df, D²f)` with `Φ` smooth, is smooth
in time and space together. -/
theorem contDiffOn_uncurry_of_eq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ} {U : Set E} (hI : UniqueDiffOn ℝ I)
    (hU : IsOpen U) {f : ℝ → E → F} {W : Set ((F × (E →L[ℝ] F)) × (E →L[ℝ] E →L[ℝ] F))}
    (hW : IsOpen W) {Φ : (F × (E →L[ℝ] F)) × (E →L[ℝ] E →L[ℝ] F) → F} (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hf : ∀ t ∈ I, ContDiffOn ℝ ∞ (f t) U)
    (hm : ∀ t ∈ I, ∀ y ∈ U,
      ((f t y, fderiv ℝ (f t) y), fderiv ℝ (fderiv ℝ (f t)) y) ∈ W)
    (hc : ∀ l, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ l (f p.1) p.2) (I ×ˢ U))
    (heq : ∀ l, ∀ t ∈ I, ∀ y ∈ U, HasDerivWithinAt (fun s => iteratedFDeriv ℝ l (f s) y)
      (iteratedFDeriv ℝ l
        (fun z => Φ ((f t z, fderiv ℝ (f t) z), fderiv ℝ (fderiv ℝ (f t)) z)) y) I t) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => f p.1 p.2) (I ×ˢ U) := by
  have hd1 : ∀ t ∈ I, ContDiffOn ℝ ∞ (fderiv ℝ (f t)) U := fun t ht =>
    (hf t ht).fderiv_of_isOpen hU (by simp)
  have hd2 : ∀ t ∈ I, ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (f t))) U := fun t ht =>
    (hd1 t ht).fderiv_of_isOpen hU (by simp)
  have key : ∀ (N l : ℕ),
      ContDiffOn ℝ N (fun p : ℝ × E => iteratedFDeriv ℝ l (f p.1) p.2) (I ×ˢ U) := by
    intro N
    induction N with
    | zero => exact fun l => contDiffOn_zero.2 (hc l)
    | succ N ih =>
      intro l
      have ih' : ∀ l, ContDiffOn ℝ ((N : ℕ∞) : ℕ∞ω)
          (fun p : ℝ × E => iteratedFDeriv ℝ l (f p.1) p.2) (I ×ˢ U) := ih
      have hR : ContDiffOn ℝ N (fun p : ℝ × E => iteratedFDeriv ℝ l
          (fun z => Φ ((f p.1 z, fderiv ℝ (f p.1) z), fderiv ℝ (fderiv ℝ (f p.1)) z)) p.2)
          (I ×ˢ U) :=
        contDiffOn_iteratedFDeriv_comp (N := (N : ℕ∞)) hU l
          (f := fun t z => ((f t z, fderiv ℝ (f t) z), fderiv ℝ (fderiv ℝ (f t)) z)) hW hΦ
          (fun t ht => ((hf t ht).prodMk (hd1 t ht)).prodMk (hd2 t ht)) hm
          (contDiffOn_iteratedFDeriv_prodMk hU (fun t ht => (hf t ht).prodMk (hd1 t ht)) hd2
            (contDiffOn_iteratedFDeriv_prodMk hU hf hd1 ih'
              (contDiffOn_iteratedFDeriv_fderiv ih'))
            (contDiffOn_iteratedFDeriv_fderiv (f := fun t => fderiv ℝ (f t))
              (contDiffOn_iteratedFDeriv_fderiv ih')))
      have h₂ : ContDiffOn ℝ N
          (fun p : ℝ × E => fderiv ℝ (iteratedFDeriv ℝ l (f p.1)) p.2) (I ×ˢ U) :=
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (l + 1) => E)
          F).toContinuousLinearEquiv.contDiff.comp_contDiffOn (ih (l + 1))).congr fun p _ => by
            simp [fderiv_iteratedFDeriv]
      rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        (UniqueDiffOn.prod hI hU.uniqueDiffOn)]
      refine ⟨by simp, fun p => (ContinuousLinearMap.fst ℝ ℝ E).smulRight (iteratedFDeriv ℝ l
          (fun z => Φ ((f p.1 z, fderiv ℝ (f p.1) z), fderiv ℝ (fderiv ℝ (f p.1)) z)) p.2) +
        (fderiv ℝ (iteratedFDeriv ℝ l (f p.1)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ E),
        ?_, fun p hp => ?_⟩
      · exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) (E [×l]→L[ℝ] F)
          (ContinuousLinearMap.fst ℝ ℝ E)).contDiff.comp_contDiffOn hR).add
          (h₂.clm_comp contDiffOn_const)
      · refine hasFDerivWithinAt_uncurry (h := fun s z => iteratedFDeriv ℝ l (f s) z)
          (h₂ := fun s z => fderiv ℝ (iteratedFDeriv ℝ l (f s)) z) hU hp.2
          (heq l p.1 hp.1 p.2 hp.2) (fun s hs z hz => ?_) (h₂.continuousOn p hp)
        exact (((hf s hs).contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv
          (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top l))).hasFDerivAt
  refine contDiffOn_infty.2 fun N => ?_
  exact ((continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (key N 0)).congr fun p _ => by simp

end SmoothLimit
