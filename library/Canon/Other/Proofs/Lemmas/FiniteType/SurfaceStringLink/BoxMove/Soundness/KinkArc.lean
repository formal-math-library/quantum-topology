import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RealisesTransport
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.LineFamily
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusTracks
import Mathlib.Analysis.Convex.Basic

/-!
# An arc with kinks is straightened by a diffeomorphism

A smooth family of embedded arcs that are one vertical line outside a window is the trace of a
diffeomorphism of space that fixes any closed set the windows avoid. An arc whose double points
in the plane of sight all have one order in depth is straightened: the depth becomes linearly a
monotone one, then the plane part becomes linearly straight and at last the depth goes away.

## Main results

* `Canon.SlabTangle.exists_diffeomorph_of_arcFamily`
* `Canon.SlabTangle.exists_diffeomorph_straight`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Filter
open Real (smoothTransition)
open Canon.YGraphModel (IsLineFamily line planar)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

private lemma combo_false {p q u : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : u ∈ Icc (0 : ℝ) 1)
    (e : (1 - u) * p + u * q = 0) : False := by
  rcases hu.1.eq_or_lt with rfl | h0
  · linarith
  · linarith [mul_pos h0 hq, mul_nonneg (sub_nonneg.2 hu.2) hp.le]

/-- The change of coordinates that takes the vertical line over `(x₀, 0)` to the first of the
three lines and squeezes across it by the factor `l`. -/
private def lineCoords (x₀ l : ℝ) (hl : l ≠ 0) : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V where
  toFun p := !₂[7 / 3 + l * (p 0 - x₀), p 2, l * p 1]
  invFun p := !₂[x₀ + (p 0 - 7 / 3) / l, p 2 / l, p 1]
  left_inv p := by
    ext i
    fin_cases i <;> simp [hl]
  right_inv p := by
    ext i
    fin_cases i <;> simp
    all_goals (field_simp; try ring)
  contMDiff_toFun := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp
    exacts [contDiff_const.add (contDiff_const.mul ((contDiff_coord 0).sub contDiff_const)),
      contDiff_coord 2, contDiff_const.mul (contDiff_coord 1)]).contMDiff
  contMDiff_invFun := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp
    exacts [contDiff_const.add (((contDiff_coord 0).sub contDiff_const).div_const _),
      (contDiff_coord 2).div_const _, contDiff_coord 1]).contMDiff

private lemma lineCoords_apply {x₀ l : ℝ} (hl : l ≠ 0) (p : V) :
    lineCoords x₀ l hl p = !₂[7 / 3 + l * (p 0 - x₀), p 2, l * p 1] := rfl

/-- A smooth family of embedded arcs that outside a window are a vertical line is the trace of a
diffeomorphism of space that fixes a closed set avoided by the windows. -/
theorem exists_diffeomorph_of_arcFamily {x₀ k a : ℝ} {c : ℝ → ℝ → V}
    (hc : ContDiff ℝ ∞ (uncurry c))
    (hline : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, a ≤ |t - k| → c u t = !₂[x₀, 0, t])
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (c u) t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective (c u)) {S : Set V} (hS : IsClosed S)
    (havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t - k| ≤ a → c u t ∉ S) :
    ∃ Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ t, Φ (c 0 t) = c 1 t) ∧ ∀ x ∈ S, Φ x = x := by
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := k - a) (b := k + a))).bddAbove_image hc.continuous.norm.continuousOn
  set B : ℝ := |R| + |x₀| with hB
  set l : ℝ := 1 / (B + 1) with hl
  have hl0 : 0 < l := by positivity
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      |l * (c u t 0 - x₀)| < 1 ∧ |l * c u t 1| < 1 := by
    intro u hu t
    have key : |c u t 0 - x₀| ≤ B ∧ |c u t 1| ≤ B := by
      rcases le_or_gt a |t - k| with h | h
      · have hB0 : 0 ≤ B := by positivity
        simp [hline u hu t h, hB0]
      · have hn : ‖c u t‖ ≤ R :=
          hR ⟨(u, t), ⟨hu, by linarith [abs_le.1 h.le], by linarith [abs_le.1 h.le]⟩, rfl⟩
        have h0 := (PiLp.norm_apply_le (c u t) 0).trans hn
        have h1 := (PiLp.norm_apply_le (c u t) 1).trans hn
        rw [Real.norm_eq_abs] at h0 h1
        exact ⟨(abs_sub _ _).trans (by linarith [le_abs_self R]),
          h1.trans (by linarith [le_abs_self R, abs_nonneg x₀])⟩
    have hlt : l * B < 1 := by
      rw [hl, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
      linarith
    rw [abs_mul, abs_mul, abs_of_pos hl0]
    exact ⟨(mul_le_mul_of_nonneg_left key.1 hl0.le).trans_lt hlt,
      (mul_le_mul_of_nonneg_left key.2 hl0.le).trans_lt hlt⟩
  set A := lineCoords x₀ l hl0.ne' with hA
  let F : ℝ → Fin 3 → ℝ → V := fun u j b => if j = 0 then A (c u b) else line j b
  have hline' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j b, a ≤ |b - k| → F u j b = line j b := by
    intro u hu j b hb
    simp only [F]
    split_ifs with hj
    · subst hj
      rw [hline u hu b hb, hA, lineCoords_apply]
      ext i
      fin_cases i <;> simp [line, planar]
    · rfl
  have hF : IsLineFamily F := by
    refine ⟨fun j => ?_, ⟨|k| + a, fun u hu j b hb => hline' u hu j b
      (by linarith [abs_sub_abs_le_abs_sub b k])⟩, fun u hu j b => ?_, fun u hu => ?_⟩
    · simp only [F]
      split_ifs
      · exact A.contMDiff.contDiff.comp hc
      · exact (YGraphModel.contDiff_line j).comp contDiff_snd
    · simp only [F]
      split_ifs with hj
      · have hcu : HasDerivAt (c u) (deriv (c u) b) b := ((hc.comp (f := fun t : ℝ => (u, t))
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) b).hasDerivAt
        have hd := (A.contMDiff.contDiff.differentiable (by simp) (c u b)).hasFDerivAt
          |>.comp_hasDerivAt b hcu
        rw [show (fun b => A (c u b)) = A ∘ c u from rfl, hd.deriv]
        intro e
        refine himm u hu b ?_
        have hs := (A.symm.contMDiff.contDiff.differentiable (by simp) (A (c u b))).hasFDerivAt
          |>.comp_hasDerivAt b (f := fun t => A (c u t)) hd
        have := (hcu.unique (hs.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp)))
        rw [this, e, map_zero]
      · rw [show line j = fun b => planar j ((fun _ => (7 / 3 : ℝ)) b) (id b) from rfl,
          (YGraphModel.hasDerivAt_planar j (hasDerivAt_const b _) (hasDerivAt_id b)).deriv]
        intro e
        simpa [YGraphModel.planar_apply_one] using congrArg (fun p : V => p (j + 1)) e
    · have hdiff : ∀ b b' : ℝ, ∀ j : Fin 3, j ≠ 0 → A (c u b) ≠ line j b' := by
        intro b b' j hj e
        obtain ⟨h0, h2⟩ := hnear u hu b
        have e0 := congrArg (fun p : V => p 0) e
        have e2 := congrArg (fun p : V => p 2) e
        fin_cases j <;> simp [hA, lineCoords_apply, line, planar] at hj e0 e2
        · rw [e2] at h2
          linarith [abs_lt.1 h0]
        · rw [e2] at h2
          norm_num at h2
      rintro ⟨j, b⟩ ⟨k, b'⟩ e
      simp only [F] at e
      split_ifs at e with hj hk hk
      · subst hj hk
        exact congrArg _ (hinj u hu (A.injective e))
      · exact absurd e (hdiff b b' k hk)
      · exact absurd e.symm (hdiff b' b j hj)
      · obtain ⟨h₁, -, h₂⟩ := YGraphModel.planar_eq_planar (by norm_num) (by norm_num) e
        exact Prod.ext h₁ h₂
  set K := uncurry c '' (Icc (0 : ℝ) 1 ×ˢ Icc (k - a) (k + a)) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hc.continuous
  have hKS : S ⊆ Kᶜ := by
    rintro x hx ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    exact havoid u hu t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hx
  obtain ⟨ψ, -, hψ, hfix, -⟩ := hF.exists_ambientIsotopy (C := A '' S) (U := A '' Kᶜ)
    (A.toHomeomorph.isClosedMap _ hS) (A.toHomeomorph.isOpenMap _ hKc.isClosed.isOpen_compl)
    (image_mono hKS) fun s hs j b hm v hv => by
      simp only [F] at hm ⊢
      split_ifs with hj
      · rw [if_pos hj] at hm
        have hb : a ≤ |b - k| := by
          by_contra hlt
          obtain ⟨x, hx, e⟩ := hm
          have hlt' := abs_le.1 (not_le.1 hlt).le
          exact hx ⟨(s, b), ⟨hs, by linarith [hlt'.1], by linarith [hlt'.2]⟩, (A.injective e).symm⟩
        rw [hline s hs b hb, hline v hv b hb]
      · rfl
  refine ⟨conjugate A.symm ψ.endDiffeomorph, fun t => ?_, fun x hx => ?_⟩
  · have := hψ 0 t
    simp only [F, if_true] at this
    show A.symm (ψ.toFun 1 (A (c 0 t))) = c 1 t
    rw [this, A.symm_apply_apply]
  · show A.symm (ψ.toFun 1 (A x)) = x
    rw [hfix _ ⟨x, hx, rfl⟩, A.symm_apply_apply]

/-- An arc that is a vertical line outside a window, with regular projection to the plane of the
first and third coordinates and one order in depth at all double points, is straightened by a
diffeomorphism that fixes a closed set outside a convex region which holds the window and the
straight segment and no more of the line. -/
theorem exists_diffeomorph_straight {x₀ k a a' σ d : ℝ} (ha : 0 < a) (haa' : a < a') {c : ℝ → V}
    (hc : ContDiff ℝ ∞ c) (hline : ∀ t, a ≤ |t - k| → c t = !₂[x₀, 0, t])
    (hd₀ : 0 < d) (hy : ∀ t, |c t 1| ≤ d) (himm : ∀ t, deriv c t 0 ≠ 0 ∨ deriv c t 2 ≠ 0)
    (hσ' : σ = 1 ∨ σ = -1)
    (hdouble : ∀ s t, s < t → |s - k| < a → |t - k| < a → c s 0 = c t 0 → c s 2 = c t 2 →
      0 < σ * (c t 1 - c s 1))
    {M : Set (ℝ × ℝ)} (hM : Convex ℝ M)
    (hin : ∀ t, |t - k| < a → (c t 0, c t 2) ∈ M ∧ (x₀, t) ∈ M)
    (hout : ∀ t, a ≤ |t - k| → (x₀, t) ∉ M) {S : Set V} (hS : IsClosed S)
    (hSM : ∀ x ∈ S, |x 1| ≤ d → (x 0, x 2) ∉ M)
    (hSline : ∀ y t, |y| ≤ d → |t - k| ≤ a' → !₂[x₀, y, t] ∉ S) :
    ∃ Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ t, Φ (c t) = !₂[x₀, 0, t]) ∧ ∀ x ∈ S, Φ x = x := by
  have hσ : |σ| = 1 := by rcases hσ' with rfl | rfl <;> simp
  -- the depth: linear on the window, zero from `T` on
  obtain ⟨T₁, hT₁, hT₁'⟩ := exists_between haa'
  obtain ⟨T, hT, hT'⟩ := exists_between hT₁'
  set m : ℝ → ℝ := fun t => d * σ * ((t - k) / a') *
    smoothTransition ((T ^ 2 - (t - k) ^ 2) / (T ^ 2 - T₁ ^ 2)) with hm
  have hTT : 0 < T ^ 2 - T₁ ^ 2 := by nlinarith
  have hms : ContDiff ℝ ∞ m :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const _)).mul
      (smoothTransition.contDiff.comp
        ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _))
  have hm0 : ∀ t, T ≤ |t - k| → m t = 0 := fun t ht => by
    have h2 : T ^ 2 ≤ (t - k) ^ 2 := by nlinarith [sq_abs (t - k), abs_nonneg (t - k)]
    simp [m, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h2) hTT.le)]
  have hm1 : ∀ t, |t - k| ≤ T₁ → m t = d * σ * ((t - k) / a') := fun t ht => by
    have h2 : (t - k) ^ 2 ≤ T₁ ^ 2 := by nlinarith [sq_abs (t - k), abs_nonneg (t - k)]
    have h3 : 1 ≤ (T ^ 2 - (t - k) ^ 2) / (T ^ 2 - T₁ ^ 2) := (one_le_div hTT).2 (by linarith)
    simp [m, smoothTransition.one_of_one_le h3]
  have hmle : ∀ t, |m t| ≤ d := fun t => by
    rcases le_or_gt T |t - k| with h | h
    · simp [hm0 t h, hd₀.le]
    · simp only [m, abs_mul, hσ, mul_one, abs_div, abs_of_pos (show 0 < a' by linarith),
        abs_of_pos hd₀, abs_of_nonneg (smoothTransition.nonneg _)]
      rw [mul_assoc]
      exact mul_le_of_le_one_right hd₀.le (mul_le_one₀ ((div_le_one (by linarith)).2 (by linarith))
        (smoothTransition.nonneg _) (smoothTransition.le_one _))
  have hmd : ∀ t, |t - k| ≤ a → deriv m t ≠ 0 := fun t ht => by
    have hev : m =ᶠ[𝓝 t] fun r => d * σ * ((r - k) / a') :=
      (((continuous_id.sub continuous_const).abs.tendsto t).eventually
        (eventually_lt_nhds (ht.trans_lt hT₁))).mono
        fun r hr => hm1 r hr.le
    rw [hev.deriv_eq, ((((hasDerivAt_id' t).sub_const k).div_const a').const_mul (d * σ)).deriv]
    have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
    exact mul_ne_zero (mul_ne_zero hd₀.ne' hσ0) (by simp; linarith)
  -- the stages
  let P : ℝ → ℝ → ℝ → V := fun v w t =>
    !₂[(1 - v) * c t 0 + v * x₀, w, (1 - v) * c t 2 + v * t]
  have hPline : ∀ v w t, a ≤ |t - k| → P v w t = !₂[x₀, w, t] := fun v w t ht => by
    simp only [P, hline t ht]
    ext i
    fin_cases i <;> simp <;> ring
  have hPM : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w t, |t - k| < a → (P v w t 0, P v w t 2) ∈ M := by
    intro v hv w t ht
    simpa [P] using hM (hin t ht).1 (hin t ht).2 (sub_nonneg.2 hv.2) hv.1 (sub_add_cancel 1 v)
  have stage : ∀ v w : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry v) → ContDiff ℝ ∞ (uncurry w) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, v u t ∈ Icc (0 : ℝ) 1 ∧ |w u t| ≤ d ∧ (T ≤ |t - k| → w u t = 0)) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (fun r => P (v u r) (w u r) r) t ≠ 0) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |s - k| < a → |t - k| < a → s < t →
        P (v u s) (w u s) s ≠ P (v u t) (w u t) t) →
      ∃ Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ t, Φ (P (v 0 t) (w 0 t) t) = P (v 1 t) (w 1 t) t) ∧
        ∀ x ∈ S, Φ x = x := by
    intro v w hv hw hrange himm' hinj'
    refine exists_diffeomorph_of_arcFamily (a := T) (k := k) (x₀ := x₀)
      (c := fun u t => P (v u t) (w u t) t) ?_ (fun u hu t ht => ?_) himm' (fun u hu => ?_) hS
      fun u hu t ht => ?_
    · refine contDiff_euclidean.2 fun i => ?_
      have hc' : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.2 i := fun i =>
        (contDiff_coord i).comp (hc.comp contDiff_snd)
      fin_cases i <;> simp [P, uncurry]
      exacts [((contDiff_const.sub hv).mul (hc' 0)).add (hv.mul contDiff_const), hw,
        ((contDiff_const.sub hv).mul (hc' 2)).add (hv.mul contDiff_snd)]
    · rw [hPline _ _ t (by linarith), (hrange u hu t).2.2 ht]
    · intro s t e
      have e' : ((P (v u s) (w u s) s 0, P (v u s) (w u s) s 2) : ℝ × ℝ) =
          (P (v u t) (w u t) t 0, P (v u t) (w u t) t 2) := by
        rw [show P (v u s) (w u s) s = _ from e]
      rcases lt_or_ge |s - k| a with hs | hs <;> rcases lt_or_ge |t - k| a with ht | ht
      · rcases lt_trichotomy s t with h | h | h
        exacts [absurd e (hinj' u hu s t hs ht h), h, absurd e.symm (hinj' u hu t s ht hs h)]
      · have hmem := hPM _ (hrange u hu s).1 (w u s) s hs
        rw [e', hPline _ _ t ht] at hmem
        exact absurd (by simpa using hmem) (hout t ht)
      · have hmem := hPM _ (hrange u hu t).1 (w u t) t ht
        rw [← e', hPline _ _ s hs] at hmem
        exact absurd (by simpa using hmem) (hout s hs)
      · simpa [hPline _ _ s hs, hPline _ _ t ht] using congrArg (fun p : V => p 2) e
    · rcases lt_or_ge |t - k| a with h | h
      · exact fun hx => hSM _ hx (by simpa [P] using (hrange u hu t).2.1)
          (hPM _ (hrange u hu t).1 _ t h)
      · rw [hPline _ _ t h]
        exact hSline _ _ (hrange u hu t).2.1 (ht.trans hT'.le)
  have hcoord : ∀ i t, HasDerivAt (fun r => c r i) (deriv c t i) t := fun i t =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by simp) t).hasDerivAt
  have hcd : ∀ i, Differentiable ℝ fun r => c r i := fun i r => (hcoord i r).differentiableAt
  have hmdiff : Differentiable ℝ m := hms.differentiable (by simp)
  have hcy : ∀ t, T ≤ |t - k| → c t 1 = 0 := fun t ht => by simp [hline t (by linarith)]
  obtain ⟨Φ₁, h₁, h₁'⟩ := stage (fun _ _ => 0) (fun u t => (1 - u) * c t 1 + u * m t)
    contDiff_const (((contDiff_const.sub contDiff_fst).mul
      ((contDiff_coord 1).comp (hc.comp contDiff_snd))).add
      (contDiff_fst.mul (hms.comp contDiff_snd)))
    (fun u hu t => ⟨by simp, by
      simpa using abs_le.2 ⟨by nlinarith [abs_le.1 (hy t), abs_le.1 (hmle t), hu.1, hu.2],
        by nlinarith [abs_le.1 (hy t), abs_le.1 (hmle t), hu.1, hu.2]⟩,
      fun ht => by simp [hcy t ht, hm0 t ht]⟩)
    (fun u hu t e => by
      have hd : DifferentiableAt ℝ (fun r => P 0 ((1 - u) * c r 1 + u * m r) r) t :=
        differentiableAt_euclidean.2 fun i => by
          fin_cases i <;> simp [P]
          exacts [(hcoord 0 t).differentiableAt, (((hcoord 1 t).differentiableAt.const_mul _).add
            ((hms.differentiable (by simp) t).const_mul _)), (hcoord 2 t).differentiableAt]
      have key : ∀ i, i ≠ 1 → deriv c t i = 0 := fun i hi => by
        have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
        rw [e] at h
        refine (hcoord i t).unique ((h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
          |>.congr_deriv (map_zero _))
        fin_cases i <;> simp [P] at hi ⊢
      rcases himm t with h | h
      exacts [h (key 0 (by decide)), h (key 2 (by decide))])
    (fun u hu s t hs ht hst e => by
      have e0 := congrArg (fun p : V => p 0) e
      have e1 := congrArg (fun p : V => p 1) e
      have e2 := congrArg (fun p : V => p 2) e
      simp [P] at e0 e1 e2
      rw [hm1 s (by linarith), hm1 t (by linarith)] at e1
      have h1 := hdouble s t hst hs ht e0 e2
      have h2 : 0 < σ * (d * σ * ((t - k) / a') - d * σ * ((s - k) / a')) := by
        rw [← mul_sub, ← mul_assoc, show σ * (d * σ) = d * σ ^ 2 by ring, ← sq_abs σ, hσ,
          ← sub_div, one_pow, mul_one]
        exact mul_pos hd₀ (div_pos (by linarith) (by linarith))
      have h3 : (1 - u) * (σ * (c t 1 - c s 1)) +
          u * (σ * (d * σ * ((t - k) / a') - d * σ * ((s - k) / a'))) = 0 := by
        linear_combination -σ * e1
      exact combo_false h1 h2 hu h3)
  obtain ⟨Φ₂, h₂, h₂'⟩ := stage (fun u _ => u) (fun _ t => m t) contDiff_fst
    (hms.comp contDiff_snd) (fun u hu t => ⟨hu, hmle t, hm0 t⟩)
    (fun u hu t e => by
      have hd : DifferentiableAt ℝ (fun r => P u (m r) r) t :=
        differentiableAt_euclidean.2 fun i => by
          have h0 := hcd 0 t
          have h2 := hcd 2 t
          fin_cases i <;> simp [P] <;> fun_prop
      rcases le_or_gt |t - k| a with h | h
      · have h' := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          hd.hasDerivAt
        rw [e] at h'
        refine hmd t h ((h'.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).deriv.trans
          (map_zero _))
        simp [P]
      · have h' := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          hd.hasDerivAt
        rw [e] at h'
        have hev : (fun r => P u (m r) r 2) =ᶠ[𝓝 t] fun r => r :=
          (((continuous_id.sub continuous_const).abs.tendsto t).eventually
            (eventually_gt_nhds h)).mono fun r hr => by
            simp [hPline _ _ r hr.le]
        simpa using (hev.deriv_eq.symm.trans (h'.deriv.trans (map_zero _))).symm)
    (fun u _ s t hs ht hst e => by
      have e1 := congrArg (fun p : V => p 1) e
      simp [P, hm1 s (by linarith : |s - k| ≤ T₁), hm1 t (by linarith : |t - k| ≤ T₁)] at e1
      have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
      rcases e1 with e1 | e1
      · exact hst.ne (sub_left_inj.1 ((div_left_inj' (show (0 : ℝ) < a' by linarith).ne').1 e1))
      · exact e1.elim hd₀.ne' hσ0)
  obtain ⟨Φ₃, h₃, h₃'⟩ := stage (fun _ _ => 1) (fun u t => (1 - u) * m t) contDiff_const
    ((contDiff_const.sub contDiff_fst).mul (hms.comp contDiff_snd))
    (fun u hu t => ⟨by simp, by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hu.1])).trans (hmle t),
      fun ht => by simp [hm0 t ht]⟩)
    (fun u _ t e => by
      have hd : DifferentiableAt ℝ (fun r => P 1 ((1 - u) * m r) r) t :=
        differentiableAt_euclidean.2 fun i => by
          fin_cases i <;> simp [P]
          exact (hms.differentiable (by simp) t).const_mul _
      have h' := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        hd.hasDerivAt
      rw [e] at h'
      have := h'.deriv.trans (map_zero _)
      simp [P, comp_def] at this)
    (fun u _ s t _ _ hst e => hst.ne (by simpa [P] using congrArg (fun p : V => p 2) e))
  refine ⟨(Φ₁.trans Φ₂).trans Φ₃, fun t => ?_, fun x hx => by
    simp [h₁' x hx, h₂' x hx, h₃' x hx]⟩
  have e : c t = P 0 (c t 1) t := by
    ext i
    fin_cases i <;> simp [P]
  have e₁ := h₁ t
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at e₁
  have e₃ := h₃ t
  simp only [sub_zero, one_mul, sub_self, zero_mul] at e₃
  show Φ₃ (Φ₂ (Φ₁ (c t))) = _
  rw [e, e₁, h₂ t, e₃]
  simp [P]

end Canon.SlabTangle
