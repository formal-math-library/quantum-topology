/-
Replacing an arc of a core system over a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.HalfTwist
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.Fibred.Crossings
import Canon.Lemmas.Skein.Fibred.DiscBall
import Canon.Lemmas.Skein.Fibred.RoundShift

/-!
# Replacing an arc of a core system

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface, `ψ` a fibre chart
over the chart `e` of the base, and `c` a core system of `M`.  `Skein.Fibred.replaceArc` replaces
the arc of the `i`-th core at the parameters within `ρ` of `s₀` by the curve with a given shadow
`w` in the plane of the chart and the old height; the moves of the shadow of a core near a cusp
are instances.

## Main results

* `Skein.Fibred.replaceArc_of_not`, `Skein.Fibred.replaceArc_of_abs_lt`,
  `Skein.Fibred.replaceArc_add_one`: the two branches of the definition and its period.
* `Skein.Fibred.replaceArc_eq_self`: replacing the arc by its own shadow changes nothing.
* `Skein.Fibred.eventuallyEq_replaceArc`: near every parameter off the inner part of the window
  the new curve is the old one, if the new shadow agrees with the old one near the ends of the
  window.
* `Skein.Fibred.contMDiff_replaceArc`, `Skein.Fibred.contMDiff_replaceArc_apply`: the new curves
  depend smoothly on the time and the parameter, if the new shadows do and agree with the old
  ones near the ends of the window.
* `Skein.Fibred.injective_mfderiv_replaceArc`: the new curves are immersed, if the height of the
  old arc has nonvanishing derivative.
* `Skein.Fibred.isCoreSystem_replaceArc`, `Skein.Fibred.isCoreFamily_replaceArc`: the new curves
  form a core system, and a smooth family of core systems, if moreover the inner part of the new
  shadow lies in a set of the plane over which the cores have no other point than those of the
  window.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The system of curves `c` with an arc of its `i`-th curve replaced, in the fibre chart `ψ`:
at the parameters within `ρ` of `s₀`, and at their translates by integers, the new curve has the
shadow `w s`, read in the base chart, and the height of the old one; all other points are kept. -/
def replaceArc (ψ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ} (c : Fin n → ℝ → M) (i : Fin n)
    (s₀ ρ : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin 2)) : Fin n → ℝ → M := fun j s =>
  open Classical in
  if j = i ∧ |s - round (s - s₀) - s₀| < ρ then
    ψ (planeLift (w (s - round (s - s₀))) + heightLift (chartHeight ψ (c i s)))
  else c j s

/-! ### The two branches of the definition -/

omit [TopologicalSpace M] in
/-- At a translate of the window the new curve is given by the new shadow and the old height. -/
theorem replaceArc_of_abs_add_lt {n : ℕ} {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ}
    (hρ : ρ ≤ 1 / 2) {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} {k : ℤ}
    (hk : |s + k - s₀| < ρ) :
    replaceArc ψ c i s₀ ρ w i s =
      ψ (planeLift (w (s + k)) + heightLift (chartHeight ψ (c i s))) := by
  have harg : s - round (s - s₀) = s + k := by
    rw [round_sub_eq_neg hρ hk]
    push_cast
    ring
  have hwin : |s - round (s - s₀) - s₀| < ρ := by rwa [harg]
  rw [replaceArc, if_pos ⟨rfl, hwin⟩, harg]

omit [TopologicalSpace M] in
/-- Away from the translates of the window, and on the other curves, nothing is changed. -/
theorem replaceArc_of_not {n : ℕ} {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {j : Fin n} {s : ℝ}
    (h : ¬ (j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ)) : replaceArc ψ c i s₀ ρ w j s = c j s := by
  rw [replaceArc, if_neg]
  rintro ⟨hj, hs⟩
  refine h ⟨hj, -round (s - s₀), ?_⟩
  have h1 : s + ((-round (s - s₀) : ℤ) : ℝ) - s₀ = s - round (s - s₀) - s₀ := by
    push_cast
    ring
  rwa [h1]

/-- A point of the image of a fibre chart is given back by its shadow, read in the base chart,
and its height. -/
theorem IsFibreChart.apply_planeLift_add_heightLift (hψ : IsFibreChart o p e ψ) {x : M}
    (hx : x ∈ range ψ) : ψ (planeLift (e (p x)) + heightLift (chartHeight ψ x)) = x := by
  obtain ⟨q, rfl⟩ := hx
  have h1 : e (p (ψ q)) = !₂[q 0, q 1] := by
    rw [hψ.proj q, e.right_inv (by rw [hψ.target_eq]; exact mem_univ _)]
  rw [hψ.chartHeight_eq (mem_range_self q), hψ.fibreInv_apply, h1, planeLift_add_heightLift]

/-- Where the new shadow is the shadow of the old arc read in the base chart, the new curve is
the old one: this holds at every parameter which is not a translate of a parameter within `ρ'`
of `s₀`, if near the two ends of the window the plane curve is the chart reading. -/
theorem replaceArc_of_forall_lt (hψ : IsFibreChart o p e ψ) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) {i : Fin n} {s₀ ρ' ρ : ℝ} (hρ2 : ρ ≤ 1 / 2)
    (hsrc : ∀ s, |s - s₀| < ρ → p (c i s) ∈ e.source) {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hwe : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w s = e (p (c i s))) (j : Fin n) {s : ℝ}
    (hs : ∀ k : ℤ, ρ' < |s + k - s₀|) : replaceArc ψ c i s₀ ρ w j s = c j s := by
  by_cases hwin : j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ
  · obtain ⟨rfl, k, hk⟩ := hwin
    have hper : c j (s + k) = c j s := hc.apply_add_intCast j s k
    have hmem : c j s ∈ range ψ := by
      rw [← hper]
      exact hψ.mem_range _ (hc.2.2.2.2 j _) (hsrc _ hk)
    rw [replaceArc_of_abs_add_lt hρ2 hk, hwe _ (hs k).le hk, hper,
      hψ.apply_planeLift_add_heightLift hmem]
  · exact replaceArc_of_not hwin

/-- Near every parameter which is not a translate of a parameter within `ρ'` of `s₀` the new
curve is the old one, if near the two ends of the window the plane curve is the chart reading of
the old arc. -/
theorem eventuallyEq_replaceArc (hψ : IsFibreChart o p e ψ) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) {i : Fin n} {s₀ ρ' ρ : ℝ} (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2)
    (hsrc : ∀ s, |s - s₀| < ρ → p (c i s) ∈ e.source) {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hwe : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w s = e (p (c i s))) (j : Fin n) {s : ℝ}
    (hs : j = i → ∀ k : ℤ, ρ' < |s + k - s₀|) : replaceArc ψ c i s₀ ρ w j =ᶠ[𝓝 s] c j := by
  by_cases hj : j = i
  · subst hj
    by_cases hwin : ∃ k : ℤ, |s + k - s₀| < ρ
    · -- an outer parameter of the window: so are the parameters nearby
      obtain ⟨k, hk⟩ := hwin
      have h1 : IsOpen {t : ℝ | ρ' < |t + k - s₀|} := isOpen_lt continuous_const (by fun_prop)
      have h2 : IsOpen {t : ℝ | |t + k - s₀| < ρ} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [(h1.inter h2).mem_nhds ⟨hs rfl k, hk⟩] with t ht
      refine replaceArc_of_forall_lt hψ hc hρ2.le hsrc hwe j fun k' => ?_
      by_cases hkk : k' = k
      · rw [hkk]
        exact ht.1
      · have h1 : (1 : ℝ) ≤ |(k' : ℝ) - k| := by
          have h2 : (1 : ℤ) ≤ |k' - k| := Int.one_le_abs (sub_ne_zero.2 hkk)
          exact_mod_cast h2
        have h3 : (k' : ℝ) - k = (t + k' - s₀) - (t + k - s₀) := by ring
        rw [h3] at h1
        have h4 := abs_sub (t + k' - s₀) (t + k - s₀)
        have h5 : |t + k - s₀| < ρ := ht.2
        linarith
    · -- a parameter off the window: the parameters nearby are off the inner window
      have hfar : ∀ k : ℤ, ρ ≤ |s + k - s₀| := fun k => not_lt.1 fun hk => hwin ⟨k, hk⟩
      have hopen : IsOpen {t : ℝ | |t - s| < ρ - ρ'} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds (by simpa using sub_pos.2 hρ)] with t ht
      refine replaceArc_of_forall_lt hψ hc hρ2.le hsrc hwe j fun k => ?_
      have h1 : s + k - s₀ = (t + k - s₀) - (t - s) := by ring
      have h2 := hfar k
      rw [h1] at h2
      have h3 := abs_sub (t + k - s₀) (t - s)
      linarith
  · exact Eventually.of_forall fun t => replaceArc_of_not fun h => hj h.1

omit [TopologicalSpace M] in
/-- In the window the new curve is given by its shadow and the old height. -/
theorem replaceArc_of_abs_lt {n : ℕ} {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ}
    (hρ : ρ ≤ 1 / 2) {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : |s - s₀| < ρ) :
    replaceArc ψ c i s₀ ρ w i s = ψ (planeLift (w s) + heightLift (chartHeight ψ (c i s))) := by
  have h := replaceArc_of_abs_add_lt (ψ := ψ) (c := c) (i := i) (w := w) hρ (k := 0) (s := s)
    (by simpa using hs)
  simpa using h

omit [TopologicalSpace M] in
/-- The new curves have period `1` if the old ones have. -/
theorem replaceArc_add_one {n : ℕ} {c : Fin n → ℝ → M} (hc : ∀ j s, c j (s + 1) = c j s)
    {i : Fin n} {s₀ ρ : ℝ} {w : ℝ → EuclideanSpace ℝ (Fin 2)} (j : Fin n) (s : ℝ) :
    replaceArc ψ c i s₀ ρ w (j) (s + 1) = replaceArc ψ c i s₀ ρ w j s := by
  have h1 : s + 1 - s₀ = s - s₀ + 1 := by ring
  have h2 : s + 1 - ((round (s - s₀) + 1 : ℤ) : ℝ) = s - round (s - s₀) := by
    push_cast
    ring
  simp only [replaceArc, h1, round_add_one, h2, hc]

/-- Replacing the arc by itself changes nothing. -/
theorem replaceArc_eq_self (hψ : IsFibreChart o p e ψ) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    (hsrc : ∀ s, |s - s₀| < ρ → p (c i s) ∈ e.source) {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ s, |s - s₀| < ρ → w s = e (p (c i s))) : replaceArc ψ c i s₀ ρ w = c := by
  funext j s
  exact replaceArc_of_forall_lt hψ hc hρ hsrc (ρ' := -1) (fun t _ ht => hw t ht) j fun k => by
    linarith [abs_nonneg (s + k - s₀)]

/-! ### Smoothness -/

/-- **The curves with an arc replaced depend smoothly on the time
and the parameter.** -/
theorem contMDiff_replaceArc (hψ : IsFibreChart o p e ψ) {n : ℕ} {C : ℝ → Fin n → ℝ → M}
    (hC : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 j q.2)
    (hCs : ∀ u, IsCoreSystem I (C u)) (i : Fin n) {s₀ ρ' ρ : ℝ} (hρ : ρ' < ρ)
    (hρ2 : ρ < 1 / 2) (hsrc : ∀ u s, |s - s₀| < ρ → p (C u i s) ∈ e.source)
    {w : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Metric.ball s₀ ρ))
    (hwe : ∀ u s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w u s = e (p (C u i s))) (j : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
      fun q : ℝ × ℝ => replaceArc ψ (C q.1) i s₀ ρ (w q.1) j q.2 := by
  intro q₀
  by_cases hwin : j = i ∧ ∃ k : ℤ, |q₀.2 + k - s₀| < ρ
  · -- near a parameter of the window the new curve is read in the fibre chart
    obtain ⟨rfl, k, hk⟩ := hwin
    have hopen : IsOpen {q : ℝ × ℝ | |q.2 + k - s₀| < ρ} :=
      isOpen_lt (by fun_prop) continuous_const
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, |q.2 + k - s₀| < ρ := hopen.mem_nhds hk
    have hmem : ∀ q : ℝ × ℝ, |q.2 + k - s₀| < ρ → C q.1 j q.2 ∈ range ψ := by
      intro q hq
      rw [← (hCs q.1).apply_add_intCast j q.2 k]
      exact hψ.mem_range _ ((hCs q.1).2.2.2.2 j _) (hsrc _ _ hq)
    -- the new shadow
    have hw1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => w q.1 (q.2 + k)) q₀ := by
      have hmap : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, q.2 + (k : ℝ)) :=
        contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
      have hin : (q₀.1, q₀.2 + (k : ℝ)) ∈ (Set.univ : Set ℝ) ×ˢ Metric.ball s₀ ρ :=
        ⟨mem_univ _, by rwa [Metric.mem_ball, Real.dist_eq]⟩
      have h1 : ContDiffAt ℝ ∞ (Function.uncurry w) (q₀.1, q₀.2 + (k : ℝ)) :=
        hw.contDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hin)
      exact h1.comp q₀ hmap.contDiffAt
    -- the old height
    have hz1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => chartHeight ψ (C q.1 j q.2)) q₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => fibreInv ψ (C q.1 j q.2)) q₀ :=
        hψ.contDiffAt_fibreInv_comp (hC j) (hmem q₀ hk)
      have h2 : ContDiffAt ℝ ∞
          (fun q : ℝ × ℝ => Reidemeister.heightL (fibreInv ψ (C q.1 j q.2))) q₀ :=
        Reidemeister.heightL.contDiff.contDiffAt.comp q₀ h1
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hev] with q hq
      rw [Reidemeister.heightL_apply]
      exact hψ.chartHeight_eq (hmem q hq)
    have hΓ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
        planeLift (w q.1 (q.2 + k)) + heightLift (chartHeight ψ (C q.1 j q.2))) q₀ :=
      (planeLift.contDiff.contDiffAt.comp q₀ hw1).add (heightLift.contDiff.contDiffAt.comp q₀ hz1)
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ =>
        ψ (planeLift (w q.1 (q.2 + k)) + heightLift (chartHeight ψ (C q.1 j q.2)))) q₀ :=
      hψ.contMDiff.contMDiffAt.comp q₀ hΓ.contMDiffAt
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    exact replaceArc_of_abs_add_lt hρ2.le hq
  · -- elsewhere the new curve is the old one nearby
    refine ((hC j) q₀).congr_of_eventuallyEq ?_
    by_cases hj : j = i
    · subst hj
      have hfar : ∀ k : ℤ, ρ ≤ |q₀.2 + k - s₀| := fun k =>
        not_lt.1 fun hk => hwin ⟨rfl, k, hk⟩
      have hopen : IsOpen {q : ℝ × ℝ | |q.2 - q₀.2| < ρ - ρ'} :=
        isOpen_lt (by fun_prop) continuous_const
      have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, |q.2 - q₀.2| < ρ - ρ' :=
        hopen.mem_nhds (by simpa using sub_pos.2 hρ)
      filter_upwards [hev] with q hq
      refine replaceArc_of_forall_lt hψ (hCs q.1) hρ2.le (hsrc q.1) (hwe q.1) j fun k => ?_
      have h1 : q₀.2 + k - s₀ = (q.2 + k - s₀) - (q.2 - q₀.2) := by ring
      have h2 := hfar k
      rw [h1] at h2
      have h3 := abs_sub (q.2 + k - s₀) (q.2 - q₀.2)
      linarith
    · exact Eventually.of_forall fun q => replaceArc_of_not fun h => hj h.1

/-! ### The differential -/

/-- **The curves with an arc replaced are immersed.**  The differential of every
new curve is injective at every parameter: away from the window it is the old curve, and on the
window its height has nonzero derivative. -/
theorem injective_mfderiv_replaceArc (hψ : IsFibreChart o p e ψ) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (i : Fin n) {s₀ ρ' ρ : ℝ} (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2)
    (hsrc : ∀ s, |s - s₀| < ρ → p (c i s) ∈ e.source)
    (hz : ∀ s, |s - s₀| < ρ → deriv (fun s => chartHeight ψ (c i s)) s ≠ 0)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw : ContDiffOn ℝ ∞ w (Metric.ball s₀ ρ))
    (hwe : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w s = e (p (c i s))) (j : Fin n) (s : ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ) I (replaceArc ψ c i s₀ ρ w j) s) := by
  by_cases hwin : j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ
  · -- on the window: the curve read in the fibre chart has nonzero vertical velocity
    obtain ⟨rfl, k, hk⟩ := hwin
    set z : ℝ → ℝ := fun t => chartHeight ψ (c j t) with hzdef
    set Γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => planeLift (w (t + k)) + heightLift (z t)
      with hΓdef
    have hopen : IsOpen {t : ℝ | |t + k - s₀| < ρ} := isOpen_lt (by fun_prop) continuous_const
    have hev : replaceArc ψ c j s₀ ρ w j =ᶠ[𝓝 s] fun t => ψ (Γ t) := by
      filter_upwards [hopen.mem_nhds hk] with t ht
      exact replaceArc_of_abs_add_lt hρ2.le ht
    -- the height has the same derivative at the translate
    have hzper : (fun t => z (t + k)) = z := by
      funext t
      simp only [hzdef, hc.apply_add_intCast j t k]
    have hzs : deriv z s ≠ 0 := by
      have h1 : deriv (fun t => z (t + k)) s = deriv z (s + k) := deriv_comp_add_const _ _ _
      rw [hzper] at h1
      rw [h1]
      exact hz _ hk
    have hzd : DifferentiableAt ℝ z s := differentiableAt_of_deriv_ne_zero hzs
    have hwd : DifferentiableAt ℝ (fun t => w (t + k)) s := by
      have h1 : ContDiffAt ℝ ∞ w (s + k) :=
        hw.contDiffAt (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, Real.dist_eq]))
      have h2 : DifferentiableAt ℝ w (s + k) := h1.differentiableAt (by simp)
      exact h2.comp s ((differentiableAt_id).add_const _)
    have hΓd : DifferentiableAt ℝ Γ s :=
      (planeLift.differentiableAt.comp s hwd).add (heightLift.differentiableAt.comp s hzd)
    have hne : deriv Γ s ≠ 0 := by
      intro h0
      apply hzs
      have h2 : z = ⇑Reidemeister.heightL ∘ Γ := by
        funext t
        simp only [hΓdef, Function.comp_apply, Reidemeister.heightL_apply]
        exact (planeLift_add_heightLift_apply_two _ _).symm
      rw [h2, (Reidemeister.heightL.hasFDerivAt.comp_hasDerivAt s hΓd.hasDerivAt).deriv, h0,
        map_zero]
    rw [hev.mfderiv_eq]
    exact (hψ.injective_mfderiv_comp_iff hΓd).2 hne
  · -- elsewhere the new curve is the old one nearby
    have hev : replaceArc ψ c i s₀ ρ w j =ᶠ[𝓝 s] c j :=
      eventuallyEq_replaceArc hψ hc hρ hρ2 hsrc hwe j fun hj k =>
        hρ.trans_le (not_lt.1 fun hk => hwin ⟨hj, k, hk⟩)
    rw [hev.mfderiv_eq]
    exact hc.2.2.1 j s

/-! ### The core system with an arc replaced -/

/-- A real function with nowhere vanishing derivative on an interval is injective there. -/
theorem injOn_of_forall_deriv_ne_zero {z : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hz : ∀ s ∈ J, deriv z s ≠ 0) : InjOn z J := by
  have key : ∀ a ∈ J, ∀ b ∈ J, a < b → z a ≠ z b := by
    intro a ha b hb hab heq
    have hcont : ContinuousOn z (Icc a b) := fun t ht =>
      (differentiableAt_of_deriv_ne_zero (hz t (hJ.out ha hb ht))).continuousAt.continuousWithinAt
    obtain ⟨t, ht, h0⟩ := exists_deriv_eq_zero hab hcont heq
    exact hz t (hJ.out ha hb ⟨ht.1.le, ht.2.le⟩) h0
  intro a ha b hb heq
  rcases lt_trichotomy a b with h | h | h
  · exact absurd heq (key a ha b hb h)
  · exact h
  · exact absurd heq.symm (key b hb a ha h)

/-- The shadow of a point of the new arc is the point of the new plane curve, read back by the
base chart. -/
theorem IsFibreChart.proj_replaceArc (hψ : IsFibreChart o p e ψ) {n : ℕ} {c : Fin n → ℝ → M}
    {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2) {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} {k : ℤ}
    (hk : |s + k - s₀| < ρ) : p (replaceArc ψ c i s₀ ρ w i s) = e.symm (w (s + k)) := by
  rw [replaceArc_of_abs_add_lt hρ hk, hψ.proj, shadow_planeLift_add_heightLift]

/-- Every curve with an arc replaced is smooth, if the new shadow is smooth on the window and near
its two ends is the shadow of the old arc read in the chart. -/
theorem contMDiff_replaceArc_apply (hψ : IsFibreChart o p e ψ) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (i : Fin n) {s₀ ρ' ρ : ℝ} (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2)
    (hsrc : ∀ s, |s - s₀| < ρ → p (c i s) ∈ e.source) {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hw : ContDiffOn ℝ ∞ w (Metric.ball s₀ ρ))
    (hwe : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w s = e (p (c i s))) (j : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (replaceArc ψ c i s₀ ρ w j) := by
  have h := contMDiff_replaceArc hψ (C := fun _ => c)
    (fun j => (hc.1 j).comp contDiff_snd.contMDiff) (fun _ => hc) i hρ hρ2 (fun _ => hsrc)
    (w := fun _ => w) (hw.comp contDiff_snd.contDiffOn fun q hq => hq.2) (fun _ => hwe) j
  exact h.comp (contDiff_const (c := (0 : ℝ))|>.prodMk contDiff_id).contMDiff

/-- The points of the curves with an arc replaced are interior points. -/
theorem isInteriorPoint_replaceArc (hψ : IsFibreChart o p e ψ) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (j : Fin n) (s : ℝ) :
    I.IsInteriorPoint (replaceArc ψ c i s₀ ρ w j s) := by
  by_cases hwin : j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ
  · obtain ⟨rfl, k, hk⟩ := hwin
    rw [replaceArc_of_abs_add_lt hρ hk]
    exact hψ.isInteriorPoint _
  · rw [replaceArc_of_not hwin]
    exact hc.2.2.2.2 j s

/-- **The core system with an arc replaced.**  Let the arc of the `i`-th curve of the core system
`c` at the parameters within `ρ < 1/2` of `s₀` lie over the domain of the base chart `e` of a
fibre chart `ψ`, with nowhere vanishing vertical velocity.  Let `w` be a plane curve, smooth on
the window, which near its two ends (`ρ' ≤ |s - s₀|`) is the shadow of the arc read in the chart,
and whose inner part lies in a set `B` of the plane over which the cores have no other point
than those of the window.  Then the curves with the arc replaced form a core system. -/
theorem isCoreSystem_replaceArc (hψ : IsFibreChart o p e ψ) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (i : Fin n) {s₀ ρ' ρ : ℝ} (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2)
    (hsrc : ∀ s, |s - s₀| < ρ → p (c i s) ∈ e.source)
    (hz : ∀ s, |s - s₀| < ρ → deriv (fun s => chartHeight ψ (c i s)) s ≠ 0)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hw : ContDiffOn ℝ ∞ w (Metric.ball s₀ ρ))
    (hwe : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w s = e (p (c i s)))
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : ∀ j s, p (c j s) ∈ e.symm '' B → j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ)
    (hwB : ∀ s, |s - s₀| ≤ ρ' → w s ∈ B) : IsCoreSystem I (replaceArc ψ c i s₀ ρ w) := by
  refine ⟨contMDiff_replaceArc_apply hψ hc i hρ hρ2 hsrc hw hwe, replaceArc_add_one hc.2.1,
    injective_mfderiv_replaceArc hψ hc i hρ hρ2 hsrc hz hw hwe, ?_,
    isInteriorPoint_replaceArc hψ hc hρ2.le⟩
  -- injectivity: the height is injective on the window
  have hzinj : InjOn (fun s => chartHeight ψ (c i s)) (Metric.ball s₀ ρ) := by
    refine injOn_of_forall_deriv_ne_zero (Real.ball_eq_Ioo s₀ ρ ▸ ordConnected_Ioo) ?_
    intro s hs
    exact hz s (by rwa [Metric.mem_ball, Real.dist_eq] at hs)
  -- a parameter off the window against any parameter
  have hoff : ∀ j j' s s', ¬ (j' = i ∧ ∃ k : ℤ, |s' + k - s₀| < ρ) →
      replaceArc ψ c i s₀ ρ w j s = replaceArc ψ c i s₀ ρ w j' s' → c j s = c j' s' := by
    intro j j' s s' hnot heq
    rw [replaceArc_of_not hnot] at heq
    by_cases hin : j = i ∧ ∃ k : ℤ, |s + k - s₀| ≤ ρ'
    · -- an inner parameter of the window has its new shadow over `B`
      obtain ⟨rfl, k, hk⟩ := hin
      exfalso
      refine hnot (hB j' s' ?_)
      rw [← heq, hψ.proj_replaceArc hρ2.le (hk.trans_lt hρ)]
      exact ⟨_, hwB _ hk, rfl⟩
    · rw [← heq]
      by_cases hj : j = i
      · subst hj
        exact (replaceArc_of_forall_lt hψ hc hρ2.le hsrc hwe j fun k =>
          not_le.1 fun hk => hin ⟨rfl, k, hk⟩).symm
      · exact (replaceArc_of_not fun h => hj h.1).symm
  intro j j' s s' heq
  by_cases hwin : j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ
  · by_cases hwin' : j' = i ∧ ∃ k : ℤ, |s' + k - s₀| < ρ
    · -- both on the window: the heights agree
      obtain ⟨rfl, k, hk⟩ := hwin
      obtain ⟨rfl, k', hk'⟩ := hwin'
      rw [replaceArc_of_abs_add_lt hρ2.le hk, replaceArc_of_abs_add_lt hρ2.le hk'] at heq
      have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) (hψ.injective heq)
      simp only [planeLift_add_heightLift_apply_two] at h1
      rw [← hc.apply_add_intCast j' s k, ← hc.apply_add_intCast j' s' k'] at h1
      have h2 : s + k = s' + k' := hzinj (by rwa [Metric.mem_ball, Real.dist_eq])
        (by rwa [Metric.mem_ball, Real.dist_eq]) h1
      refine ⟨rfl, k - k', ?_⟩
      push_cast
      linarith
    · exact hc.2.2.2.1 j j' s s' (hoff j j' s s' hwin' heq)
  · obtain ⟨hjj, k, hk⟩ := hc.2.2.2.1 j' j s' s (hoff j' j s' s hwin heq.symm)
    refine ⟨hjj.symm, -k, ?_⟩
    push_cast
    linarith

/-- **Replacing an arc in a family of core systems.**  Let `C u` be a smooth
family of core systems, for all real `u`, and let the arc of the `i`-th core at the parameters
within `ρ < 1/2` of `s₀` lie over the domain of the base chart `e` of a fibre chart `ψ`, with
nowhere vanishing vertical velocity.  Let `w u` be plane curves, jointly smooth on the window,
which near its two ends (`ρ' ≤ |s - s₀|`) are the shadow of the arc read in the chart, and whose
inner part lies in a set `B` of the plane over which the cores have no other point than those of
the window.  Then the curves with the arc replaced form a smooth family of core systems. -/
theorem isCoreFamily_replaceArc (_hp : IsFibred o p) (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {C : ℝ → Fin n → ℝ → M}
    (hC : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 j q.2)
    (hCs : ∀ u, IsCoreSystem I (C u)) (i : Fin n) {s₀ ρ' ρ : ℝ} (_hρ' : 0 < ρ') (hρ : ρ' < ρ)
    (hρ2 : ρ < 1 / 2) (hsrc : ∀ u s, |s - s₀| < ρ → p (C u i s) ∈ e.source)
    (hz : ∀ u s, |s - s₀| < ρ → deriv (fun s => chartHeight ψ (C u i s)) s ≠ 0)
    {w : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Metric.ball s₀ ρ))
    (hwe : ∀ u s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w u s = e (p (C u i s)))
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : ∀ u j s, p (C u j s) ∈ e.symm '' B → j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ)
    (hwB : ∀ u s, |s - s₀| ≤ ρ' → w u s ∈ B) :
    (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
      fun q : ℝ × ℝ => replaceArc ψ (C q.1) i s₀ ρ (w q.1) j q.2) ∧
    ∀ u, IsCoreSystem I (replaceArc ψ (C u) i s₀ ρ (w u)) :=
  ⟨contMDiff_replaceArc hψ hC hCs i hρ hρ2 hsrc hw hwe, fun u =>
    isCoreSystem_replaceArc hψ (hCs u) i hρ hρ2 (hsrc u) (hz u)
      (hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hs => ⟨mem_univ _, hs⟩)
      (hwe u) (hB u) (hwB u)⟩

end Skein.Fibred
