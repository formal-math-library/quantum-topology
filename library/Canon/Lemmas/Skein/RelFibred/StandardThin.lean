/-
Band germs along the two strips of the standard crossing in a fibre chart are regular; the thin
germs of a relative link in standard position at a crossing.
-/
import Canon.Lemmas.Skein.Fibred.StandardRegular
import Canon.Lemmas.Skein.RelFibred.ThinStrips

/-!
# Band germs along the strips of the standard crossing

Let `p : M → F` be a map from an oriented three-manifold to a surface and `ψ` a fibre chart of
`p` over the chart `e` of the surface.  The standard crossing has two strips, the over strip
`Skein.overStrip` along the first axis and the under strip `Skein.underStrip` along the second
axis.  This file shows that a band germ which, over a subset `Q` of the surface, runs along
these two strips in the fibre chart is regular over `Q`, provided that it runs along them
lengthwise: near every parameter of a core over `Q` the germ is `ψ ∘ overStrip ∘ G` or
`ψ ∘ underStrip ∘ G` for a map `G` of the plane with injective derivative whose velocity along
the centre line has slope less than `4`.  The strips have half width `1/4`, so that the shadow
of such a core has velocity closer to the first axis than to the second on the over strip, and
closer to the second axis on the under strip.  Hence two cores along the same strip have the
same shadow only at a common point, and cores along different strips cross transversally.

This applies to the thin germ (`Skein.RelFibred.thinGerm`) of a collared parametrised relative
framed link which over a square of the fibre chart is the standard crossing: for all small
widths the thin germ runs along the two strips
(`Skein.RelFibred.exists_forall_strip_thinGerm_of_crossing`), so it is regular over the square.

## Main results

* `Skein.RelFibred.isRegularGermOver_of_kinds`: a band germ is regular over a set when the
  parameters of its cores over the set are of two kinds, nowhere vertical, with the same shadow
  only at the same point inside a kind, and with independent velocities across the kinds.
* `Skein.RelFibred.deriv_chart_and_twistDet_ne_zero`: a germ which in the base chart is a map of
  the plane with injective derivative, with rescaled coordinates, is not vertical.
* `Skein.RelFibred.twistDet_ne_zero_and_abs_lt_of_overStrip`,
  `Skein.RelFibred.twistDet_ne_zero_and_abs_lt_of_underStrip`: the velocity of the shadow of a
  core along the over strip or the under strip lies in the cone around the axis of the strip.
* `Skein.RelFibred.isRegularGermOver_of_strips`: a band germ along the two strips is regular.
* `Skein.RelFibred.isRegularGermOver_thinGerm_of_crossing`: the thin germs of a relative link in
  standard position at a crossing are regular over the square, for all small widths.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred Diagram

section Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Regularity from two kinds of strands -/

/-- **Regularity over a set from two kinds of strands.**  Let the parameters of the cores of a
band germ whose shadows lie in a subset `W` of the surface have their shadows in the domain of
the base chart of a fibre chart, and let them be of two kinds, such that the germ is nowhere
vertical over `W`, two parameters of the same kind with the same shadow give the same point, and
at two parameters of different kinds with the same shadow the velocities of the shadows are
linearly independent.  Then the germ is regular over `W`. -/
theorem isRegularGermOver_of_kinds {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {n : ℕ} {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g)
    {W : Set F}
    (hW : ∀ i s, p (g i (s, 0)) ∈ W → p (g i (s, 0)) ∈ e.source) (τ : Fin n → ℝ → Bool)
    (htw : ∀ i s, p (g i (s, 0)) ∈ W → twistDet p e g i s ≠ 0)
    (hinj : ∀ i j s s', p (g i (s, 0)) ∈ W → p (g i (s, 0)) = p (g j (s', 0)) →
      τ i s = τ j s' → g i (s, 0) = g j (s', 0))
    (hpair : ∀ i j s s', p (g i (s, 0)) ∈ W → p (g i (s, 0)) = p (g j (s', 0)) →
      τ i s ≠ τ j s' → LinearIndependent ℝ
        ![deriv (fun s => e (p (g i (s, 0)))) s, deriv (fun s => e (p (g j (s, 0)))) s']) :
    IsRegularGermOver o p g W := by
  have same : ∀ i j s s', p (g i (s, 0)) ∈ W → p (g i (s, 0)) = p (g j (s', 0)) →
      τ i s = τ j s' → i = j ∧ ∃ k : ℤ, s' = s + k := fun i j s s' hs hss' hτ =>
    hg.2.2.2.1 i j s s' (hinj i j s s' hs hss' hτ)
  refine ⟨isRegularOver_of_exists_isFibreChart hg.isCoreSystem ?_ ?_ ?_,
    fun e' ψ' h' i s hs hsrc' h0 => ?_⟩
  · intro i s hs
    refine ⟨e, ψ, hψ, hW i s hs, fun h0 => htw i s hs ?_⟩
    change planeDet (deriv (fun s => e (p (g i (s, 0)))) s) _ = 0
    rw [h0]
    simp [planeDet]
  · intro i j s s' hs hss' hne
    by_cases hτ : τ i s = τ j s'
    · exact absurd (same i j s s' hs hss' hτ) hne
    · exact ⟨e, ψ, hψ, hW i s hs, hpair i j s s' hs hss' hτ⟩
  · intro i j k s s' s'' hs hss' hs's''
    by_cases h12 : τ i s = τ j s'
    · exact Or.inl (same i j s s' hs hss' h12)
    by_cases h23 : τ j s' = τ k s''
    · exact Or.inr (Or.inl (same j k s' s'' (hss' ▸ hs) hs's'' h23))
    have h13 : τ i s = τ k s'' := by
      cases h1 : τ i s <;> cases h2 : τ j s' <;> cases h3 : τ k s'' <;> simp_all
    exact Or.inr (Or.inr (same i k s s'' hs (hss'.trans hs's'') h13))
  · have hint := hg.2.2.2.2 i s
    exact absurd (h'.twistDet_eq_zero_of_twistDet_eq_zero hψ hg.1 i (h'.mem_range _ hint hsrc')
      (hψ.mem_range _ hint (hW i s hs)) h0) (htw i s hs)

/-- Two vectors of the plane, one closer to the first axis than to the second and the other
closer to the second axis than to the first, are linearly independent. -/
theorem linearIndependent_of_cones {v v' : EuclideanSpace ℝ (Fin 2)} (h : |v 1| < |v 0|)
    (h' : |v' 0| < |v' 1|) : LinearIndependent ℝ ![v, v'] := by
  have hD : v 0 * v' 1 - v 1 * v' 0 ≠ 0 := by
    intro h0
    have h1 : |v 0| * |v' 1| = |v 1| * |v' 0| := by
      rw [← abs_mul, ← abs_mul]
      congr 1
      linarith
    have h2 : |v 1| * |v' 0| ≤ |v 0| * |v' 0| :=
      mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
    have h3 : |v 0| * |v' 0| < |v 0| * |v' 1| :=
      mul_lt_mul_of_pos_left h' ((abs_nonneg _).trans_lt h)
    linarith
  rw [LinearIndependent.pair_iff]
  intro c d hcd
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hcd
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hcd
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
  have hc : c * (v 0 * v' 1 - v 1 * v' 0) = 0 := by linear_combination v' 1 * h0 - v' 0 * h1
  have hd : d * (v 0 * v' 1 - v 1 * v' 0) = 0 := by linear_combination v 0 * h1 - v 1 * h0
  exact ⟨(mul_eq_zero.1 hc).resolve_right hD, (mul_eq_zero.1 hd).resolve_right hD⟩

/-! ### Germs given in the base chart by a plane map -/

/-- The derivative of a curve of the plane given by its two coordinates. -/
theorem hasDerivAt_vec2 {f₀ f₁ : ℝ → ℝ} {a b s : ℝ} (h₀ : HasDerivAt f₀ a s)
    (h₁ : HasDerivAt f₁ b s) :
    HasDerivAt (fun s' => (!₂[f₀ s', f₁ s'] : EuclideanSpace ℝ (Fin 2))) !₂[a, b] s := by
  have h : HasDerivAt (fun s' => (![f₀ s', f₁ s'] : Fin 2 → ℝ)) ![a, b] s := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using h₀
    · simpa using h₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt s h

/-- An injective linear map of the plane has nonzero determinant. -/
theorem plane_det_ne_zero_of_injective {G' : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hG : Function.Injective G') :
    (G' (1, 0)).1 * (G' (0, 1)).2 - (G' (1, 0)).2 * (G' (0, 1)).1 ≠ 0 := by
  intro h
  have key : ∀ c d : ℝ, G' (c, d) = c • G' (1, 0) + d • G' (0, 1) := by
    intro c d
    have h5 : ((c, d) : ℝ × ℝ) = c • ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [h5, map_add, map_smul, map_smul]
  have h1 : G' ((G' (0, 1)).2, -(G' (1, 0)).2) = 0 := by
    rw [key]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
      ring
  have h2 : G' ((G' (0, 1)).1, -(G' (1, 0)).1) = 0 := by
    rw [key]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
      linarith
  have h3 := hG (h1.trans (map_zero G').symm)
  have h4 := hG (h2.trans (map_zero G').symm)
  have h5 : G' (1, 0) = 0 := by
    ext
    · have := congrArg Prod.snd h4
      simp only [Prod.snd_zero, neg_eq_zero] at this
      simpa using this
    · have := congrArg Prod.snd h3
      simp only [Prod.snd_zero, neg_eq_zero] at this
      simpa using this
  have h6 := hG (h5.trans (map_zero G').symm)
  exact one_ne_zero (congrArg Prod.fst h6)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- **A germ which in the base chart is a plane map with rescaled coordinates.**  If near the
parameter `s` of its `i`-th core the shadow of the germ `g`, read in the chart `e`, is
`(a₀ + κ₀ * (G r).1, a₁ + κ₁ * (G r).2)` for a map `G` of the plane with injective derivative at
`(s, 0)` and nonzero factors `κ₀`, `κ₁`, then the velocity of the shadow of the core is the
velocity of `s' ↦ G (s', 0)` with its coordinates multiplied by `κ₀`, `κ₁`, and the germ is not
vertical at `s`. -/
theorem deriv_chart_and_twistDet_ne_zero {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {g : Fin n → ℝ × ℝ → M}
    {i : Fin n} {s a₀ a₁ κ₀ κ₁ : ℝ} {G : ℝ × ℝ → ℝ × ℝ} {G' : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hev : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ),
      e (p (g i r)) = !₂[a₀ + κ₀ * (G r).1, a₁ + κ₁ * (G r).2])
    (hG : HasFDerivAt G G' (s, 0)) (hGi : Function.Injective G') (hκ₀ : κ₀ ≠ 0)
    (hκ₁ : κ₁ ≠ 0) :
    deriv (fun s' => e (p (g i (s', 0)))) s = !₂[κ₀ * (G' (1, 0)).1, κ₁ * (G' (1, 0)).2] ∧
      twistDet p e g i s ≠ 0 := by
  have hc1 : ContinuousAt (fun s' : ℝ => ((s', 0) : ℝ × ℝ)) s := by fun_prop
  have hc2 : ContinuousAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) 0 := by fun_prop
  have h1 : (fun s' => e (p (g i (s', 0)))) =ᶠ[𝓝 s]
      fun s' => !₂[a₀ + κ₀ * (G (s', 0)).1, a₁ + κ₁ * (G (s', 0)).2] := by
    filter_upwards [hc1.eventually hev] with s' hs' using hs'
  have h2 : (fun t => e (p (g i (s, t)))) =ᶠ[𝓝 0]
      fun t => !₂[a₀ + κ₀ * (G (s, t)).1, a₁ + κ₁ * (G (s, t)).2] := by
    filter_upwards [hc2.eventually hev] with t ht using ht
  have hA : HasDerivAt (fun s' : ℝ => G (s', 0)) (G' (1, 0)) s :=
    hG.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
  have hB : HasDerivAt (fun t : ℝ => G (s, t)) (G' (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := G) (0 : ℝ) hG
      ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ)))
  have hfst : ∀ {c : ℝ → ℝ × ℝ} {c' : ℝ × ℝ} {t : ℝ}, HasDerivAt c c' t →
      HasDerivAt (fun u => (c u).1) c'.1 t := fun hc =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hc
  have hsnd : ∀ {c : ℝ → ℝ × ℝ} {c' : ℝ × ℝ} {t : ℝ}, HasDerivAt c c' t →
      HasDerivAt (fun u => (c u).2) c'.2 t := fun hc =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hc
  have hd1 : HasDerivAt (fun s' => (!₂[a₀ + κ₀ * (G (s', 0)).1, a₁ + κ₁ * (G (s', 0)).2] :
      EuclideanSpace ℝ (Fin 2))) !₂[κ₀ * (G' (1, 0)).1, κ₁ * (G' (1, 0)).2] s :=
    hasDerivAt_vec2 (((hfst hA).const_mul κ₀).const_add a₀)
      (((hsnd hA).const_mul κ₁).const_add a₁)
  have hd2 : HasDerivAt (fun t => (!₂[a₀ + κ₀ * (G (s, t)).1, a₁ + κ₁ * (G (s, t)).2] :
      EuclideanSpace ℝ (Fin 2))) !₂[κ₀ * (G' (0, 1)).1, κ₁ * (G' (0, 1)).2] 0 :=
    hasDerivAt_vec2 (((hfst hB).const_mul κ₀).const_add a₀)
      (((hsnd hB).const_mul κ₁).const_add a₁)
  have e1 := h1.deriv_eq.trans hd1.deriv
  have e2 := h2.deriv_eq.trans hd2.deriv
  refine ⟨e1, ?_⟩
  rw [twistDet, e1, e2]
  have hdet := plane_det_ne_zero_of_injective hGi
  have h3 : planeDet (!₂[κ₀ * (G' (1, 0)).1, κ₁ * (G' (1, 0)).2] : EuclideanSpace ℝ (Fin 2))
      !₂[κ₀ * (G' (0, 1)).1, κ₁ * (G' (0, 1)).2] =
      κ₀ * κ₁ * ((G' (1, 0)).1 * (G' (0, 1)).2 - (G' (1, 0)).2 * (G' (0, 1)).1) := by
    simp [planeDet]
    ring
  rw [h3]
  exact mul_ne_zero (mul_ne_zero hκ₀ hκ₁) hdet

/-! ### Germs along the two strips of the standard crossing -/

/-- **A germ along the over strip of a fibre chart.**  If near the parameter `s` of its `i`-th
core the germ `g` is the over strip of the fibre chart `ψ` composed with a map `G` of the plane
which at `(s, 0)` has injective derivative and whose velocity along the centre line has slope
less than `4`, then `g` is not vertical at `s` and the velocity of the shadow of its core is
closer to the first axis than to the second. -/
theorem twistDet_ne_zero_and_abs_lt_of_overStrip {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {n : ℕ} {g : Fin n → ℝ × ℝ → M} {i : Fin n} {s : ℝ}
    {G : ℝ × ℝ → ℝ × ℝ}
    (hev : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), g i r = ψ (overStrip (G r)))
    (hG : DifferentiableAt ℝ G (s, 0)) (hGi : Function.Injective (fderiv ℝ G (s, 0)))
    (hcone : |(fderiv ℝ G (s, 0) (1, 0)).2| < 4 * |(fderiv ℝ G (s, 0) (1, 0)).1|) :
    twistDet p e g i s ≠ 0 ∧
      |deriv (fun s' => e (p (g i (s', 0)))) s 1| <
        |deriv (fun s' => e (p (g i (s', 0)))) s 0| := by
  have hev' : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ),
      e (p (g i r)) = !₂[0 + 1 * (G r).1, 0 + 1 / 4 * (G r).2] := by
    filter_upwards [hev] with r hr
    rw [hr, hψ.chart_proj]
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Reidemeister.shadowL_apply_zero, overStrip_apply_zero]
      simp
    · simp only [Fin.mk_one, Reidemeister.shadowL_apply_one, overStrip_apply_one]
      simp
      ring
  obtain ⟨e1, htw⟩ := deriv_chart_and_twistDet_ne_zero hev' hG.hasFDerivAt hGi one_ne_zero
    (by norm_num)
  refine ⟨htw, ?_⟩
  have h0 : deriv (fun s' => e (p (g i (s', 0)))) s 0 = (fderiv ℝ G (s, 0) (1, 0)).1 := by
    rw [e1]
    simp
  have h1 : deriv (fun s' => e (p (g i (s', 0)))) s 1 =
      1 / 4 * (fderiv ℝ G (s, 0) (1, 0)).2 := by
    rw [e1]
    simp
  rw [h0, h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith

/-- **A germ along the under strip of a fibre chart.**  If near the parameter `s` of its `i`-th
core the germ `g` is the under strip of the fibre chart `ψ` composed with a map `G` of the plane
which at `(s, 0)` has injective derivative and whose velocity along the centre line has slope
less than `4`, then `g` is not vertical at `s` and the velocity of the shadow of its core is
closer to the second axis than to the first. -/
theorem twistDet_ne_zero_and_abs_lt_of_underStrip {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {n : ℕ} {g : Fin n → ℝ × ℝ → M} {i : Fin n} {s : ℝ}
    {G : ℝ × ℝ → ℝ × ℝ}
    (hev : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), g i r = ψ (underStrip (G r)))
    (hG : DifferentiableAt ℝ G (s, 0)) (hGi : Function.Injective (fderiv ℝ G (s, 0)))
    (hcone : |(fderiv ℝ G (s, 0) (1, 0)).2| < 4 * |(fderiv ℝ G (s, 0) (1, 0)).1|) :
    twistDet p e g i s ≠ 0 ∧
      |deriv (fun s' => e (p (g i (s', 0)))) s 0| <
        |deriv (fun s' => e (p (g i (s', 0)))) s 1| := by
  have hev' : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ),
      e (p (g i r)) = !₂[0 + 1 / 4 * ((G r).2, (G r).1).1, 0 + 1 * ((G r).2, (G r).1).2] := by
    filter_upwards [hev] with r hr
    rw [hr, hψ.chart_proj]
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Reidemeister.shadowL_apply_zero, underStrip_apply_zero]
      simp
      ring
    · simp only [Fin.mk_one, Reidemeister.shadowL_apply_one, underStrip_apply_one]
      simp
  have hS : HasFDerivAt (fun r => ((G r).2, (G r).1))
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
        (fderiv ℝ G (s, 0))) (s, 0) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.comp
      (s, 0) hG.hasFDerivAt
  have hSi : Function.Injective
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
        (fderiv ℝ G (s, 0))) := by
    intro u v huv
    have h1 := congrArg Prod.fst huv
    have h2 := congrArg Prod.snd huv
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst'] at h1 h2
    exact hGi (Prod.ext h2 h1)
  obtain ⟨e1, htw⟩ := deriv_chart_and_twistDet_ne_zero hev' hS hSi (by norm_num) one_ne_zero
  refine ⟨htw, ?_⟩
  have h0 : deriv (fun s' => e (p (g i (s', 0)))) s 0 =
      1 / 4 * (fderiv ℝ G (s, 0) (1, 0)).2 := by
    rw [e1]
    simp
  have h1 : deriv (fun s' => e (p (g i (s', 0)))) s 1 = (fderiv ℝ G (s, 0) (1, 0)).1 := by
    rw [e1]
    simp
  rw [h0, h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith

/-- **A band germ along the two strips of the standard crossing is regular.**  Let `g` be a band
germ and `Q` a subset of the surface such that near every parameter of a core whose shadow lies
in `Q` the germ is the over strip or the under strip of the standard crossing in the fibre chart
`ψ`, composed with a map `G` of the plane which at this parameter has injective derivative and
whose velocity along the centre line has slope less than `4`.  Then `g` is regular over `Q`:
the shadows of two cores along the same strip meet only where the cores meet, and the shadows of
a core along the over strip and of a core along the under strip cross transversally. -/
theorem isRegularGermOver_of_strips {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {N : ℕ} {g : Fin N → ℝ × ℝ → M} (hg : IsBandGerm I g)
    {Q : Set F}
    (hloc : ∀ x σ, p (g x (σ, 0)) ∈ Q →
      ∃ (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (G : ℝ × ℝ → ℝ × ℝ),
        (S = overStrip ∨ S = underStrip) ∧
        (∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), g x r = ψ (S (G r))) ∧
        DifferentiableAt ℝ G (σ, 0) ∧ Function.Injective (fderiv ℝ G (σ, 0)) ∧
        |(fderiv ℝ G (σ, 0) (1, 0)).2| < 4 * |(fderiv ℝ G (σ, 0) (1, 0)).1|) :
    IsRegularGermOver o p g Q := by
  -- every parameter over `Q` is of one of two kinds
  have hkind : ∀ x σ, p (g x (σ, 0)) ∈ Q →
      (∃ q : ℝ × ℝ, g x (σ, 0) = ψ (overStrip q) ∧ twistDet p e g x σ ≠ 0 ∧
        |deriv (fun s' => e (p (g x (s', 0)))) σ 1| <
          |deriv (fun s' => e (p (g x (s', 0)))) σ 0|) ∨
      ∃ q : ℝ × ℝ, g x (σ, 0) = ψ (underStrip q) ∧ twistDet p e g x σ ≠ 0 ∧
        |deriv (fun s' => e (p (g x (s', 0)))) σ 0| <
          |deriv (fun s' => e (p (g x (s', 0)))) σ 1| := by
    intro x σ hx
    obtain ⟨S, G, rfl | rfl, hev, hG, hGi, hcone⟩ := hloc x σ hx
    · obtain ⟨htw, hlt⟩ := twistDet_ne_zero_and_abs_lt_of_overStrip hψ hev hG hGi hcone
      exact Or.inl ⟨_, hev.self_of_nhds, htw, hlt⟩
    · obtain ⟨htw, hlt⟩ := twistDet_ne_zero_and_abs_lt_of_underStrip hψ hev hG hGi hcone
      exact Or.inr ⟨_, hev.self_of_nhds, htw, hlt⟩
  have hsrc : ∀ x σ, p (g x (σ, 0)) ∈ Q → p (g x (σ, 0)) ∈ e.source := by
    intro x σ hx
    rcases hkind x σ hx with ⟨q, hq, -, -⟩ | ⟨q, hq, -, -⟩ <;>
      · rw [hq]
        exact hψ.proj_mem_source _
  classical
  refine isRegularGermOver_of_kinds hψ hg hsrc (fun x σ => decide
    (∃ q : ℝ × ℝ, g x (σ, 0) = ψ (overStrip q) ∧ twistDet p e g x σ ≠ 0 ∧
      |deriv (fun s' => e (p (g x (s', 0)))) σ 1| <
        |deriv (fun s' => e (p (g x (s', 0)))) σ 0|)) ?_ ?_ ?_
  · intro x σ hx
    rcases hkind x σ hx with ⟨q, -, htw, -⟩ | ⟨q, -, htw, -⟩ <;> exact htw
  · intro x y σ σ' hx hxy hτ
    have hy := hx
    rw [hxy] at hy
    simp only [decide_eq_decide] at hτ
    by_cases hO : ∃ q : ℝ × ℝ, g x (σ, 0) = ψ (overStrip q) ∧ twistDet p e g x σ ≠ 0 ∧
      |deriv (fun s' => e (p (g x (s', 0)))) σ 1| <
        |deriv (fun s' => e (p (g x (s', 0)))) σ 0|
    · obtain ⟨q', hq', -, -⟩ := hτ.1 hO
      obtain ⟨q, hq, -, -⟩ := hO
      rw [hq, hq'] at hxy ⊢
      obtain ⟨h0, h1⟩ := hψ.apply_eq_of_proj_eq hxy
      rw [overStrip_apply_zero, overStrip_apply_zero] at h0
      rw [overStrip_apply_one, overStrip_apply_one] at h1
      have hqq : q = q' := Prod.ext h0 (by linarith)
      rw [hqq]
    · obtain ⟨q, hq, -, -⟩ := (hkind x σ hx).resolve_left hO
      obtain ⟨q', hq', -, -⟩ := (hkind y σ' hy).resolve_left fun hO' => hO (hτ.2 hO')
      rw [hq, hq'] at hxy ⊢
      obtain ⟨h0, h1⟩ := hψ.apply_eq_of_proj_eq hxy
      rw [underStrip_apply_zero, underStrip_apply_zero] at h0
      rw [underStrip_apply_one, underStrip_apply_one] at h1
      have hqq : q = q' := Prod.ext h1 (by linarith)
      rw [hqq]
  · intro x y σ σ' hx hxy hτ
    have hy := hx
    rw [hxy] at hy
    simp only [ne_eq, decide_eq_decide] at hτ
    by_cases hO : ∃ q : ℝ × ℝ, g x (σ, 0) = ψ (overStrip q) ∧ twistDet p e g x σ ≠ 0 ∧
      |deriv (fun s' => e (p (g x (s', 0)))) σ 1| <
        |deriv (fun s' => e (p (g x (s', 0)))) σ 0|
    · obtain ⟨q', -, -, hlt'⟩ := (hkind y σ' hy).resolve_left fun hO' =>
        hτ ⟨fun _ => hO', fun _ => hO⟩
      obtain ⟨q, -, -, hlt⟩ := hO
      exact linearIndependent_of_cones hlt hlt'
    · obtain ⟨q, -, -, hlt⟩ := (hkind x σ hx).resolve_left hO
      have hO' : ∃ q : ℝ × ℝ, g y (σ', 0) = ψ (overStrip q) ∧ twistDet p e g y σ' ≠ 0 ∧
          |deriv (fun s' => e (p (g y (s', 0)))) σ' 1| <
            |deriv (fun s' => e (p (g y (s', 0)))) σ' 0| := by
        by_contra hO'
        exact hτ ⟨fun h1 => absurd h1 hO, fun h1 => absurd h1 hO'⟩
      obtain ⟨q', -, -, hlt'⟩ := hO'
      exact LinearIndependent.pair_symm_iff.1 (linearIndependent_of_cones hlt' hlt)

end Plane

section Crossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}

/-! ### The thin germs of a standard crossing -/

/-- **The thin germs of a standard crossing are regular over the square, for all small
widths.**  Let a parametrised relative framed link with collars of size `δ₀`, whose zone lies
off the closed square of half side `14/5` of a fibre chart, be in standard position over the
open square of half side `27/10`: two of its strands are the over strip and the under strip of
the standard crossing, at full width, and every point of a centre line over the square lies on
one of them.  Then for `0 < δ ≤ δ₀` and all small widths `w` the thin germ of sizes `δ` and `w`
is regular over the open square of half side `53/20`. -/
theorem isRegularGermOver_thinGerm_of_crossing [T2Space W] [T2Space F]
    (hps : IsSectioned I (𝓡∂ 2) p s) (hψ : IsFibreChart o p e ψ) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    {δ₀ : ℝ} (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ₀ a)
    (hzone : Disjoint (zone χ δ₀) (e.symm '' {v | |v 0| ≤ 14 / 5 ∧ |v 1| ≤ 14 / 5}))
    {x₁ x₂ : Fin (n + m)} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ window (relPer n m) x₁ ∧
        relGerm b a x₁ (t₁ + c₁ * x, e₁ * r) = ψ (overStrip (x, r)))
    (hunder : ∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * x ∈ window (relPer n m) x₂ ∧
        relGerm b a x₂ (t₂ + c₂ * x, e₂ * r) = ψ (underStrip (x, r)))
    (hcore : ∀ x, ∀ σ ∈ window (relPer n m) x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < 27 / 10 →
      |q 1| < 27 / 10 → relGerm b a x (σ, 0) = ψ q →
      (∃ t : ℝ, |t| ≤ 14 / 5 ∧ SameParam (relPer n m) x x₁ σ (t₁ + c₁ * t) ∧
          q = overStrip (t, 0)) ∨
        ∃ t : ℝ, |t| ≤ 14 / 5 ∧ SameParam (relPer n m) x x₂ σ (t₂ + c₂ * t) ∧
          q = underStrip (t, 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w ∈ Ioc 0 w₀, w ≤ δ / 4 →
      IsRegularGermOver o p (thinGerm δ w b a)
        (e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20}) := by
  obtain ⟨w₀, hw₀, hloc⟩ := exists_forall_strip_thinGerm_of_crossing hps hψ h hcol hzone hc₁ hc₂
    he₁ he₂ hover hunder hcore hδ hδ₀
  exact ⟨w₀, hw₀, fun w hw hwδ => isRegularGermOver_of_strips hψ
    (isBandGerm_thinGerm h hδ (hδ₀.trans_lt hcol.2.1) hw.1 hwδ) (hloc w hw hwδ)⟩

end Crossing

end Skein.RelFibred
