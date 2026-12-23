import Canon.Other.Proofs.Knot.Diagram.Plane
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Origin
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.SwitchLayout
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# A layout seen along nearby directions

When the direction of projection is changed a little, the crossings of the pairs of a layout
persist and move continuously, and the heights of a set of pairs still separate the double points
and switch no others.

## Main results

* `Canon.Link.SwitchLayout.exists_crossing`: the crossings persist.
* `Canon.Link.SwitchLayout.eventually_separates`: the heights keep their properties.
* `Canon.Link.SwitchLayout.eventually_eq_or_immersed`: heights change only where the shadow is
  immersed.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon.Link.SwitchLayout

open GeneralPosition (tilt shearLink)

variable {L : Link} {d : ℕ}

/-- Along the vertical a tilted point is its shadow. -/
theorem tilt_zero_curve (c : Fin L.numComponents) (t : ℝ) : tilt 0
    (L.curve c t) = L.shadow c t := by
  simp [tilt, Link.shadow]

/-- Along the vertical a tilted velocity is that of the shadow. -/
theorem tilt_zero_deriv (c : Fin L.numComponents) (t : ℝ) :
    tilt 0 (deriv (L.curve c) t) = deriv (L.shadow c) t := by
  rw [← GeneralPosition.deriv_shadow_shearLink,
    funext fun s => (GeneralPosition.shadow_shearLink L 0 c s).trans (tilt_zero_curve c s)]

/-- Tilted points depend continuously on direction and parameter. -/
@[fun_prop]
theorem continuous_tilt_curve (c : Fin L.numComponents) :
    Continuous fun z : (ℝ × ℝ) × ℝ => tilt z.1 (L.curve c z.2) := by
  have h := (L.smooth c).continuous
  simp only [tilt]
  fun_prop

/-- Tilted velocities depend continuously on direction and parameter. -/
@[fun_prop]
theorem continuous_tilt_deriv (c : Fin L.numComponents) :
    Continuous fun z : (ℝ × ℝ) × ℝ => tilt z.1 (deriv (L.curve c) z.2) := by
  have h := (L.smooth c).continuous_deriv (by simp)
  simp only [tilt]
  fun_prop

/-- Points with one tilted image and one height are one point of the link. -/
private theorem sameParam_of_tilt_eq {w : ℝ × ℝ} {p q : Fin L.numComponents × ℝ}
    (h : tilt w (L.curve p.1 p.2) = tilt w (L.curve q.1 q.2))
    (hz : L.curve p.1 p.2 2 = L.curve q.1 q.2 2) : SameParam p q := by
  simp only [tilt, Prod.ext_iff, hz, add_left_inj] at h
  exact L.eq_imp _ _ _ _ (by ext j; fin_cases j <;> simp [h.1, h.2, hz])

/-- A property of periodic pairs of parameters that holds near each pair holds of all. -/
private theorem eventually_forall_times {X : Type*} [TopologicalSpace X] {x₀ : X}
    {Q : X → ℝ → ℝ → Prop} (hQ : ∀ x s t, Q x (Int.fract s) (Int.fract t) → Q x s t)
    (h : ∀ s t, ∀ᶠ z in 𝓝 (x₀, (s, t)), Q z.1 z.2.1 z.2.2) :
    ∀ᶠ x in 𝓝 x₀, ∀ s t, Q x s t := by
  have := (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually (x₀ := x₀)
    (P := fun x (y : ℝ × ℝ) => Q x y.1 y.2)
    (K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) fun y _ => h y.1 y.2
  filter_upwards [this] with x hx s t
  exact hQ x s t (hx (Int.fract s, Int.fract t)
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

variable (P : L.SwitchLayout d)

/-- The crossings of the pairs persist, move continuously and are locally the only ones. -/
theorem exists_crossing (i : Fin d) (b : Bool) :
    ∃ σ : ℝ × ℝ → ℝ × ℝ, σ 0 = (P.upperTime i b, P.lowerTime i b) ∧ ContinuousAt σ 0 ∧
      (∀ᶠ w in 𝓝 0,
        tilt w (L.curve (P.upper i) (σ w).1) = tilt w (L.curve (P.lower i) (σ w).2)) ∧
      ∃ N ∈ 𝓝 (P.upperTime i b, P.lowerTime i b), ∀ᶠ w in 𝓝 0, ∀ z ∈ N,
        tilt w (L.curve (P.upper i) z.1) = tilt w (L.curve (P.lower i) z.2) → z = σ w := by
  set a := P.upper i
  set c := P.lower i
  set z₀ : ℝ × ℝ := (P.upperTime i b, P.lowerTime i b)
  set u := deriv (L.shadow a) z₀.1
  set v := deriv (L.shadow c) z₀.2
  have hcross : planeCross u v ≠ 0 := fun h => by
    have hne := (P.cross_mul_cross_neg i).ne
    cases b
    · exact hne (by rw [show planeCross (deriv (L.shadow (P.upper i)) (P.upperTime i false))
        (deriv (L.shadow (P.lower i)) (P.lowerTime i false)) = 0 from h, zero_mul])
    · exact hne (by rw [show planeCross (deriv (L.shadow (P.upper i)) (P.upperTime i true))
        (deriv (L.shadow (P.lower i)) (P.lowerTime i true)) = 0 from h, mul_zero])
  set f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
    fun x => tilt x.1 (L.curve a x.2.1) - tilt x.1 (L.curve c x.2.2) with hf
  have hcd : ContDiff ℝ ∞ f := by
    have ha := contDiff_euclidean.1 (L.smooth a)
    have hc := contDiff_euclidean.1 (L.smooth c)
    simp only [hf, tilt]
    fun_prop
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v with hA
  have hA' : HasFDerivAt (fun z => f (0, z)) A z₀ := by
    simp only [hf, tilt_zero_curve]
    exact ((L.hasDerivAt_shadow a z₀.1).hasFDerivAt.comp z₀ hasFDerivAt_fst).sub
      ((L.hasDerivAt_shadow c z₀.2).hasFDerivAt.comp z₀ hasFDerivAt_snd) |>.congr_fderiv
        (by ext <;> simp [hA, u, v])
  have hinv : (fderiv ℝ f (0, z₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)).IsInvertible := by
    rw [← ((hcd.differentiable (by simp) (0, z₀)).hasFDerivAt.comp z₀
      (hasFDerivAt_prodMk_right (0 : ℝ × ℝ) z₀)).unique hA' |>.symm]
    refine ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap
      ((injective_iff_map_eq_zero _).2 fun z hz => ?_)).toContinuousLinearEquiv, by ext <;> rfl⟩
    simp [hA, Prod.ext_iff, sub_eq_zero] at hz
    have h1 : z.1 * planeCross u v = 0 := by
      simp only [planeCross]; linear_combination v.2 * hz.1 - v.1 * hz.2
    have h2 : z.2 * planeCross u v = 0 := by
      simp only [planeCross]; linear_combination u.2 * hz.1 - u.1 * hz.2
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_right hcross)
      ((mul_eq_zero.1 h2).resolve_right hcross)
  have hd : ContDiffAt ℝ ∞ f (0, z₀) := hcd.contDiffAt
  have pn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h0 : f (0, z₀) = 0 := by
    simp [hf, tilt_zero_curve, z₀, a, c, P.shadow_eq i b]
  refine ⟨hd.implicitFunction pn hinv, hd.implicitFunction_apply_self pn hinv,
    (hd.hasStrictFDerivAt_implicitFunction pn hinv).continuousAt, ?_, ?_⟩
  · filter_upwards [hd.eventually_apply_implicitFunction pn hinv] with w hw
    exact sub_eq_zero.1 (hw.trans h0)
  · have h := hd.eventually_apply_eq_iff_implicitFunction pn hinv
    rw [nhds_prod_eq, eventually_prod_iff] at h
    obtain ⟨pw, hpw, pz, hpz, h⟩ := h
    refine ⟨{z | pz z}, hpz, ?_⟩
    filter_upwards [hpw] with w hw z hz he
    exact ((h hw hz).1 ((sub_eq_zero.2 he).trans h0.symm)).symm

/-- Seen along a nearby direction, the heights of a set separate the double points, and a double
point that they switch lies near a crossing of a pair outside the set. -/
theorem eventually_separates (S : Finset (Fin d)) {N : Fin d → Bool → Set (ℝ × ℝ)}
    (hN : ∀ i b, N i b ∈ 𝓝 (P.upperTime i b, P.lowerTime i b)) :
    ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), ∀ p q : Fin L.numComponents × ℝ,
      tilt w (L.curve p.1 p.2) = tilt w (L.curve q.1 q.2) → ¬SameParam p q →
        P.height S p.1 p.2 ≠ P.height S q.1 q.2 ∧
        (L.curve p.1 p.2 2 < L.curve q.1 q.2 2 → P.height S q.1 q.2 < P.height S p.1 p.2 →
          ∃ i ∉ S, ∃ b, p.1 = P.lower i ∧ q.1 = P.upper i ∧
            ∃ k l : ℤ, (q.2 + k, p.2 + l) ∈ N i b) := by
  let Q : Fin L.numComponents → Fin L.numComponents → ℝ × ℝ → ℝ → ℝ → Prop := fun a c w s t =>
    tilt w (L.curve a s) = tilt w (L.curve c t) → ¬SameParam (a, s) (c, t) →
      P.height S a s ≠ P.height S c t ∧
      (L.curve a s 2 < L.curve c t 2 → P.height S c t < P.height S a s →
        ∃ i ∉ S, ∃ b, a = P.lower i ∧ c = P.upper i ∧ ∃ k l : ℤ, (t + k, s + l) ∈ N i b)
  suffices ∀ a c, ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), ∀ s t, Q a c w s t by
    filter_upwards [eventually_all.2 fun a => eventually_all.2 (this a)] with w hw
    exact fun p q => hw p.1 q.1 p.2 q.2
  intro a c
  refine eventually_forall_times (fun w s t h he hne => ?_) fun s t => ?_
  · have hs : ∀ e : Fin L.numComponents, ∀ x : ℝ, L.curve e x = L.curve e (Int.fract x) ∧
        P.height S e x = P.height S e (Int.fract x) := fun e x => by
      constructor
      · conv_lhs => rw [← Int.fract_add_floor x, L.curve_add_int]
      · exact ((P.periodic_height S e).sub_int_mul_eq (x := x) ⌊x⌋).symm.trans
          (by rw [mul_one]; rfl)
    simp only [hs a s, hs c t] at he ⊢
    obtain ⟨h₁, h₂⟩ := h he fun h' => hne ⟨h'.1, by
      obtain ⟨k, hk⟩ := h'.2
      exact ⟨k + ⌊t⌋ - ⌊s⌋, by
        simp only at hk ⊢; rw [Int.fract, Int.fract] at hk; push_cast; linarith⟩⟩
    refine ⟨h₁, fun hz hh => ?_⟩
    obtain ⟨i, hi, b, ha, hc, k, l, hkl⟩ := h₂ hz hh
    exact ⟨i, hi, b, ha, hc, k - ⌊t⌋, l - ⌊s⌋, by
      convert hkl using 2 <;> simp [← Int.self_sub_floor] <;> ring⟩
  -- near one pair of parameters
  have cs : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ => z.2.1) (0, (s, t)) := by fun_prop
  have ct : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ => z.2.2) (0, (s, t)) := by fun_prop
  have cz : ∀ e : Fin L.numComponents, Continuous fun x => L.curve e x 2 := fun e =>
    ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).comp (L.smooth e).continuous
  have ch : ∀ e, Continuous (P.height S e) := fun e => (P.contDiff_height S e).continuous
  by_cases he : L.shadow a s = L.shadow c t
  swap
  · have hc : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ =>
        tilt z.1 (L.curve a z.2.1) - tilt z.1 (L.curve c z.2.2) :=
      ((continuous_tilt_curve a).comp (f := fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.1))
        (by fun_prop)).sub
      ((continuous_tilt_curve c).comp (f := fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.2))
        (by fun_prop))
    filter_upwards [hc.continuousAt.eventually_ne (y := 0) (x := (0, (s, t)))
      (by simpa [tilt_zero_curve, sub_eq_zero] using he)] with z hz h
    exact absurd (sub_eq_zero.2 h) hz
  by_cases hsame : SameParam (a, s) (c, t)
  · obtain ⟨rfl, k, rfl⟩ : a = c ∧ ∃ k : ℤ, t = s + k := hsame
    have hk : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ => z.2.2 - k) (0, (s, s + k)) := by fun_prop
    have hk' : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => z.2.2 - k) (𝓝 (0, (s, s + k))) (𝓝 s) := by
      simpa using hk.tendsto
    rcases P.height_eq_or_immersed S a s with hh | hh
    · filter_upwards [cs.tendsto.eventually hh, hk'.eventually hh] with z h₁ h₂ h hne
      have h₂' : P.height S a z.2.2 = L.curve a z.2.2 2 := by
        rw [← L.curve_add_int a (z.2.2 - k) k] at *
        simp only [sub_add_cancel] at *
        rw [← h₂, ← (P.periodic_height S a).sub_int_mul_eq (x := z.2.2) k, mul_one]
      refine ⟨fun e => hne (sameParam_of_tilt_eq h (h₁.symm.trans (e.trans h₂'))),
        fun h₃ h₄ => absurd h₄ ?_⟩
      rw [h₁, h₂']
      exact h₃.asymm
    · have key : ∀ π : ℝ × ℝ →L[ℝ] ℝ, π (deriv (L.shadow a) s) ≠ 0 →
          ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ), (s, s + k)), Q a a z.1 z.2.1 z.2.2 := by
        intro π hπ
        have h := (π.continuous.comp (continuous_tilt_deriv a)).continuousAt.eventually_ne
          (y := 0) (x := ((0 : ℝ × ℝ), s)) (by simpa [tilt_zero_deriv] using hπ)
        rw [nhds_prod_eq, eventually_prod_iff] at h
        obtain ⟨pw, hpw, pu, hpu, h⟩ := h
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpu
        filter_upwards [(continuous_fst.tendsto _).eventually hpw,
          cs.tendsto.eventually (Metric.ball_mem_nhds s hδ),
          hk'.eventually (Metric.ball_mem_nhds s hδ)] with z hw h₁ h₂ he' hne
        exfalso
        let g : ℝ → ℝ := fun x => π (tilt z.1 (L.curve a x))
        have hg : ∀ x, HasDerivAt g (π (tilt z.1 (deriv (L.curve a) x))) x := fun x => by
          have := π.hasFDerivAt.comp_hasDerivAt x ((shearLink L z.1).hasDerivAt_shadow a x)
          rwa [GeneralPosition.deriv_shadow_shearLink,
            funext (GeneralPosition.shadow_shearLink L z.1 a)] at this
        have hg' : g z.2.1 = g (z.2.2 - k) := by
          simp only [g, he']
          rw [← L.curve_add_int a (z.2.2 - k) k, sub_add_cancel]
        have hord : ∀ {x y : ℝ}, x ∈ Metric.ball s δ → y ∈ Metric.ball s δ → g x = g y →
            ¬x < y := fun {x y} hx hy hxy hlt => by
          obtain ⟨m, hm, hm'⟩ := exists_hasDerivAt_eq_zero hlt
            (fun m _ => (hg m).continuousAt.continuousWithinAt) hxy fun m _ => hg m
          rw [Real.ball_eq_Ioo] at hx hy
          exact h hw (hball m (by rw [Real.ball_eq_Ioo]; exact
            ⟨hx.1.trans hm.1, hm.2.trans hy.2⟩)) hm'
        refine hne ⟨rfl, k, ?_⟩
        have := le_antisymm (not_lt.1 (hord h₂ h₁ hg'.symm)) (not_lt.1 (hord h₁ h₂ hg'))
        simp only; linarith
      by_cases h1 : (deriv (L.shadow a) s).1 = 0
      · exact key (ContinuousLinearMap.snd ℝ ℝ ℝ) fun h2 => hh (Prod.ext h1 h2)
      · exact key (ContinuousLinearMap.fst ℝ ℝ ℝ) h1
  -- two different points over one
  have hne := fun e => hsame (P.height_ne S (a, s) (c, t) he e)
  have hz : L.curve a s 2 ≠ L.curve c t 2 := fun e => hsame (sameParam_of_tilt_eq (w := 0)
    (p := (a, s)) (q := (c, t)) (by simpa [tilt_zero_curve] using he) e)
  have h₁ := ((ch a).continuousAt.comp cs).sub ((ch c).continuousAt.comp ct)
  suffices ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (0, (s, t)),
      L.curve a z.2.1 2 < L.curve c z.2.2 2 → P.height S c z.2.2 < P.height S a z.2.1 →
        ∃ i ∉ S, ∃ b, a = P.lower i ∧ c = P.upper i ∧
          ∃ k l : ℤ, (z.2.2 + k, z.2.1 + l) ∈ N i b by
    filter_upwards [h₁.eventually_ne (y := 0) (sub_ne_zero.2 hne), this] with z hz₁ hz₂ _ _
    exact ⟨sub_ne_zero.1 hz₁, hz₂⟩
  rcases lt_or_gt_of_ne hz with hlt | hlt
  · rcases lt_or_gt_of_ne hne with hh | hh
    · filter_upwards [((ch a).continuousAt.comp cs).eventually_lt ((ch c).continuousAt.comp ct) hh]
        with z hz' _ h₂
      exact absurd h₂ hz'.asymm
    · obtain ⟨i, hi, b, ⟨ha, k, hk⟩, hc, l, hl⟩ := P.flipped S (a, s) (c, t) he hlt hh
      have : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.2.2 - l, z.2.1 - k))
          (𝓝 (0, (s, t))) (𝓝 (P.upperTime i b, P.lowerTime i b)) := by
        have h := ((ct.sub continuousAt_const (g := fun _ => (l : ℝ))).prodMk
          (cs.sub continuousAt_const (g := fun _ => (k : ℝ)))).tendsto
        simpa [show t = P.upperTime i b + l from hl, show s = P.lowerTime i b + k from hk] using h
      filter_upwards [this (hN i b)] with z hz' _ _
      exact ⟨i, hi, b, ha, hc, -l, -k, by simpa [sub_eq_add_neg] using mem_preimage.1 hz'⟩
  · filter_upwards [((cz c).continuousAt.comp ct).eventually_lt ((cz a).continuousAt.comp cs) hlt]
      with z hz' h₁ _
    exact absurd h₁ hz'.asymm

/-- Seen along a nearby direction, heights change only where the shadow is immersed. -/
theorem eventually_eq_or_immersed (S : Finset (Fin d)) :
    ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), ∀ c t, (∀ᶠ u in 𝓝 t, P.height S c u = L.curve c u 2) ∨
      tilt w (deriv (L.curve c) t) ≠ 0 := by
  refine eventually_all.2 fun c => ?_
  have h : ∀ t, ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ), t), (∀ᶠ u in 𝓝 z.2, P.height S c u = L.curve c u 2) ∨
      tilt z.1 (deriv (L.curve c) z.2) ≠ 0 := fun t => by
    rcases P.height_eq_or_immersed S c t with hh | hh
    · exact ((continuous_snd.tendsto _).eventually hh.eventually_nhds).mono fun z => Or.inl
    · exact ((continuous_tilt_deriv c).continuousAt.eventually_ne (y := 0)
        (by simpa [tilt_zero_deriv] using hh)).mono fun z => Or.inr
  filter_upwards [(isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (P := fun w t => (∀ᶠ u in 𝓝 t, P.height S c u = L.curve c u 2) ∨
      tilt w (deriv (L.curve c) t) ≠ 0) fun t _ => h t] with w hw t
  rcases hw (Int.fract t) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ with hh | hh
  · left
    have hsub : Tendsto (fun u : ℝ => u - ⌊t⌋) (𝓝 t) (𝓝 (Int.fract t)) :=
      (continuous_sub_right _).tendsto t
    filter_upwards [hsub.eventually hh] with u hu
    rw [← (P.periodic_height S c).sub_int_mul_eq (x := u) ⌊t⌋, mul_one, hu,
      ← L.curve_add_int c (u - ⌊t⌋) ⌊t⌋, sub_add_cancel]
  · right
    rwa [← GeneralPosition.deriv_shadow_shearLink,
      ← (shearLink L w).deriv_shadow_add_int c t (-⌊t⌋), GeneralPosition.deriv_shadow_shearLink,
      Int.cast_neg, ← sub_eq_add_neg]

end Canon.Link.SwitchLayout

end
