/-
The signed length of an arc between horocycles is unique.
-/
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinateLink
import Canon.Lemmas.Teichmuller.Penner.CuspLift
import Canon.Lemmas.Teichmuller.StandardFace

/-!
# Uniqueness of the signed length

At a point of decorated Teichmüller space of a punctured surface a set has at most one signed
length: another parametrisation of the arc, another projection carrying the metric and other
coordinates at the cusps give the same two horocycles and the same geodesic.

* `Teichmuller.IsCuspCoordinate.exists_of_isometry`: coordinates are carried by isometries.
* `Teichmuller.IsCuspChart.heights_eq`: one cusp, one function of height.
* `Teichmuller.DecoratedSpace.HasSignedLength.unique`: the signed length is unique.
-/

open UpperHalfPlane Topology MeasureTheory Set Filter
open scoped MatrixGroups

namespace Teichmuller

/-- The reflection in the imaginary axis and the conjugate of a Möbius map by it. -/
theorem mirror_smul (g : SL(2, ℝ)) (z : ℍ) : mirror (g • z) = mirrorConj g • mirror z := by
  have h : ∀ u : ℍ, (mirror u : ℂ) = -(starRingEnd ℂ) (u : ℂ) := fun u =>
    Complex.ext (by simp [mirror]) (by simp [mirror])
  exact UpperHalfPlane.ext ((h _).trans (mirrorConj_smul_coe g (h z)).symm)

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {Δ : Subgroup SL(2, ℝ)}
  {p : ℍ → S} {ι : S → Sbar} {g n : ℕ}

/-- An isometry over a homeomorphism isotopic to the identity carries a cusp coordinate of one
projection to a cusp coordinate of the other at the same puncture, and keeps the heights. -/
theorem IsCuspCoordinate.exists_of_isometry {p' : ℍ → S} (hι : Surface.IsPuncturedSurface ι g n)
    {h : S ≃ₜ S} (hh : h.IsotopicB (Homeomorph.refl S)) {f : ℍ → ℍ} (hf : Isometry f)
    (hfp : ∀ z, p (f z) = h (p' z)) {q : Puncture ι} {c' : SL(2, ℝ)}
    (hc : IsCuspCoordinate ι p' q c') :
    ∃ c : SL(2, ℝ), IsCuspCoordinate ι p q c ∧ ∀ u, (c⁻¹ • f u).im = (c'⁻¹ • u).im := by
  obtain ⟨htend, hper, hmin⟩ := hc
  have hkey : ∀ (c : SL(2, ℝ)) (σ : ℍ → ℍ) (e : ℝ), (e = 1 ∨ e = -1) →
      (∀ w, σ (σ w) = w) → (∀ w, (σ w).im = w.im) → (∀ (t : ℝ) w, σ (t +ᵥ w) = (e * t) +ᵥ σ w) →
      (∀ w, c • w = f (c' • σ w)) →
      IsCuspCoordinate ι p q c ∧ ∀ u, (c⁻¹ • f u).im = (c'⁻¹ • u).im := by
    intro c σ e he hσσ hσim hσt hcw
    refine ⟨⟨?_, fun z => ?_, fun t ht => ?_⟩, fun u => ?_⟩
    · simp only [hcw, hfp]
      refine tendsto_def.2 fun N hN => ?_
      obtain ⟨V, hV, hVN⟩ := exists_nhds_of_isotopicB hι hh q.2 hN
      obtain ⟨A, hA⟩ := (atImInfty_mem _).1 (htend hV)
      exact (atImInfty_mem _).2 ⟨A, fun w hw => hVN _ (hA (σ w) (by rwa [hσim]))⟩
    · rw [hcw, hcw, hfp, hfp, hσt, mul_one]
      rcases he with rfl | rfl
      · rw [hper]
      · rw [← hper ((-1 : ℝ) +ᵥ σ z), vadd_vadd, add_neg_cancel, zero_vadd]
    · obtain ⟨w, hw⟩ := hmin t ht
      rcases he with rfl | rfl
      · refine ⟨σ w, ?_⟩
        rwa [hcw, hcw, hfp, hfp, hσt, one_mul, hσσ, ne_eq, h.injective.eq_iff]
      · refine ⟨σ (t +ᵥ w), ?_⟩
        rw [hcw, hcw, hfp, hfp, hσt, hσσ, vadd_vadd, neg_one_mul, neg_add_cancel, zero_vadd,
          ne_eq, h.injective.eq_iff]
        exact fun h' => hw h'.symm
    · have : c⁻¹ • f u = σ (c'⁻¹ • u) := by rw [inv_smul_eq_iff, hcw, hσσ, smul_inv_smul]
      rw [this, hσim]
  obtain ⟨M, hM | hM⟩ := exists_eq_smul_or_smul_mirror hf
  · exact ⟨M * c', hkey _ id 1 (Or.inl rfl) (fun _ => rfl) (fun _ => rfl)
      (fun t w => by simp) fun w => by rw [hM, mul_smul]; rfl⟩
  · exact ⟨M * mirrorConj c', hkey _ mirror (-1) (Or.inr rfl) mirror_mirror mirror_im
      (fun t w => by rw [mirror_vadd, neg_one_mul])
      fun w => by rw [hM, mirror_smul, mirror_mirror, mul_smul]⟩

/-- Charts in whose horoballs one map rises to infinity are at one point and have one height. -/
theorem IsCuspChart.heights_eq [T2Space Sbar] {q : ℍ → Sbar} {v v' : Sbar} {c c' : SL(2, ℝ)}
    (hc : IsCuspChart Δ q v c) (hc' : IsCuspChart Δ q v' c') (hv : ∀ u, q u ≠ v)
    (hfib : ∀ u u', q u = q u' → ∃ γ ∈ Δ, γ • u = u') (hinv : ∀ γ ∈ Δ, ∀ u, q (γ • u) = q u)
    {T : Type*} {l : Filter T} [l.NeBot] {β : T → ℍ}
    (hβ : Tendsto (fun t => c⁻¹ • β t) l atImInfty)
    (hβ' : Tendsto (fun t => c'⁻¹ • β t) l atImInfty) :
    v = v' ∧ ∀ u : ℍ, (c'⁻¹ • u).im = (c⁻¹ • u).im := by
  have h1 : Tendsto (fun t => q (β t)) l (𝓝 v) := by
    simpa [Function.comp_def] using hc.tendsto_atImInfty.comp hβ
  have h2 : Tendsto (fun t => q (β t)) l (𝓝 v') := by
    simpa [Function.comp_def] using hc'.tendsto_atImInfty.comp hβ'
  obtain rfl := tendsto_nhds_unique h1 h2
  refine ⟨rfl, ?_⟩
  obtain ⟨γ, hγ, b, hb⟩ := hc.exists_eq_smul_trans hc' hv hfib hinv
  have him : ∀ u : ℍ, (c'⁻¹ • u).im = ((γ * c)⁻¹ • u).im := fun u => by
    have e : c'⁻¹ • u = trans (-b) • (γ * c)⁻¹ • u := by
      rw [inv_smul_eq_iff, hb, ← mul_smul (trans b), ← trans_add, add_neg_cancel, trans_zero,
        one_smul, ← mul_smul γ c, smul_inv_smul]
    rw [e, trans_smul_im]
  obtain ⟨Y₀, -, heq⟩ := hc.cuspHoroball_mul_eq
  have hev : ∀ {d : SL(2, ℝ)}, Tendsto (fun t => d⁻¹ • β t) l atImInfty →
      ∀ᶠ t in l, Y₀ < (d⁻¹ • β t).im := fun hd =>
    hd.eventually (atImInfty_basis.eventually_iff.2 ⟨Y₀ + 1, trivial, fun w hw =>
      (lt_add_one Y₀).trans_le hw⟩)
  obtain ⟨t, ht, ht'⟩ := ((hev hβ).and (hev hβ')).exists
  rw [him] at ht'
  have hall := heq γ hγ 1 Δ.one_mem ⟨β t, ht', by rw [one_mul]; exact ht⟩
  intro u
  rw [him]
  refine eq_of_forall_lt_iff fun Y => ?_
  have h := Set.ext_iff.1 (hall Y) u
  rw [one_mul] at h
  exact h

/-- In two coordinates a geodesic that joins their cusps crosses the horocycles of two given
heights at a determined distance. -/
theorem geodesic_crossing_unique {c₀ c₁ : SL(2, ℝ)} {H₀ H₁ : ℝ} {γ γ' : ℝ → ℍ} {δ δ' : ℝ}
    (hγ : Isometry γ) (hγ' : Isometry γ')
    (h₀ : Tendsto (fun t => c₀⁻¹ • γ t) atBot atImInfty)
    (h₁ : Tendsto (fun t => c₁⁻¹ • γ t) atTop atImInfty)
    (h₀' : Tendsto (fun t => c₀⁻¹ • γ' t) atBot atImInfty)
    (h₁' : Tendsto (fun t => c₁⁻¹ • γ' t) atTop atImInfty)
    (e₀ : (c₀⁻¹ • γ 0).im = H₀) (e₁ : (c₁⁻¹ • γ δ).im = H₁)
    (e₀' : (c₀⁻¹ • γ' 0).im = H₀) (e₁' : (c₁⁻¹ • γ' δ').im = H₁) : δ = δ' := by
  have key : ∀ (η : ℝ → ℍ) (d : ℝ), Isometry η →
      Tendsto (fun t => c₀⁻¹ • η t) atBot atImInfty →
      Tendsto (fun t => c₁⁻¹ • η t) atTop atImInfty →
      (c₀⁻¹ • η 0).im = H₀ → (c₁⁻¹ • η d).im = H₁ →
      (c₁⁻¹ * c₀) 1 0 ^ 2 * H₀ * H₁ = Real.exp d := by
    intro η d hη ha hb ha0 hb0
    set M := c₁⁻¹ * c₀ with hM
    have hdown := geodesic_re_im ((isometry_smul ℍ c₀⁻¹).comp hη) ha
    have hup := geodesic_re_im (γ := fun t => c₁⁻¹ • η (-t))
      ((isometry_smul ℍ c₁⁻¹).comp (hη.comp (Isometry.of_dist_eq fun a b => by
        rw [dist_neg_neg]))) (hb.comp tendsto_neg_atBot_atTop)
    simp only [Function.comp_apply] at hdown
    have hM' : ∀ t, c₁⁻¹ • η t = M • c₀⁻¹ • η t := fun t => by
      rw [hM, mul_smul c₁⁻¹ c₀, smul_inv_smul]
    set x := (c₀⁻¹ • η 0).re
    set K := (c₁⁻¹ • η 0).im with hK
    have hK0 : 0 < K := (c₁⁻¹ • η 0).im_pos
    have hH : 0 < H₀ := ha0 ▸ (c₀⁻¹ • η 0).im_pos
    have hform : ∀ t : ℝ, K * Real.exp t *
        ((M 1 0 * x + M 1 1) ^ 2 + (M 1 0 * (H₀ * Real.exp (-t))) ^ 2) = H₀ * Real.exp (-t) := by
      intro t
      obtain ⟨hre, him⟩ := hdown t
      rw [ha0] at him
      have h2 := (hup (-t)).2
      simp only [neg_neg, neg_zero] at h2
      rw [← hK] at h2
      have hne := sl2_denom_ne_zero M (c₀⁻¹ • η t)
      have h3 : (c₁⁻¹ • η t).im = (c₀⁻¹ • η t).im /
          Complex.normSq ((M 1 0 : ℂ) * ((c₀⁻¹ • η t : ℍ) : ℂ) + (M 1 1 : ℂ)) := by
        rw [hM', ← coe_im, sl2_smul_coe, Complex.div_im, ← sub_div]
        congr 1
        have := sl2_det M
        simp
        linear_combination (c₀⁻¹ • η t).im * this
      rw [h2, eq_div_iff (Complex.normSq_pos.2 hne).ne'] at h3
      have e : Complex.normSq ((M 1 0 : ℂ) * ((c₀⁻¹ • η t : ℍ) : ℂ) + (M 1 1 : ℂ)) =
          (M 1 0 * x + M 1 1) ^ 2 + (M 1 0 * (H₀ * Real.exp (-t))) ^ 2 := by
        rw [Complex.normSq_apply]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.mul_im, coe_re, coe_im, hre, him]
        ring
      rw [e, him] at h3
      exact h3
    have h0 := hform 0
    have h1 := hform 1
    simp only [neg_zero, Real.exp_zero, mul_one] at h0
    have hee : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    have hpole : (M 1 0 * x + M 1 1) ^ 2 = 0 := by
      have h2 : K * (M 1 0 * x + M 1 1) ^ 2 * (Real.exp 1 ^ 2 - 1) = 0 := by
        linear_combination Real.exp 1 * h1 - h0 +
          (H₀ - K * (M 1 0 * H₀) ^ 2 * (Real.exp 1 * Real.exp (-1) + 1)) * hee
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact (mul_eq_zero.1 h3).resolve_left hK0.ne'
      · nlinarith
    rw [hpole, zero_add] at h0
    have hMK : K * (M 1 0 ^ 2 * H₀) = 1 := by
      refine mul_right_cancel₀ hH.ne' ?_
      linear_combination h0
    have h2 := (hup (-d)).2
    simp only [neg_neg, neg_zero] at h2
    rw [hb0, ← hK] at h2
    rw [h2]
    linear_combination Real.exp d * hMK
  exact Real.exp_injective ((key γ δ hγ h₀ h₁ e₀ e₁).symm.trans (key γ' δ' hγ' h₀' h₁' e₀' e₁'))

/-- A map into the horoballs of `c` is carried into them by a map that keeps the cusp. -/
theorem tendsto_smul_of_keeps {c : SL(2, ℝ)} {F : ℍ → ℍ}
    (hF : ∀ Y : ℝ, ∃ Y', ∀ u ∈ cuspHoroball c Y', F u ∈ cuspHoroball c Y) {T : Type*}
    {l : Filter T} {β : T → ℍ} (hβ : Tendsto (fun t => c⁻¹ • β t) l atImInfty) :
    Tendsto (fun t => c⁻¹ • F (β t)) l atImInfty := by
  refine atImInfty_basis.tendsto_right_iff.2 fun A _ => ?_
  obtain ⟨Y', hY'⟩ := hF A
  exact (hβ.eventually (atImInfty_basis.eventually_iff.2 ⟨Y' + 1, trivial, fun w hw => hw⟩)).mono
    fun t ht => show A ≤ _ from le_of_lt (hY' _ ((lt_add_one Y').trans_le ht))

namespace DecoratedSpace

/-- Two lifts, for one projection, of the same arc in the same direction, one of them moved by a
homeomorphism isotopic to the identity, give the same signed length. -/
theorem eq_of_lifts (hι : Surface.IsPuncturedSurface ι g n)
    (hpA : IsFiniteAreaUniformization p) {h : S ≃ₜ S} (hh : h.IsotopicB (Homeomorph.refl S))
    {H : Puncture ι → ℝ} {l l' : ℝ → ℍ} (hl : Continuous l) (hl' : Continuous l')
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hbot : Tendsto φ atBot atBot) (htop : Tendsto φ atTop atTop)
    (hll' : ∀ t, p (l' t) = h (p (l (φ t)))) {γ γ' : ℝ → ℍ} (hγ : Isometry γ) (hγ' : Isometry γ')
    {c₀ c₁ c₀' c₁' : SL(2, ℝ)} {q₀ q₁ q₀' q₁' : Puncture ι} {δ δ' : ℝ}
    (hc₀ : IsCuspCoordinate ι p q₀ c₀) (hc₁ : IsCuspCoordinate ι p q₁ c₁)
    (hc₀' : IsCuspCoordinate ι p q₀' c₀') (hc₁' : IsCuspCoordinate ι p q₁' c₁')
    (hl₀ : Tendsto (fun t => c₀⁻¹ • l t) atBot atImInfty)
    (hl₁ : Tendsto (fun t => c₁⁻¹ • l t) atTop atImInfty)
    (hl₀' : Tendsto (fun t => c₀'⁻¹ • l' t) atBot atImInfty)
    (hl₁' : Tendsto (fun t => c₁'⁻¹ • l' t) atTop atImInfty)
    (hγ₀ : Tendsto (fun t => c₀⁻¹ • γ t) atBot atImInfty)
    (hγ₁ : Tendsto (fun t => c₁⁻¹ • γ t) atTop atImInfty)
    (hγ₀' : Tendsto (fun t => c₀'⁻¹ • γ' t) atBot atImInfty)
    (hγ₁' : Tendsto (fun t => c₁'⁻¹ • γ' t) atTop atImInfty)
    (he₀ : (c₀⁻¹ • γ 0).im = H q₀) (he₁ : (c₁⁻¹ • γ δ).im = H q₁)
    (he₀' : (c₀'⁻¹ • γ' 0).im = H q₀') (he₁' : (c₁'⁻¹ • γ' δ').im = H q₁') : δ = δ' := by
  obtain ⟨⟨Δ, hp⟩, -⟩ := id hpA
  have := t2Space_of_isPuncturedSurface hι
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  have hfib := hp.exists_smul_of_comp_eq (ι := ι) hι.2.1.injective
  have hinv : ∀ γ ∈ Δ, ∀ u, (ι ∘ p) (γ • u) = (ι ∘ p) u := fun _ hγ u => hp.comp_smul hγ u
  obtain ⟨F, hFp, -, hFkeep⟩ := hp.exists_lift_of_isotopicB hι hh
  obtain ⟨d, hd, hd0⟩ :=
    (hp.2.2.2 (l' 0) (F (l (φ 0)))).1 (by rw [hll', hFp])
  have hlift : (fun t => d • l' t) = fun t => F (l (φ t)) :=
    cov.eq_of_comp_eq ((continuous_const_smul d).comp hl') (F.continuous.comp (hl.comp hφ))
      (funext fun t => by simp only [Function.comp_apply, hp.apply_smul hd, hll', hFp]) 0 hd0
  have main : ∀ {q q' : Puncture ι} {c c' : SL(2, ℝ)} {L : Filter ℝ} [L.NeBot],
      IsCuspCoordinate ι p q c → IsCuspCoordinate ι p q' c' → Tendsto φ L L →
      Tendsto (fun t => c⁻¹ • l t) L atImInfty → Tendsto (fun t => c'⁻¹ • l' t) L atImInfty →
      q = q' ∧ ∀ u : ℍ, (c'⁻¹ • u).im = (c⁻¹ • d • u).im := by
    intro q q' c c' L _ hc hc' hφL hlc hlc'
    have hC := hc.isCuspChart hp hι hpA
    have hC' := (hc'.isCuspChart hp hι hpA).translate hinv hd
    have h1 : Tendsto (fun t => c⁻¹ • F (l (φ t))) L atImInfty :=
      tendsto_smul_of_keeps (hFkeep q.1 q.2 c hC) (hlc.comp hφL)
    have h2 : Tendsto (fun t => (d * c')⁻¹ • F (l (φ t))) L atImInfty := by
      simpa [← congrFun hlift, mul_smul] using hlc'
    obtain ⟨he, him⟩ :=
      hC.heights_eq hC' (comp_ne_of_notMem_range q.2) hfib hinv h1 h2
    refine ⟨Subtype.ext he, fun u => ?_⟩
    rw [← him, mul_inv_rev, mul_smul, inv_smul_smul]
  obtain ⟨hq₀, hm₀⟩ := main hc₀ hc₀' hbot hl₀ hl₀'
  obtain ⟨hq₁, hm₁⟩ := main hc₁ hc₁' htop hl₁ hl₁'
  subst hq₀ hq₁
  have hmove : ∀ {c c' : SL(2, ℝ)} {L : Filter ℝ}, (∀ u : ℍ, (c'⁻¹ • u).im = (c⁻¹ • d • u).im) →
      Tendsto (fun t => c'⁻¹ • γ' t) L atImInfty →
      Tendsto (fun t => c⁻¹ • d • γ' t) L atImInfty := fun hm ht =>
    atImInfty_basis.tendsto_right_iff.2 fun A _ =>
      (atImInfty_basis.tendsto_right_iff.1 ht A trivial).mono fun t h => by
        simpa [hm] using h
  refine geodesic_crossing_unique hγ ((isometry_smul ℍ d).comp hγ') hγ₀ hγ₁
    (hmove hm₀ hγ₀') (hmove hm₁ hγ₁') he₀ he₁ ?_ ?_
  · rw [Function.comp_apply, ← hm₀, he₀']
  · rw [Function.comp_apply, ← hm₁, he₁']

/-- **The signed length is unique.** At a point of the decorated Teichmüller space of a punctured
surface a set has at most one signed length. -/
theorem HasSignedLength.unique (hι : Surface.IsPuncturedSurface ι g n) {x : DecoratedSpace ι}
    {A : Set S} {δ δ' : ℝ} (hδ : HasSignedLength x A δ) (hδ' : HasSignedLength x A δ') :
    δ = δ' := by
  obtain ⟨p, hpA, a, l, γ, c₀, c₁, q₀, q₁, hx, ha, hA, hl, hc₀, hc₁, hγ, hl₀, hl₁, hγ₀, hγ₁,
    he₀, he₁⟩ := hδ
  obtain ⟨p', hpA', a', l', γ', c₀', c₁', q₀', q₁', hx', ha', hA', hl', hc₀', hc₁', hγ', hl₀',
    hl₁', hγ₀', hγ₁', he₀', he₁'⟩ := hδ'
  simp only [mem_liftedHorocycle_iff] at he₀ he₁ he₀' he₁'
  obtain ⟨h, f, hh, hhf⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 (hx'.trans hx.symm)
  have hfp : ∀ z, p (f z) = h (p' z) := fun z => (congrFun hhf z).symm
  -- the change of parameter
  let e := ha'.toHomeomorph.trans ((Homeomorph.setCongr (hA'.trans hA.symm)).trans
    ha.toHomeomorph.symm)
  have hae : ∀ t, a (e t) = a' t := fun t =>
    congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply _)
  obtain ⟨d₀, hd₀, him₀⟩ := hc₀'.exists_of_isometry hι hh f.isometry hfp
  obtain ⟨d₁, hd₁, him₁⟩ := hc₁'.exists_of_isometry hι hh f.isometry hfp
  have hmove : ∀ {c c' : SL(2, ℝ)} {L : Filter ℝ} {β : ℝ → ℍ},
      (∀ u : ℍ, (c⁻¹ • f u).im = (c'⁻¹ • u).im) →
      Tendsto (fun t => c'⁻¹ • β t) L atImInfty →
      Tendsto (fun t => c⁻¹ • f (β t)) L atImInfty := fun hm ht =>
    atImInfty_basis.tendsto_right_iff.2 fun A _ =>
      (atImInfty_basis.tendsto_right_iff.1 ht A trivial).mono fun t h => by
        simpa [hm] using h
  have hlift : ∀ t, p (f (l' t)) = h (p (l (e t))) := fun t => by rw [hfp, hl', ← hae, hl]
  rcases e.continuous.strictMono_of_inj e.injective with hmono | hanti
  · exact eq_of_lifts hι hpA hh (H := fun q => 1 / (x.horocycleLength q : ℝ)) l.continuous
      (f.continuous.comp l'.continuous) e.continuous
      (hmono.orderIsoOfSurjective _ e.surjective).tendsto_atBot
      (hmono.orderIsoOfSurjective _ e.surjective).tendsto_atTop
      hlift hγ (f.isometry.comp hγ') hc₀ hc₁ hd₀ hd₁ hl₀ hl₁ (hmove him₀ hl₀') (hmove him₁ hl₁')
      hγ₀ hγ₁ (hmove him₀ hγ₀') (hmove him₁ hγ₁') he₀ he₁ (by simp [him₀, he₀'])
      (by simp [him₁, he₁'])
  · -- the second arc is read backwards
    have hneg : StrictMono fun t => e (-t) := fun s t hst => hanti (neg_lt_neg hst)
    have hsurj : Function.Surjective fun t => e (-t) := fun y => by
      obtain ⟨t, rfl⟩ := e.surjective y
      exact ⟨-t, by simp⟩
    have hshift : Tendsto (fun t : ℝ => δ' - t) atBot atTop :=
      tendsto_atTop_add_const_left _ δ' tendsto_neg_atBot_atTop
    have hshift' : Tendsto (fun t : ℝ => δ' - t) atTop atBot :=
      tendsto_atBot_add_const_left _ δ' tendsto_neg_atTop_atBot
    exact eq_of_lifts hι hpA hh (H := fun q => 1 / (x.horocycleLength q : ℝ)) l.continuous
      (f.continuous.comp (l'.continuous.comp continuous_neg)) (e.continuous.comp continuous_neg)
      (hneg.orderIsoOfSurjective _ hsurj).tendsto_atBot
      (hneg.orderIsoOfSurjective _ hsurj).tendsto_atTop
      (fun t => hlift (-t)) hγ
      (f.isometry.comp (hγ'.comp (Isometry.of_dist_eq fun s t => dist_sub_left δ' s t)))
      hc₀ hc₁ hd₁ hd₀ hl₀ hl₁
      ((hmove him₁ hl₁').comp tendsto_neg_atBot_atTop)
      ((hmove him₀ hl₀').comp tendsto_neg_atTop_atBot)
      hγ₀ hγ₁ ((hmove him₁ hγ₁').comp hshift) ((hmove him₀ hγ₀').comp hshift') he₀ he₁
      (by simp [him₁, he₁']) (by simp [him₀, he₀'])

/-- The signed length of a set is the value of the relation, when it has one. -/
theorem HasSignedLength.signedLength_eq (hι : Surface.IsPuncturedSurface ι g n)
    {x : DecoratedSpace ι} {A : Set S} {δ : ℝ} (hδ : HasSignedLength x A δ) :
    signedLength x A = δ := by
  have h : {d | HasSignedLength x A d} = {δ} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hδ, fun _ hd => hd.unique hι hδ⟩
  rw [signedLength, h, csSup_singleton]

end DecoratedSpace

end Teichmuller
