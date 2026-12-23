/-
A smoothing at a box as an isotopic link on the turns of the model, parametrised for the sum.
-/
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Surface.PlaneMaps
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.GermParam
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelBallSum
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.MovedSmoothing
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.SmoothingFacts

/-!
# The smoothing set up for the sum at two balls

A smoothing at a box in space is isotopic to a link which lies in the squeezed window on the turns
of the model, runs through the two poles at unit speed at parameters that are apart, leaves the
window on both components through the poles, and whose other components are components of the
link of the box with their parameters.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_turnsLink`: that link.
-/

open Set Filter Function Knot Kirby.CrossingCircle
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The turn of the model of a given sign. -/
private def modelTurn (e τ v : ℝ) : ℝ × ℂ :=
  (τ * √(turnSq e (v ^ 2)), ((τ * (v / √(turnSq e (v ^ 2))) : ℝ) : ℂ))

private theorem sqrt_turnSq_pos (e v : ℝ) : 0 < √(turnSq e (v ^ 2)) :=
  Real.sqrt_pos.2 (by linarith [(turnSq_ge (e := e) (v ^ 2) (sq_nonneg v)).1])

/-- The pole of a sign is on the turn of that sign, at the parameter `0`. -/
private theorem modelTurn_eq_pole {e τ τ' v : ℝ} (hτ : τ = 1 ∨ τ = -1) (hτ' : τ' = 1 ∨ τ' = -1)
    (h : ((τ, 0) : ℝ × ℂ) = modelTurn e τ' v) : τ' = τ ∧ v = 0 := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [modelTurn] at h1 h2
  have hp := sqrt_turnSq_pos e v
  rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl <;>
    first
    | (refine ⟨rfl, ?_⟩; simpa [hp.ne'] using h2.symm)
    | linarith

private theorem continuous_modelTurn {e : ℝ} (he : 0 < e) (he5 : e ≤ 1 / 5) (τ : ℝ) :
    Continuous (modelTurn e τ) := by
  have hs : Continuous fun v : ℝ => √(turnSq e (v ^ 2)) :=
    ((contDiff_turnSq he he5).continuous.comp (continuous_pow 2)).sqrt
  exact (continuous_const.mul hs).prodMk (Complex.continuous_ofReal.comp (continuous_const.mul
    (continuous_id.div hs fun v => (sqrt_turnSq_pos e v).ne')))

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L' : Link (𝓡 3) M n} {Φ : ℝ × ℂ → M} {k k' : ℝ × ℂ → ℝ × ℂ}
  {e : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A link on the turns of the model, with the poles on the components `comp`, has each turn in
the component of its pole. -/
private theorem apply_modelTurn_mem_range (he : 0 < e) (he5 : e ≤ 1 / 5)
    (hf : Continuous fun p => Φ (k p))
    (hturn : ∀ p, Φ (k p) ∈ L'.carrier ↔ p ∈ modelTurns e) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    {c : Fin n} (hc : Φ (k (τ, 0)) ∈ range (L' c)) (v : ℝ) :
    Φ (k (modelTurn e τ v)) ∈ range (L' c) := by
  have hcar : ∀ v, ∃ d, Φ (k (modelTurn e τ v)) ∈ range (L' d) := fun v =>
    mem_iUnion.1 ((hturn _).2 ⟨τ, v, hτ, rfl⟩)
  choose d hd using hcar
  have hpole : ((τ, 0) : ℝ × ℂ) = modelTurn e τ 0 := by
    obtain ⟨τ', v', hτ', e'⟩ := (hturn _).1 (mem_iUnion.2 ⟨c, hc⟩)
    obtain ⟨rfl, rfl⟩ := modelTurn_eq_pole hτ hτ' e'
    exact e'
  have hfib : ∀ i, IsClosed (d ⁻¹' {i}) := fun i => by
    have : d ⁻¹' {i} = (fun v => Φ (k (modelTurn e τ v))) ⁻¹' range (L' i) := by
      ext v
      refine ⟨fun h => (show d v = i from h) ▸ hd v, fun ⟨t, ht⟩ => ?_⟩
      obtain ⟨t', ht'⟩ := hd v
      exact (L'.injective (ht'.trans ht.symm)).1
    rw [this]
    exact ((L'.periodic i).compact_of_continuous Real.two_pi_pos.ne'
      (L'.contMDiff i).continuous).isClosed.preimage (hf.comp (continuous_modelTurn he he5 τ))
  have hcont : Continuous d := continuous_iff_isClosed.2 fun s _ => by
    rw [show d ⁻¹' s = ⋃ i ∈ s, d ⁻¹' {i} by ext; simp]
    exact s.toFinite.isClosed_biUnion fun i _ => hfib i
  have h0 : d 0 = c := by
    obtain ⟨t, ht⟩ := hc
    obtain ⟨t', ht'⟩ := hd 0
    rw [hpole] at ht
    exact (L'.injective (ht'.trans ht.symm)).1
  rw [← h0, ← PreconnectedSpace.constant inferInstance hcont (x := v) (y := 0)]
  exact hd v

omit [IsManifold (𝓡 3) ∞ M] in
/-- A link on the turns of the model leaves the window on the components through the poles. -/
private theorem exists_notMem_window (he : 0 < e) (he5 : e ≤ 1 / 5)
    (hf : Continuous fun p => Φ (k p)) (hinv : ContinuousOn (invFunOn Φ window) (Φ '' window))
    (hinj : InjOn Φ window) (hkw : ∀ p, k p ∈ window) (hk' : ContinuousOn k' window)
    (hl : ∀ p, k' (k p) = p)
    (hturn : ∀ p, Φ (k p) ∈ L'.carrier ↔ p ∈ modelTurns e) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    {c : Fin n} (hc : Φ (k (τ, 0)) ∈ range (L' c)) : ∃ t, L' c t ∉ Φ '' window := by
  by_contra! h
  have hsub : range (L' c) ⊆ Φ '' window := range_subset_iff.2 h
  have hK : IsCompact (k' '' (invFunOn Φ window '' range (L' c))) := by
    refine (((L'.periodic c).compact_of_continuous Real.two_pi_pos.ne'
      (L'.contMDiff c).continuous).image_of_continuousOn (hinv.mono hsub)).image_of_continuousOn
        (hk'.mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hsub hx
    rw [hinj.leftInvOn_invFunOn hp]
    exact hp
  obtain ⟨C, hC⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
  have hmem : modelTurn e τ (C + 1) ∈ k' '' (invFunOn Φ window '' range (L' c)) :=
    ⟨_, mem_image_of_mem _ (apply_modelTurn_mem_range he he5 hf hturn hτ hc (C + 1)), by
      rw [hinj.leftInvOn_invFunOn (hkw _), hl]⟩
  have h1 := hC _ (mem_image_of_mem Prod.fst hmem)
  have hτ' : |τ| = 1 := by rcases hτ with rfl | rfl <;> simp
  have h2 : C + 1 ≤ √(turnSq e ((C + 1) ^ 2)) :=
    Real.le_sqrt_of_sq_le (turnSq_ge _ (sq_nonneg _)).2
  simp only [modelTurn, Real.norm_eq_abs, abs_mul, hτ', one_mul,
    abs_of_pos (sqrt_turnSq_pos e (C + 1))] at h1
  linarith

/-- **The smoothing set up for the sum at two balls.** -/
theorem exists_turnsLink {m m₀ : ℕ} {L : Link (𝓡 3) R3 m} {a b : Fin m} {Φ : ℝ × ℂ → R3}
    (hbox : IsBox L a b Φ) {L₀ : Link (𝓡 3) R3 m₀} (h₀ : IsSmoothing L Φ L₀) (he : 0 < e)
    (he5 : e ≤ 1 / 5) (hk : ContDiff ℝ ∞ k) (hkw : ∀ p, k p ∈ window)
    (hkid : ∀ p, |p.1| ≤ 19 / 10 → ‖p.2‖ ≤ 4 → k p = p)
    (hks : ∀ p, ∀ s : ℂ, s = 1 ∨ s = -1 → ((k p).2 = s ↔ p.2 = s))
    (hk' : ContinuousOn k' window) (hl : ∀ p, k' (k p) = p)
    (hr : ∀ q ∈ window, k (k' q) = q) :
    ∃ (L₁ : Link (𝓡 3) R3 m₀) (comp : Fin 2 → Fin m₀) (base : Fin 2 → ℝ),
      L₀.IsotopicB L₁ ∧ (∀ p, Φ (k p) ∈ L₁.carrier ↔ p ∈ modelTurns e) ∧
      L₁.carrier \ Φ '' window = L.carrier \ Φ '' window ∧
      (comp 0 = comp 1 → ∀ z : ℤ, 1 < |base 1 - base 0 + z * (2 * Real.pi)|) ∧
      (∀ j s, (s = 1 ∨ s = -1) → ∀ᶠ x : ℝ in 𝓝 0,
        L₁ (comp j) (base j + x) = Φ (k (poleChart (poleSign j) s (x, 0)))) ∧
      (∀ i, (∀ j, comp j ≠ i) → ∃ l, ∀ t, L₁ i t = L l t ∧ L₁ i t ∉ Φ '' window) ∧
      ∀ j, ∃ (t₀ : ℝ) (l : Fin m) (θ : ℝ → ℝ) (r : ℝ), 0 < r ∧ HasDerivAt θ r t₀ ∧
        L₁ (comp j) t₀ ∉ Φ '' window ∧ ∀ᶠ t in 𝓝 t₀, L₁ (comp j) t = L l (θ t) := by
  have hkinj : Injective k := LeftInverse.injective hl
  obtain ⟨J, L₀', hJor, hJL, hJid, hturn, hout, hlocal, comp, base, γ, hγ0, hγs, hγd, hγax,
    hsep⟩ := exists_movedSmoothing hbox h₀ he he5 hkw hkinj hkid hks
  have hiso : L₀.IsotopicB L₀' := by
    have hdet : ∀ x, 0 < (fderiv ℝ J x).det :=
      (Manifold.Orientation.preserves_ofModel_iff _ J.continuous
        ((contMDiff_iff_contDiff.1 J.contMDiff).differentiable (by simp)) fun _ _ => rfl).1
          fun x => hJor (Manifold.Orientation.euclidean 3) x
    exact (Link.isotopic_mapDiffeo_of_det_pos L₀ J hdet).symm.trans
      (Link.IsotopicB.of_eq (Link.ext fun i t => (hJL i t).symm))
  have hf : Continuous fun p => Φ (k p) :=
    hbox.contMDiffOn.continuousOn.comp_continuous hk.continuous hkw
  have hinv : ContinuousOn (invFunOn Φ window) (Φ '' window) := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hbox.exists_contMDiffAt_invFunOn hp).1.continuousAt.continuousWithinAt
  -- the poles
  have hpole : ∀ j, Φ (k (poleSign j, 0)) ∈ range (L₀' (comp j)) := fun j => by
    refine ⟨γ j 0, ?_⟩
    rw [(hγax j 1).self_of_nhds, Prod.mk_zero_zero]
    exact congrArg (fun p => Φ (k p)) (poleChart_zero (poleSign_mem j))
  -- the components without poles miss the window
  have hfree : ∀ i, (∀ j, comp j ≠ i) → ∀ t, L₀' i t ∉ Φ '' window := by
    rintro i hi t ⟨q, hq, hqe⟩
    obtain ⟨p, rfl⟩ : ∃ p, k p = q := ⟨k' q, hr q hq⟩
    obtain ⟨τ, v, hτ, rfl⟩ := (hturn p).1 (hqe ▸ mem_iUnion.2 ⟨i, t, rfl⟩)
    obtain ⟨j, rfl⟩ : ∃ j, poleSign j = τ := by
      rcases hτ with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    obtain ⟨t', ht'⟩ := apply_modelTurn_mem_range he he5 hf hturn hτ (hpole j) v
    exact hi j (L₀'.injective (ht'.trans hqe)).1
  -- those components are components of the link
  have hkept : ∀ i, (∀ j, comp j ≠ i) → ∃ (l : Fin m) (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ ∧
      (∀ t, 0 < deriv ψ t) ∧ (∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi) ∧
      ∀ t, L l t = L₀' i (ψ t) := fun i hi => by
    have hsame : ∀ t, L₀ i t ∉ Φ '' window ∧ L₀' i t = L₀ i t := fun t => by
      have h1 : J (L₀' i t) = L₀' i t := hJid _ (hfree i hi t)
      rw [hJL] at h1
      have h2 : L₀' i t = L₀ i t := (hJL i t).trans (J.injective h1)
      exact ⟨h2 ▸ hfree i hi t, h2⟩
    obtain ⟨l, -, -, hrange', hloc⟩ := h₀.exists_component_eq hbox i fun t => (hsame t).1
    have hsm : ∀ {p : ℕ} (K : Link (𝓡 3) R3 p) (d : Fin p), ContDiff ℝ ∞ (K d) := fun K d =>
      contMDiff_iff_contDiff.1 (K.contMDiff d)
    have hne : ∀ {p : ℕ} (K : Link (𝓡 3) R3 p) (d : Fin p) (t : ℝ), deriv (K d) t ≠ 0 :=
      fun K d t h => K.mfderiv_ne_zero d t (by
        rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h]
        exact ContinuousLinearMap.toSpanSingleton_zero ℝ)
    obtain ⟨s, r, hr, hev⟩ := hloc 0
    have heq : L₀' i = L₀ i := funext fun t => (hsame t).2
    have hd : deriv (L₀' i) 0 = r • deriv (L l) s := by
      rw [heq, Filter.EventuallyEq.deriv_eq (f := fun τ => L l (s + r * (τ - 0))) hev]
      have h := ((hsm L l).differentiable (by simp) (s + r * (0 - 0))).hasDerivAt.scomp (0 : ℝ)
        ((((hasDerivAt_id' (0 : ℝ)).sub_const 0).const_mul r).const_add s)
      simp only [sub_zero, mul_zero, add_zero, mul_one] at h
      simpa [Function.comp_def] using h.deriv
    refine ⟨l, Link.exists_reparam_of_range_subset (hsm L₀' i) (L₀'.periodic i) (hne L₀' i)
      (fun s t h => (L₀'.injective h).2) (hsm L l) (L.periodic l) (hne L l)
      (fun s t h => (L.injective h).2) (by rw [heq, hrange']) ⟨s, 0, ?_, r⁻¹, inv_pos.2 hr, ?_⟩⟩
    · rw [heq, hev.self_of_nhds, sub_zero, mul_zero, add_zero]
    · rw [hd, inv_smul_smul₀ hr.ne']
  -- the parameters
  obtain ⟨L₂, φ, base', hL₂, hcar₂, hφ, hφ1, hφper, hφid, -, hapart, hgerm⟩ :=
    exists_germParam_apart L₀' comp base γ hγs hγ0 hγd hsep
  have hψ : ∀ i, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧
      (∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi) ∧
      ((∃ j, comp j = i) → ∀ t, ψ t = t) ∧
      ((∀ j, comp j ≠ i) → ∃ l, ∀ t, L l t = L₀' i (ψ t)) := fun i => by
    by_cases hi : ∀ j, comp j ≠ i
    · obtain ⟨l, ψ, h1, h2, h3, h4⟩ := hkept i hi
      exact ⟨ψ, h1, h2, h3, fun ⟨j, hj⟩ => absurd hj (hi j), fun _ => ⟨l, h4⟩⟩
    · exact ⟨fun t => t, contDiff_id, fun t => by simp, fun _ => rfl, fun _ _ => rfl,
        fun h => absurd h hi⟩
  choose ψ hψs hψd hψper hψid hψkept using hψ
  set L₁ := L₂.reparam ψ hψs hψd hψper with hL₁def
  have hcar₁ : L₁.carrier = L₀'.carrier :=
    (L₂.carrier_reparam ψ hψs hψd hψper).trans hcar₂
  have hcomp : ∀ j t, L₁ (comp j) t = L₂ (comp j) t := fun j t => by
    rw [hL₁def, Link.reparam_apply, hψid _ ⟨j, rfl⟩]
  refine ⟨L₁, comp, base', (hiso.trans (Link.isotopic_of_reparam φ hφ hφ1 hφper hL₂)).trans
    (L₂.isotopic_reparam ψ hψs hψd hψper), fun p => hcar₁ ▸ hturn p, hcar₁ ▸ hout, hapart,
    fun j s _ => ?_, fun i hi => ?_, fun j => ?_⟩
  · filter_upwards [hgerm j, hγax j s] with x h1 h2
    rw [hcomp, ← h1, h2]
    rfl
  · obtain ⟨l, hl'⟩ := hψkept i hi
    refine ⟨l, fun t => ?_⟩
    have h : L₁ i t = L₀' i (ψ i t) := by
      rw [hL₁def, Link.reparam_apply, hL₂, hφid i hi]
    exact ⟨h.trans (hl' t).symm, h ▸ hfree i hi _⟩
  · obtain ⟨t', ht'⟩ := exists_notMem_window he he5 hf hinv hbox.injOn hkw hk' hl hturn
      (poleSign_mem j) (hpole j)
    have hmem : L₀' (comp j) t' ∈ L₀'.carrier := mem_iUnion.2 ⟨comp j, t', rfl⟩
    rw [← hcar₂] at hmem
    obtain ⟨i, t₀, ht₀⟩ := mem_iUnion.1 hmem
    rw [hL₂] at ht₀
    obtain ⟨rfl, -⟩ := L₀'.injective ht₀
    rw [← ht₀] at ht'
    obtain ⟨l, s, r, hr, hev⟩ := hlocal _ _ fun h => by
      obtain ⟨p, hp, hpe⟩ := h
      exact ht' ⟨p, ⟨(abs_le.2 hp.1).trans_lt (by norm_num),
        (mem_closedBall_zero_iff.1 hp.2).trans_lt (by norm_num)⟩, hpe⟩
    refine ⟨t₀, l, fun t => s + r * (φ (comp j) t - φ (comp j) t₀),
      r * deriv (φ (comp j)) t₀, mul_pos hr (hφ1 _ _),
      ((((hφ (comp j)).differentiable (by simp) t₀).hasDerivAt.sub_const _).const_mul r
        ).const_add s, by rwa [hcomp, hL₂], ?_⟩
    filter_upwards [((hφ (comp j)).continuous.tendsto t₀).eventually hev] with t ht
    rw [hcomp, hL₂, ht]

end SeibergWitten.TorsionSide.BallCut

end
