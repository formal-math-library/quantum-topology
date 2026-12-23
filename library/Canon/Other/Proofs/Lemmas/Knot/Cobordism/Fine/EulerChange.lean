import Canon.Other.Proofs.Lemmas.Knot.Cobordism.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.CircleEvent
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SaddleEvent
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SlicePosition
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.OfFine
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieEuler

/-!
# The Euler characteristic below a time of a fine surface

Through times without critical points the Euler characteristic of the part of a surface below a
time stays. At the one critical point of a Morse event it grows by one for a minimum or a maximum
and drops by one for a saddle.

## Main results

* `LinkCobordism.hasEulerChar_below_of_regular`;
* `LinkCobordism.hasEulerChar_below_congr`;
* `LinkCobordism.IsColumn.mem_columnPiece`: the critical points of a column are over its disc;
* `LinkCobordism.IsFine.exists_step_of_critical`;
* `LinkCobordism.IsFine.hasEulerChar_below_of_critical`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.LinkCobordism

open LinkHomology

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {L₀ L₁ : Link} {T T' : LinkCobordism L₀ L₁}

/-- Through times without critical points the Euler characteristic below does not change. -/
theorem hasEulerChar_below_of_regular {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 1)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → ¬ T.IsCriticalPoint p) {χ : ℤ}
    (h : HasEulerChar (T.below a) χ) : HasEulerChar (T.below b) χ := by
  choose δ hδ hF using fun τ : Icc a b => T.exists_isSliceFamily_of_regular (hsub τ.2)
    fun p hp hpt => hreg p hp (hpt ▸ τ.2)
  obtain ⟨u, hu₀, hum, ⟨m, hm⟩, huc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun τ : Icc a b => Subtype.val ⁻¹' Metric.ball (τ : ℝ) (δ τ))
    (fun τ => Metric.isOpen_ball.preimage continuous_subtype_val)
    fun τ _ => mem_iUnion.2 ⟨τ, Metric.mem_ball_self (hδ τ)⟩
  suffices ∀ n, HasEulerChar (T.below (u n)) χ by
    have := this m
    rwa [hm m le_rfl] at this
  intro n
  induction n with
  | zero => rwa [hu₀]
  | succ n ih =>
    rcases eq_or_lt_of_le (Subtype.coe_le_coe.2 (hum n.le_succ)) with he | hlt
    · rwa [← he]
    obtain ⟨τ, hτ⟩ := huc n
    have hin : ∀ v ∈ Icc (u n : ℝ) (u (n + 1)), v ∈ Icc a b := fun v hv =>
      ⟨(u n).2.1.trans hv.1, hv.2.trans (u (n + 1)).2.2⟩
    obtain ⟨F, hFs⟩ := hF τ _ _ hlt fun v hv => by
      have hb : v ∈ Metric.ball (τ : ℝ) (δ τ) :=
        hτ (show (⟨v, hin v hv⟩ : Icc a b) ∈ Icc (u n) (u (n + 1)) from hv)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
      exact ⟨⟨by linarith, by linarith⟩, hsub (hin v hv)⟩
    obtain ⟨γ, -⟩ := hFs.exists_sweep (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      zero_le_one
    have e₀ : (u n : ℝ) + 0 * ((u (n + 1) : ℝ) - u n) = u n := by ring
    have e₁ : (u n : ℝ) + 1 * ((u (n + 1) : ℝ) - u n) = u (n + 1) := by ring
    exact e₁ ▸ γ.hasEulerChar_below (e₀.symm ▸ ih)

/-- A homeomorphism that rests outside a set lying to one side of a time carries the part below
that time of one surface to that of the other. -/
theorem hasEulerChar_below_congr {e : SpaceTime ≃ₜ SpaceTime} (he : e '' T.carrier = T'.carrier)
    {U : Set SpaceTime} (hfix : ∀ q ∉ U, e q = q) {c : ℝ}
    (hside : ∀ q ∈ U, ∀ q' ∈ U, (q.2 ≤ c ↔ q'.2 ≤ c)) {χ : ℤ}
    (h : HasEulerChar (T.below c) χ) : HasEulerChar (T'.below c) χ := by
  have htime : ∀ q, (e q).2 ≤ c ↔ q.2 ≤ c := fun q => by
    by_cases hq : q ∈ U
    · refine (hside q hq _ ?_).symm
      by_contra h'
      exact h' ((e.injective (hfix _ h')).symm ▸ hq)
    · rw [hfix q hq]
  refine (h.of_homeomorph (e.image _)).of_homeomorph (Homeomorph.setCongr ?_)
  rw [below, below, ← he]
  ext q
  constructor
  · rintro ⟨z, ⟨hz, hzc⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hz, (htime z).2 hzc⟩
  · rintro ⟨⟨z, hz, rfl⟩, hzc⟩
    exact ⟨z, ⟨hz, (htime z).1 hzc⟩, rfl⟩

/-- A diffeomorphism that keeps the times carries critical points to critical points. -/
theorem isCriticalPoint_image_iff {e : SpaceTime ≃ SpaceTime} (he : Differentiable ℝ e)
    (he' : Differentiable ℝ e.symm) (htime : ∀ z, (e z).2 = z.2)
    (hT : T'.carrier = e '' T.carrier) {q : SpaceTime} :
    T'.IsCriticalPoint (e q) ↔ T.IsCriticalPoint q := by
  have hd : ∀ z v, (fderiv ℝ e z v).2 = v.2 := fun z v => by
    have h1 := (ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt.comp z (he z).hasFDerivAt
    rw [show (ContinuousLinearMap.snd ℝ R3 ℝ) ∘ e = ContinuousLinearMap.snd ℝ R3 ℝ from
      funext htime] at h1
    exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L v)
      (h1.unique (ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt)
  unfold IsCriticalPoint
  rw [hT, e.injective.mem_set_image]
  refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · rw [← hd q]
    refine h _ ((mem_tangentSpan_image_iff he he').2 ?_)
    simpa [EndFixed.fderiv_symm_fderiv he he'] using hv
  · rw [← EndFixed.fderiv_fderiv_symm he he' (e q) v, Equiv.symm_apply_apply, hd q]
    exact h _ (by simpa using (mem_tangentSpan_image_iff he he').1 hv)

/-- The critical points during a column lie over its disc. -/
theorem IsColumn.mem_columnPiece {c : ℝ × ℝ} {r s t : ℝ} (h : T.IsColumn c r s t) {p : SpaceTime}
    (hp : T.IsCriticalPoint p) (ht : p.2 ∈ Icc s t) : p ∈ T.columnPiece c r s t := by
  refine ⟨hp.1, ?_, ht⟩
  by_contra hout
  exact ((h.generic_outside _ ht).1 p ⟨hp.1, rfl, fun hm => hout (le_of_lt
    (show _ < r ^ 2 from hm))⟩).1 hp

namespace IsHandleWindow

variable {t ε r σ σ' : ℝ} {w : ℝ → ℝ} {h : ℝ × ℝ → ℝ}

/-- The point over the middle of the disc is critical, and near it the time less the middle one is
the form. -/
theorem exists_critical (hwin : T.IsHandleWindow t ε r σ σ' w h) :
    T.IsCriticalPoint (!₂[0, 0, h (0, 0)], t) ∧
      ∀ᶠ q in 𝓝 ((!₂[0, 0, h (0, 0)], t) : SpaceTime),
        q ∈ T.carrier ↔ q.1 2 = h (q.1 0, q.1 1) ∧ q.2 - t = σ * q.1 0 ^ 2 + σ' * q.1 1 ^ 2 := by
  set z : SpaceTime := (!₂[0, 0, h (0, 0)], t)
  have hε := hwin.eps_pos
  have hr := hwin.radius_pos
  have hnear : ∀ᶠ q in 𝓝 z,
      q ∈ T.carrier ↔ q.1 2 = h (q.1 0, q.1 1) ∧ q.2 - t = σ * q.1 0 ^ 2 + σ' * q.1 1 ^ 2 := by
    have h₁ : ∀ᶠ q : SpaceTime in 𝓝 z, |q.2 - t| < ε :=
      (by fun_prop : Continuous fun q : SpaceTime => |q.2 - t|).continuousAt.eventually_lt
        continuousAt_const (by simpa [z] using hε)
    have h₂ : ∀ᶠ q : SpaceTime in 𝓝 z, q.1 0 ^ 2 + q.1 1 ^ 2 < r ^ 2 / 4 :=
      (by fun_prop : Continuous fun q : SpaceTime => q.1 0 ^ 2 + q.1 1 ^ 2).continuousAt.eventually_lt
        continuousAt_const (by simpa [z] using pow_pos hr 2)
    filter_upwards [h₁, h₂] with ⟨y, τ⟩ hτ hy
    rw [hwin.mem_iff τ hτ.le y (by nlinarith [pow_pos hr 2]),
      hwin.weight_one _ (by positivity) hy.le]
    exact and_congr_right fun _ => ⟨fun e => by linarith, fun e => by linarith⟩
  have hz : z ∈ T.carrier := hnear.self_of_nhds.2 ⟨by simp [z], by simp [z]⟩
  refine ⟨⟨hz, fun v hv => ?_⟩, hnear⟩
  have hd : HasFDerivAt
      (fun q : SpaceTime => q.2 - t - (σ * q.1 0 ^ 2 + σ' * q.1 1 ^ 2))
      (ContinuousLinearMap.snd ℝ R3 ℝ) z := by
    have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ R3 ℝ)).hasFDerivAt (x := z)
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ R3 ℝ)).hasFDerivAt (x := z)
    refine (((ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt.sub_const t).sub
      (((h0.pow 2).const_mul σ).add ((h1.pow 2).const_mul σ'))).congr_fderiv ?_
    simp [z]
  exact LinearMap.mem_ker.1 (tangentSpan_le_ker (S := T.carrier) hd
    (eventually_nhdsWithin_iff.2 (hnear.mono fun q hq hqT => by
      have := (hq.1 hqT).2
      simp [z]; linarith)) hv)

end IsHandleWindow

/-- Across the one critical point between two times of a fine surface, after a change of it in
space between these times, one step of a movie takes place, of degree one at an extremum and minus
one at a saddle. -/
theorem IsFine.exists_step_of_critical (hT : T.IsFine) {a b : ℝ} {p : SpaceTime}
    (hsub : Icc a b ⊆ Icc 0 1) (hp : T.IsCriticalPoint p) (hpt : p.2 ∈ Ioo a b)
    (honly : ∀ q, T.IsCriticalPoint q → q.2 ∈ Icc a b → q = p) {d : ℤ}
    (hd : d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
        IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
      d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
        ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) :
    ∃ (T' : LinkCobordism L₀ L₁) (e : SpaceTime ≃ₜ SpaceTime) (ε : ℝ), 0 < ε ∧
      a ≤ p.2 - ε ∧ p.2 + ε ≤ b ∧ T'.carrier = e '' T.carrier ∧ (∀ z, (e z).2 = z.2) ∧
      (∀ z, z.2 ∉ Ioo a b → e z = z) ∧
      (∀ q ∈ T'.carrier, q.2 ∈ Icc a b → q.2 ≠ p.2 → ¬ T'.IsCriticalPoint q) ∧
      ∃ (D D' : LinkDiagram) (L L' : Link) (V : D.Drawing L) (V' : D'.Drawing L')
        (step : MovieStep D D'), step.degree = d ∧ T'.IsSliceAt (p.2 - ε) L ∧
          T'.IsSliceAt (p.2 + ε) L' ∧ step.IsSweptOut T' (p.2 - ε) (p.2 + ε) V V' := by
  have hpI := hsub (Ioo_subset_Icc_self hpt)
  have hsing : ¬ T.IsGenericOver p.2 univ := fun h => (h.1 p ⟨hp.1, rfl, mem_univ _⟩).1 hp
  obtain ⟨hcrit, hvert, halone, hgen⟩ : T.IsNondegenerateCriticalPoint p ∧
      T.HasNoVerticalTangent p ∧
      (∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p) ∧
      T.IsGenericOver p.2 {shadowPoint p}ᶜ := by
    rcases hT.event p.2 hpI hsing with ⟨q, hq, hcrit, h₁, h₂, h₃⟩ | ⟨c, c', F, s, hF, hs, he, -⟩
    · obtain rfl := honly q hcrit.1 (hq ▸ Ioo_subset_Icc_self hpt)
      exact ⟨hcrit, h₁, h₂, h₃⟩
    · exact absurd hp (hF.not_isCriticalPoint hs he.symm)
  obtain ⟨a', b', F, ha', hat, htb, hb', hF, hwin⟩ :=
    T.exists_handleWindow hcrit hvert halone hgen
      (η := min (p.2 - a) (b - p.2)) (lt_min (sub_pos.2 hpt.1) (sub_pos.2 hpt.2))
  have haa' : a ≤ a' := by linarith [min_le_left (p.2 - a) (b - p.2)]
  have hbb' : b' ≤ b := by linarith [min_le_right (p.2 - a) (b - p.2)]
  have h01 := hsub (left_mem_Icc.2 (hpt.1.trans hpt.2).le)
  have h01' := hsub (right_mem_Icc.2 (hpt.1.trans hpt.2).le)
  obtain ⟨T', hT', -⟩ := hF.exists_image (h01.1.trans haa') (hbb'.trans h01'.2) T
  obtain ⟨ε, r, σ, σ', w, h, hσ, hH, hae, heb, -, -⟩ := hwin T' hT'
  have hd₁ := contDiff_apply_one hF.contDiff
  have hd₁' := contDiff_symm_apply_one hF.contDiff_symm
  set e : SpaceTime ≃ₜ SpaceTime := ⟨F 1, hd₁.continuous, hd₁'.continuous⟩
  have htime : ∀ z, (F 1 z).2 = z.2 := hF.snd_eq 1
  have htime' : ∀ z, ((F 1).symm z).2 = z.2 := fun z => by
    rw [← htime ((F 1).symm z), Equiv.apply_symm_apply]
  have hreg : ∀ q ∈ T'.carrier, q.2 ∈ Icc a b → q.2 ≠ p.2 → ¬ T'.IsCriticalPoint q :=
    fun q _ hqt hne hc => by
      obtain ⟨z, rfl⟩ := (F 1).surjective q
      rw [htime] at hqt hne
      have := honly z ((isCriticalPoint_image_iff (hd₁.differentiable (by simp))
        (hd₁'.differentiable (by simp)) htime hT').1 hc) hqt
      exact hne (this ▸ rfl)
  have hε := hH.eps_pos
  -- the sign of the event
  set z : SpaceTime := (!₂[0, 0, h (0, 0)], p.2)
  obtain ⟨hzc, hnear⟩ := hH.exists_critical
  have hzp : (F 1).symm z = p := honly _ ((isCriticalPoint_image_iff (hd₁.differentiable (by simp))
    (hd₁'.differentiable (by simp)) htime hT').1 (by simpa using hzc))
    (by rw [htime']; exact Ioo_subset_Icc_self hpt)
  have htend : Tendsto e (𝓝[T.carrier] p) (𝓝[T'.carrier] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun q hq =>
      hT'.symm ▸ mem_image_of_mem _ hq⟩
    refine (e.continuous.tendsto' p z ?_).mono_left nhdsWithin_le_nhds
    show F 1 p = z
    rw [← hzp, Equiv.apply_symm_apply]
  have hform : ∀ᶠ q in 𝓝[T.carrier] p,
      q.2 - p.2 = σ * (e q).1 0 ^ 2 + σ' * (e q).1 1 ^ 2 :=
    (htend.eventually (eventually_nhdsWithin_iff.2 (hnear.mono fun q hq hqT => (hq.1 hqT).2))).mono
      fun q hq => by rwa [show (e q).2 = q.2 from htime q] at hq
  have hstep : ∃ (D D' : LinkDiagram) (L L' : Link) (V : D.Drawing L) (V' : D'.Drawing L')
      (step : MovieStep D D'), step.degree = d ∧ T'.IsSliceAt (p.2 - ε) L ∧
        T'.IsSliceAt (p.2 + ε) L' ∧ step.IsSweptOut T' (p.2 - ε) (p.2 + ε) V V' := by
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hmin : IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p :=
        hform.mono fun q hq => by linarith [sq_nonneg ((e q).1 0), sq_nonneg ((e q).1 1)]
      obtain rfl : d = 1 := hd.elim And.left fun h => absurd hmin h.2.1
      exact hH.exists_step_of_extremum (.inl rfl)
    · have hmax : IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p :=
        hform.mono fun q hq => by linarith [sq_nonneg ((e q).1 0), sq_nonneg ((e q).1 1)]
      obtain rfl : d = 1 := hd.elim And.left fun h => absurd hmax h.2.2
      exact hH.exists_step_of_extremum (.inr rfl)
    · have hcurve : ∀ c d : ℝ, ∃ᶠ q in 𝓝[T.carrier] p, ∃ s : ℝ, s ≠ 0 ∧
          q.2 - p.2 = s ^ 2 * (c ^ 2 - d ^ 2) := fun c d => by
        let g : ℝ → SpaceTime := fun s => (F 1).symm
          (!₂[s * c, s * d, h (s * c, s * d)], p.2 + s ^ 2 * (c ^ 2 - d ^ 2))
        have hhc := hH.contDiff.continuous
        have hg0 : Tendsto (fun s : ℝ => ((!₂[s * c, s * d, h (s * c, s * d)],
            p.2 + s ^ 2 * (c ^ 2 - d ^ 2)) : SpaceTime)) (𝓝 0) (𝓝 z) :=
          (by fun_prop : Continuous fun s : ℝ => ((!₂[s * c, s * d, h (s * c, s * d)],
            p.2 + s ^ 2 * (c ^ 2 - d ^ 2)) : SpaceTime)).tendsto' _ _ (by simp [z])
        have hgT : Tendsto g (𝓝[≠] 0) (𝓝[T.carrier] p) := by
          refine tendsto_nhdsWithin_iff.2 ⟨((hd₁'.continuous.tendsto' z p hzp).comp hg0).mono_left
            nhdsWithin_le_nhds, ?_⟩
          refine ((hg0.eventually hnear).filter_mono nhdsWithin_le_nhds).mono fun s hs => ?_
          have := hs.2 ⟨by simp, by simp [mul_pow]; ring⟩
          rw [hT', mem_image_equiv] at this
          exact this
        refine hgT.frequently ((eventually_nhdsWithin_of_forall fun s hs => ?_).frequently)
        exact ⟨s, hs, by rw [htime']; simp⟩
      have hnmin : ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p := fun hm => by
        obtain ⟨q, ⟨s, hs, hq⟩, hle⟩ := ((hcurve 0 1).and_eventually hm).exists
        nlinarith [sq_pos_of_ne_zero hs]
      have hnmax : ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p := fun hm => by
        obtain ⟨q, ⟨s, hs, hq⟩, hle⟩ := ((hcurve 1 0).and_eventually hm).exists
        nlinarith [sq_pos_of_ne_zero hs]
      obtain rfl : d = -1 := hd.elim (fun h => (h.2.elim hnmin hnmax).elim) And.left
      exact hH.exists_step_of_saddle
  exact ⟨T', e, ε, hε, by linarith, by linarith, hT', htime,
    fun z hz => hF.eq_self 1 z fun h => hz ⟨haa'.trans_lt h.1, h.2.trans_le hbb'⟩, hreg, hstep⟩

/-- Across the one critical point between two times of a fine surface the Euler characteristic
below changes by one, upwards at an extremum and downwards at a saddle. -/
theorem IsFine.hasEulerChar_below_of_critical (hT : T.IsFine) {a b : ℝ} {p : SpaceTime}
    (hsub : Icc a b ⊆ Icc 0 1) (hp : T.IsCriticalPoint p) (hpt : p.2 ∈ Ioo a b)
    (honly : ∀ q, T.IsCriticalPoint q → q.2 ∈ Icc a b → q = p) {d : ℤ}
    (hd : d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
        IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
      d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
        ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) {χ : ℤ}
    (hχ : HasEulerChar (T.below a) χ) : HasEulerChar (T.below b) (χ + d) := by
  obtain ⟨T', e, ε, hε, hae, heb, hT', htime, -, hreg, D, D', L, L', V, V', step, rfl, -, -,
    hswept⟩ := hT.exists_step_of_critical hsub hp hpt honly hd
  have h01 := hsub (left_mem_Icc.2 (hpt.1.trans hpt.2).le)
  have h01' := hsub (right_mem_Icc.2 (hpt.1.trans hpt.2).le)
  have hbelow : ∀ c, T'.below c = e '' T.below c := fun c => Set.ext fun q => by
    constructor
    · rintro ⟨hq, hqc⟩
      obtain ⟨z, hz, rfl⟩ := hT' ▸ hq
      exact ⟨z, ⟨hz, htime z ▸ hqc⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzc⟩, rfl⟩
      exact ⟨hT'.symm ▸ mem_image_of_mem _ hz, (htime z).trans_le hzc⟩
  have hχ' : HasEulerChar (T'.below a) χ :=
    (hχ.of_homeomorph (e.image _)).of_homeomorph (Homeomorph.setCongr (hbelow a).symm)
  have h₁ := hasEulerChar_below_of_regular (T := T') (a := a) (b := p.2 - ε) hae
    (fun x hx => hsub ⟨hx.1, by linarith [hx.2]⟩)
    (fun q hq hqt => hreg q hq ⟨hqt.1, by linarith [hqt.2]⟩ (by linarith [hqt.2] : q.2 < p.2).ne)
    hχ'
  have h₂ := step.hasEulerChar_below hswept (by linarith [h01.1]) (by linarith)
    (by linarith [h01'.2]) h₁
  have h₃ := hasEulerChar_below_of_regular (T := T') (a := p.2 + ε) (b := b) (by linarith)
    (fun x hx => hsub ⟨by linarith [hx.1], hx.2⟩)
    (fun q hq hqt => hreg q hq ⟨by linarith [hqt.1], hqt.2⟩
      (by linarith [hqt.1] : p.2 < q.2).ne') h₂
  exact (h₃.of_homeomorph (Homeomorph.setCongr (hbelow b))).of_homeomorph (e.image _).symm

end Canon.LinkCobordism

end
