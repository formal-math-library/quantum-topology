/-
Curves with the same limits of their fields of functions on a strip.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ConnectionDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.NearLifts
import Canon.Lemmas.SeibergWitten.VortexSurface.SpreadPlaces

/-!
# Curves with the same ends

If two holomorphic curves have the same limits at an end of the time, together with the normal
fields of functions on a strip, then these fields are near each other at late times.

## Main result

* `SeibergWitten.VortexSurface.LiftEnd.IsEnd.exists_areNearLifts`: the fields are near each other.
-/

open Complex Filter Manifold MeasureTheory SeibergWitten.LargeField Set Topology
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Functions with the same limits are near each other. -/
private theorem tendsto_sub_of_ultrafilter {X E : Type*} [NormedAddCommGroup E] {l : Filter X}
    {f f₁ : X → E} (h : ∀ g : Ultrafilter X, ↑g ≤ l → ∃ a, Tendsto f g (𝓝 a) ∧
      Tendsto f₁ g (𝓝 a)) : Tendsto (fun p => f p - f₁ p) l (𝓝 0) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
  obtain ⟨a, h1, h2⟩ := h g hg
  simpa using h1.sub h2

variable {Y : Type*} {n : ℕ} {σ σ₁ P P₁ B B₁ : ℝ → Y → ℍ[ℝ]} {I : Fin n → Set ℝ}
  {π π₁ : ℝ × Y → ℂ} {L L' L₁ L₁' X X' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]}
  {χ : Fin n → ℂ → ℝ}

/-- Zeros with a field of a function that is zero off `I`. -/
theorem IsSeen.mem_stripZeros {p : ℝ × Y} (h : IsSeen χ π L L' p) (h0 : σ p.1 p.2 = 0)
    (hχ : ∀ j z, χ j z ≠ 0 → z.re ∈ I j) : p ∈ stripZeros σ π L L' I := by
  classical
  obtain ⟨b, hb⟩ := h
  refine ⟨h0, ?_⟩
  have h1 (M : EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ])
      (hM : M (.toLp 2 fun j => χ j (π p) • b j) ≠ 0) :
      ∃ j, (π p).re ∈ I j ∧ M (EuclideanSpace.single j (χ j (π p) • b j)) ≠ 0 := by
    by_contra h1
    push Not at h1
    refine hM ?_
    have h2 : (.toLp 2 fun j => χ j (π p) • b j : EuclideanSpace ℂ (Fin n)) =
        ∑ j, EuclideanSpace.single j (χ j (π p) • b j) := by
      ext i
      simp
    rw [h2, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h3 : χ j (π p) = 0
    · rw [h3, zero_smul]
      exact (congrArg M (PiLp.single_eq_zero_iff ..|>.2 rfl)).trans (map_zero M)
    · exact h1 j (hχ j _ h3)
  obtain hb | hb := hb
  · obtain ⟨j, h2, h3⟩ := h1 _ hb
    exact ⟨j, _, h2, .inl h3⟩
  · obtain ⟨j, h2, h3⟩ := h1 _ hb
    exact ⟨j, _, h2, .inr h3⟩

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {c ς : ℝ} {Q : LiftEnd Y n} {H : ℝ × Y → ℍ[ℝ]}

/-- Bounds for the motions on a part `S` of the curve. -/
private def HasBounds (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ])
    (L L' X X' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]) (H : ℝ × Y → ℍ[ℝ])
    (S : Set (ℝ × Y)) : Prop :=
  ∃ K, ∀ p ∈ S, ‖X p‖ ≤ K ∧ ‖X' p‖ ≤ K ∧ ‖H p‖ ≤ K ∧ ∀ b,
    L p b = pathDeriv e σ p.1 p.2 (X p b) ∧ L' p b = H p * pathDeriv e σ p.1 p.2 (X' p b)

private theorem HasBounds.union {S S' : Set (ℝ × Y)} (h : HasBounds e σ L L' X X' H S)
    (h' : HasBounds e σ L L' X X' H S') : HasBounds e σ L L' X X' H (S ∪ S') := by
  obtain ⟨K, h⟩ := h
  obtain ⟨K', h'⟩ := h'
  refine ⟨max K K', fun p hp => hp.elim (fun hp => ?_) fun hp => ?_⟩
  · exact ⟨(h p hp).1.trans (le_max_left _ _), (h p hp).2.1.trans (le_max_left _ _),
      (h p hp).2.2.1.trans (le_max_left _ _), (h p hp).2.2.2⟩
  · exact ⟨(h' p hp).1.trans (le_max_right _ _), (h' p hp).2.1.trans (le_max_right _ _),
      (h' p hp).2.2.1.trans (le_max_right _ _), (h' p hp).2.2.2⟩

private theorem LiftEnd.HasLimits.exists_hasBounds {y : Y}
    (h : Q.HasLimits e c ς σ π L L' X X' H y) :
    ∃ U ∈ lateZeros σ ς y, ∀ S ⊆ U, HasBounds e σ L L' X X' H S := by
  let K := ‖Q.E y‖ + ‖Q.E' y‖ + ‖Q.h y‖ + 1
  have h1 := h.motion.norm.eventually_lt_const (show ‖Q.E y‖ < K by
    linarith [norm_nonneg (Q.E' y), norm_nonneg (Q.h y)])
  have h2 := h.motion'.norm.eventually_lt_const (show ‖Q.E' y‖ < K by
    linarith [norm_nonneg (Q.E y), norm_nonneg (Q.h y)])
  have h3 := h.factor.norm.eventually_lt_const (show ‖Q.h y‖ < K by
    linarith [norm_nonneg (Q.E y), norm_nonneg (Q.E' y)])
  exact ⟨_, h1.and (h2.and (h3.and h.eventually_eq)), fun S hS => ⟨K, fun p hp =>
    ⟨(hS hp).1.le, (hS hp).2.1.le, (hS hp).2.2.1.le, (hS hp).2.2.2⟩⟩⟩

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v v₁ : ℝ → Y → Fin 3 → ℝ} {Ω Ω₁ : Set (ℝ × Y)}
  {d d₁ : ℝ} {foot foot₁ : ℝ × Y → ℝ × Y} {R R₁ : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Late places with a field belong to late times. -/
private theorem LiftEnd.IsEnd.exists_le (h : Q.IsEnd e c ς I σ π L L') (hc : 0 < c) (hς : |ς| = 1)
    (hd : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hχ : ∀ j z, χ j z ≠ 0 → z.re ∈ I j) (N : ℝ) : ∃ T, ∀ p : ℝ × Y,
      ‖σ p.1 p.2‖ < d → IsSeen χ π L L' (foot p) → T ≤ ς * (π (foot p)).im → N ≤ ς * p.1 := by
  obtain ⟨M, hM⟩ := h.exists_abs_sub_le
  obtain ⟨C, hC⟩ := hd.exists_abs_fst_sub_foot_le hσ
  refine ⟨(N + M + |C| * d) / c, fun p hp hs hT => ?_⟩
  have h1 := hM _ (hs.mem_stripZeros (hd.isRetraction.eq_zero p hp) hχ)
  have h2 : |p.1 - (foot p).1| ≤ |C| * d := (hC p hp).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hp.le (abs_nonneg C)))
  have h3 (a : ℝ) : -|a| ≤ ς * a := by
    rw [← one_mul |a|, ← hς, ← abs_mul]
    exact neg_abs_le _
  have h4 := h3 (p.1 - (foot p).1)
  have h5 := h3 ((foot p).1 - c * (π (foot p)).im)
  rw [abs_sub_comm] at h5
  rw [div_le_iff₀ hc] at hT
  nlinarith

/-- The limits at the centres of late normal discs. -/
private theorem LiftEnd.HasLimits.comp_foot {l : Filter (ℝ × Y)} {y : Y}
    (h : Q.HasLimits e c ς σ π L L' X X' H y) (hd : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hl : Tendsto (fun p => ς * p.1) l atTop)
    (hy : Tendsto Prod.snd l (𝓝 y)) (h0 : Tendsto (fun p => σ p.1 p.2) l (𝓝 0)) :
    Tendsto (fun p => π (foot p) - (p.1 / c : ℝ) * Complex.I) l (𝓝 (Q.s y)) ∧
      Tendsto (fun p => X (foot p)) l (𝓝 (Q.E y)) ∧ Tendsto (fun p => X' (foot p)) l (𝓝 (Q.E' y)) ∧
      Tendsto (fun p => H (foot p)) l (𝓝 (Q.h y)) := by
  obtain ⟨h1, h2⟩ := hd.tendsto_foot hσ hl hy h0
  refine ⟨?_, h.motion.comp h1, h.motion'.comp h1, h.factor.comp h1⟩
  have h3 : Tendsto (fun p : ℝ × Y => (((p.1 - (foot p).1) / c : ℝ) : ℂ) * Complex.I) l (𝓝 0) := by
    simpa using ((continuous_ofReal.tendsto _).comp (h2.div_const c)).mul_const Complex.I
  have h4 := (h.place.comp h1).sub h3
  rw [sub_zero] at h4
  refine h4.congr fun p => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

/-- Late points of narrow tubes about zeros with a field are near the limits. -/
private theorem LiftEnd.IsEnd.exists_forall_mem (h : Q.IsEnd e c ς I σ π L L')
    (hd : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hχ : ∀ j z, χ j z ≠ 0 → z.re ∈ I j) {N : Set Y} (hN : ∀ y ∈ Q.Z, N ∈ 𝓝 y) :
    ∃ r > 0, ∃ T, ∀ p : ℝ × Y, T ≤ ς * p.1 → ‖σ p.1 p.2‖ < r → ‖σ p.1 p.2‖ < d →
      IsSeen χ π L L' (foot p) → p.2 ∈ N := by
  set S : Set (ℝ × Y) := {p | ‖σ p.1 p.2‖ < d ∧ IsSeen χ π L L' (foot p) ∧ p.2 ∉ N}
  have h1 : comap (fun p : ℝ × Y => ς * p.1) atTop ⊓ comap (fun p : ℝ × Y => σ p.1 p.2) (𝓝 0) ⊓
      𝓟 S = ⊥ := by
    by_contra h1
    have := neBot_iff.2 h1
    obtain ⟨g, hg⟩ := Ultrafilter.exists_le (comap (fun p : ℝ × Y => ς * p.1) atTop ⊓
      comap (fun p : ℝ × Y => σ p.1 p.2) (𝓝 0) ⊓ 𝓟 S)
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (g.map Prod.snd) (by simp)
    have hy : Tendsto (fun p : ℝ × Y => p.2) g (𝓝 y) := hy
    have hl : Tendsto (fun p : ℝ × Y => ς * p.1) g atTop :=
      tendsto_comap.mono_left (hg.trans (inf_le_left.trans inf_le_left))
    have h0 : Tendsto (fun p : ℝ × Y => σ p.1 p.2) g (𝓝 0) :=
      tendsto_comap.mono_left (hg.trans (inf_le_left.trans inf_le_right))
    have hS : ∀ᶠ p in g, p ∈ S := hg.trans inf_le_right (mem_principal_self S)
    have h2 : y ∈ Q.Z := h.mem ((hd.tendsto_foot hσ hl hy h0).1.frequently (hS.mono fun p hp =>
      hp.2.1.mem_stripZeros (hd.isRetraction.eq_zero p hp.1) hχ).frequently)
    obtain ⟨p, h3, h4⟩ := ((hy.eventually (hN y h2)).and hS).exists
    exact h4.2.2 h3
  obtain ⟨⟨T, r⟩, ⟨-, hr⟩, h2⟩ := (((atTop_basis.comap _).inf
    (Metric.nhds_basis_ball.comap _)).inf_principal S).mem_iff.1 (h1 ▸ mem_bot : ∅ ∈ _)
  refine ⟨r, hr, T, fun p hT hp hpd hs => by_contra fun h3 => ?_⟩
  exact h2 ⟨⟨hT, mem_ball_zero_iff.2 hp⟩, hpd, hs, h3⟩

/-- Late points near the zeros of one of two sections whose limits have the same zeros on `N`. -/
private theorem exists_tendsto (h : Q.IsEnd e c ς I σ π L L') (h₁ : Q.IsEnd e c ς I σ₁ π₁ L₁ L₁')
    (hς : |ς| = 1) (hd : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hd₁ : IsCurveSetting he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ R₁)
    (hσ₁ : IsTransverseSection he u v₁ σ₁) {x x₁ : Y → ℍ[ℝ]} (hxc : Continuous x)
    (hx : HasEnd e x fun t => σ (ς * t)) (hxc₁ : Continuous x₁)
    (hx₁ : HasEnd e x₁ fun t => σ₁ (ς * t)) {N : Set Y} (hN : IsClosed N)
    (h0 : ∀ y ∈ N, x y = 0 ↔ x₁ y = 0) (hχ : ∀ j z, χ j z ≠ 0 → z.re ∈ I j)
    {g : Ultrafilter (ℝ × Y)} (hl : Tendsto (fun p : ℝ × Y => ς * p.1) g atTop)
    (hgN : ∀ᶠ p : ℝ × Y in g, p.2 ∈ N)
    (hm : Tendsto (fun p : ℝ × Y => min ‖σ p.1 p.2‖ ‖σ₁ p.1 p.2‖) g (𝓝 0))
    (hp : ∀ᶠ p : ℝ × Y in g, ‖σ p.1 p.2‖ < d ∧ IsSeen χ π L L' (foot p) ∨
      ‖σ₁ p.1 p.2‖ < d₁ ∧ IsSeen χ π₁ L₁ L₁' (foot₁ p)) :
    ∃ y ∈ Q.Z, Tendsto (fun p : ℝ × Y => p.2) g (𝓝 y) ∧
      Tendsto (fun p : ℝ × Y => σ p.1 p.2) g (𝓝 0) ∧
      Tendsto (fun p : ℝ × Y => σ₁ p.1 p.2) g (𝓝 0) := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (g.map Prod.snd) (by simp)
  have hy : Tendsto (fun p : ℝ × Y => p.2) g (𝓝 y) := hy
  have h0 := h0 y (hN.mem_of_tendsto hy hgN)
  have h1 := hx.tendsto_late hς hl hy hxc
  have h2 := hx₁.tendsto_late hς hl hy hxc₁
  have h3 : x y = 0 := by
    have h3 := tendsto_nhds_unique hm (h1.norm.min h2.norm)
    obtain h4 | h4 := min_choice ‖x y‖ ‖x₁ y‖
    · rwa [h4, eq_comm, norm_eq_zero] at h3
    · rwa [h4, eq_comm, norm_eq_zero, ← h0] at h3
  rw [h3] at h1
  rw [h0.1 h3] at h2
  refine ⟨y, ?_, hy, h1, h2⟩
  obtain hp | hp := Ultrafilter.eventually_or.1 hp
  · exact h.mem ((hd.tendsto_foot hσ hl hy h1).1.frequently (hp.mono fun p hp =>
      hp.2.mem_stripZeros (hd.isRetraction.eq_zero p hp.1) hχ).frequently)
  · exact h₁.mem ((hd₁.tendsto_foot hσ₁ hl hy h2).1.frequently (hp.mono fun p hp =>
      hp.2.mem_stripZeros (hd₁.isRetraction.eq_zero p hp.1) hχ).frequently)

variable [MeasurableSpace Y] [BorelSpace Y] {K : ℝ} {W : Fin n → Set ℂ}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)}

/-- **Curves with the same limits are near each other**, with the fields of functions on the strip.
The limits `x`, `x₁` of the sections only have the same zeros near the limits of the fields, and the
unit fields are equal there. -/
theorem LiftEnd.IsEnd.exists_areNearLifts (h : Q.IsEnd e c ς I σ π L L')
    (h₁ : Q.IsEnd e c ς I σ₁ π₁ L₁ L₁') (hc : 0 < c) (hς : |ς| = 1)
    (hd : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hd₁ : IsCurveSetting he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ R₁) (hσ₁ : IsTransverseSection he u v₁ σ₁)
    (hL₁ : IsStripLift he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ K W π₁ L₁ L₁' A A' C)
    {x x₁ : Y → ℍ[ℝ]} (hxc : Continuous x) (hx : HasEnd e x fun t => σ (ς * t))
    (hxc₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x₁) (hx₁ : HasEnd e x₁ fun t => σ₁ (ς * t))
    (h0 : ∀ y ∈ Q.Z, ∀ᶠ z in 𝓝 y, x z = 0 ↔ x₁ z = 0) {w w₁ : Y → ℍ[ℝ]} (hwc : Continuous w)
    (hwc₁ : Continuous w₁) (hv : HasEnd e w fun t y => imQ (v (ς * t) y))
    (hv₁ : HasEnd e w₁ fun t y => imQ (v₁ (ς * t) y)) (hww : ∀ y ∈ Q.Z, w y = w₁ y)
    (hQ : IsClosed Q.Z) (hW : ∀ y ∈ Q.Z, ∃ j b,
      W j ∈ comap (fun z : ℂ => ς * z.im) atTop ⊓ comap re (𝓝 (Q.s y)) ∧
        pathDeriv e (fun _ => x₁) 0 y (Q.E y (EuclideanSpace.single j b)) ≠ 0)
    (hχ : ∀ j z, χ j z ≠ 0 → z.re ∈ I j) : ∃ r > 0, ∀ d' ∈ Ioc 0 r, ∃ X X' X₁ X₁' H H₁ D D₁,
      ∀ᶠ K in atTop, AreNearLifts e v v₁ σ σ₁ d' d' foot foot₁ K ς χ π π₁ L L' L₁ L₁' X X' X₁ X₁' H
        H₁ D D₁ := by
  -- narrow tubes are near the limits
  obtain ⟨N, hNo, hQN, hN⟩ := normal_exists_closure_subset hQ isOpen_interior fun y hy =>
    mem_interior_iff_mem_nhds.2 (h0 y hy)
  have hQN (y : Y) (hy : y ∈ Q.Z) : closure N ∈ 𝓝 y :=
    mem_of_superset (hNo.mem_nhds (hQN hy)) subset_closure
  have hN (y : Y) (hy : y ∈ closure N) : x y = 0 ↔ x₁ y = 0 :=
    Eventually.self_of_nhds (p := fun z => x z = 0 ↔ x₁ z = 0) (mem_interior_iff_mem_nhds.1 (hN hy))
  obtain ⟨r, hr, T, hT⟩ := h.exists_forall_mem hd hσ hχ hQN
  obtain ⟨r₁, hr₁, T₁, hT₁⟩ := h₁.exists_forall_mem hd₁ hσ₁ hχ hQN
  have hdp := hd.isRetraction.pos
  have hdp₁ := hd₁.isRetraction.pos
  refine ⟨min (min r r₁) (min d d₁), by positivity, fun d' ⟨hd0, hd'⟩ => ?_⟩
  simp only [le_min_iff] at hd'
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hd'
  obtain ⟨X, X', H, hX⟩ := h.exists_motion
  obtain ⟨X₁, X₁', H₁, hX₁⟩ := h₁.exists_motion
  -- the parts of the curves where the motions are bounded
  obtain ⟨D, -, -, ⟨K', hD⟩, hDZ⟩ := exists_isClosed_mem_lateZeros (ς := ς) hσ.contMDiff.continuous
    hQ.isCompact (P := HasBounds e σ L L' X X' H) ⟨0, fun p hp => hp.elim⟩ (fun _ _ => .union)
    fun y hy => (hX y hy).exists_hasBounds.imp fun U hU => ⟨hU.1, fun S hS _ _ => hU.2 S hS⟩
  obtain ⟨D₁, hD₁c, hD₁0, ⟨⟨K₁, hD₁⟩, hD₁s⟩, hDZ₁⟩ := exists_isClosed_mem_lateZeros (ς := ς)
    hσ₁.contMDiff.continuous hQ.isCompact
    (P := fun S => HasBounds e σ₁ L₁ L₁' X₁ X₁' H₁ S ∧ IsSpreadOut e σ₁ d₁ foot₁ π₁ S)
    ⟨⟨0, fun p hp => hp.elim⟩, isSpreadOut_empty⟩ (fun _ _ h h' => ⟨h.1.union h'.1, h.2.union h'.2⟩)
    fun y hy => by
      obtain ⟨U, hU, h1⟩ := (hX₁ y hy).exists_hasBounds
      obtain ⟨j, b, hj, hb⟩ := hW y hy
      obtain ⟨U', hU', h2⟩ := hL₁.exists_isSpreadOut hd₁ hc hς hxc₁ hx₁ (hX₁ y hy).place hj
        (hX₁ y hy).motion ((hX₁ y hy).eventually_eq.mono fun p hp b => (hp b).1) hb
      exact ⟨U ∩ U', inter_mem hU hU', fun S hS hSc hS0 => ⟨h1 S (hS.trans inter_subset_left),
        h2 S (hS.trans inter_subset_right) hSc hS0⟩⟩
  obtain ⟨K₂, hK₂, h2⟩ := hD₁s.exists_integral_le
  refine ⟨X, X', X₁, X₁', H, H₁, D, D₁, ?_⟩
  filter_upwards [eventually_ge_atTop K', eventually_ge_atTop K₁, eventually_ge_atTop K₂]
    with K hK hK' hK''
  refine ⟨hD₁c, fun p hp => (hD₁s.1 p hp).mono hD₁0, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · exact ⟨(hD p hp).1.trans hK, (hD p hp).2.1.trans hK, (hD p hp).2.2.1.trans hK, (hD p hp).2.2.2⟩
  · exact ⟨(hD₁ p hp).1.trans hK', (hD₁ p hp).2.1.trans hK', (hD₁ p hp).2.2.1.trans hK',
      (hD₁ p hp).2.2.2⟩
  · intro r hr b hb hbc hb0
    have hr : r ∈ Ioc 0 d₁ := ⟨hr.1, hr.2.trans e4⟩
    refine ⟨(h2 r hr b hb hbc hb0).1, (h2 r hr b hb hbc hb0).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK'' (sq_nonneg r))
      (integral_nonneg hb0)
  · -- the limits, for ultrafilters
    intro l hl hm hp
    have hpN : ∀ᶠ p in l, p.2 ∈ closure N := by
      filter_upwards [hp, hl.eventually_ge_atTop T, hl.eventually_ge_atTop T₁] with p hp h3 h4
      exact hp.elim (fun h5 => hT p h3 (h5.1.trans_le e1) (h5.1.trans_le e3) h5.2)
        fun h5 => hT₁ p h4 (h5.1.trans_le e2) (h5.1.trans_le e4) h5.2
    have h3 (g : Ultrafilter (ℝ × Y)) (hg : ↑g ≤ l) := exists_tendsto h h₁ hς hd hσ hd₁ hσ₁
      hxc hx hxc₁.continuous hx₁ isClosed_closure hN hχ (g := g) (hl.mono_left hg)
      (hpN.filter_mono hg) (hm.mono_left hg) ((hp.filter_mono hg).mono fun p hp =>
        hp.imp (fun h => ⟨h.1.trans_le e3, h.2⟩) fun h => ⟨h.1.trans_le e4, h.2⟩)
    have h4 (g : Ultrafilter (ℝ × Y)) (hg : ↑g ≤ l) {y : Y} (hy : y ∈ Q.Z)
        (hgy : Tendsto (fun p : ℝ × Y => p.2) g (𝓝 y))
        (h0 : Tendsto (fun p : ℝ × Y => σ p.1 p.2) g (𝓝 0)) :=
      (hX y hy).comp_foot hd hσ (hl.mono_left hg) hgy h0
    have h5 (g : Ultrafilter (ℝ × Y)) (hg : ↑g ≤ l) {y : Y} (hy : y ∈ Q.Z)
        (hgy : Tendsto (fun p : ℝ × Y => p.2) g (𝓝 y))
        (h0 : Tendsto (fun p : ℝ × Y => σ₁ p.1 p.2) g (𝓝 0)) :=
      (hX₁ y hy).comp_foot hd₁ hσ₁ (hl.mono_left hg) hgy h0
    refine ⟨mem_iff_ultrafilter.2 fun g hg => ?_, (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_,
      ?_, ?_, tendsto_sub_of_ultrafilter fun g hg => ?_, tendsto_sub_of_ultrafilter fun g hg => ?_,
      tendsto_sub_of_ultrafilter fun g hg => ?_⟩
    · obtain ⟨y, hy, hgy, h6, h7⟩ := h3 g hg
      exact ((hd.tendsto_foot hσ (hl.mono_left hg) hgy h6).1.eventually (hDZ y hy)).and
        ((hd₁.tendsto_foot hσ₁ (hl.mono_left hg) hgy h7).1.eventually (hDZ₁ y hy))
    · obtain ⟨y, hy, hgy, h6, h7⟩ := h3 g hg
      simpa using h6.norm.add h7.norm
    · have h6 : Tendsto (fun p : ℝ × Y => imQ (v p.1 p.2) - imQ (v₁ p.1 p.2)) l (𝓝 0) :=
        tendsto_sub_of_ultrafilter fun g hg => by
          obtain ⟨y, hy, hgy, -⟩ := h3 g hg
          refine ⟨_, hv.tendsto_late (σ := fun t y => imQ (v t y)) hς (hl.mono_left hg) hgy hwc, ?_⟩
          rw [hww y hy]
          exact hv₁.tendsto_late (σ := fun t y => imQ (v₁ t y)) hς (hl.mono_left hg) hgy hwc₁
      refine tendsto_pi_nhds.2 fun k => squeeze_zero_norm (fun p => ?_) (by simpa using h6.norm)
      exact (abs_apply_le_norm_imQ _ k).trans_eq (congrArg norm (map_sub imQCLM _ _))
    · have h6 : Tendsto (fun p => (π (foot p) - (p.1 / c : ℝ) * Complex.I) -
          (π₁ (foot₁ p) - (p.1 / c : ℝ) * Complex.I)) l (𝓝 0) :=
        tendsto_sub_of_ultrafilter fun g hg => by
          obtain ⟨y, hy, hgy, h6, h7⟩ := h3 g hg
          exact ⟨_, (h4 g hg hy hgy h6).1, (h5 g hg hy hgy h7).1⟩
      exact h6.congr fun p => sub_sub_sub_cancel_right _ _ _
    · obtain ⟨y, hy, hgy, h6, h7⟩ := h3 g hg
      exact ⟨_, (h4 g hg hy hgy h6).2.1, (h5 g hg hy hgy h7).2.1⟩
    · obtain ⟨y, hy, hgy, h6, h7⟩ := h3 g hg
      exact ⟨_, (h4 g hg hy hgy h6).2.2.1, (h5 g hg hy hgy h7).2.2.1⟩
    · obtain ⟨y, hy, hgy, h6, h7⟩ := h3 g hg
      exact ⟨_, (h4 g hg hy hgy h6).2.2.2, (h5 g hg hy hgy h7).2.2.2⟩
  · intro N
    obtain ⟨T, hT⟩ := h.exists_le hc hς hd hσ hχ N
    obtain ⟨T', hT'⟩ := h₁.exists_le hc hς hd₁ hσ₁ hχ N
    exact ⟨max T T', fun p => ⟨fun hp hs hTp => hT p (hp.trans_le e3) hs
      ((le_max_left _ _).trans hTp), fun hp hs hTp => hT' p (hp.trans_le e4) hs
        ((le_max_right _ _).trans hTp)⟩⟩

end SeibergWitten.VortexSurface
