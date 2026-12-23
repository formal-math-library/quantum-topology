/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.FieldHomotopy
import Canon.Lemmas.Skein.Wall.TangencyShift
import Canon.Lemmas.Skein.Wall.TwistClass

/-!
# Standard bands turned by full turns through the wall

Let a germ of a tangle be standard along a window of one of its cores about a wall parameter
`s₀`: the vertical band `ψ (s - s₀, 0, z₀ + t)` in a wall chart `ψ`.  A germ with the same
cores, equal to the standard germ off the window, is the germ *turned by `M` full turns* if
along the window its transversal is the vertical vector turned about the core by an angle which
vanishes near the two ends of the window and is `M` full turns at `s₀`.

The thin bands of a turned germ are equivalent, under the moves of the wall presentation, to
those of the standard germ, as soon as one full turn goes through the wall
(`Skein.KRel.HasFullTurn`): two germs turned by the same number of full turns are equivalent,
their angles being homotopic through such angles; the standard germ is turned by no full turn;
and for every `M` a germ turned by `M` full turns which is standard on a smaller window has a
full turn taken through the wall there, which gives a germ turned by `M + 1` full turns.
Induction on `M` in both directions concludes.

## Main definitions

* `Skein.KRel.HasFullTurn I o W n m`: a full turn of a standard band goes through the wall; the
  hypothesis of the results of this file about the moves of the wall presentation.
* `Skein.KRel.IsTurned I ψ c c' a a' k₀ s₀ δ z₀ M`: the germ `(c', a')` is the standard germ
  `(c, a)` turned by `M` full turns along the window.

## Main results

* `Skein.KRel.IsTurned.thinWallEquiv`: two germs turned by the same number of full turns have
  equivalent thin bands.
* `Skein.KRel.exists_isTurned_succ_of`: one more full turn.
* `Skein.KRel.thinWallEquiv_of_standard_twist_of`: a turned germ has thin bands equivalent to
  those of the standard germ.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-! ### A full turn through the wall -/

variable (I) in
/-- **A full turn goes through the wall**, as a statement about the germs of tangles with `n`
closed components and `m` arcs and the wall `W`.  Every germ `(c, a)` with cores in good
position which is exactly vertical at the wall and standard along a window of one core about a
wall parameter `s₀`, the vertical band `ψ (s - s₀, 0, z₀ + t)` over a straight segment across
the wall in a wall chart `ψ`, has two germs with the same cores, equal to it off the window,
which along the window are the bands `ψ ((s - s₀, 0, z₀) + t • ρ)` turned about the core,
`ρ = axisRot (θ (s - s₀)) (0, 0, 1)`, for two profiles `θ₁`, `θ₂` which vanish near the two
ends of the window, with `θ₁ 0 = 0` and `θ₂ 0 = 2 π`, and whose thin bands of small widths are
equivalent under the moves of the wall presentation. -/
def HasFullTurn (o : Manifold.Orientation I S) (W : Set S) (n m : ℕ) : Prop :=
  ∀ {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}, IsWallChart o W e ψ →
    ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
    IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a →
    ∀ {k₀ : Fin n ⊕ Fin m} {s₀ δ τ z₀ : ℝ}, 0 < δ → δ < 1 / 2 → 0 < τ →
    Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀) →
    (∀ s t, |s - s₀| ≤ δ → |t| ≤ τ → Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t]) →
    IsExactAtWall W c a τ →
    ∃ (θ₁ θ₂ : ℝ → ℝ) (c₁ c₂ : Fin n → ℝ × ℝ → S × ℝ) (a₁ a₂ : Fin m → ℝ × ℝ → S × ℝ)
      (τ' : ℝ), 0 < τ' ∧ ContDiff ℝ ∞ θ₁ ∧ ContDiff ℝ ∞ θ₂ ∧
      (∀ x, δ / 2 ≤ |x| → θ₁ x = 0 ∧ θ₂ x = 0) ∧ θ₁ 0 = 0 ∧ θ₂ 0 = 2 * Real.pi ∧
      IsTangleGerm I (I.boundary S) c₁ a₁ ∧ IsTangleGerm I (I.boundary S) c₂ a₂ ∧
      SameCores c₁ c a₁ a ∧ SameCores c₂ c a₂ a ∧
      EqOffArc c₁ c a₁ a k₀ (s₀ - δ) (s₀ + δ) ∧ EqOffArc c₂ c a₂ a k₀ (s₀ - δ) (s₀ + δ) ∧
      (∀ s t, |s - s₀| ≤ δ → |t| ≤ τ' → Sum.elim c₁ a₁ k₀ (s, t) =
        ψ (!₂[s - s₀, 0, z₀] + t • axisRot (θ₁ (s - s₀)) (EuclideanSpace.single 2 1))) ∧
      (∀ s t, |s - s₀| ≤ δ → |t| ≤ τ' → Sum.elim c₂ a₂ k₀ (s, t) =
        ψ (!₂[s - s₀, 0, z₀] + t • axisRot (θ₂ (s - s₀)) (EuclideanSpace.single 2 1))) ∧
      ThinWallEquiv o W c₁ c₂ a₁ a₂

/-! ### Turned germs and their classes -/

section Class

variable {s₀ δ τ z₀ : ℝ}

variable (I ψ) in
/-- The germ `(c', a')` is the germ `(c, a)` *turned by `M` full turns* along the window
`|s - s₀| ≤ δ` of the component `k₀`: it is a germ of a tangle with the cores of `(c, a)`, equal
to `(c, a)` off the window, and along the window, for small `t`, it is the band
`ψ ((s - s₀, 0, z₀) + t • ρ s)` whose transversal `ρ s` is the vertical vector turned about the
first axis by an angle `Θ s`, where `Θ` is a smooth function which vanishes near the two ends of
the window and is `M` full turns at `s₀`. -/
def IsTurned (c c' : Fin n → ℝ × ℝ → S × ℝ) (a a' : Fin m → ℝ × ℝ → S × ℝ)
    (k₀ : Fin n ⊕ Fin m) (s₀ δ z₀ : ℝ) (M : ℤ) : Prop :=
  IsTangleGerm I (I.boundary S) c' a' ∧ SameCores c' c a' a ∧
    EqOffArc c' c a' a k₀ (s₀ - δ) (s₀ + δ) ∧
    ∃ (Θ : ℝ → ℝ) (δ₁ τ' : ℝ), ContDiff ℝ ∞ Θ ∧ 0 < δ₁ ∧ δ₁ < δ ∧ 0 < τ' ∧
      (∀ s, δ₁ ≤ |s - s₀| → Θ s = 0) ∧ Θ s₀ = M * (2 * Real.pi) ∧
      ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ' → Sum.elim c' a' k₀ (s, t) =
        ψ (!₂[s - s₀, 0, z₀] + t • axisRot (Θ s) (EuclideanSpace.single 2 1))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A germ which is standard along a window is itself turned by no full turn. -/
theorem isTurned_zero (hg : IsTangleGerm I (I.boundary S) c a) (hδ : 0 < δ) (hτ : 0 < τ)
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t]) :
    IsTurned I ψ c c a a k₀ s₀ δ z₀ 0 := by
  refine ⟨hg, SameCores.refl c a, EqOffArc.refl c a k₀ _ _, fun _ => 0, δ / 2, τ, contDiff_const,
    by positivity, by linarith, hτ, fun _ _ => rfl, by simp, fun s t hs ht => ?_⟩
  rw [hstd s t hs ht, axisRot_zero, vec_add_smul_single]

/-- **Turned germs of one class have equivalent thin bands**: the angle of the one is carried
to the angle of the other through angles which are the same number of full turns at the wall
parameter. -/
theorem IsTurned.thinWallEquiv [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (hW : IsWallCurve I W) (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) (hτ : 0 < τ)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t])
    (hex : IsExactAtWall W c a τ) {M : ℤ} {c₁ c₂ : Fin n → ℝ × ℝ → S × ℝ}
    {a₁ a₂ : Fin m → ℝ × ℝ → S × ℝ} (h₁ : IsTurned I ψ c c₁ a a₁ k₀ s₀ δ z₀ M)
    (h₂ : IsTurned I ψ c c₂ a a₂ k₀ s₀ δ z₀ M) : ThinWallEquiv o W c₁ c₂ a₁ a₂ := by
  obtain ⟨hg₁, hcore₁, hoff₁, Θ₁, δ₁, τ₁, hΘ₁, hδ₁, hδ₁', hτ₁, hend₁, hs₁, haff₁⟩ := h₁
  obtain ⟨hg₂, hcore₂, hoff₂, Θ₂, δ₂, τ₂, hΘ₂, hδ₂, hδ₂', hτ₂, hend₂, hs₂, haff₂⟩ := h₂
  have hfib : ∀ s, |s - s₀| ≤ δ → Fibred.fibreInv ψ (core c a k₀ s) = !₂[s - s₀, 0, z₀] :=
    fun s hs => hψ.fibreInv_core_of_standard hτ.le hstd hs
  have hs₀ : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  refine thinWallEquiv_of_field_homotopy hE o hW hψ hg hgood (δ₁ := max δ₁ δ₂)
    (lt_max_of_lt_left hδ₁) (max_lt hδ₁' hδ₂') hδ2 hτ hwin
    (fun s hs => hψ.core_mem_source_of_standard hτ.le hstd hs)
    (fun s hs => by
      rw [hψ.deriv_chart_core_of_standard hg hδ hτ.le hwin hstd hs]
      exact one_ne_zero)
    ((hψ.core_mem_wall_iff_of_standard hτ.le hstd hs₀).2 rfl) hex
    (α := fun _ => EuclideanSpace.single 2 1)
    (fun s t hs ht => by rw [hfib s hs, hstd s t hs ht, vec_add_smul_single])
    (F := fun r s => axisRot ((1 - r) * Θ₁ s + r * Θ₂ s) (EuclideanSpace.single 2 1))
    (fun r _ => ((contDiff_const.mul hΘ₁).add (contDiff_const.mul hΘ₂)).axisRot contDiff_const)
    ((((continuous_const.sub continuous_fst).mul (hΘ₁.continuous.comp continuous_snd)).add
      (continuous_fst.mul (hΘ₂.continuous.comp continuous_snd))).continuousOn.axisRot
        continuousOn_const)
    (fun r _ s => by simp) (fun r _ s _ => fun h => single_two_ne_zero (axisRot_eq_zero_iff.1 h))
    (fun r _ s hs _ => by
      rw [hend₁ s ((le_max_left _ _).trans hs), hend₂ s ((le_max_right _ _).trans hs)]
      simp)
    (fun r _ => ⟨1, one_pos, by
      rw [hs₁, hs₂, one_smul]
      have : (1 - r) * (M * (2 * Real.pi)) + r * (M * (2 * Real.pi)) = M * (2 * Real.pi) := by
        ring
      rw [this, axisRot_int_mul_two_pi]⟩)
    hg₁ hg₂ hcore₁ hcore₂ hoff₁ hoff₂ hτ₁ hτ₂
    (fun s t hs ht => by
      rw [hfib s hs, haff₁ s t hs ht]
      simp)
    (fun s t hs ht => by
      rw [hfib s hs, haff₂ s t hs ht]
      simp)

/-- **One more full turn.**  For every integer `M` there are a germ turned by `M` full turns and
a germ turned by `M + 1` full turns whose thin bands are equivalent: the first is standard on a
smaller window, where a full turn is taken through the wall. -/
theorem exists_isTurned_succ_of (hmodel : HasFullTurn I o W n m) (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) (hτ : 0 < τ)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t])
    (hex : IsExactAtWall W c a τ) (M : ℤ) :
    ∃ (c₁ c₂ : Fin n → ℝ × ℝ → S × ℝ) (a₁ a₂ : Fin m → ℝ × ℝ → S × ℝ),
      IsTurned I ψ c c₁ a a₁ k₀ s₀ δ z₀ M ∧ IsTurned I ψ c c₂ a a₂ k₀ s₀ δ z₀ (M + 1) ∧
        ThinWallEquiv o W c₁ c₂ a₁ a₂ := by
  have hfib : ∀ s, |s - s₀| ≤ δ → Fibred.fibreInv ψ (core c a k₀ s) = !₂[s - s₀, 0, z₀] :=
    fun s hs => hψ.fibreInv_core_of_standard hτ.le hstd hs
  have hs₀ : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hsrc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), (core c a k₀ s).1 ∈ e.source := fun s hs =>
    hψ.core_mem_source_of_standard hτ.le hstd hs
  have htr : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), deriv (fun s' => e (core c a k₀ s').1 0) s ≠ 0 := by
    intro s hs
    rw [hψ.deriv_chart_core_of_standard hg hδ hτ.le hwin hstd hs]
    exact one_ne_zero
  have hδ4 : (0 : ℝ) < δ / 4 := by positivity
  obtain ⟨ρ, hρ, -, hρ1, hρ0⟩ := exists_contDiff_bump_abs_sub s₀ hδ4
  have hρs₀ : ρ s₀ = 1 := hρ1 s₀ (by simpa using hδ4.le)
  -- a germ turned by `M` full turns which is standard on the window of radius `δ / 4`
  obtain ⟨cg, ag, τg, hτg, hgg, hcoreg, hoffg, haffg⟩ :=
    exists_affine_germ_of_field hψ hg (δ₁ := δ / 2) (by positivity) (by linarith) hδ2 hτ hwin
      hsrc htr (α := fun _ => EuclideanSpace.single 2 1)
      (β := fun s => axisRot (M * (2 * Real.pi) * ρ s) (EuclideanSpace.single 2 1))
      (fun s t hs ht => by rw [hfib s hs, hstd s t hs ht, vec_add_smul_single])
      ((contDiff_const.mul hρ).axisRot contDiff_const) (fun s => by simp)
      (fun s _ h => single_two_ne_zero (axisRot_eq_zero_iff.1 h))
      (fun s hs _ => by
        rw [hρ0 s (by linarith), mul_zero, axisRot_zero])
  have hstdg : ∀ s t, |s - s₀| ≤ δ / 4 → |t| ≤ min τ τg →
      Sum.elim cg ag k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t] := by
    intro s t hs ht
    have hs' : |s - s₀| ≤ δ := hs.trans (by linarith)
    rw [haffg s t hs' (ht.trans (min_le_right _ _)), hfib s hs', hρ1 s hs, mul_one,
      axisRot_int_mul_two_pi, vec_add_smul_single]
  -- it is exactly vertical at the wall
  have hexg : IsExactAtWall W cg ag (min τ τg) :=
    isExactAtWall_of_affine hψ hgg hex hcoreg hδ.le hoffg (hwin.trans interior_subset) hsrc htr
      ((hψ.mem_wall_iff _ (hsrc s₀ hs₀)).1
        ((hψ.core_mem_wall_iff_of_standard hτ.le hstd hs₀).2 rfl)) one_pos
      fun t ht => by
        rw [haffg s₀ t (by simpa using hδ.le) ht, hρs₀, mul_one, axisRot_int_mul_two_pi, one_smul]
  -- a full turn through the wall on the smaller window
  obtain ⟨θ₁, θ₂, c₁, c₂, a₁, a₂, τ', hτ', hθ₁, hθ₂, hθend, hθ₁0, hθ₂0, hg₁, hg₂, hcore₁, hcore₂,
      hoff₁, hoff₂, haff₁, haff₂, hequiv⟩ :=
    hmodel hψ hgg (IsCoreGood.of_sameCores_on hg hgood hcoreg)
      (δ := δ / 4) hδ4 (by linarith) (lt_min hτ hτg)
      ((Icc_subset_Icc (by linarith) (by linarith)).trans hwin) hstdg hexg
  have hturn : ∀ {c' : Fin n → ℝ × ℝ → S × ℝ} {a' : Fin m → ℝ × ℝ → S × ℝ} {θ : ℝ → ℝ} {N : ℤ},
      ContDiff ℝ ∞ θ → (∀ x, δ / 4 / 2 ≤ |x| → θ x = 0) →
      M * (2 * Real.pi) + θ 0 = N * (2 * Real.pi) → IsTangleGerm I (I.boundary S) c' a' →
      SameCores c' cg a' ag → EqOffArc c' cg a' ag k₀ (s₀ - δ / 4) (s₀ + δ / 4) →
      (∀ s t, |s - s₀| ≤ δ / 4 → |t| ≤ τ' → Sum.elim c' a' k₀ (s, t) =
        ψ (!₂[s - s₀, 0, z₀] + t • axisRot (θ (s - s₀)) (EuclideanSpace.single 2 1))) →
      IsTurned I ψ c c' a a' k₀ s₀ δ z₀ N := by
    intro c' a' θ N hθ hθe hθ0 hg' hcore' hoff' haff'
    refine ⟨hg', hcore'.trans hcoreg,
      (hoff'.mono (by linarith) (by linarith)).trans hoffg,
      fun s => M * (2 * Real.pi) * ρ s + θ (s - s₀), δ / 2, min τ' τg,
      (contDiff_const.mul hρ).add (hθ.comp (contDiff_id.sub contDiff_const)), by positivity,
      by linarith, lt_min hτ' hτg, fun s hs => ?_, ?_, fun s t hs ht => ?_⟩
    · beta_reduce
      rw [hρ0 s (by linarith), hθe (s - s₀) (by linarith)]
      simp
    · beta_reduce
      rw [hρs₀, sub_self, mul_one, hθ0]
    · beta_reduce
      by_cases hs4 : |s - s₀| ≤ δ / 4
      · rw [haff' s t hs4 (ht.trans (min_le_left _ _)), hρ1 s hs4, mul_one, axisRot_add,
          axisRot_int_mul_two_pi]
      · have hsdom : s ∈ coreDom (n := n) (m := m) k₀ :=
          interior_subset (hwin (abs_sub_le_iff_mem_Icc.1 hs))
        rw [hoff' k₀ s hsdom (not_exists_sameParam_Icc (by linarith) hs (not_le.1 hs4)) t,
          haffg s t hs (ht.trans (min_le_right _ _)), hfib s hs,
          hθe (s - s₀) (by linarith [not_le.1 hs4]), add_zero]
  exact ⟨c₁, c₂, a₁, a₂, hturn hθ₁ (fun x hx => (hθend x hx).1) (by rw [hθ₁0, add_zero]) hg₁
    hcore₁ hoff₁ haff₁, hturn hθ₂ (fun x hx => (hθend x hx).2)
    (by rw [hθ₂0]; push_cast; ring) hg₂ hcore₂ hoff₂ haff₂, hequiv⟩

/-- **A standard band turned by full turns through the wall.**  Let the germ `(c, a)`, with
cores in good position and exactly vertical at the wall, be standard along a window about a wall
parameter `s₀`: the vertical band `ψ (s - s₀, 0, z₀ + t)`.  A germ with the same cores, equal to
`(c, a)` off the window, which along the window is the band turned about the core by the angle
`Θ s`, where `Θ` vanishes near the two ends of the window and `Θ s₀` is a multiple of the full
turn, has thin bands equivalent to those of `(c, a)`. -/
theorem thinWallEquiv_of_standard_twist_of [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hmodel : HasFullTurn I o W n m)
    (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a)
    {k₀ : Fin n ⊕ Fin m} {s₀ δ δ₁ τ z₀ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ) (hδ2 : δ < 1 / 2)
    (hτ : 0 < τ)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t])
    (hex : IsExactAtWall W c a τ)
    (hg' : IsTangleGerm I (I.boundary S) c' a') (hcore : SameCores c' c a' a)
    (hoff : EqOffArc c' c a' a k₀ (s₀ - δ) (s₀ + δ))
    {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) (hΘend : ∀ s, δ₁ ≤ |s - s₀| → Θ s = 0)
    {M : ℤ} (hΘs₀ : Θ s₀ = M * (2 * Real.pi))
    (haff : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ → Sum.elim c' a' k₀ (s, t) =
      ψ (!₂[s - s₀, 0, z₀] + t • axisRot (Θ s) (EuclideanSpace.single 2 1))) :
    ThinWallEquiv o W c c' a a' := by
  have hδ0 : 0 < δ := hδ₁.trans hδ
  -- all germs turned by `M` full turns are equivalent to `(c, a)`
  have key : ∀ M : ℤ, ∀ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
      IsTurned I ψ c c' a a' k₀ s₀ δ z₀ M → ThinWallEquiv o W c c' a a' := by
    intro M
    induction M using Int.induction_on with
    | zero =>
      intro c' a' h
      exact (isTurned_zero hg hδ0 hτ hstd).thinWallEquiv hE o hW hψ hg hgood hδ0 hδ2 hτ hwin
        hstd hex h
    | succ N ih =>
      intro c' a' h
      obtain ⟨c₁, c₂, a₁, a₂, h₁, h₂, h₁₂⟩ :=
        exists_isTurned_succ_of hmodel hψ hg hgood hδ0 hδ2 hτ hwin hstd hex (N : ℤ)
      exact ((ih c₁ a₁ h₁).trans h₁.1 h₁₂).trans h₂.1
        (h₂.thinWallEquiv hE o hW hψ hg hgood hδ0 hδ2 hτ hwin hstd hex h)
    | pred N ih =>
      intro c' a' h
      obtain ⟨c₁, c₂, a₁, a₂, h₁, h₂, h₁₂⟩ :=
        exists_isTurned_succ_of hmodel hψ hg hgood hδ0 hδ2 hτ hwin hstd hex (-(N : ℤ) - 1)
      rw [sub_add_cancel] at h₂
      exact ((ih c₂ a₂ h₂).trans h₂.1 h₁₂.symm).trans h₁.1
        (h₁.thinWallEquiv hE o hW hψ hg hgood hδ0 hδ2 hτ hwin hstd hex h)
  exact key M c' a' ⟨hg', hcore, hoff, Θ, δ₁, τ, hΘ, hδ₁, hδ, hτ, hΘend, hΘs₀, haff⟩

end Class

end Skein.KRel
