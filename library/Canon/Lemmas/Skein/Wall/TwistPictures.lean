/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.OffWallArc
import Canon.Lemmas.Skein.Wall.ThinWidth
import Canon.Lemmas.Skein.Wall.TwistBox
import Canon.Lemmas.Skein.Wall.TwistCurlIsotopy
import Canon.Lemmas.Skein.Wall.TwistGerms
import Canon.Lemmas.Skein.Wall.TwistThroughWall

/-!
# A full turn goes through the wall

A germ of a tangle is the standard vertical band along a window of one core which crosses the
wall, over a wall chart.  This file gives the two pictures of the twist move at the wall: two
germs which coincide with the given one off the window and are there bands turned about the
core, the first one with no turn at the wall parameter and the second one with a full turn
there, whose thin bands are equivalent under the moves of the wall presentation.

The chart is rescaled in the base, so that the window is long and has a free box
(`Skein.KRel.exists_rescaled_window`).  A full turn is undone far on the right of the wall; the
first germ has a further full turn on the right of the wall, between the wall and the far turn,
and the second one has it on the left of the wall.  A full turn beside the wall is a curl
(`Skein.KRel.IsCurl.thinWallEquiv_twist`), and a curl goes through the wall
(`Skein.KRel.IsCurl.thinWallEquiv_through`):

    turn on the right  ~  curl on the right  ~  curl on the left  ~  turn on the left

## Main definitions

* `Skein.KRel.turnAngle`: the profile of a full turn about a place of the window.

## Main results

* `Skein.KRel.IsCurl.exists_thinWallEquiv_turn_curl`: a full turn and a curl implanted at the
  same place beside the wall have equivalent thin bands.
* `Skein.KRel.elim_eq_axisRot_of_turns`: the window formula of the germs with the turns.
* `Skein.KRel.exists_thinWallEquiv_twist`: the two pictures.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### The step -/

/-- The smooth step which is `0` up to `-2` and `1` from `2` on. -/
def turnStep (x : ℝ) : ℝ :=
  Real.smoothTransition ((x + 2) / 4)

/-- The step is smooth. -/
theorem contDiff_turnStep : ContDiff ℝ ∞ turnStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

/-- The step vanishes up to `-2`. -/
theorem turnStep_of_le {x : ℝ} (hx : x ≤ -2) : turnStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step is `1` from `2` on. -/
theorem turnStep_of_ge {x : ℝ} (hx : 2 ≤ x) : turnStep x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The profile of a full turn about the point `d`: `0` up to `d - 2`, the full turn from
`d + 2` on. -/
def turnAngle (d x : ℝ) : ℝ :=
  2 * Real.pi * turnStep (x - d)

/-- The profile of a full turn is smooth. -/
theorem contDiff_turnAngle (d : ℝ) : ContDiff ℝ ∞ (turnAngle d) :=
  contDiff_const.mul (contDiff_turnStep.comp (contDiff_id.sub contDiff_const))

/-- The profile of a full turn vanishes up to `d - 2`. -/
theorem turnAngle_of_le {d x : ℝ} (hx : x ≤ d - 2) : turnAngle d x = 0 := by
  rw [turnAngle, turnStep_of_le (by linarith), mul_zero]

/-- The profile of a full turn is the full turn from `d + 2` on. -/
theorem turnAngle_of_ge {d x : ℝ} (hx : d + 2 ≤ x) : turnAngle d x = 2 * Real.pi := by
  rw [turnAngle, turnStep_of_ge (by linarith), mul_one]

/-! ### Bands in a rescaled chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e e' : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The twisted band of a chart rescaled in the base by the factor `ℓ`, with the transversal
`(0, sin θ / ℓ, cos θ)`, is the band of the given chart turned about its core by the angle
`θ`, for every angle with the same sine and cosine. -/
theorem apply_twistGerm_of_rescale {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (hψ' : ∀ q, ψ' q = ψ !₂[ℓ * q 0, ℓ * q 1, q 2]) (θ : ℝ → ℝ) (z₀ x t : ℝ) {ϑ : ℝ}
    (hs : Real.sin ϑ = Real.sin (θ x)) (hc : Real.cos ϑ = Real.cos (θ x)) :
    ψ' (twistGerm (1 / ℓ) θ z₀ (x, t)) =
      ψ (!₂[ℓ * x, 0, z₀] + t • axisRot ϑ (EuclideanSpace.single 2 1)) := by
  rw [hψ', axisRot_single_two, hs, hc]
  congr 1
  ext i
  fin_cases i
  · simp [twistGerm]
  · simp [twistGerm]
    field_simp
  · simp [twistGerm]

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- A parameter of a window shorter than `1` which is not a parameter of an arc of the window
is not the same point of the tangle as a parameter of the arc. -/
theorem not_exists_sameParam_of_notMem {k : Fin n ⊕ Fin m} {s s₁ s₂ p q : ℝ} (hpq : q - p < 1)
    (hs : s ∈ Icc p q) (h12 : Icc s₁ s₂ ⊆ Icc p q) (hns : s ∉ Icc s₁ s₂) :
    ¬∃ s' ∈ Icc s₁ s₂, SameParam k k s s' := by
  rintro ⟨s', hs', -, rfl | ⟨-, z, rfl⟩⟩
  · exact hns hs'
  · have h1 := h12 hs'
    have hz : |(z : ℝ)| < 1 := abs_lt.2 ⟨by linarith [h1.1, hs.2], by linarith [h1.2, hs.1]⟩
    have hz0 : z = 0 := by
      have : |z| < 1 := by exact_mod_cast hz
      exact Int.abs_lt_one_iff.1 this
    subst hz0
    simp only [Int.cast_zero, add_zero] at hs'
    exact hns hs'

/-- The base charts of a wall chart and of the chart rescaled in the base have the same
centre. -/
theorem symm_zero_eq_of_rescale (hψ : IsWallChart o W e ψ) (hψ₁ : IsWallChart o W e' ψ')
    {ℓ : ℝ} (hψ' : ∀ q, ψ' q = ψ !₂[ℓ * q 0, ℓ * q 1, q 2]) : e'.symm 0 = e.symm 0 := by
  have h0 : (!₂[(0 : EuclideanSpace ℝ (Fin 3)) 0, (0 : EuclideanSpace ℝ (Fin 3)) 1] :
      EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    fin_cases i <;> simp
  have h1 := hψ₁.isFibreChart.proj 0
  have h2 := hψ.isFibreChart.proj 0
  rw [h0] at h1 h2
  rw [← h1, ← h2, hψ']
  congr 2
  ext i
  fin_cases i <;> simp

end Chart

/-! ### The pictures -/

section Pictures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

variable {o : Manifold.Orientation I S} {W : Set S}
  {e e' : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c cF cT : Fin n → ℝ × ℝ → S × ℝ} {a aF aT : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- **A twist and a curl at the same place.**  Let the germ `(c, a)`, with cores in good
position and exactly vertical at the wall, be standard along the window `|x| ≤ 10` of a wall
chart, with a free box.  For a place `d` with `3 < |d| ≤ 7`, beside the wall, the germ with a
full turn implanted at `d` and the germ with the curl implanted at `d` have equivalent thin
bands. -/
theorem IsCurl.exists_thinWallEquiv_turn_curl [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (hW : IsWallCurve I W) {Xc Yc Zc : ℝ → ℝ}
    {sE sW ρ η : ℝ} (hcurl : IsCurl Xc Yc Zc sE sW ρ) (hZη : ∀ s, |Zc s| ≤ η)
    (hYE : deriv Yc sE < 0) (hYW : 0 < deriv Yc sW)
    (hZpos : ∀ s ∈ Icc sE sW, 0 < deriv Zc s) (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a)
    {s₀ ℓ τ τe z₀ H d : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * 20 < 1) (hτ : 0 < τ) (hτe : 0 < τe)
    (hηH : η < H) (hd : 3 < |d|) (hd7 : |d| ≤ 7)
    (hwin : Icc (s₀ + ℓ * (-10)) (s₀ + ℓ * 10) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hex : IsExactAtWall W c a τe)
    (hstd : ∀ x ∈ Icc (-10 : ℝ) 10, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ !₂[x, 0, z₀ + t])
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∈ ψ '' {q | q 0 ∈ Icc (-10 : ℝ) 10 ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
      ∃ x ∈ Icc (-10 : ℝ) 10, SameParam k k₀ s (s₀ + ℓ * x)) :
    ∃ (cT cC : Fin n → ℝ × ℝ → S × ℝ) (aT aC : Fin m → ℝ × ℝ → S × ℝ) (τ' : ℝ), 0 < τ' ∧
      IsTangleGerm I (I.boundary S) cT aT ∧ IsTangleGerm I (I.boundary S) cC aC ∧
      SameCores cT c aT a ∧
      EqOffArc cT c aT a k₀ (s₀ + ℓ * (d - 5 / 2)) (s₀ + ℓ * (d + 5 / 2)) ∧
      EqOffArc cC c aC a k₀ (s₀ + ℓ * (d - 5 / 2)) (s₀ + ℓ * (d + 5 / 2)) ∧
      (∀ x ∈ Icc (-10 : ℝ) 10, ∀ t, |t| ≤ τ' →
        Sum.elim cT aT k₀ (s₀ + ℓ * x, t) = ψ (twistGerm (1 / ℓ) (turnAngle d) z₀ (x, t))) ∧
      (∀ x ∈ Icc (-10 : ℝ) 10, ∀ t, |t| ≤ τ' →
        Sum.elim cC aC k₀ (s₀ + ℓ * x, t) = ψ (curlGerm Xc Yc Zc z₀ d (x, t))) ∧
      ThinWallEquiv o W cT cC aT aC := by
  have hd7' := abs_le.1 hd7
  have hH : 0 < H := lt_of_le_of_lt ((abs_nonneg _).trans (hZη 0)) hηH
  have hy : (-10 : ℝ) < d - 5 / 2 ∧ d - 5 / 2 < d + 5 / 2 ∧ d + 5 / 2 < 10 :=
    ⟨by linarith [hd7'.1], by linarith, by linarith [hd7'.2]⟩
  have hlt' : ℓ * (10 - (-10)) < 1 := by linarith
  -- the germ with the twist
  obtain ⟨cT, aT, τT, hτT, hgT, hcoreT, hoffT, hformT⟩ :=
    exists_germ_twistGerm hψ hg hℓ hlt' hτ hH hy hwin hstd hfree (one_div_ne_zero hℓ.ne')
      (contDiff_turnAngle d) (fun x hx => by
        by_cases hx1 : d - 5 / 2 < x
        · have hx2 : d + 5 / 2 ≤ x := not_lt.1 fun h => hx ⟨hx1, h⟩
          rw [turnAngle_of_ge (by linarith)]
          exact ⟨Real.sin_two_pi, Real.cos_two_pi⟩
        · rw [turnAngle_of_le (by linarith [not_lt.1 hx1])]
          exact ⟨Real.sin_zero, Real.cos_zero⟩)
  -- the germ with the curl
  obtain ⟨cC, aC, τC, hτC, hgC, hoffC, hformC⟩ :=
    hcurl.exists_germ_curlGerm hψ hg hℓ hlt' hτ hy hwin hstd hfree hZη hηH
      (by linarith : d - 5 / 2 ≤ d - 2) (by linarith : d + 2 ≤ d + 5 / 2)
  set τ' : ℝ := min (min τT τC) τe with hτ'def
  have hτ' : 0 < τ' := lt_min (lt_min hτT hτC) hτe
  have hτ'T : τ' ≤ τT := (min_le_left _ _).trans (min_le_left _ _)
  have hτ'C : τ' ≤ τC := (min_le_left _ _).trans (min_le_right _ _)
  have hsub : Icc (d - 3) (d + 3) ⊆ Icc (-10 : ℝ) 10 :=
    Icc_subset_Icc (by linarith [hd7'.1]) (by linarith [hd7'.2])
  refine ⟨cT, cC, aT, aC, τ', hτ', hgT, hgC, hcoreT, hoffT, hoffC,
    fun x hx t ht => hformT x hx t (ht.trans hτ'T), fun x hx t ht => hformC x hx t (ht.trans hτ'C),
    ?_⟩
  -- the twist is off the wall
  have hnoT : ∀ s ∈ Icc (s₀ + ℓ * (d - 5 / 2)) (s₀ + ℓ * (d + 5 / 2)),
      (core cT aT k₀ s).1 ∉ W := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := exists_eq_add_mul_of_mem_Icc hℓ hs
    rw [core_eq_elim, hformT x ⟨by linarith [hx.1], by linarith [hx.2]⟩ 0
      (by simpa using hτT.le), twistGerm_apply_zero, hψ.fst_mem_wall_iff]
    intro hx0
    have hx0' : x = 0 := by simpa using hx0
    rw [hx0'] at hx
    rcases lt_abs.1 hd with h | h
    · linarith [hx.1]
    · linarith [hx.2]
  have hexT : IsExactAtWall W cT aT τ' :=
    (isExactAtWall_of_eqOffArc_of_core_notMem hgT hex hoffT hnoT).mono (min_le_right _ _)
  have hmul1 : ℓ * (d - 3) ≤ ℓ * (d - 5 / 2) := mul_le_mul_of_nonneg_left (by linarith) hℓ.le
  have hmul2 : ℓ * (d + 5 / 2) ≤ ℓ * (d + 3) := mul_le_mul_of_nonneg_left (by linarith) hℓ.le
  have hmul3 : ℓ * (-10) ≤ ℓ * (d - 3) :=
    mul_le_mul_of_nonneg_left (by linarith [hd7'.1]) hℓ.le
  have hmul4 : ℓ * (d + 3) ≤ ℓ * 10 := mul_le_mul_of_nonneg_left (by linarith [hd7'.2]) hℓ.le
  refine hcurl.thinWallEquiv_twist hE o hW hZη hYE hYW hZpos hψ hgT hgC
    (hgood.of_sameCores_on hg hcoreT) hℓ (by linarith) hτ' (one_div_pos.2 hℓ) hηH hd
    ((Icc_subset_Icc (by linarith) (by linarith)).trans hwin) hexT ?_ (contDiff_turnAngle d)
    (fun x hx => turnAngle_of_le hx) (fun x hx => turnAngle_of_ge hx)
    ((hoffT.trans hoffC.symm).mono (by linarith) (by linarith))
    (fun x hx t ht => hformT x (hsub hx) t (ht.trans hτ'T))
    (fun x hx t ht => hformC x (hsub hx) t (ht.trans hτ'C))
  -- the free box of the shorter window
  intro k s hs hmem
  rw [hcoreT k s hs] at hmem
  exact exists_sameParam_of_subset hψ hg
    (Q := {q | q 0 ∈ Icc (-10 : ℝ) 10 ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H})
    (Q' := {q | q 0 ∈ Icc (d - 3) (d + 3) ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H})
    (fun q hq => ⟨hsub hq.1, hq.2⟩) hfree (γ := fun x => !₂[x, 0, z₀])
    (fun x hx => by rw [core_eq_elim, hstd x hx 0 (by simpa using hτ.le), add_zero])
    (fun x _ hq => by simpa using hq.1) k s hs hmem

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **The window formula of a turned germ.**  Let the germ `(cF, aF)` be the germ `(c, a)`,
standard along the window `|s - s₀| ≤ δ` in the chart `ψ`, with a full turn undone about the
place `14` of the rescaled chart `ψ'`, and let `(cT, aT)` be `(cF, aF)` with a full turn about
the place `d`, `|d| ≤ 7`.  Then along the whole window `(cT, aT)` is the band of the chart `ψ`
turned about its core by the difference of the two profiles. -/
theorem elim_eq_axisRot_of_turns {s₀ ℓ δ τ τF τT z₀ d : ℝ} (hℓ : 0 < ℓ) (hℓδ : ℓ * 36 ≤ δ)
    (hδ2 : δ < 1 / 2)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hψ' : ∀ q, ψ' q = ψ !₂[ℓ * q 0, ℓ * q 1, q 2])
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t])
    (hoffF : EqOffArc cF c aF a k₀ (s₀ + ℓ * 11) (s₀ + ℓ * 17))
    (hformF : ∀ x ∈ Icc (-18 : ℝ) 18, ∀ t, |t| ≤ τF → Sum.elim cF aF k₀ (s₀ + ℓ * x, t) =
      ψ' (twistGerm (1 / ℓ) (fun x => 2 * Real.pi - turnAngle 14 x) z₀ (x, t)))
    (hd : |d| ≤ 7)
    (hoffT : EqOffArc cT cF aT aF k₀ (s₀ + ℓ * (d - 5 / 2)) (s₀ + ℓ * (d + 5 / 2)))
    (hformT : ∀ x ∈ Icc (-10 : ℝ) 10, ∀ t, |t| ≤ τT → Sum.elim cT aT k₀ (s₀ + ℓ * x, t) =
      ψ' (twistGerm (1 / ℓ) (turnAngle d) z₀ (x, t)))
    {s t : ℝ} (hs : |s - s₀| ≤ δ) (ht : |t| ≤ min (min τT τF) τ) :
    Sum.elim cT aT k₀ (s, t) = ψ (!₂[s - s₀, 0, z₀] +
      t • axisRot (turnAngle d ((s - s₀) / ℓ) - turnAngle 14 ((s - s₀) / ℓ))
        (EuclideanSpace.single 2 1)) := by
  have hd' := abs_le.1 hd
  have htT : |t| ≤ τT := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htF : |t| ≤ τF := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htτ : |t| ≤ τ := ht.trans (min_le_right _ _)
  have hsI : s ∈ Icc (s₀ - δ) (s₀ + δ) := abs_sub_le_iff_mem_Icc.1 hs
  have hsdom : s ∈ coreDom (n := n) (m := m) k₀ := interior_subset (hwin hsI)
  obtain ⟨x, rfl⟩ : ∃ x, s = s₀ + ℓ * x := ⟨(s - s₀) / ℓ, by field_simp; ring⟩
  have hxδ : |ℓ * x| ≤ δ := by rwa [add_sub_cancel_left] at hs
  have hxδ' := abs_le.1 hxδ
  simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hℓ.ne']
  by_cases h10 : |x| ≤ 10
  · -- inside the window of the four germs
    have h10' := abs_le.1 h10
    rw [hformT x h10' t htT]
    refine apply_twistGerm_of_rescale hℓ.ne' hψ' _ z₀ x t ?_ ?_ <;>
      rw [turnAngle_of_le (show x ≤ 14 - 2 by linarith [h10'.2]), sub_zero]
  · -- outside: the germ is the germ with the far turn
    have h10' : 10 < |x| := not_le.1 h10
    have hnin : ¬∃ s' ∈ Icc (s₀ + ℓ * (d - 5 / 2)) (s₀ + ℓ * (d + 5 / 2)),
        SameParam k₀ k₀ (s₀ + ℓ * x) s' := by
      have h1 : ℓ * (d - 5 / 2) ≤ ℓ * (19 / 2) := mul_le_mul_of_nonneg_left (by linarith) hℓ.le
      have h2 : ℓ * (-(19 / 2)) ≤ ℓ * (d - 5 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hℓ.le
      have h3 : ℓ * (d + 5 / 2) ≤ ℓ * (19 / 2) := mul_le_mul_of_nonneg_left (by linarith) hℓ.le
      refine not_exists_sameParam_of_notMem (p := s₀ - δ) (q := s₀ + δ) (by linarith) hsI
        (Icc_subset_Icc (by linarith) (by linarith)) fun hmem => ?_
      obtain ⟨x', hx', hxx⟩ := exists_eq_add_mul_of_mem_Icc hℓ hmem
      have hxx' : x = x' := mul_left_cancel₀ hℓ.ne' (add_left_cancel hxx)
      rw [← hxx'] at hx'
      rcases lt_abs.1 h10' with h | h
      · linarith [hx'.2]
      · linarith [hx'.1]
    rw [hoffT k₀ _ hsdom hnin t]
    by_cases h18 : |x| ≤ 18
    · have h18' := abs_le.1 h18
      rw [hformF x h18' t htF]
      rcases lt_abs.1 h10' with h | h
      · refine apply_twistGerm_of_rescale hℓ.ne' hψ' _ z₀ x t ?_ ?_ <;>
          rw [turnAngle_of_ge (show d + 2 ≤ x by linarith)]
      · refine apply_twistGerm_of_rescale hℓ.ne' hψ' _ z₀ x t ?_ ?_ <;>
          rw [turnAngle_of_le (show x ≤ d - 2 by linarith),
            turnAngle_of_le (show x ≤ 14 - 2 by linarith), sub_zero, sub_zero]
        · rw [Real.sin_zero, Real.sin_two_pi]
        · rw [Real.cos_zero, Real.cos_two_pi]
    · -- beyond the far turn the germ is the given one
      have h18' : 18 < |x| := not_le.1 h18
      have hnin' : ¬∃ s' ∈ Icc (s₀ + ℓ * 11) (s₀ + ℓ * 17),
          SameParam k₀ k₀ (s₀ + ℓ * x) s' := by
        refine not_exists_sameParam_of_notMem (p := s₀ - δ) (q := s₀ + δ) (by linarith) hsI
          (Icc_subset_Icc (by linarith) (by linarith)) fun hmem => ?_
        obtain ⟨x', hx', hxx⟩ := exists_eq_add_mul_of_mem_Icc hℓ hmem
        have hxx' : x = x' := mul_left_cancel₀ hℓ.ne' (add_left_cancel hxx)
        rw [← hxx'] at hx'
        rcases lt_abs.1 h18' with h | h
        · linarith [hx'.2]
        · linarith [hx'.1]
      rw [hoffF k₀ _ hsdom hnin' t, hstd _ t hs htτ, add_sub_cancel_left]
      have hang : turnAngle d x - turnAngle 14 x = 0 := by
        rcases lt_abs.1 h18' with h | h
        · rw [turnAngle_of_ge (show d + 2 ≤ x by linarith),
            turnAngle_of_ge (show (14 : ℝ) + 2 ≤ x by linarith), sub_self]
        · rw [turnAngle_of_le (show x ≤ d - 2 by linarith),
            turnAngle_of_le (show x ≤ 14 - 2 by linarith), sub_self]
      rw [hang, axisRot_zero]
      congr 1
      ext i
      fin_cases i <;> simp

/-- **A full turn goes through the wall.**  Let the germ `(c, a)`, with cores in good
position and exactly vertical at the wall, be standard along a window of one core about a wall
parameter `s₀`: there it is the vertical band `ψ (s - s₀, 0, z₀ + t)` over a straight segment
across the wall.  Then there are two germs with the same cores, equal to `(c, a)` off the
window, which on the window are the bands `ψ ((s - s₀, 0, z₀) + t • ρ)` turned about the core,
`ρ = axisRot (θ (s - s₀)) (0, 0, 1)`, for two profiles `θ₁`, `θ₂` which vanish near the two
ends of the window, with `θ₁ 0 = 0` and `θ₂ 0 = 2 π`, and whose thin bands of small widths are
equivalent under the moves of the wall presentation.

In a chart rescaled in the base, with a long window and a free box about it
(`Skein.KRel.exists_rescaled_window`), a full turn is undone far on the right of the wall; the
first germ has a full turn on the right of the wall, the second one on its left.  Each of these
turns is a curl (`Skein.KRel.IsCurl.thinWallEquiv_twist`), and the curl goes through the wall
(`Skein.KRel.IsCurl.thinWallEquiv_through`). -/
theorem exists_thinWallEquiv_twist [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a)
    {k₀ : Fin n ⊕ Fin m} {s₀ δ τ z₀ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hτ : 0 < τ)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t])
    (hex : IsExactAtWall W c a τ) :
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
      ThinWallEquiv o W c₁ c₂ a₁ a₂ := by
  -- the rescaled chart, its long window and the free box
  obtain ⟨e', ψ', ℓ, H, hℓ, hℓL, hH, hψ', hψψ', hfree, hgap⟩ :=
    exists_rescaled_window hE o hW hψ hg hgood hδ hτ hwin hstd (L := 18) (by norm_num)
  have hℓδ : ℓ * 36 ≤ δ := by linarith
  have hstd' : ∀ x ∈ Icc (-18 : ℝ) 18, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ' !₂[x, 0, z₀ + t] := by
    intro x hx t ht
    have hxδ : |s₀ + ℓ * x - s₀| ≤ δ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hℓ]
      have := mul_le_mul_of_nonneg_left (abs_le.2 hx) hℓ.le
      linarith
    rw [hstd _ t hxδ ht, hψψ', add_sub_cancel_left]
    congr 1
    ext i
    fin_cases i <;> simp
  have hwin18 : Icc (s₀ + ℓ * (-18)) (s₀ + ℓ * 18) ⊆
      interior (coreDom (n := n) (m := m) k₀) :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans hwin
  have hwin10 : Icc (s₀ + ℓ * (-10)) (s₀ + ℓ * 10) ⊆
      interior (coreDom (n := n) (m := m) k₀) :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans hwin
  have hfree18 : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∈ ψ' '' {q | q 0 ∈ Icc (-18 : ℝ) 18 ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
      ∃ x ∈ Icc (-18 : ℝ) 18, SameParam k k₀ s (s₀ + ℓ * x) := by
    intro k s hs hmem
    refine hfree k s hs ?_
    obtain ⟨q, ⟨hq0, hq1, hq2⟩, hqe⟩ := hmem
    exact ⟨q, ⟨abs_le.2 hq0, hq1, hq2⟩, hqe⟩
  -- the curl
  obtain ⟨Xc, Yc, Zc, sE, sW, ρ, hcurl, hZη, hYE, hYW, hZpos⟩ :=
    exists_isCurl_valley (half_pos hH)
  have hηH : H / 2 < H := half_lt_self hH
  -- a full turn is undone far on the right of the wall
  obtain ⟨cF, aF, τF, hτF, hgF, hcoreF, hoffF, hformF⟩ :=
    exists_germ_twistGerm hψ' hg (x₁ := -18) (x₂ := 18) (y₁ := 11) (y₂ := 17) (ν := 1 / ℓ)
      (θ := fun x => 2 * Real.pi - turnAngle 14 x) hℓ (by linarith) hτ hH (by norm_num) hwin18
      hstd' hfree18 (one_div_ne_zero hℓ.ne') (contDiff_const.sub (contDiff_turnAngle 14))
      (fun x hx => by
        by_cases hx1 : (11 : ℝ) < x
        · have hx2 : (17 : ℝ) ≤ x := not_lt.1 fun h => hx ⟨hx1, h⟩
          rw [turnAngle_of_ge (by linarith), sub_self]
          exact ⟨Real.sin_zero, Real.cos_zero⟩
        · rw [turnAngle_of_le (by linarith [not_lt.1 hx1]), sub_zero]
          exact ⟨Real.sin_two_pi, Real.cos_two_pi⟩)
  have hgoodF : IsCoreGood o W cF aF := hgood.of_sameCores_on hg hcoreF
  have hnoF : ∀ s ∈ Icc (s₀ + ℓ * 11) (s₀ + ℓ * 17), (core cF aF k₀ s).1 ∉ W := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := exists_eq_add_mul_of_mem_Icc hℓ hs
    rw [core_eq_elim, hformF x ⟨by linarith [hx.1], by linarith [hx.2]⟩ 0
      (by simpa using hτF.le), twistGerm_apply_zero, hψ'.fst_mem_wall_iff]
    intro hx0
    have hx0' : x = 0 := by simpa using hx0
    linarith [hx.1]
  have hexF : IsExactAtWall W cF aF τ :=
    isExactAtWall_of_eqOffArc_of_core_notMem hgF hex hoffF hnoF
  have hstdF : ∀ x ∈ Icc (-10 : ℝ) 10, ∀ t, |t| ≤ τF →
      Sum.elim cF aF k₀ (s₀ + ℓ * x, t) = ψ' !₂[x, 0, z₀ + t] := by
    intro x hx t ht
    rw [hformF x ⟨by linarith [hx.1], by linarith [hx.2]⟩ t ht]
    refine congrArg ψ' (twistGerm_of_sin_eq_zero ?_ ?_ t) <;>
      rw [turnAngle_of_le (show x ≤ 14 - 2 by linarith [hx.2]), sub_zero]
    · exact Real.sin_two_pi
    · exact Real.cos_two_pi
  have hfreeF : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core cF aF k s ∈ ψ' '' {q | q 0 ∈ Icc (-10 : ℝ) 10 ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
      ∃ x ∈ Icc (-10 : ℝ) 10, SameParam k k₀ s (s₀ + ℓ * x) := by
    intro k s hs hmem
    rw [hcoreF k s hs] at hmem
    exact exists_sameParam_of_subset hψ' hg
      (Q := {q | q 0 ∈ Icc (-18 : ℝ) 18 ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H})
      (Q' := {q | q 0 ∈ Icc (-10 : ℝ) 10 ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H})
      (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩) hfree18
      (γ := fun x => !₂[x, 0, z₀])
      (fun x hx => by rw [core_eq_elim, hstd' x hx 0 (by simpa using hτ.le), add_zero])
      (fun x _ hq => by simpa using hq.1) k s hs hmem
  -- the turn and the curl on the right of the wall, and on its left
  obtain ⟨cTR, cCR, aTR, aCR, τR, hτR, hgTR, hgCR, hcoreTR, hoffTR, hoffCR, hformTR, hformCR,
    hequivR⟩ := hcurl.exists_thinWallEquiv_turn_curl hE o hW hZη hYE hYW hZpos hψ' hgF hgoodF hℓ
      (by linarith) hτF hτ hηH (d := 6) (by norm_num) (by norm_num) hwin10 hexF hstdF hfreeF
  obtain ⟨cTL, cCL, aTL, aCL, τL, hτL, hgTL, hgCL, hcoreTL, hoffTL, hoffCL, hformTL, hformCL,
    hequivL⟩ := hcurl.exists_thinWallEquiv_turn_curl hE o hW hZη hYE hYW hZpos hψ' hgF hgoodF hℓ
      (by linarith) hτF hτ hηH (d := -6) (by norm_num) (by norm_num) hwin10 hexF hstdF hfreeF
  -- the curl goes through the wall
  have hthrough : ThinWallEquiv o W cCL cCR aCL aCR := by
    have hnoCL : ∀ s ∈ Icc (s₀ + ℓ * (-6 - 5 / 2)) (s₀ + ℓ * (-6 + 5 / 2)),
        (core cCL aCL k₀ s).1 ∉ W := by
      intro s hs
      obtain ⟨x, hx, rfl⟩ := exists_eq_add_mul_of_mem_Icc hℓ hs
      rw [core_eq_elim, hformCL x ⟨by linarith [hx.1], by linarith [hx.2]⟩ 0
        (by simpa using hτL.le)]
      exact hcurl.curlGerm_notMem_wall hψ' z₀ (by norm_num) (by norm_num)
        (fun h0 => by linarith [h0.2]) hx 0
    have hτ₂ : 0 < min (min τL τR) τ := lt_min (lt_min hτL hτR) hτ
    refine hcurl.thinWallEquiv_through hE o hW hψ' hgCL hgCR
      (hgoodF.of_eqOffArc hgCL hoffCL hnoCL) hℓ hτ₂ hZη hηH (L := 10) (dL := -6) (dR := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Icc_subset_Icc (by linarith) (by linarith)).trans hwin)
      ((isExactAtWall_of_eqOffArc_of_core_notMem hgCL hexF hoffCL hnoCL).mono (min_le_right _ _))
      ?_ ?_ ((hoffCL.mono (by linarith) (by linarith)).trans
        (hoffCR.mono (by linarith) (by linarith)).symm)
      (fun x hx t ht => hformCL x hx t (ht.trans ((min_le_left _ _).trans (min_le_left _ _))))
      (fun x hx t ht => hformCR x hx t (ht.trans ((min_le_left _ _).trans (min_le_right _ _))))
    · -- the free box
      refine EqOffArc.exists_sameParam_of_core_mem hℓ hoffCL (x₁ := -10) (x₂ := 10)
        (by norm_num) (by norm_num) fun k s hs hmem => hfreeF k s hs ?_
      obtain ⟨q, ⟨hq0, hq1, hq2⟩, hqe⟩ := hmem
      exact ⟨q, ⟨abs_le.1 hq0, hq1, hq2⟩, hqe⟩
    · -- the gap of the heights on the wall
      intro k s hs hsW hnot hcomp
      have hnin : ¬∃ s' ∈ Icc (s₀ + ℓ * (-6 - 5 / 2)) (s₀ + ℓ * (-6 + 5 / 2)),
          SameParam k k₀ s s' := by
        rintro ⟨s', hs', hsame⟩
        obtain ⟨x, hx, rfl⟩ := exists_eq_add_mul_of_mem_Icc hℓ hs'
        exact hnot ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hsame⟩
      have hc1 : core cCL aCL k s = core c a k s := by
        rw [core_eq_elim, hoffCL k s hs hnin 0, ← core_eq_elim, hcoreF k s hs]
      rw [hc1] at hsW hcomp ⊢
      rw [symm_zero_eq_of_rescale hψ hψ' hψψ'] at hcomp
      refine hgap k s hs hsW (fun hsame => hnot ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩) hcomp
      rwa [mul_zero, add_zero]
  -- the two germs
  refine ⟨fun x => turnAngle 6 (x / ℓ) - turnAngle 14 (x / ℓ),
    fun x => turnAngle (-6) (x / ℓ) - turnAngle 14 (x / ℓ), cTR, cTL, aTR, aTL,
    min (min (min τR τL) τF) τ, lt_min (lt_min (lt_min hτR hτL) hτF) hτ,
    ((contDiff_turnAngle 6).comp (contDiff_id.div_const ℓ)).sub
      ((contDiff_turnAngle 14).comp (contDiff_id.div_const ℓ)),
    ((contDiff_turnAngle (-6)).comp (contDiff_id.div_const ℓ)).sub
      ((contDiff_turnAngle 14).comp (contDiff_id.div_const ℓ)), fun x hx => ?_, ?_, ?_, hgTR,
    hgTL, fun k s hs => (hcoreTR k s hs).trans (hcoreF k s hs),
    fun k s hs => (hcoreTL k s hs).trans (hcoreF k s hs),
    (hoffTR.mono (by linarith) (by linarith)).trans (hoffF.mono (by linarith) (by linarith)),
    (hoffTL.mono (by linarith) (by linarith)).trans (hoffF.mono (by linarith) (by linarith)),
    fun s t hs ht => ?_, fun s t hs ht => ?_,
    hequivR.trans hgCR (hthrough.symm.trans hgCL hequivL.symm)⟩
  · -- the profiles vanish near the ends of the window
    rcases le_abs.1 hx with h | h
    · have h18 : 18 ≤ x / ℓ := by
        rw [le_div_iff₀ hℓ]
        linarith
      simp only [turnAngle_of_ge (show (6 : ℝ) + 2 ≤ x / ℓ by linarith),
        turnAngle_of_ge (show (14 : ℝ) + 2 ≤ x / ℓ by linarith),
        turnAngle_of_ge (show (-6 : ℝ) + 2 ≤ x / ℓ by linarith), sub_self, and_self]
    · have h18 : x / ℓ ≤ -18 := by
        rw [div_le_iff₀ hℓ]
        linarith
      simp only [turnAngle_of_le (show x / ℓ ≤ 6 - 2 by linarith),
        turnAngle_of_le (show x / ℓ ≤ 14 - 2 by linarith),
        turnAngle_of_le (show x / ℓ ≤ -6 - 2 by linarith), sub_self, and_self]
  · simp only [zero_div]
    rw [turnAngle_of_le (by norm_num), turnAngle_of_le (by norm_num), sub_zero]
  · simp only [zero_div]
    rw [turnAngle_of_ge (by norm_num), turnAngle_of_le (by norm_num), sub_zero]
  · exact elim_eq_axisRot_of_turns hℓ hℓδ hδ2 hwin hψψ' hstd hoffF hformF (by norm_num) hoffTR
      hformTR hs (ht.trans (min_le_min_right _ (min_le_min_right _ (min_le_left _ _))))
  · exact elim_eq_axisRot_of_turns hℓ hℓδ hδ2 hwin hψψ' hstd hoffF hformF (by norm_num) hoffTL
      hformTL hs (ht.trans (min_le_min_right _ (min_le_min_right _ (min_le_right _ _))))

end Pictures

end Skein.KRel
