/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CoreNear
import Canon.Lemmas.Skein.Wall.WallGap
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallChartRescale
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.Position
import Canon.Lemmas.Skein.Wall.WallChartChange

/-!
# The rescaled window of a standard vertical band

Let a germ of a tangle, with cores in good position with respect to a wall, be the standard
vertical band along a window of one of its cores which crosses the wall, in a wall chart `ψ`.
Rescaling the chart in the base makes the window as long as we like, and a small enough box of
the rescaled chart about the window contains no other point of the cores, while the other wall
points of the cores over the same component of the wall stay away from the height of the
window.

## Main statements

* `Skein.KRel.IsWallChart.exists_rescale_apply`: the wall chart `q ↦ ψ (r q₀, r q₁, q₂)`.
* `Skein.KRel.exists_rescaled_window`: the rescaled window, its free box and the gap of the
  heights of the wall points.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **A wall chart rescaled in the base, with its formula.**  For every `r > 0` the map
`q ↦ ψ (r q₀, r q₁, q₂)` is a wall chart. -/
theorem IsWallChart.exists_rescale_apply {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ) {r : ℝ} (hr : 0 < r) :
    ∃ e' ψ', IsWallChart o W e' ψ' ∧ ∀ q, ψ' q = ψ !₂[r * q 0, r * q 1, q 2] := by
  obtain ⟨e', ψ', hψ', hsymm⟩ := hψ.exists_rescale hr
  refine ⟨e', ψ', hψ', fun q => ?_⟩
  have h1 : r • (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) = !₂[r * q 0, r * q 1] := by
    ext i
    fin_cases i <;> simp
  rw [hψ'.apply_eq, hψ.apply_eq, hsymm, h1]
  simp

/-- **The rescaled window.**  Let the germ `(c, a)`, with cores in good position, be the standard
vertical band `ψ (s - s₀, 0, z₀ + t)` along the window `|s - s₀| ≤ δ`.  For every length `L`
there are a wall chart `ψ'`, the chart `ψ` rescaled in the base by a factor `ℓ` with
`ℓ L ≤ δ / 2`, and a height `H` such that the box `|x| ≤ L`, `|y| ≤ 2`, `|z - z₀| ≤ H` of `ψ'`
contains no point of the cores off the window, and no wall point of the cores other than the one
of the window, over the component of the wall through the chart, has its height within `H` of
`z₀`. -/
theorem exists_rescaled_window [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a)
    {k₀ : Fin n ⊕ Fin m} {s₀ δ τ z₀ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ s t, |s - s₀| ≤ δ → |t| ≤ τ →
      Sum.elim c a k₀ (s, t) = ψ !₂[s - s₀, 0, z₀ + t])
    {L : ℝ} (hL : 0 < L) :
    ∃ (e' : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ' : EuclideanSpace ℝ (Fin 3) → S × ℝ) (ℓ H : ℝ), 0 < ℓ ∧ ℓ * L ≤ δ / 2 ∧ 0 < H ∧
      IsWallChart o W e' ψ' ∧ (∀ q, ψ' q = ψ !₂[ℓ * q 0, ℓ * q 1, q 2]) ∧
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        core c a k s ∈ ψ' '' {q | |q 0| ≤ L ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
        ∃ x ∈ Icc (-L) L, SameParam k k₀ s (s₀ + ℓ * x)) ∧
      ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
        ¬SameParam k k₀ s s₀ →
        connectedComponentIn W (core c a k s).1 = connectedComponentIn W (e.symm 0) →
        (core c a k s).2 ∉ Icc (z₀ - H) (z₀ + H) := by
  -- the cores along the window
  have hcore : ∀ s, |s - s₀| ≤ δ → core c a k₀ s = ψ !₂[s - s₀, 0, z₀] := by
    intro s hs
    have h := hstd s 0 hs (by rw [abs_zero]; exact hτ.le)
    rw [add_zero] at h
    rw [← h]
    cases k₀ <;> rfl
  have hs₀ : s₀ ∈ coreDom (n := n) (m := m) k₀ :=
    interior_subset (hwin ⟨by linarith, by linarith⟩)
  have hcore₀ : core c a k₀ s₀ = ψ !₂[0, 0, z₀] := by
    have h := hcore s₀ (by rw [sub_self, abs_zero]; exact hδ.le)
    rwa [sub_self] at h
  -- core points near the centre of the window lie on the window
  have hfam := hg.isTangleGermFamily_const
  have hN : {q : ℝ × ℝ | |q.2 - s₀| < δ} ∈ 𝓝 ((0 : ℝ), s₀) := by
    refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
    change |s₀ - s₀| < δ
    rw [sub_self, abs_zero]
    exact hδ
  obtain ⟨δ', hδ', U, hU, hnear⟩ := exists_nhds_forall_sameParam_of_core_mem hfam.1 hfam.2.1
    (T := univ) (fun _ _ => hg) (mem_univ (0 : ℝ)) hs₀ hN
  have hnear' : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ U →
      ∃ s', SameParam k k₀ s s' ∧ |s' - s₀| < δ := fun k s hs hsU =>
    hnear 0 (mem_univ _) (by rw [sub_self, abs_zero]; exact hδ'.le) k s hs hsU
  -- a box of the chart inside this neighbourhood
  rw [hcore₀] at hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hψ.isFibreChart.contMDiff.continuous.continuousAt.preimage_mem_nhds hU)
  have hbox : ∀ x y z : ℝ, |x| ≤ ε / 2 → |y| ≤ ε / 2 → |z - z₀| ≤ ε / 2 →
      ψ !₂[x, y, z] ∈ U := by
    intro x y z hx hy hz
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖(!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, z₀]‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, sub_zero]
      have h1 : x ^ 2 ≤ (ε / 2) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hx).1]) (abs_le.1 hx).2
      have h2 : y ^ 2 ≤ (ε / 2) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hy).1]) (abs_le.1 hy).2
      have h3 : (z - z₀) ^ 2 ≤ (ε / 2) ^ 2 :=
        sq_le_sq' (by linarith [(abs_le.1 hz).1]) (abs_le.1 hz).2
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  -- the gap of the heights of the wall points
  obtain ⟨γ, hγ, hgap⟩ := hfam.exists_pos_forall_le_abs_wallHeight_sub hW.isClosed
    (hW.exists_isWallChart hE o) (F := univ) isClosed_univ fun _ _ _ => hgood
  -- the scale and the height
  set ℓ : ℝ := min (δ / (2 * L)) (min (ε / (2 * L)) (ε / 4)) with hℓ
  have hℓpos : 0 < ℓ := by
    rw [hℓ]
    positivity
  have hℓ1 : ℓ * L ≤ δ / 2 := by
    have h : ℓ ≤ δ / (2 * L) := min_le_left _ _
    calc ℓ * L ≤ δ / (2 * L) * L := mul_le_mul_of_nonneg_right h hL.le
      _ = δ / 2 := by field_simp
  have hℓ2 : ℓ * L ≤ ε / 2 := by
    have h : ℓ ≤ ε / (2 * L) := (min_le_right _ _).trans (min_le_left _ _)
    calc ℓ * L ≤ ε / (2 * L) * L := mul_le_mul_of_nonneg_right h hL.le
      _ = ε / 2 := by field_simp
  have hℓ3 : ℓ * 2 ≤ ε / 2 := by
    have h : ℓ ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨e', ψ', hψ', hψ'eq⟩ := hψ.exists_rescale_apply hℓpos
  have hHpos : 0 < min (ε / 2) (γ / 2) := by positivity
  refine ⟨e', ψ', ℓ, min (ε / 2) (γ / 2), hℓpos, hℓ1, hHpos, hψ', hψ'eq, ?_, ?_⟩
  · rintro k s hs ⟨q, ⟨hq0, hq1, hq2⟩, hq⟩
    rw [hψ'eq] at hq
    have hqU : core c a k s ∈ U := by
      rw [← hq]
      refine hbox _ _ _ ?_ ?_ (hq2.trans (min_le_left _ _))
      · rw [abs_mul, abs_of_pos hℓpos]
        exact (mul_le_mul_of_nonneg_left hq0 hℓpos.le).trans hℓ2
      · rw [abs_mul, abs_of_pos hℓpos]
        exact (mul_le_mul_of_nonneg_left hq1 hℓpos.le).trans hℓ3
    obtain ⟨s', hsame, hs'⟩ := hnear' k s hs hqU
    have h1 : core c a k s = ψ !₂[s' - s₀, 0, z₀] := by
      rw [hsame.core_eq hg, hcore s' hs'.le]
    have h2 := hψ.isFibreChart.injective (hq.trans h1)
    have h3 : ℓ * q 0 = s' - s₀ := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h2
      simpa using this
    refine ⟨q 0, ⟨by linarith [(abs_le.1 hq0).1], (abs_le.1 hq0).2⟩, ?_⟩
    rw [h3, add_sub_cancel]
    exact hsame
  · intro k s hs hsW hns hcomp hmem
    have h0 : (core c a k₀ s₀).1 = e.symm 0 := by
      have hz : (!₂[(!₂[(0 : ℝ), 0, z₀] : EuclideanSpace ℝ (Fin 3)) 0,
          (!₂[(0 : ℝ), 0, z₀] : EuclideanSpace ℝ (Fin 3)) 1] : EuclideanSpace ℝ (Fin 2)) = 0 := by
        ext i
        fin_cases i <;> simp
      rw [hcore₀, hψ.apply_eq, hz]
    have h0z : (core c a k₀ s₀).2 = z₀ := by
      rw [hcore₀, hψ.height]
      simp
    have h0W : (core c a k₀ s₀).1 ∈ W := by
      rw [h0]
      have hsrc : e.symm 0 ∈ e.source :=
        e.map_target (by rw [hψ.isFibreChart.target_eq]; exact mem_univ _)
      rw [hψ.mem_wall_iff _ hsrc, e.right_inv (by rw [hψ.isFibreChart.target_eq]; exact mem_univ _)]
      rfl
    have h := hgap 0 ⟨le_rfl, zero_le_one⟩ (mem_univ _) k k₀ s hs s₀ hs₀ hsW h0W
      (by rw [hcomp, h0]) hns
    rw [h0z] at h
    have hle : |(core c a k s).2 - z₀| ≤ γ / 2 := by
      rw [abs_le]
      have h1 := hmem.1
      have h2 := hmem.2
      have h3 : min (ε / 2) (γ / 2) ≤ γ / 2 := min_le_right _ _
      constructor <;> linarith
    linarith

end Skein.KRel
