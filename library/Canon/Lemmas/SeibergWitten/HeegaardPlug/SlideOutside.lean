/-
The unit field beside a ring about the axis of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FilledField

/-!
# The unit field beside a slide

A line slides in a ring about the third axis of a handle. If the points of the ring are on the
pages, the zeros lie in a set in which nothing moves and which does not meet the ring.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_isFilled_disjoint`: the unit field.
-/

open Complex HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A ring is bounded. -/
private theorem norm_le_of_sqrt_le {r : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : √(p 0 ^ 2 + p 1 ^ 2) ≤ r) (hp2 : |p 2| ≤ 1) : ‖p‖ ≤ r + 1 := by
  have h1 := Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2)
  have h2 := Real.sq_sqrt (by positivity : 0 ≤ p 0 ^ 2 + p 1 ^ 2)
  have h3 := sq_le_one_iff_abs_le_one (p 2) |>.2 hp2
  refine le_trans ((sq_le_sq₀ (norm_nonneg p) (by positivity)).1 ?_) (add_le_add_left hp 1)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- A ring is compact. -/
private theorem isCompact_ring (r r' : ℝ) : IsCompact
    {p : EuclideanSpace ℝ (Fin 3) | √(p 0 ^ 2 + p 1 ^ 2) ∈ Icc r r' ∧ |p 2| ≤ 1} := by
  refine (isCompact_closedBall 0 (r' + 1)).of_isClosed_subset ?_ fun p hp =>
    mem_closedBall_zero_iff.2 (norm_le_of_sqrt_le hp.1.2 hp.2)
  exact (isClosed_Icc.preimage (f := fun p : EuclideanSpace ℝ (Fin 3) => √(p 0 ^ 2 + p 1 ^ 2))
    (by fun_prop)).inter (isClosed_le (f := fun p : EuclideanSpace ℝ (Fin 3) => |p 2|)
      (by fun_prop) continuous_const)

namespace AlignedField

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

variable [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  (hD : IsPlugDiagram a b c T) (hw : 0 < w) (hd : 0 ≤ d) (hδ : 0 < δ) (hμ : 0 < μ)
  (hB : H.radius (d + 1) + 1 ≤ B) (hε : ε ∈ Ioo 0 (1 / 2)) (hμε : μ ≤ ε)
  (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖ ∧
    ∀ z : ℂ, F.winding x = exp (2 * π / T * z) → z.im ∉ Icc (1 + ε / 2) (2 - ε / 2)) {η : ℝ}
  (hη : ∀ j, ∀ p : ℂ × ℝ, p.2 ∈ Ioo 0 (N.delay j) → |p.1.im| ≤ η * N.height j p.2 →
    p ∈ lineDomain δ μ (-δ) (N.delay j))

include hD hw hd hδ hμ hB hε hμε hH hη

/-- **The unit field of an aligned field**, in a set that does not meet a ring about the third axis
of a handle. The points of the handle are on the pages, except on this axis. -/
theorem exists_isFilled_disjoint (j₀ : Fin g ⊕ Fin g)
    (hF : ∀ p : ℂ × ℝ, p.1 ≠ 0 → spacePoint p ∈ ball 0 B →
      N.handle j₀ (spacePoint p) ∈ F.page.target) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : t₂ < d)
    {r₀ r₁ r r' : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < r₁) (hr : r₁ < r) (hrr' : r < r')
    (hr' : r' + 1 ≤ H.tubeLength) :
    ∃ κ > 0, ∃ (V V₀ : Set M) (n : M → Fin 3 → ℝ) (m : M → ℝ), N.IsOutside κ η r r' V ∧
      Disjoint V (N.handle j₀ ''
        {p | √(p 0 ^ 2 + p 1 ^ 2) ∈ Icc (H.radius t₁) (H.radius t₂) ∧ |p 2| ≤ 1}) ∧
      V₀ ⊆ V ∧ N.IsFilled V₀ n m ∧
      (∀ j, ∀ x ∈ Icc 0 r₀, N.handle j (spacePoint (x, 0)) ∈ interior V₀) ∧
      (∀ j, ∀ x ∈ Icc r₁ (H.radius 1), N.handle j (spacePoint (x, 0)) ∉ V₀) ∧
      ∀ j, ∀ x : ℝ, x ∈ Icc (-1 / 4) r' →
        n (N.handle j (spacePoint (x, 0))) = zeroSign j • ![1, 0, 0] := by
  have hR := strictMono_of_deriv_pos H.deriv_radius_pos
  have hR0 : r' + 1 ≤ H.radius 0 := hr'.trans (H.tubeLength_le_core.trans (H.le_radius 0 le_rfl))
  have hR1 : H.radius 0 < H.radius t₁ := hR ht₁
  have hRB : H.radius t₂ + 1 < B := by linarith [hR (show t₂ < d + 1 by linarith)]
  have hs {p : EuclideanSpace ℝ (Fin 3)} (hp : √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius t₂)
      (hp2 : |p 2| ≤ 1) : p ∈ ball 0 B :=
    mem_ball_zero_iff.2 ((norm_le_of_sqrt_le hp hp2).trans_lt hRB)
  refine N.exists_isFilled_of_isCompact hD hw hd hδ hμ hB hε hμε hH hη hr₀ hr₁ hr hrr' hr'
    ((isCompact_ring _ _).image_of_continuousOn ((N.handle j₀).continuousOn.mono fun p hp =>
      (N.isScaled j₀).source_eq ▸ hs hp.1.2 hp.2)) (image_subset_iff.2 fun p hp => ?_)
    fun j p h1 h2 h3 ⟨q, hq, h⟩ => ?_
  · obtain ⟨q, rfl⟩ := exists_spacePoint p
    refine hF q (fun h => ?_) (hs hp.1.2 hp.2)
    have h1 : H.radius t₁ ≤ √(q.1.re ^ 2 + q.1.im ^ 2) := hp.1.1
    rw [h] at h1
    norm_num at h1
    linarith
  · have h4 : ‖spacePoint p‖ < H.radius 0 := by
      refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_) hR0
      rw [norm_spacePoint_sq, ← normSq_eq_norm_sq, normSq_apply]
      nlinarith [h1.1, h1.2, abs_le.1 h2, abs_le.1 h3]
    have h5 : spacePoint p ∈ (N.handle j).source := by
      rw [(N.isScaled j).source_eq, mem_ball_zero_iff]
      linarith [hR (show (0 : ℝ) < d + 1 by linarith)]
    have h6 : q ∈ (N.handle j₀).source := (N.isScaled j₀).source_eq ▸ hs hq.1.2 hq.2
    obtain rfl : j = j₀ := by
      by_contra h7
      exact disjoint_left.1 (N.disjoint h7) (.inl ((N.handle j).map_source h5))
        (.inl (h ▸ (N.handle j₀).map_source h6))
    obtain rfl := (N.handle j).injOn h6 h5 h
    have h7 : √(p.1.re ^ 2 + p.1.im ^ 2) ≤ ‖spacePoint p‖ := by
      refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
      rw [norm_spacePoint_sq, ← normSq_eq_norm_sq, normSq_apply]
      nlinarith [sq_nonneg p.2]
    linarith [show H.radius t₁ ≤ √(p.1.re ^ 2 + p.1.im ^ 2) from hq.1.1]

end AlignedField

end SeibergWitten.HeegaardPlug
