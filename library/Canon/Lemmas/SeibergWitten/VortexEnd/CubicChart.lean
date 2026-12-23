/-
Zeros of fields at which the field is of third order along a line.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStart

/-!
# Zeros of third order

In flat coordinates near a zero the field grows at a constant rate across a line, and slowly along
the line. For the fields of Heegaard diagrams it is of third order there.

## Main definition

* `SeibergWitten.VortexEnd.FlatChart.IsCubic`: these coordinates.

## Main result

* `SeibergWitten.VortexEnd.StillSet.exists_eq_of_field_eq_zero`: there are no other zeros.
-/

open Complex Manifold Metric Set SeibergWitten.VortexLine SeibergWitten.ZeroLine Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {F : Y → Fin 3 → ℝ}

/-- The coordinates have their origin at a zero of the field. Near it the component of the field
along the line is of third order: the field runs out of the zero, or into it. -/
def FlatChart.IsCubic (Z : FlatChart he u F) : Prop :=
  ∃ s a c R : ℝ, (s = 1 ∨ s = -1) ∧ 0 < a ∧ 0 < c ∧ 0 < R ∧ ball 0 R ⊆ Z.region ∧
    2 * I * Z.rate = s * a ∧ ∀ t, |t| < R → Z.length t = s * a * (c * t ^ 3)

/-- The field near a zero of third order. -/
theorem _root_.SeibergWitten.ZeroLine.IsFlatLine.apply_eq {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
    {f : ℝ × ℂ → Y} {μ : ℂ} {l : ℝ → ℝ} {F : Y → Fin 3 → ℝ}
    (h : IsFlatLine he u v m n w D f μ l F) {b c R : ℝ} (hμ : 2 * I * μ = b)
    (hl : ∀ t, |t| < R → l t = b * (c * t ^ 3)) {p : ℝ × ℂ} (hp : p ∈ D) (hR : |p.1| < R) :
    F (f p) = b •
      ((c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m)) := by
  have h1 : deriv l p.1 = b * (c * (3 * p.1 ^ 2)) := by
    have h2 : l =ᶠ[𝓝 p.1] fun t => b * (c * t ^ 3) :=
      (continuous_abs.continuousAt.eventually_lt continuousAt_const hR).mono hl
    rw [h2.deriv_eq]
    simp
  have h2 : 2 * I * acrossField l μ p =
      (b * ((1 - 3 * c * p.1 ^ 2) * p.2.re) : ℝ) - (b * p.2.im : ℝ) * I := by
    have h3 : conj p.2 = p.2.re - p.2.im * I := by
      simpa [sub_eq_add_neg] using (re_add_im (conj p.2)).symm
    rw [acrossField, h1, mul_add, ← mul_assoc, hμ, h3]
    push_cast
    linear_combination (b * (c * (3 * p.1 ^ 2)) * p.2.re : ℂ) * I_sq
  rw [h.field_apply p hp, h2, hl _ hR]
  simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, sub_im,
    mul_im, zero_sub, add_zero, sub_self]
  module

/-- The zeros of the field are the centres of the coordinates. -/
theorem StillSet.exists_eq_of_field_eq_zero {J : Type*} {N : StillSet he u J}
    (hl : ∀ j, (N.chart j).IsCubic) (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {y : Y} (hy : y ∈ N.domain)
    (h0 : N.field y = 0) : ∃ j, 0 ∈ (N.chart j).region ∧ (N.chart j).toFun 0 = y := by
  rcases hy with hy | hy
  · obtain ⟨-, -, h1, h2⟩ := N.eventually_vacuum.self_of_nhdsSet y hy
    rw [h0, show imQ 0 = 0 from rfl, mul_eq_zero, mul_eq_zero, star_eq_zero] at h2
    have h3 := LargeField.norm_imQ (hn y)
    rw [(h2.resolve_right h1).resolve_left h1, norm_zero] at h3
    exact absurd h3 zero_ne_one
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨s, a, c, R, hs, ha, -, hR0, hRN, hμ, hl⟩ := hl j
  have hZ := (N.chart j).isFlatLine
  have hf := hZ.isFlatRegion
  have hps := (N.chart j).closure_subset hp
  have h1 := hf.dotProduct_line
  have h2 := hf.dotProduct_plane
  have h3 := hf.dotProduct_eq_zero
  have h4 := hZ.field_apply p hps
  rw [h0] at h4
  have h5 : (N.chart j).length p.1 = 0 := by
    have h5 := congrArg ((N.chart j).line ⬝ᵥ ·) h4
    simpa [dotProduct_add, h1, h3] using h5.symm
  obtain ⟨q, C, h6⟩ := N.exists_pow_le j
  have h7 : p.1 = 0 := by
    have h7 := h6 p hp
    rw [h5, abs_zero, mul_zero] at h7
    exact abs_eq_zero.1 (eq_zero_of_pow_eq_zero (h7.antisymm (by positivity)))
  have h8 : (N.chart j).side ⬝ᵥ (N.chart j).line = 0 := by rw [dotProduct_comm, h3]
  have h9 : s * a ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) ha.ne'
  have h10 := hZ.apply_eq (b := s * a) (by rw [hμ]; push_cast; rfl) hl hps
    (by rwa [h7, abs_zero])
  rw [h0, h7, eq_comm, smul_eq_zero_iff_right h9] at h10
  have h11 : p.2.re = 0 := by
    have h11 := congrArg ((N.chart j).side ⬝ᵥ ·) h10
    simpa [dotProduct_add, dotProduct_sub, h2, h8] using h11
  have h12 : p.2.im = 0 := by
    have h12 := congrArg (((N.chart j).line ⨯₃ (N.chart j).side) ⬝ᵥ ·) h10
    rw [h11] at h12
    simpa [dotProduct_sub, cross_dot_cross, h1, h2, h3, h8] using h12
  exact ⟨j, hRN (mem_ball_self hR0), congrArg _ (Prod.ext h7.symm (Complex.ext h11.symm h12.symm))⟩

end SeibergWitten.VortexEnd
