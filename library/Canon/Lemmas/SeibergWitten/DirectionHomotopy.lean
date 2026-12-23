/-
The directions of homologous vector fields in a frame are homotopic maps of unit length.
-/
import Canon.Lemmas.SeibergWitten.Direction
import Canon.EulerStructure.RelativeVectorField

/-!
# Homologous vector fields and their directions in a frame

Let `e` be a smooth frame of the tangent bundle of a three-manifold.  The coefficients of
tangent vectors in the frame are continuous on the tangent bundle
(`Manifold.continuous_frame_coeff_totalSpace`), so a homotopy of vector fields without zeros
gives a homotopy of their directions `SeibergWitten.direction`, maps of unit length to the space
of triples of real numbers.  For homologous vector fields `u` and `v`
(`SmoothEulerStructure.Homologous`) this joins the directions of `u` and `v` on every punctured
component (`SeibergWitten.exists_direction_homotopy_of_homologous`).
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The coefficients of tangent vectors in a smooth frame are continuous functions on the
tangent bundle. -/
theorem continuous_frame_coeff_totalSpace (he : IsLocalFrameOn I E ∞ e univ) :
    Continuous fun p : TangentBundle I M => fun j => he.coeff j p.1 p.2 :=
  (contMDiff_frame_coeff_totalSpace he).continuous

end Manifold

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The direction of a vector field depends only on its value at the point. -/
theorem direction_congr (he : IsLocalFrameOn I E ∞ e univ) {u v : (x : M) → TangentSpace I x}
    {x : M} (h : u x = v x) : direction he u x = direction he v x := by
  unfold direction
  rw [h]

/-- The sum of the squares of the coefficients in a frame of a non-zero vector is not zero. -/
theorem sum_sq_coeff_ne_zero (he : IsLocalFrameOn I E ∞ e univ) {x : M} {w : TangentSpace I x}
    (hw : w ≠ 0) : ∑ j, he.coeff j x w ^ 2 ≠ 0 := by
  intro h0
  apply hw
  have hc : ∀ j, he.coeff j x w = 0 := by
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (he.coeff j x w)).1 h0 j
      (Finset.mem_univ j)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have h1 := he.coeff_sum_eq (fun _ => w) (mem_univ x)
  rw [h1]
  simp [hc]

/-- The direction of a vector field at a point where it does not vanish is a unit vector. -/
theorem sum_sq_direction (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    {x : M} (hx : u x ≠ 0) : ∑ j, direction he u x j ^ 2 = 1 := by
  have hS := sum_sq_coeff_ne_zero he hx
  have hS0 : 0 ≤ ∑ j, he.coeff j x (u x) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  unfold direction
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hS0, inv_mul_cancel₀ hS]

/-- The direction of a vector field at a point where it does not vanish has scalar square
one. -/
theorem dotProduct_direction_self (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) {x : M} (hx : u x ≠ 0) :
    direction he u x ⬝ᵥ direction he u x = 1 := by
  rw [← sum_sq_direction he u hx]
  simp only [dotProduct, pow_two]

/-- **Homologous vector fields have homotopic directions.**  Let `u` and `v` be homologous
vector fields on a three-manifold with a smooth frame.  For every point `x` their directions in
the frame, maps to the triples of real numbers, are joined on the component of `x` with `x`
removed by a continuous homotopy of maps of unit length: the directions of the fields of a
homotopy from `u` to `v` through fields without zeros. -/
theorem exists_direction_homotopy_of_homologous (he : IsLocalFrameOn I E ∞ e univ)
    {u v : (x : M) → TangentSpace I x} (h : SmoothEulerStructure.Homologous I u v) (x : M) :
    ∃ N : ℝ → M → Fin 3 → ℝ,
      ContinuousOn (fun p : ℝ × M => N p.1 p.2) (Icc 0 1 ×ˢ (connectedComponent x \ {x})) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x \ {x}, ∑ j, N t y j ^ 2 = 1) ∧
      ∀ y ∈ connectedComponent x \ {x}, N 0 y = direction he u y ∧ N 1 y = direction he v y := by
  obtain ⟨F, hFc, hF0, hFuv⟩ := h x
  refine ⟨fun t => direction he (F t), ?_,
    fun t ht y hy => sum_sq_direction he (F t) (hF0 t ht y hy).1,
    fun y hy => ⟨direction_congr he (hFuv y hy).1, direction_congr he (hFuv y hy).2⟩⟩
  -- the coefficients of the homotopy in the frame
  have hc : ContinuousOn (fun p : ℝ × M => fun j => he.coeff j p.2 (F p.1 p.2))
      (Icc 0 1 ×ˢ (connectedComponent x \ {x})) := by
    have h1 := (Manifold.continuous_frame_coeff_totalSpace he).comp_continuousOn hFc
    exact h1
  intro p hp
  have hne : ∑ j, he.coeff j p.2 (F p.1 p.2) ^ 2 ≠ 0 :=
    sum_sq_coeff_ne_zero he (hF0 p.1 hp.1 p.2 hp.2).1
  have h2 := (contDiffAt_inv_sqrt_smul (y := fun j => he.coeff j p.2 (F p.1 p.2))
    hne).continuousAt
  have h3 := h2.comp_continuousWithinAt (hc p hp)
  exact h3

end SeibergWitten
