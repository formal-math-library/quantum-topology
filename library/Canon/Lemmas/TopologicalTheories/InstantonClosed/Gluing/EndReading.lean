/-
A reading along small zeros and the signs of kernel vectors of index one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# Readings and signs of index one

Zeros of an operator plus a remainder of higher order, bordered by a functional, move along the
kernel vector on which the functional is `1`.  So a reading whose differential is positive there
grows with the functional.  A form which is positive on the vectors of sign one of a solution of
index one takes on each kernel vector the sign along it.

* `FarTopology.InstantonClosed.mul_pos_of_isIndexOneSign`: the reading along a kernel vector.
* `FarTopology.InstantonClosed.eventually_reading_zero`: the reading along a family of zeros.
-/

open scoped Manifold ContDiff Topology
open Set Filter Asymptotics InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The reading along a family of zeros.**  Small zeros of an operator plus a remainder of
higher order, on which the bordering functional is positive, raise a function whose differential
is positive on the bordered kernel vector. -/
theorem eventually_reading_zero {ι : Type*} {l : Filter ι} (D : E →L[ℝ] F) (q : E →L[ℝ] ℝ)
    (S : F × ℝ →L[ℝ] E) (N : E → F) (hSD : ∀ u, S (D u, q u) = u) (hN : N =o[𝓝 0] fun u => u)
    {g : E → ℝ} {p : E →L[ℝ] ℝ} (hg : HasFDerivAt g p 0) (hp : 0 < p (S (0, 1))) {d : ι → E}
    (hd : Tendsto d l (𝓝 0)) (hz : ∀ᶠ i in l, D (d i) + N (d i) = 0)
    (hq : ∀ᶠ i in l, 0 < q (d i)) : ∀ᶠ i in l, g 0 < g (d i) := by
  set k := S (0, 1)
  set c := ‖S‖ + 1 with hc
  set P := ‖p‖ + 1 with hP
  have hc0 : 0 < c := by positivity
  have hP0 : 0 < P := by positivity
  set ε := min (1 / (2 * c)) (p k / (8 * c * c * P)) with hε
  set η := p k / (8 * c) with hη
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hN' := hd.eventually (hN.bound hε0)
  have hg' := hd.eventually ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hg).bound
    (show 0 < η by positivity))
  filter_upwards [hN', hg', hz, hq] with i h1 h2 h3 h4
  rw [zero_add] at h2
  have hDd : D (d i) = -N (d i) := eq_neg_of_add_eq_zero_left h3
  have hsplit : d i = S (-N (d i), 0) + q (d i) • k := by
    rw [← map_smul, ← map_add]
    simpa [hDd] using (hSD (d i)).symm
  have hS : ‖S (-N (d i), 0)‖ ≤ c * (ε * ‖d i‖) := by
    refine (S.le_opNorm _).trans (mul_le_mul (by simp [hc]) ?_ (norm_nonneg _) hc0.le)
    simpa [Prod.norm_def] using h1
  have hk : ‖k‖ ≤ c := by
    refine (S.le_opNorm _).trans ?_
    simp [Prod.norm_def, hc]
  have hsize : ‖d i‖ ≤ 2 * c * q (d i) := by
    have h := norm_add_le (S (-N (d i), 0)) (q (d i) • k)
    rw [← hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos h4] at h
    have hε' : c * ε ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hc0.le).trans_eq ?_
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right hε' (norm_nonneg (d i)),
      mul_le_mul_of_nonneg_left hk h4.le]
  have hε'' : P * (c * ε) * (2 * c) ≤ p k / 4 := by
    calc P * (c * ε) * (2 * c) ≤ P * (c * (p k / (8 * c * c * P))) * (2 * c) := by
          gcongr; exact min_le_right _ _
      _ = p k / 4 := by field_simp; ring
  have hlow : -(P * (c * ε) * (2 * c) * q (d i)) ≤ p (S (-N (d i), 0)) := by
    have h := (p.le_opNorm (S (-N (d i), 0))).trans
      (mul_le_mul (show ‖p‖ ≤ P by simp [hP]) hS (norm_nonneg _) hP0.le)
    rw [Real.norm_eq_abs] at h
    have := (abs_le.1 h).1
    nlinarith [mul_le_mul_of_nonneg_left hsize (show 0 ≤ P * (c * ε) by positivity)]
  have hsum : p (d i) = p (S (-N (d i), 0)) + q (d i) * p k := by
    conv_lhs => rw [hsplit]
    simp
  have hη' : η * ‖d i‖ ≤ q (d i) * (p k / 4) := by
    refine (mul_le_mul_of_nonneg_left hsize (by positivity)).trans_eq ?_
    rw [hη]; field_simp; ring
  rw [Real.norm_eq_abs] at h2
  nlinarith [(abs_le.1 h2).1, mul_le_mul_of_nonneg_right hε'' h4.le]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {fα fβ : Border (PairPath M) (PairPath M)} {B : ℝ → Form M} {v : PairPath M} {σ : ℤ}

/-- **The reading along a kernel vector.**  A form which is positive on the vectors of sign one
takes the sign along a vector of the kernel there. -/
theorem mul_pos_of_isIndexOneSign {p : PairPath M → ℝ}
    (hp : ∀ w, IsIndexOneSign H fα fβ B w 1 → 0 < p w) (hneg : p (-v) = -p v)
    (hv : v ∈ orientationSections e) (hσ : IsUnit σ) (hsign : IsIndexOneSign H fα fβ B v σ) :
    σ = 1 ∧ 0 < p v ∨ σ = -1 ∧ p v < 0 := by
  rcases Int.isUnit_iff.1 hσ with rfl | rfl
  · exact .inl ⟨rfl, hp v hsign⟩
  · have h := hsign.smul hv (show (-1 : ℝ) ≠ 0 by norm_num)
    rw [sign_neg (show (-1 : ℝ) < 0 by norm_num), SignType.coe_neg_one, neg_one_mul, neg_neg,
      neg_one_smul] at h
    exact .inr ⟨rfl, by linarith [hp _ h]⟩

end FarTopology.InstantonClosed

end
