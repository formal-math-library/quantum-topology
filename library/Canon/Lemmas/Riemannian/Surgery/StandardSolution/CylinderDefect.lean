/-
The deviation of a curvature tensor of dimension three from that of a cylinder.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.ScalarBounds
import Canon.Lemmas.Riemannian.ThreeDim.TracelessEvolution

/-!
# The quantity `R² - 2 |Ric|²`

In dimension three with non-negative sectional curvature `R² - 2 |Ric|²` is four times the sum of
the products of two sectional curvatures of a frame diagonalising the Ricci tensor, so it is
non-negative and vanishes exactly on the curvature of a product of a surface with a line. The
hypothesis is that `g(R(u, v)v, u) ≥ 0`.

* `Riemannian.ThreeDim.two_mul_tensorInner_ric_le`: `2 |Ric|² ≤ R²`.
* `Riemannian.ThreeDim.exists_hasDerivWithinAt_sq_scal_sub_le`: under the Ricci flow
  `(∂ - Δ)(R² - 2|Ric|²) ≤ 2 R (R² - 2|Ric|²) + C |∇Rm|²`.
-/

open Matrix Finset
open scoped ContDiff Topology

namespace Riemannian

namespace ThreeDim

open Coord

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3}

/-- A frame diagonalising the Ricci tensor, in which the three sums in pairs are at least half of
the total where the sectional curvature is non-negative. -/
theorem exists_ricci_frame_nonneg (hg : IsMetricOn g U) (hy : y ∈ U)
    (hsec : ∀ u v, 0 ≤ g y (curvature g y u v v) u) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ), Pᵀ * gram g y * P = 1 ∧
      Pᵀ * ricMatrix g y * P = diagonal d ∧ scal g y = ∑ i, d i ∧
      tensorInner g (ric g) (ric g) y = ∑ i, d i ^ 2 ∧
      ∀ p q, p ≠ q → 0 ≤ d p + d q - (∑ j, d j) / 2 := by
  obtain ⟨P, d, hP, hd⟩ := exists_ricci_frame hg hy
  have h1 : scal g y = ∑ i, d i := by
    have := trace_pow_inv_mul hP hd 1
    simp only [pow_one] at this
    rw [scal_eq_trace hg hy, this]
  have h2 : tensorInner g (ric g) (ric g) y = ∑ i, d i ^ 2 := by
    rw [← compInner_two, ← trace_pow_inv_mul hP hd 2, ← compSq_ricComp_eq_trace hg hy]
    rfl
  have key : ∀ p q, p ≠ q → 0 ≤ d p + d q - (∑ j, d j) / 2 := fun p q hpq => by
    have h := hsec (column P p) (column P q)
    rw [apply_curvature_column hg hy hP hd p q q p] at h
    simpa [hpq, hpq.symm] using h
  exact ⟨P, d, hP, hd, h1, h2, key⟩

/-- **Where the sectional curvature is non-negative the Ricci tensor has `2 |Ric|² ≤ R²`.** -/
theorem two_mul_tensorInner_ric_le (hg : IsMetricOn g U) (hy : y ∈ U)
    (hsec : ∀ u v, 0 ≤ g y (curvature g y u v v) u) :
    2 * tensorInner g (ric g) (ric g) y ≤ scal g y ^ 2 := by
  obtain ⟨P, d, -, -, h1, h2, h⟩ := exists_ricci_frame_nonneg hg hy hsec
  rw [h1, h2]
  linarith [(sum_sq_le_half_sq h).2]

/-- The reaction of `R² - 2|Ric|²` in three numbers. -/
theorem cylinder_reaction {a b c : ℝ} (ha : 0 ≤ b + c - (a + b + c) / 2)
    (hb : 0 ≤ a + c - (a + b + c) / 2) (hc : 0 ≤ a + b - (a + b + c) / 2) :
    4 * (a + b + c) ^ 3 - 16 * (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) +
        16 * (a ^ 3 + b ^ 3 + c ^ 3) ≤
      2 * (a + b + c) * ((a + b + c) ^ 2 - 2 * (a ^ 2 + b ^ 2 + c ^ 2)) := by
  nlinarith [mul_nonneg (mul_nonneg ha hb) hc]

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {I : Set ℝ} {t : ℝ}

/-- **The evolution of `R² - 2|Ric|²`**: where the sectional curvature is
non-negative its heat operator is at most twice
its product with `R`, up to a multiple of `|∇Rm|²`. -/
theorem exists_hasDerivWithinAt_sq_scal_sub_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (I : Set ℝ) (U : Set (Space 3)),
      IsFlowOn G I U → I.OrdConnected → I.Nontrivial → ∀ t ∈ I, ∀ y ∈ U,
        (∀ u v, 0 ≤ G t y (curvature (G t) y u v v) u) →
        ∃ r, HasDerivWithinAt
            (fun s => scal (G s) y ^ 2 - 2 * tensorInner (G s) (ric (G s)) (ric (G s)) y) r I t ∧
          r - lap (G t)
              (fun z => scal (G t) z ^ 2 - 2 * tensorInner (G t) (ric (G t)) (ric (G t)) z) y ≤
            2 * scal (G t) y *
                (scal (G t) y ^ 2 - 2 * tensorInner (G t) (ric (G t)) (ric (G t)) y) +
              C * derivSq (G t) 1 y := by
  refine ⟨4 * (3 : ℕ) ^ 2, by positivity, fun G I U hG hI hI' t ht y hy hsec => ?_⟩
  have hm := hG.isMetricOn t
  have hN := hG.hasDerivWithinAt_tensorInner_ric hI hI' ht hy
  have hR := hG.hasDerivWithinAt_scal hI hI' ht hy
  refine ⟨_, (hR.fun_pow 2).sub (hN.const_mul 2), ?_⟩
  have hS := contDiffOn_scal hm
  have hTS : ContDiffOn ℝ ∞ (tensorInner (G t) (ric (G t)) (ric (G t))) U :=
    contDiffOn_tensorInner hm (contDiffOn_ric hm) (contDiffOn_ric hm)
  have hlap : lap (G t)
      (fun z => scal (G t) z ^ 2 - 2 * tensorInner (G t) (ric (G t)) (ric (G t)) z) y =
      2 * scal (G t) y * lap (G t) (scal (G t)) y +
        2 * gradInner (G t) (scal (G t)) (scal (G t)) y -
        2 * lap (G t) (tensorInner (G t) (ric (G t)) (ric (G t))) y := by
    rw [show (fun z => scal (G t) z ^ 2 - 2 * tensorInner (G t) (ric (G t)) (ric (G t)) z) =
        scal (G t) * scal (G t) - (2 : ℝ) • tensorInner (G t) (ric (G t)) (ric (G t)) from
      funext fun z => by simp [pow_two],
      lap_sub hm.isOpen (show ContDiffOn ℝ ∞ (scal (G t) * scal (G t)) U from hS.mul hS)
        (show ContDiffOn ℝ ∞ ((2 : ℝ) • tensorInner (G t) (ric (G t)) (ric (G t))) U from
          hTS.const_smul (2 : ℝ)) hy, lap_const_smul hm.isOpen hTS hy, lap_mul hm hS hS hy]
    ring
  have hgrad : 0 ≤ gradInner (G t) (scal (G t)) (scal (G t)) y := by
    have := compSq_nonneg hm hy (fun a : Fin 1 → Fin 3 => pd (a 0) (scal (G t)))
    rwa [compSq, compInner_pd] at this
  have hD : gradTensorSq (G t) (cov2 (G t) (ric (G t))) y ≤ (3 : ℕ) ^ 2 * derivSq (G t) 1 y := by
    rw [← compSq_cov_two]
    exact (compSq_cov_ricComp_le_derivSq_one hm hy).trans_eq (by norm_num)
  obtain ⟨P, d, hP, hd, h1, h2, h⟩ := exists_ricci_frame_nonneg hm hy hsec
  have hA : tensorInner (G t) (riemRic (G t)) (ric (G t)) y = 5 / 2 * (∑ i, d i) * ∑ i, d i ^ 2
      - (∑ i, d i) ^ 3 / 2 - 2 * ∑ i, d i ^ 3 := by
    have := trace_pow_inv_mul hP hd 1
    simp only [pow_one] at this
    rw [tensorInner_riemRic_eq hm hy, this, trace_pow_inv_mul hP hd 2, trace_pow_inv_mul hP hd 3]
  rw [hlap, hA, h1, h2]
  have k01 := h 0 1 (by decide)
  have k02 := h 0 2 (by decide)
  have k12 := h 1 2 (by decide)
  simp only [Fin.sum_univ_three] at k01 k02 k12 ⊢
  have := cylinder_reaction k12 k02 k01
  push_cast at hD ⊢
  linarith

end ThreeDim

end Riemannian
