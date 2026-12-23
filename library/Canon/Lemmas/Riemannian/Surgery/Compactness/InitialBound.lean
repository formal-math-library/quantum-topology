/-
Bounds on the derivatives of the Christoffel symbols from bounds on those of the metric.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.ChartBootstrap
import Canon.Lemmas.Riemannian.Coordinate.FlowBootstrap
import Canon.Lemmas.Riemannian.Surgery.Compactness.UniformBootstrap

/-!
# Derivatives of the Christoffel symbols

* `Riemannian.Coord.gammaJetMap`: the Christoffel symbols as a bilinear expression of the inverse
  metric and the derivative of the metric.
* `Riemannian.Coord.exists_bound_bilin_fderiv`: bounds of all derivatives pass to a bilinear
  expression in a family and the first derivatives of another.
* `Riemannian.Coord.exists_bound_gammaVal`: for a family of metrics bounded below on a compact
  set, with all derivatives bounded uniformly in the family, all derivatives of the inverse metric
  and of the Christoffel symbols are bounded uniformly.
-/

open scoped ContDiff Topology
open Set

set_option maxSynthPendingDepth 5

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The Christoffel symbols in the inverse metric and the derivative of the metric. -/
noncomputable def gammaJetMap (n : ℕ) :
    (Fin n → Fin n → ℝ) →L[ℝ] (Space n →L[ℝ] Space n →L[ℝ] Space n →L[ℝ] ℝ) →L[ℝ]
      Fin n → Fin n → Fin n → ℝ :=
  (LinearMap.mk₂ ℝ
    (fun (W : Fin n → Fin n → ℝ) (P : Space n →L[ℝ] Space n →L[ℝ] Space n →L[ℝ] ℝ) =>
      fun k i j => ∑ l, W l k * ((P (vec i) (vec j) (vec l) + P (vec j) (vec i) (vec l) -
        P (vec l) (vec i) (vec j)) / 2))
    (fun W W' P => by funext k i j; simp [add_mul, Finset.sum_add_distrib])
    (fun c W P => by funext k i j; simp [Finset.mul_sum, mul_assoc])
    (fun W P P' => by
      funext k i j
      simp only [_root_.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring)
    (fun c W P => by
      funext k i j
      simp only [_root_.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring)).toContinuousBilinearMap

/-- The Christoffel symbols through the first derivative of the metric. -/
theorem gammaVal_eq (hg : IsMetricOn g U) (hy : y ∈ U) :
    gammaVal g y = gammaJetMap n (ginvVal g y) (fderiv ℝ g y) := by
  funext k i j
  have hd := (hg.contDiffAt hy).differentiableAt (by simp)
  have e : ∀ a b c : Fin n,
      pd a (fun z => gram g z b c) y = fderiv ℝ g y (vec a) (vec b) (vec c) := fun a b c =>
    fderiv_bilin_apply hd (vec a) (vec b) (vec c)
  simp only [gammaVal, gamma_eq hg hy, e]
  rfl

/-- Bounds of all derivatives pass to a bilinear expression in a family and the first derivatives
of another family. -/
theorem exists_bound_bilin_fderiv {ι E A F R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {S K : Set E} (hS : IsOpen S) (hKS : K ⊆ S)
    (B : A →L[ℝ] (E →L[ℝ] F) →L[ℝ] R) {w : ι → E → A} {G : ι → E → F} {H : ι → E → R}
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) S) (hG : ∀ i, ContDiffOn ℝ ∞ (G i) S)
    (hH : ∀ i, EqOn (H i) (fun z => B (w i z) (fderiv ℝ (G i) z)) S) {j : ℕ}
    (hwb : ∀ l ≤ j, ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (w i) y‖ ≤ C)
    (hGb : ∀ l, ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (G i) y‖ ≤ C) :
    ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (H i) y‖ ≤ C := by
  obtain ⟨CW, hCW0, hCW⟩ := SmoothLimit.exists_bound_le
    (f := fun l (x : ι × K) => ‖iteratedFDeriv ℝ l (w x.1) x.2‖)
    fun l hl => (hwb l hl).imp fun C hC x => hC _ _ x.2.2
  obtain ⟨CP, hCP0, hCP⟩ := SmoothLimit.exists_bound_le
    (f := fun l (x : ι × K) => ‖iteratedFDeriv ℝ (l + 1) (G x.1) x.2‖) (j := j)
    fun l _ => (hGb (l + 1)).imp fun C hC x => hC _ _ x.2.2
  refine ⟨‖B‖ * 2 ^ j * (CW * CP), fun i y hy => ?_⟩
  rw [((Set.EqOn.eventuallyEq_of_mem (hH i)
    (hS.mem_nhds (hKS hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact SmoothLimit.norm_iteratedFDeriv_bilin_le hS B (hw i)
    ((hG i).fderiv_of_isOpen hS (by simp)) (hKS hy)
    (fun l hl => hCW l hl (i, ⟨y, hy⟩))
    (fun l hl => norm_iteratedFDeriv_fderiv.trans_le (hCP l hl (i, ⟨y, hy⟩)))

/-- **Bounds of all derivatives of the Christoffel symbols.**  For metrics bounded below on a
compact set with all derivatives bounded uniformly, those of the inverse metric and of the
Christoffel symbols are bounded uniformly. -/
theorem exists_bound_gammaVal {ι : Type*} {G : ι → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hg : ∀ i, IsMetricOn (G i) U) {K : Set (Space n)} (hKU : K ⊆ U) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ i, ∀ y ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ G i y v v)
    (hb : ∀ l, ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (G i) y‖ ≤ C) (j : ℕ) :
    (∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (ginvVal (G i)) y‖ ≤ C) ∧
      ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (gammaVal (G i)) y‖ ≤ C := by
  have hginv : ∀ i, ContDiffOn ℝ ∞ (ginvVal (G i)) U := fun i =>
    contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => contDiffOn_ginv (hg i) a b
  have hgam : ∀ i, ContDiffOn ℝ ∞ (gammaVal (G i)) U := fun i =>
    contDiffOn_pi.2 fun k => contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b =>
      contDiffOn_gamma (hg i) k a b
  have hW : ∀ j, (∀ l ≤ j, ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (ginvVal (G i)) y‖ ≤ C) →
      ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (gammaVal (G i)) y‖ ≤ C := by
    intro j hj
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i => isEmptyElim i⟩
    exact exists_bound_bilin_fderiv (hg i₀).isOpen hKU (gammaJetMap n) hginv
      (fun i => (hg i).contDiffOn) (fun i z hz => gammaVal_eq (hg i) hz) hj hb
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    suffices hnext : ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (ginvVal (G i)) y‖ ≤ C by
      refine ⟨hnext, hW j fun l hl => ?_⟩
      rcases hl.lt_or_eq with h | rfl
      exacts [(ih l h).1, hnext]
    rcases j with - | j
    · refine ⟨n / c, fun i y hy => ?_⟩
      rw [norm_iteratedFDeriv_zero, pi_norm_le_iff_of_nonneg (by positivity)]
      intro a
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun b => abs_ginv_le (hg i) (hKU hy) hc (hlo i y hy) a b
    obtain ⟨CW, hCW0, hCW⟩ := SmoothLimit.exists_bound_le
      (f := fun l (x : ι × K) => ‖iteratedFDeriv ℝ l (ginvVal (G x.1)) x.2‖) (j := j)
      fun l hl => ((ih l (Nat.lt_succ_of_le hl)).1).imp fun C hC x => hC _ _ x.2.2
    obtain ⟨CΓ, hCΓ0, hCΓ⟩ := SmoothLimit.exists_bound_le
      (f := fun l (x : ι × K) => ‖iteratedFDeriv ℝ l (gammaVal (G x.1)) x.2‖) (j := j)
      fun l hl => ((ih l (Nat.lt_succ_of_le hl)).2).imp fun C hC x => hC _ _ x.2.2
    refine ⟨‖ginvMap n‖ * 2 ^ j * (CΓ * CW), fun i y hy => ?_⟩
    have hU := (hg i).isOpen
    rw [SmoothLimit.norm_iteratedFDeriv_succ_eq hU
      (fun z hz => fderiv_ginvVal (hg i) hz) (hKU hy)]
    exact SmoothLimit.norm_iteratedFDeriv_bilin_le hU (ginvMap n) (hgam i) (hginv i) (hKU hy)
      (fun l hl => hCΓ l hl (i, ⟨y, hy⟩)) (fun l hl => hCW l hl (i, ⟨y, hy⟩))

end Coord

end Riemannian
