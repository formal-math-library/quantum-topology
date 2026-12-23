/-
Evolution of the index quantities of a metric in coordinates under the Ricci flow.
-/
import Canon.Lemmas.Riemannian.Coordinate.RicciEvolution

/-!
# Evolution equations in coordinates

For a flow `G t` of metrics on an open set of `ℝⁿ` (`Riemannian.Coord.IsFlowOn`) on an interval:

* `hasDerivWithinAt_ginv`: `∂g^ij = 2 R^ij`;
* the two traces of the rate `A` of the connection, `g^ij A^k_ij = 0` and `A^i_ik = -∂_k R`, and
  the trace of the rate of the Ricci tensor, `ΔR`;
* `hasDerivWithinAt_scal`: `∂R = ΔR + 2|Ric|²`;
* `hasDerivWithinAt_lap`: `∂(Δf) = Δ(∂f) + 2⟨Ric, ∇²f⟩`;
* `hasDerivWithinAt_gradInner`: `∂⟨df, dh⟩ = 2 Ric(df, dh) + ⟨∂df, dh⟩ + ⟨df, ∂dh⟩`;
* `hasDerivWithinAt_volDensity`: `∂√(det g) = -R √(det g)`.
-/

open scoped ContDiff Topology
open Set

namespace Riemannian

namespace Coord

variable {n : ℕ} {I : Set ℝ} {U : Set (Space n)}

variable {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {y : Space n}

/-- The rate of the connection is smooth. -/
theorem contDiffOn_gammaRate (hg : IsMetricOn g U) (k i j : Fin n) :
    ContDiffOn ℝ ∞ (gammaRate g k i j) U := by
  have hc := contDiffOn_cov2 hg (fun a b => contDiffOn_ric hg a b)
  exact ContDiffOn.sum fun l _ =>
    (contDiffOn_ginv hg k l).mul (((hc _ _ _).add (hc _ _ _)).sub (hc _ _ _)).neg

/-- The rate of the connection is symmetric in the lower indices. -/
theorem gammaRate_symm (hg : IsMetricOn g U) (hy : y ∈ U) (k i j : Fin n) :
    gammaRate g k i j y = gammaRate g k j i y := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [gammaRateLower, gammaRateLower,
    cov2_symm hg hy (fun z hz p q => ric_symm hg hz p q) l i j]
  ring

/-- The trace `A^i_ik` of the rate `A` of the connection is `-∂_k R`. -/
theorem sum_gammaRate (hg : IsMetricOn g U) (hy : y ∈ U) (k : Fin n) :
    ∑ i, gammaRate g i i k y = -pd k (scal g) y := by
  have hr : ∀ a b, DifferentiableAt ℝ (ric g a b) y := fun a b =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg a b) hy
  have h1 : ∑ i, ∑ l, ginv g i l y * cov2 g (ric g) i k l y =
      ∑ i, ∑ l, ginv g i l y * cov2 g (ric g) l i k y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [ginv_symm hg y a b, cov2_symm hg hy (fun z hz p q => ric_symm hg hz p q) b k a]
  have h2 : ∑ i, ∑ l, ginv g i l y * cov2 g (ric g) k i l y = pd k (scal g) y :=
    sum_ginv_cov2 hg hy hr k
  simp only [gammaRate, gammaRateLower, mul_neg, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [h1, h2]
  ring

/-- The trace `g^ij A^k_ij` of the rate `A` of the connection vanishes, by the contracted Bianchi
identity. -/
theorem sum_ginv_gammaRate (hg : IsMetricOn g U) (hy : y ∈ U) (k : Fin n) :
    ∑ i, ∑ j, ginv g i j y * gammaRate g k i j y = 0 := by
  have hr : ∀ a b, DifferentiableAt ℝ (ric g a b) y := fun a b =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg a b) hy
  have hB : ∀ l, ∑ i, ∑ j, ginv g i j y * cov2 g (ric g) j i l y =
      pd l (scal g) y / 2 := fun l => by
    rw [← contracted_bianchi hg hy l, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [ginv_symm hg y b a]
  have hz : ∀ l, ∑ i, ∑ j, ginv g i j y * gammaRateLower g i j l y = 0 := fun l => by
    simp only [gammaRateLower, mul_neg, mul_sub, mul_add, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hB, contracted_bianchi hg hy l,
      sum_ginv_cov2 hg hy hr l]
    change -(pd l (scal g) y / 2 + pd l (scal g) y / 2 - pd l (scal g) y) = 0
    ring
  calc ∑ i, ∑ j, ginv g i j y * gammaRate g k i j y
      = ∑ l, ginv g k l y * ∑ i, ∑ j, ginv g i j y * gammaRateLower g i j l y := by
        simp only [gammaRate, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp only [hz, mul_zero, Finset.sum_const_zero]

/-- The trace of the evolution of the Ricci tensor is the Laplacian of `R`. -/
theorem sum_ginv_ricRate (hm : IsMetricOn g U) (hy : y ∈ U) :
    ∑ j, ∑ k, ginv g j k y * ricRate g j k y = lap g (scal g) y := by
  simp only [← variation_ric hm hy]
  set A := gammaRate g
  have hA : ∀ a b c, DifferentiableAt ℝ (A a b c) y := fun a b c =>
    differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_gammaRate hm a b c) hy
  have hd : ∀ j k, DifferentiableAt ℝ (ginv g j k) y := fun j k =>
    differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_ginv hm j k) hy
  -- the derivative of the vanishing trace
  set X := ∑ j, ∑ k, ∑ i, ∑ m, gamma g j i m y * ginv g m k y * A i j k y
  have e1 : ∑ j, ∑ k, ginv g j k y * ∑ i, pd i (A i j k) y = 2 * X := by
    have h0 : ∀ i, ∑ j, ∑ k, (pd i (ginv g j k) y * A i j k y +
        ginv g j k y * pd i (A i j k) y) = 0 := fun i => by
      rw [← pd_const i (0 : ℝ) y,
        ← pd_congr (Filter.eventually_of_mem (hm.isOpen.mem_nhds hy)
          fun z hz => sum_ginv_gammaRate hm hz i) i,
        pd_sum (F := fun j z => ∑ k, ginv g j k z * A i j k z) _
          fun j _ => DifferentiableAt.fun_sum fun k _ => (hd j k).mul (hA i j k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pd_sum (F := fun k z => ginv g j k z * A i j k z) _
          fun k _ => (hd j k).mul (hA i j k)]
      exact Finset.sum_congr rfl fun k _ => (pd_mul (hd j k) (hA i j k) i).symm
    have h1 : ∑ j, ∑ k, ∑ i, (-∑ m, gamma g j i m y * ginv g m k y
        - ∑ m, gamma g k i m y * ginv g j m y) * A i j k y = -2 * X := by
      have hX : ∑ j, ∑ k, ∑ i, ∑ m, gamma g k i m y * ginv g j m y * A i j k y = X := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
        rw [ginv_symm hm y k m,
          show A i k j y = A i j k y from gammaRate_symm hm hy i k j]
      simp only [sub_mul, neg_mul, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        hX, X]
      ring
    calc ∑ j, ∑ k, ginv g j k y * ∑ i, pd i (A i j k) y
        = ∑ i, ∑ j, ∑ k, ginv g j k y * pd i (A i j k) y := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      _ = ∑ i, -∑ j, ∑ k, pd i (ginv g j k) y * A i j k y :=
          Finset.sum_congr rfl fun i _ => by
            have := h0 i
            simp only [Finset.sum_add_distrib] at this
            linarith
      _ = 2 * X := by
          rw [Finset.sum_neg_distrib, Finset.sum_comm,
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
          simp only [pd_ginv hm hy]
          rw [h1]
          ring
  -- the derivative of the other trace
  have e2 : ∀ j k, ∑ i, pd j (A i i k) y = -pd j (pd k (scal g)) y := fun j k => by
    rw [← pd_sum (F := fun i => A i i k) _ (fun i _ => hA i i k), ← pd_neg]
    exact pd_congr (Filter.eventually_of_mem (hm.isOpen.mem_nhds hy)
      fun z hz => sum_gammaRate hm hz k) j
  have e3 : ∀ j k, ∑ i, ∑ m, A i i m y * gamma g m j k y =
      -∑ m, gamma g m j k y * pd m (scal g) y := fun j k => by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul, sum_gammaRate hm hy m]
    ring
  have e4 : ∑ j, ∑ k, ginv g j k y *
      ∑ i, ∑ m, gamma g i i m y * A m j k y = 0 := by
    calc _ = ∑ i, ∑ m, gamma g i i m y * ∑ j, ∑ k, ginv g j k y * A m j k y := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by simp only [A, sum_ginv_gammaRate hm hy, mul_zero, Finset.sum_const_zero]
  -- the two remaining terms are `X`
  have e5 : ∑ j, ∑ k, ginv g j k y * ∑ i, ∑ m, A i j m y * gamma g m i k y = X := by
    simp only [Finset.mul_sum, X]
    conv_lhs => enter [2, j, 2, k]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    rw [ginv_symm hm y k m, show A i k j y = A i j k y from gammaRate_symm hm hy i k j]
    ring
  have e6 : ∑ j, ∑ k, ginv g j k y * ∑ i, ∑ m, gamma g i j m y * A m i k y = X := by
    simp only [Finset.mul_sum, X]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    rw [gamma_symm hm y i j m]
    ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add, e1, e2, e3, e4, e5,
    e6, mul_neg, Finset.sum_neg_distrib, lap, hess, cov1]
  ring

namespace IsFlowOn

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {t : ℝ}

/-- Evolution of the inverse metric: `∂g^ij = 2 R^ij`. -/
theorem hasDerivWithinAt_ginv (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U)
    (i j : Fin n) :
    HasDerivWithinAt (fun s => ginv (G s) i j y)
      (2 * ∑ a, ∑ b, ginv (G t) i a y * ric (G t) a b y * ginv (G t) b j y) I t := by
  refine ((hG.isMetricFamilyOn hI hI').hasDerivWithinAt_ginv ht (hG.hasDerivWithinAt t ht) hy
    i j).congr_deriv ?_
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Evolution of the scalar curvature: `∂R = ΔR + 2|Ric|²`. -/
theorem hasDerivWithinAt_scal (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U) :
    HasDerivWithinAt (fun s => scal (G s) y)
      (lap (G t) (scal (G t)) y + 2 * tensorInner (G t) (ric (G t)) (ric (G t)) y) I t := by
  have h : HasDerivWithinAt (fun s => scal (G s) y) _ I t :=
    HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun k _ =>
      (hG.hasDerivWithinAt_ginv hI hI' ht hy j k).mul (hG.hasDerivWithinAt_ric hI hI' ht hy j k)
  refine h.congr_deriv ?_
  have e0 : ∀ P Q : Fin n → Fin n → ℝ,
      ∑ i, ∑ j, (P i j + Q i j) = ∑ i, ∑ j, P i j + ∑ i, ∑ j, Q i j := fun P Q => by
    simp only [Finset.sum_add_distrib]
  rw [e0, sum_ginv_ricRate (hG.isMetricOn t) hy, add_comm]
  congr 1
  simp only [tensorInner, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [ginv_symm (hG.isMetricOn t) y b j]
  ring

variable {f h : ℝ → Space n → ℝ} {f' h' : Space n → ℝ}

/-- Evolution of the Laplacian: `∂(Δf) = Δ(∂f) + 2⟨Ric, ∇²f⟩`. -/
theorem hasDerivWithinAt_lap (hG : IsFlowOn G I U) (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => f p.1 p.2) (I ×ˢ U)) (ht : t ∈ I) (hy : y ∈ U)
    (hf' : ∀ z ∈ U, HasDerivWithinAt (fun s => f s z) (f' z) I t) :
    HasDerivWithinAt (fun s => lap (G s) (f s) y)
      (lap (G t) f' y + 2 * tensorInner (G t) (ric (G t)) (hess (G t) (f t)) y) I t := by
  have hp : ∀ z ∈ U, ∀ j, HasDerivWithinAt (fun s => pd j (f s) z) (pd j f' z) I t := fun z hz =>
    hasDerivWithinAt_pd hI hI' (hG.isMetricOn t).isOpen hf ht hz hf'
  have hpp : ∀ i j, HasDerivWithinAt (fun s => pd i (pd j (f s)) y) (pd i (pd j f') y) I t :=
    fun i j => hasDerivWithinAt_pd (F := fun s => pd j (f s)) hI hI'
      (hG.isMetricOn t).isOpen ((hG.isMetricFamilyOn hI hI').contDiffOn_pd hf j) ht hy
      (fun z hz => hp z hz j) i
  have hd : HasDerivWithinAt (fun s => lap (G s) (f s) y) _ I t :=
    HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      (hG.hasDerivWithinAt_ginv hI hI' ht hy i j).mul ((hpp i j).sub (HasDerivWithinAt.fun_sum
        fun k _ => (hG.hasDerivWithinAt_gamma hI hI' ht hy k i j).mul (hp y hy k)))
  refine hd.congr_deriv ?_
  have e : ∑ i, ∑ j, ∑ k, ginv (G t) i j y *
      (gammaRate (G t) k i j y * pd k (f t) y) = 0 := by
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, sum_ginv_gammaRate (hG.isMetricOn t) hy, zero_mul,
      Finset.sum_const_zero]
  have e' : ∑ i, ∑ j, (∑ a, ∑ b, ginv (G t) i a y * ric (G t) a b y * ginv (G t) b j y) *
      hess (G t) (f t) i j y = tensorInner (G t) (ric (G t)) (hess (G t) (f t)) y := by
    simp only [tensorInner, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [ginv_symm (hG.isMetricOn t) y i a]
    ring
  have e0 : ∀ P Q : Fin n → Fin n → ℝ,
      ∑ i, ∑ j, (P i j + Q i j) = ∑ i, ∑ j, P i j + ∑ i, ∑ j, Q i j := fun P Q => by
    simp only [Finset.sum_add_distrib]
  rw [e0, ← e', add_comm]
  congr 1
  · rw [← sub_eq_zero]
    simp only [lap, hess, cov1, mul_sub, mul_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum, e]
    ring
  · simp only [hess, cov1, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- Evolution of the inner product of differentials. -/
theorem hasDerivWithinAt_gradInner (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => f p.1 p.2) (I ×ˢ U))
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => h p.1 p.2) (I ×ˢ U)) (ht : t ∈ I) (hy : y ∈ U)
    (hf' : ∀ z ∈ U, HasDerivWithinAt (fun s => f s z) (f' z) I t)
    (hh' : ∀ z ∈ U, HasDerivWithinAt (fun s => h s z) (h' z) I t) :
    HasDerivWithinAt (fun s => gradInner (G s) (f s) (h s) y)
      (2 * tensorInner (G t) (ric (G t)) (fun a b z => pd a (f t) z * pd b (h t) z) y
        + gradInner (G t) f' (h t) y + gradInner (G t) (f t) h' y) I t := by
  have hd : HasDerivWithinAt (fun s => gradInner (G s) (f s) (h s) y) _ I t :=
    HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      (hG.hasDerivWithinAt_ginv hI hI' ht hy i j).mul
        ((hasDerivWithinAt_pd hI hI' (hG.isMetricOn t).isOpen hf ht hy hf' i).mul
          (hasDerivWithinAt_pd hI hI' (hG.isMetricOn t).isOpen hh ht hy hh' j))
  refine hd.congr_deriv ?_
  have e : ∑ i, ∑ j, (∑ a, ∑ b, ginv (G t) i a y * ric (G t) a b y * ginv (G t) b j y) *
      (pd i (f t) y * pd j (h t) y) =
        tensorInner (G t) (ric (G t)) (fun a b z => pd a (f t) z * pd b (h t) z) y := by
    simp only [tensorInner, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [ginv_symm (hG.isMetricOn t) y i a]
    ring
  have e0 : ∀ P Q : Fin n → Fin n → ℝ,
      ∑ i, ∑ j, (P i j + Q i j) = ∑ i, ∑ j, P i j + ∑ i, ∑ j, Q i j := fun P Q => by
    simp only [Finset.sum_add_distrib]
  rw [e0, ← e, add_assoc]
  congr 1
  · simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  · simp only [gradInner, mul_add, Finset.sum_add_distrib]

/-- Evolution of the volume density: `∂√(det g) = -R √(det g)`. -/
theorem hasDerivWithinAt_volDensity (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U) :
    HasDerivWithinAt (fun s => volDensity (G s) y)
      (-scal (G t) y * volDensity (G t) y) I t := by
  refine ((hG.isMetricFamilyOn hI hI').hasDerivWithinAt_volDensity ht (hG.hasDerivWithinAt t ht)
    hy).congr_deriv ?_
  simp only [scal, mul_left_comm _ (-2 : ℝ), ← Finset.mul_sum]
  ring

end IsFlowOn

end Coord

end Riemannian
