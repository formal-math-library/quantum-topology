/-
The Ricci flow with a cosmological constant in coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.RicciEvolution

/-!
# The Ricci flow with a cosmological constant

For a smooth family of metrics in coordinates with `∂_t g = -2 (Ric + μ g)` the Christoffel symbols
and the Ricci tensor change as under the Ricci flow, because `g` is parallel. The inverse metric
changes by `∂_t g^ij = 2 (R^ij + μ g^ij)`.

* `ricciUp g i k`: the Ricci tensor `R_i^k` with an index raised, and its derivatives.
* `gradScal g k`: the gradient `∇^k R` of the scalar curvature, and its derivatives.
-/

namespace Published3.Riemannian.CosmologicalFlow

open _root_.Riemannian _root_.Riemannian.Coord
open scoped ContDiff

section Metric

variable {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The Ricci tensor `R_i^k` with one index raised. -/
noncomputable def ricciUp (i k : Fin n) (y : Space n) : ℝ := ∑ l, ginv g k l y * ric g l i y

/-- The gradient `∇^k R` of the scalar curvature. -/
noncomputable def gradScal (k : Fin n) (y : Space n) : ℝ := ∑ l, ginv g k l y * pd l (scal g) y

variable {g} {U : Set (Space n)} {y : Space n} (hg : IsMetricOn g U) (hy : y ∈ U)

include hg hy

/-- The derivative of the Ricci tensor with one index raised. -/
theorem pd_ricciUp (i j k : Fin n) :
    pd i (ricciUp g j k) y = ∑ l, ginv g k l y * cov2 g (ric g) i l j y +
      ∑ m, gamma g m i j y * ricciUp g m k y - ∑ m, gamma g k i m y * ricciUp g j m y := by
  have h : _ = pd i (ricciUp g j k) y - ∑ m, gamma g m i j y * ricciUp g m k y +
      ∑ m, gamma g k i m y * ricciUp g j m y := sum_ginv_cov2_raise hg hy (S := ric g)
    (fun a b => differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg a b) hy) i k j
  linear_combination -h

/-- The derivative of the gradient of the scalar curvature. -/
theorem pd_gradScal (i k : Fin n) :
    pd i (gradScal g k) y = ∑ l, ginv g k l y * hess g (scal g) i l y -
      ∑ m, gamma g k i m y * gradScal g m y := by
  have h1 : ∀ l, DifferentiableAt ℝ (ginv g k l) y := fun l =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ginv hg k l) hy
  have h2 : ∀ l, DifferentiableAt ℝ (pd l (scal g)) y := fun l =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_pd hg.isOpen (contDiffOn_scal hg) l) hy
  have h3 : pd i (gradScal g k) y =
      ∑ l, (pd i (ginv g k l) y * pd l (scal g) y + ginv g k l y * pd i (pd l (scal g)) y) := by
    refine (pd_sum (F := fun l z => ginv g k l z * pd l (scal g) z) Finset.univ
      (fun l _ => (h1 l).mul (h2 l)) i).trans ?_
    exact Finset.sum_congr rfl fun l _ => pd_mul (h1 l) (h2 l) i
  have h4 : ∑ l, (∑ m, gamma g k i m y * ginv g m l y) * pd l (scal g) y =
      ∑ m, gamma g k i m y * gradScal g m y := by
    simp only [gradScal, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have h5 : ∑ l, (∑ m, gamma g l i m y * ginv g k m y) * pd l (scal g) y =
      ∑ l, ginv g k l y * ∑ m, gamma g m i l y * pd m (scal g) y := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  simp only [h3, pd_ginv hg hy, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, h4, h5, hess, cov1, mul_sub]
  ring

omit hg hy in
/-- The square of the Ricci tensor with one index raised. -/
theorem sum_ricciUp_mul (i k : Fin n) :
    ∑ m, ricciUp g m k y * ricciUp g i m y = ∑ l, ginv g k l y * ricSq g l i y := by
  simp only [ricciUp, ricSq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

end Metric

section Flow

variable {n : ℕ} {μ t : ℝ} {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ}
  {U : Set (Space n)} {y : Space n}

variable (hG : IsMetricFamilyOn G I U)
  (hμ : ∀ t ∈ I, ∀ z ∈ U, ∀ a b, HasDerivWithinAt (fun s => gram (G s) z a b)
    (-2 * (ric (G t) a b z + μ * gram (G t) z a b)) I t)

include hG

/-- The Ricci tensor with one index raised is smooth in time and space. -/
theorem contDiffOn_ricciUp (i k : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => ricciUp (G p.1) i k p.2) (I ×ˢ U) :=
  ContDiffOn.sum fun l _ => (hG.contDiffOn_ginv k l).mul (hG.contDiffOn_ric l i)

/-- The gradient of the scalar curvature is smooth in time and space. -/
theorem contDiffOn_gradScal (k : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => gradScal (G p.1) k p.2) (I ×ˢ U) :=
  ContDiffOn.sum fun l _ => (hG.contDiffOn_ginv k l).mul
    (hG.contDiffOn_pd (F := fun s => scal (G s)) hG.contDiffOn_scal l)

include hμ

/-- The Christoffel symbols change as under the Ricci flow. -/
theorem hasDerivWithinAt_gamma (ht : t ∈ I) (hy : y ∈ U) (k i j : Fin n) :
    HasDerivWithinAt (fun s => gamma (G s) k i j y) (gammaRate (G t) k i j y) I t := by
  have hm := hG.isMetricOn t ht
  refine (hG.hasDerivWithinAt_gamma
    (h := fun a b z => -2 * (ric (G t) a b z + μ * gram (G t) z a b))
    ht (hμ t ht) hy k i j).congr_deriv ?_
  have hr : ∀ b c, DifferentiableAt ℝ (ric (G t) b c) y := fun b c =>
    differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_ric hm b c) hy
  have hg : ∀ b c, DifferentiableAt ℝ (fun z => gram (G t) z b c) y := fun b c =>
    differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_gram hm b c) hy
  have hc : ∀ a b c : Fin n, cov2 (G t) (fun a b z => -2 * (ric (G t) a b z + μ * gram (G t) z a b))
      a b c y = -2 * cov2 (G t) (ric (G t)) a b c y := fun a b c => by
    have h0 := cov2_gram hm hy a b c
    have h1 : pd a (fun z => -2 * (ric (G t) b c z + μ * gram (G t) z b c)) y =
        -2 * (pd a (ric (G t) b c) y + μ * pd a (fun z => gram (G t) z b c) y) := by
      rw [pd_const_mul (f := fun z => ric (G t) b c z + μ * gram (G t) z b c)
          ((hr b c).add ((hg b c).const_mul μ)),
        pd_add (h := fun z => μ * gram (G t) z b c) (hr b c) ((hg b c).const_mul μ),
        pd_const_mul (hg b c)]
    simp only [cov2] at h0 ⊢
    rw [h1]
    have h2 : ∀ F : Fin n → ℝ, ∀ A B : Fin n → ℝ, ∑ m, F m * (-2 * (A m + μ * B m)) =
        -2 * (∑ m, F m * A m + μ * ∑ m, F m * B m) := fun F A B => by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [h2, h2]
    linear_combination -2 * μ * h0
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [gammaRateLower, hc, hc, hc, ginv_symm hm y k l]
  ring

/-- The Ricci tensor changes as under the Ricci flow. -/
theorem hasDerivWithinAt_ric (ht : t ∈ I) (hy : y ∈ U) (j k : Fin n) :
    HasDerivWithinAt (fun s => ric (G s) j k y) (ricRate (G t) j k y) I t := by
  have hd : ∀ a l p q : Fin n, HasDerivWithinAt (fun s => pd a (gamma (G s) l p q) y)
      (pd a (gammaRate (G t) l p q) y) I t := fun a l p q =>
    hasDerivWithinAt_pd (F := fun s z => gamma (G s) l p q z) hG.ordConnected hG.nontrivial
      hG.isOpen (hG.contDiffOn_gamma l p q) ht hy
      (fun z hz => hasDerivWithinAt_gamma hG hμ ht hz l p q) a
  have hg := fun l p q : Fin n => hasDerivWithinAt_gamma hG hμ ht hy l p q
  have h := HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (((hd i i j k).sub (hd j i i k)).add
      (HasDerivWithinAt.fun_sum fun m (_ : m ∈ Finset.univ) => (hg i i m).mul (hg m j k))).sub
      (HasDerivWithinAt.fun_sum fun m (_ : m ∈ Finset.univ) => (hg i j m).mul (hg m i k))
  refine (h.congr (fun s hs => Finset.sum_congr rfl fun i _ =>
    riem_eq (hG.isMetricOn s hs) hy i j k i)
    (Finset.sum_congr rfl fun i _ => riem_eq (hG.isMetricOn t ht) hy i j k i)).congr_deriv ?_
  exact variation_ric (hG.isMetricOn t ht) hy j k

/-- The inverse metric changes by `∂_t g^ij = 2 (R^ij + μ g^ij)`. -/
theorem hasDerivWithinAt_ginv (ht : t ∈ I) (hy : y ∈ U) (i j : Fin n) :
    HasDerivWithinAt (fun s => ginv (G s) i j y)
      (2 * (∑ a, ∑ b, ginv (G t) i a y * ric (G t) a b y * ginv (G t) b j y +
        μ * ginv (G t) i j y)) I t := by
  have hm := hG.isMetricOn t ht
  refine (hG.hasDerivWithinAt_ginv (h := fun a b z => -2 * (ric (G t) a b z + μ * gram (G t) z a b))
    ht (hμ t ht) hy i j).congr_deriv ?_
  have h1 : ∑ a, ∑ b, ginv (G t) i a y * gram (G t) y a b * ginv (G t) b j y =
      ginv (G t) i j y := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_ginv_mul_gram hm hy, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← h1]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The Ricci tensor with one index raised changes by `∂_t R_i^k = 2 R_i^m R_m^k + 2 μ R_i^k + …`,
where the dots are the change of `R_ij` with one index raised. -/
theorem hasDerivWithinAt_ricciUp (ht : t ∈ I) (hy : y ∈ U) (i k : Fin n) :
    HasDerivWithinAt (fun s => ricciUp (G s) i k y)
      (2 * ∑ m, ricciUp (G t) m k y * ricciUp (G t) i m y + 2 * μ * ricciUp (G t) i k y +
        ∑ l, ginv (G t) k l y * ricRate (G t) l i y) I t := by
  have h := HasDerivWithinAt.fun_sum fun l (_ : l ∈ Finset.univ) =>
    (hasDerivWithinAt_ginv hG hμ ht hy k l).mul (hasDerivWithinAt_ric hG hμ ht hy l i)
  refine h.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  refine congrArg (· + _) ?_
  have h1 : ∑ l, (∑ a, ∑ b, ginv (G t) k a y * ric (G t) a b y * ginv (G t) b l y) *
      ric (G t) l i y = ∑ m, ricciUp (G t) m k y * ricciUp (G t) i m y := by
    simp only [ricciUp, Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    rw [sum_comm_first_last]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun l _ => by ring
  rw [← h1, ricciUp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

end Flow

end Published3.Riemannian.CosmologicalFlow
