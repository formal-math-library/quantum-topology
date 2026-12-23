/-
The evolution of the Ricci tensor under Ricci flow.
-/
import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Lemmas.Riemannian.Coordinate.RicciVariation
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily

/-!
# The evolution of the Ricci tensor

* `Riemannian.Coord.IsFlowOn.hasDerivWithinAt_ric`: under `∂g/∂t = -2 Ric` the components of the
  Ricci tensor satisfy `∂R_jk = ΔR_jk + g^il (R_ijk^m + R_ikj^m) R_ml - 2 g^pq R_jp R_qk`.
-/

open scoped ContDiff Topology
open Set Finset

namespace Riemannian

namespace Coord

variable {n : ℕ} {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ}
  {U : Set (Space n)} {t : ℝ} {y : Space n}

/-- A flow in coordinates over an interval is a smooth family of metrics. -/
theorem IsFlowOn.isMetricFamilyOn (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) : IsMetricFamilyOn G I U where
  ordConnected := hI
  nontrivial := hI'
  isMetricOn t _ := hG.isMetricOn t
  contDiffOn := hG.contDiffOn

/-- The Christoffel symbols of a flow change at the rate `gammaRate`. -/
theorem IsFlowOn.hasDerivWithinAt_gamma (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U) (k i j : Fin n) :
    HasDerivWithinAt (fun s => gamma (G s) k i j y) (gammaRate (G t) k i j y) I t := by
  have hm := hG.isMetricOn t
  refine ((hG.isMetricFamilyOn hI hI').hasDerivWithinAt_gamma
    (h := fun a b z => -2 * ric (G t) a b z) ht
    (fun z hz a b => hG.hasDerivWithinAt t ht z hz a b) hy k i j).congr_deriv ?_
  have hc : ∀ a b c : Fin n, cov2 (G t) (fun a b z => -2 * ric (G t) a b z) a b c y =
      -2 * cov2 (G t) (ric (G t)) a b c y := fun a b c => by
    simp only [cov2]
    rw [pd_const_mul (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_ric hm b c) hy)]
    simp only [mul_sub, Finset.mul_sum]
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun m _ => by ring))
      (Finset.sum_congr rfl fun m _ => by ring)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [gammaRateLower, hc, hc, hc, ginv_symm hm y k l]
  ring

/-- **The evolution of the Ricci tensor** under Ricci flow, in coordinates. -/
theorem IsFlowOn.hasDerivWithinAt_ric (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U) (j k : Fin n) :
    HasDerivWithinAt (fun s => ric (G s) j k y) (ricRate (G t) j k y) I t := by
  have hF := hG.isMetricFamilyOn hI hI'
  have hd : ∀ a l p q : Fin n, HasDerivWithinAt (fun s => pd a (gamma (G s) l p q) y)
      (pd a (gammaRate (G t) l p q) y) I t := fun a l p q =>
    hasDerivWithinAt_pd (F := fun s z => gamma (G s) l p q z) hI hI' hF.isOpen
      (hF.contDiffOn_gamma l p q) ht hy
      (fun z hz => hG.hasDerivWithinAt_gamma hI hI' ht hz l p q) a
  have hg := fun l p q : Fin n => hG.hasDerivWithinAt_gamma hI hI' ht hy l p q
  have h : HasDerivWithinAt (fun s => ∑ i, (pd i (gamma (G s) i j k) y
      - pd j (gamma (G s) i i k) y
      + ∑ m, gamma (G s) i i m y * gamma (G s) m j k y
      - ∑ m, gamma (G s) i j m y * gamma (G s) m i k y))
      (∑ i, (pd i (gammaRate (G t) i j k) y - pd j (gammaRate (G t) i i k) y
        + ∑ m, (gammaRate (G t) i i m y * gamma (G t) m j k y
          + gamma (G t) i i m y * gammaRate (G t) m j k y)
        - ∑ m, (gammaRate (G t) i j m y * gamma (G t) m i k y
          + gamma (G t) i j m y * gammaRate (G t) m i k y))) I t :=
    HasDerivWithinAt.fun_sum fun i _ =>
      (((hd i i j k).sub (hd j i i k)).add
        (HasDerivWithinAt.fun_sum fun m _ => (hg i i m).mul (hg m j k))).sub
        (HasDerivWithinAt.fun_sum fun m _ => (hg i j m).mul (hg m i k))
  refine (h.congr (fun s _ => Finset.sum_congr rfl fun i _ => riem_eq (hG.isMetricOn s) hy i j k i)
    (Finset.sum_congr rfl fun i _ => riem_eq (hG.isMetricOn t) hy i j k i)).congr_deriv ?_
  exact variation_ric (hG.isMetricOn t) hy j k

end Coord

end Riemannian
