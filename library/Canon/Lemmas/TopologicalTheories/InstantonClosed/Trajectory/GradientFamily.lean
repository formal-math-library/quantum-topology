/-
The gradient of a perturbation along finite-dimensional families of connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.MultilinearExtension
import Canon.Lemmas.Geometry.Manifold.JetBundle.Symmetric
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The gradient on finite-dimensional families

The derivatives of every order of one gradient along lines are bounded by its weight, so by
polarisation those along a finite-dimensional affine family are, uniformly on the family.  Hence
the value at a point of the gradient of a perturbation is smooth on such families, so along
paths of connections that are polynomial in time.

## Main results

* `FarTopology.InstantonClosed.exists_norm_iteratedFDeriv_grad_family_le`: the bounds by the
  weights.
* `FarTopology.InstantonClosed.contDiff_gradient_family`: smoothness on affine families.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

/-- The derivative of order `m` on the diagonal is the derivative along the line. -/
theorem iteratedFDeriv_diag_eq {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y} (hf : ContDiff ℝ ∞ f) (m : ℕ) (s v : E) :
    iteratedFDeriv ℝ m f s (fun _ => v) =
      _root_.iteratedDeriv m (fun r : ℝ => f (s + r • v)) 0 := by
  set T : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ v
  have hf' : ContDiff ℝ ∞ fun z => f (s + z) := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv,
    show (fun r : ℝ => f (s + r • v)) = (fun z => f (s + z)) ∘ T from by funext r; simp [T],
    T.iteratedFDeriv_comp_right hf' 0 (i := m) (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp [T]

/-- **Each gradient is smooth on affine families of connections**, with derivatives of every order
bounded by its weight. -/
theorem exists_norm_iteratedFDeriv_grad_family_le {n : ℕ} {A : Form M} {b : Fin n → Form M}
    (hA : IsConnection A) (hb : ∀ k, IsConnection (b k)) (c : Fin 3) (x : M) :
    (∀ i, ContDiff ℝ ∞ fun s : Fin n → ℝ => P.grad i (A + ∑ k, s k • b k) c x) ∧
      ∀ m : ℕ, ∃ C : ℝ, ∀ i s,
        ‖iteratedFDeriv ℝ m (fun s : Fin n → ℝ => P.grad i (A + ∑ k, s k • b k) c x) s‖ ≤
          C * P.weight i := by
  choose R hR0 hR using fun k => (hb k).exists_norm_le
  set S := 1 + ∑ k, R k
  have hS : 0 < S := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => (hR0 k).le)
  set F : ℕ → (Fin n → ℝ) → ℍ[ℝ] := fun i s => P.grad i (A + ∑ k, s k • b k) c x
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i =>
    (((P.smooth i n A b hA hb).2 c).comp (contMDiff_id.prodMk
      (contMDiff_const (c := x)))).contDiff
  refine ⟨hF, fun m => ?_⟩
  obtain ⟨K, hK0, hK⟩ := norm_iteratedDeriv_grad_le P m
  obtain ⟨d, hd0, hd⟩ := exists_norm_le_of_diagonal m
  refine ⟨d * (K * S ^ m), fun i s => ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (mul_nonneg hd0 (mul_nonneg hK0 (pow_nonneg hS.le m))) (P.weight_pos i).le)
    fun v => ?_⟩
  refine (hd (iteratedFDeriv ℝ m (F i) s).toMultilinearMap (K * S ^ m * P.weight i)
    (fun σ w => Manifold.JetSpace.iteratedFDeriv_comp_perm
      ((hF i).contDiffAt.of_le (by exact_mod_cast le_top)) σ w) (fun u hu => ?_) v).trans_eq
    (by ring)
  have hA' : IsConnection (A + ∑ k, s k • b k) :=
    Finset.sum_induction _ (fun B => IsConnection (A + B)) (fun B B' h h' => by
      have h1 := (h.add h').add (hA.smul (-1))
      rwa [show A + (B + B') = A + B + (A + B') + (-1 : ℝ) • A by module])
      (by simpa using hA) fun k _ => hA.add ((hb k).smul _)
  have hB : IsConnection (∑ k, u k • b k) := by
    refine Finset.sum_induction _ IsConnection (fun B B' h h' => h.add h') ?_
      fun k _ => (hb k).smul _
    simpa using hA.smul (0 : ℝ)
  have hBS : ∀ a y, ‖(∑ k, u k • b k) a y‖ ≤ S := fun a y => by
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun k _ => ?_)
      (le_add_of_nonneg_left zero_le_one))
    rw [norm_smul]
    exact (mul_le_mul ((norm_le_pi_norm u k).trans hu) (hR k a y) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  refine (le_of_eq (congrArg (‖·‖) (iteratedFDeriv_diag_eq (hF i) m s u))).trans ?_
  have he : (fun r : ℝ => F i (s + r • u)) =
      fun r => P.grad i ((A + ∑ k, s k • b k) + r • ∑ k, u k • b k) c x := by
    funext r
    simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul, add_assoc]
  rw [he]
  exact hK i _ _ S hA' hB hS hBS 0 c x

/-- **The gradient is smooth on affine families of connections.** -/
theorem contDiff_gradient_family {n : ℕ} {A : Form M} {b : Fin n → Form M} (hA : IsConnection A)
    (hb : ∀ k, IsConnection (b k)) (c : Fin 3) (x : M) :
    ContDiff ℝ ∞ fun s : Fin n → ℝ => P.gradient π (A + ∑ k, s k • b k) c x := by
  obtain ⟨hF, hbound⟩ := exists_norm_iteratedFDeriv_grad_family_le P hA hb c x
  choose C hC using hbound
  set F : ℕ → (Fin n → ℝ) → ℍ[ℝ] := fun i s => P.grad i (A + ∑ k, s k • b k) c x
  show ContDiff ℝ ∞ fun s => ∑' i, π.1 i • F i s
  refine contDiff_tsum (v := fun m i => C m * (P.weight i * |π.1 i|))
    (fun i => (hF i).const_smul _) (fun m _ => π.2.mul_left _) fun m i s _ => ?_
  rw [show (fun s => π.1 i • F i s) = π.1 i • F i from rfl,
    iteratedFDeriv_const_smul_apply ((hF i).contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hC m i s) (abs_nonneg _)).trans_eq (by ring)

end FarTopology.InstantonClosed
