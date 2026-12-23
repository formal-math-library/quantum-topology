/-
The kernel of the Ricci tensor does not depend on time.
-/
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.NullSpace

/-!
# The null line of the Ricci tensor is constant in time

Along a flow of a three-manifold with `Ric ≥ 0`, `R > 0` and a null vector at the time `T`, the
time derivative of `Ric` at an interior time is its Laplacian, which annihilates the parallel null
field.  So the projection of a fixed null vector to the null line has no time derivative: the null
line is the same at all times up to `T`, and so are the parallel unit field and its dual form.

## Main results

* `Riemannian.Coord.sum_lap2_eq_zero_of_parallel`: the Laplacian annihilates a parallel null field.
* `Riemannian.Coord.ric_null_of_null`: the null line in coordinates.
* `Riemannian.IsRicciFlowOn.parallel_null_field_of_mem`: the field at all times up to `T`.
* `Riemannian.IsRicciFlowOn.ric_null_of_le`, `Riemannian.IsRicciFlowOn.parallel_null_field_of_le`:
  the same with the data given at any time up to `T`, the last one included.
* `Riemannian.IsRicciFlowOn.ricciTensor_null_of_null`: the null vectors at all times up to `T`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Function Matrix
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Coord

section Static

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U V : Set (Space n)}
  {ξ : Fin n → Space n → ℝ}

/-- A covariant derivative of one slot annihilates a parallel field that the slot annihilates. -/
theorem sum_pd_mul_of_parallel (hV : IsOpen V) (hξ : ∀ j, ContDiffOn ℝ ∞ (ξ j) V)
    (hpar : ∀ z ∈ V, ∀ i k, pd i (ξ k) z + ∑ j, gamma g k i j z * ξ j z = 0)
    {T : Fin n → Space n → ℝ} (hT : ∀ c, ContDiffOn ℝ ∞ (T c) V)
    (h0 : ∀ z ∈ V, ∑ c, T c z * ξ c z = 0) {z : Space n} (hz : z ∈ V) (i : Fin n) :
    ∑ c, (pd i (T c) z - ∑ k, gamma g k i c z * T k z) * ξ c z = 0 := by
  have hd : ∀ {f : Space n → ℝ}, ContDiffOn ℝ ∞ f V → DifferentiableAt ℝ f z := fun hf =>
    differentiableAt_of_contDiffOn hV hf hz
  have h1 : pd i (fun x => ∑ c, T c x * ξ c x) z = 0 := by
    rw [pd_congr (eventually_of_mem (hV.mem_nhds hz) h0), pd_const]
  rw [pd_sum (F := fun c x => T c x * ξ c x) _ fun c _ => (hd (hT c)).mul (hd (hξ c))] at h1
  simp only [pd_mul (hd (hT _)) (hd (hξ _)), Finset.sum_add_distrib] at h1
  have e : ∑ c, T c z * pd i (ξ c) z = -∑ c, (∑ k, gamma g k i c z * T k z) * ξ c z := by
    simp only [fun c => eq_neg_of_add_eq_zero_left (hpar z hz i c), mul_neg,
      Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring)
  simp only [sub_mul, Finset.sum_sub_distrib]
  linarith

/-- **The Laplacian annihilates a parallel null field.** -/
theorem sum_lap2_eq_zero_of_parallel (hg : IsMetricOn g U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hξ : ∀ j, ContDiffOn ℝ ∞ (ξ j) V)
    (hpar : ∀ z ∈ V, ∀ i k, pd i (ξ k) z + ∑ j, gamma g k i j z * ξ j z = 0)
    {S : Fin n → Fin n → Space n → ℝ} (hS : ∀ a b, ContDiffOn ℝ ∞ (S a b) U)
    (h0 : ∀ z ∈ V, ∀ p, ∑ j, S p j z * ξ j z = 0) {y : Space n} (hy : y ∈ V) (p : Fin n) :
    ∑ j, lap2 g S p j y * ξ j y = 0 := by
  have h2 : ∀ z ∈ V, ∀ i q, ∑ j, cov2 g S i q j z * ξ j z = 0 := fun z hz i q => by
    have h := sum_pd_mul_of_parallel hV hξ hpar (fun c => (hS q c).mono hVU)
      (fun x hx => h0 x hx q) hz i
    have e : ∑ j, (∑ k, gamma g k i q z * S k j z) * ξ j z = 0 := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, h0 z hz k, mul_zero]
    simp only [cov2, sub_mul, Finset.sum_sub_distrib] at h ⊢
    linarith
  have h3 : ∀ i l, ∑ j, cov3 g (cov2 g S) i l p j y * ξ j y = 0 := fun i l => by
    have h := sum_pd_mul_of_parallel hV hξ hpar
      (fun c => (contDiffOn_cov2 hg hS l p c).mono hVU) (fun x hx => h2 x hx l p) hy i
    have e1 : ∑ j, (∑ k, gamma g k i l y * cov2 g S k p j y) * ξ j y = 0 := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, h2 y hy k p, mul_zero]
    have e2 : ∑ j, (∑ k, gamma g k i p y * cov2 g S l k j y) * ξ j y = 0 := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, h2 y hy l k, mul_zero]
    simp only [cov3, sub_mul, Finset.sum_sub_distrib] at h ⊢
    linarith
  simp only [lap2, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ => by simp [mul_assoc, ← Finset.mul_sum, h3 i l]

end Static

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {I J : Set ℝ} {U : Set (Space 3)}
  {s t : ℝ} {y : Space 3}

/-- At an interior time the derivative of the Ricci tensor annihilates its null vectors. -/
theorem ricRate_mulVec_eq_zero (hG : IsFlowOn G I U) (hIc : I.OrdConnected) (hIn : I.Nontrivial)
    (h0 : ∀ s ∈ I, ∀ z ∈ U, (ricMatrix (G s) z).PosSemidef) (ht : I ∈ 𝓝 t)
    (hnull : ∀ z ∈ U, ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ricMatrix (G t) z *ᵥ v = 0) (hy : y ∈ U)
    (hR : scal (G t) y ≠ 0) {v : Fin 3 → ℝ} (hv : ricMatrix (G t) y *ᵥ v = 0) :
    (Matrix.of fun j k => ricRate (G t) j k y) *ᵥ v = 0 := by
  obtain ⟨V, ξ, hV, hyV, hVU, hξ, hp⟩ := exists_parallel_unit_field hG hIc hIn h0 ht hnull hy hR
  have hm := hG.isMetricOn t
  set u : Fin 3 → ℝ := fun j => ξ j y
  have hu0 : u ≠ 0 := fun h => by
    have := (hp y hyV).1
    simp [fun j => show ξ j y = 0 from congrFun h j] at this
  have hu : ricMatrix (G t) y *ᵥ u = 0 := funext fun p => (hp y hyV).2.1 p
  obtain ⟨-, hid, hline⟩ := ric_null_rigidity hG hIc hIn h0 ht hy hu0 hu
  obtain ⟨c, rfl⟩ := hline hR v hv
  have hlap : (Matrix.of fun j k => lap2 (G t) (ric (G t)) j k y) *ᵥ u = 0 := funext fun p =>
    sum_lap2_eq_zero_of_parallel hm hV hVU hξ (fun z hz => (hp z hz).2.2)
      (fun a b => contDiffOn_ric hm a b) (fun z hz => (hp z hz).2.1) hyV p
  have hN : 2 * (((gram (G t) y)⁻¹ * ricMatrix (G t) y) ^ 2).trace =
      ((gram (G t) y)⁻¹ * ricMatrix (G t) y).trace ^ 2 := by
    rw [sq, show (gram (G t) y)⁻¹ * ricMatrix (G t) y * ((gram (G t) y)⁻¹ * ricMatrix (G t) y) =
      (gram (G t) y)⁻¹ * (ricMatrix (G t) y * (gram (G t) y)⁻¹ * ricMatrix (G t) y) by
        simp only [Matrix.mul_assoc], hid, Matrix.mul_smul, Matrix.trace_smul,
      ← scal_eq_trace hm hy, smul_eq_mul]
    ring
  rw [mulVec_smul, ricRate_matrix hm hy, add_mulVec, hlap, sub_mulVec, add_mulVec, smul_mulVec,
    smul_mulVec, smul_mulVec, hu, ← mulVec_mulVec u (ricMatrix (G t) y * _) (ricMatrix (G t) y), hu,
    hN, sub_self]
  simp

/-- **The null line does not move.**  A null vector at one time of an open interval of interior
times with `R ≠ 0` is one at all of them. -/
theorem ric_null_of_null (hG : IsFlowOn G I U) (hIc : I.OrdConnected) (hIn : I.Nontrivial)
    (h0 : ∀ s ∈ I, ∀ z ∈ U, (ricMatrix (G s) z).PosSemidef) (hJ : IsOpen J)
    (hJc : IsPreconnected J) (hJI : J ⊆ I)
    (hnull : ∀ s ∈ J, ∀ z ∈ U, ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ricMatrix (G s) z *ᵥ v = 0)
    (hy : y ∈ U) (hR : ∀ s ∈ J, scal (G s) y ≠ 0) (hs : s ∈ J) (ht : t ∈ J) {v : Fin 3 → ℝ}
    (hv : ricMatrix (G s) y *ᵥ v = 0) : ricMatrix (G t) y *ᵥ v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact mulVec_zero _
  set W : ℝ → Fin 3 → ℝ := fun r =>
    v - (2 / scal (G r) y) • ((gram (G r) y)⁻¹ *ᵥ (ricMatrix (G r) y *ᵥ v))
  have hint : ∀ r ∈ J, I ∈ 𝓝 r := fun r hr => mem_of_superset (hJ.mem_nhds hr) hJI
  have hWnull : ∀ r ∈ J, ricMatrix (G r) y *ᵥ W r = 0 := fun r hr => by
    obtain ⟨u, hu0, hu⟩ := hnull r hr y hy
    have hid := (ric_null_rigidity hG hIc hIn h0 (hint r hr) hy hu0 hu).2.1
    simp only [W, mulVec_sub, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hid, smul_mulVec,
      smul_smul]
    rw [show 2 / scal (G r) y * (scal (G r) y / 2) = 1 by
      have := hR r hr
      field_simp, one_smul, sub_self]
  -- differentiability in time
  have hWd : ∀ r ∈ J, ∀ j, DifferentiableAt ℝ (fun r => W r j) r := fun r hr j => by
    have hri := hJI hr
    have hr' := hint r hr
    have d : ∀ {f : ℝ → ℝ} {a : ℝ}, HasDerivWithinAt f a I r → DifferentiableAt ℝ f r := fun hf =>
      (hf.hasDerivAt hr').differentiableAt
    simp only [W, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, ricMatrix,
      Matrix.of_apply]
    refine (differentiableAt_const _).sub (((differentiableAt_const _).div
      (d (hG.hasDerivWithinAt_scal hIc hIn hri hy)) (hR r hr)).mul
      (DifferentiableAt.fun_sum fun a _ => (d (hG.hasDerivWithinAt_ginv hIc hIn hri hy j a)).mul
        (DifferentiableAt.fun_sum fun b _ =>
          (d (hG.hasDerivWithinAt_ric hIc hIn hri hy a b)).mul (differentiableAt_const _))))
  set D : ℝ → Fin 3 → ℝ := fun r j => deriv (fun r => W r j) r
  have hW' : ∀ r ∈ J, ∀ j, HasDerivAt (fun r => W r j) (D r j) r := fun r hr j =>
    (hWd r hr j).hasDerivAt
  -- the derivative is a null vector
  have hDnull : ∀ r ∈ J, ricMatrix (G r) y *ᵥ D r = 0 := fun r hr => by
    have hA := ricRate_mulVec_eq_zero hG hIc hIn h0 (hint r hr) (hnull r hr) hy (hR r hr)
      (hWnull r hr)
    funext p
    have h1 : HasDerivAt (fun r => ∑ j, ric (G r) p j y * W r j)
        (∑ j, (ricRate (G r) p j y * W r j + ric (G r) p j y * D r j)) r :=
      HasDerivAt.fun_sum fun j _ =>
        ((hG.hasDerivWithinAt_ric hIc hIn (hJI hr) hy p j).hasDerivAt (hint r hr)).mul (hW' r hr j)
    have h2 : HasDerivAt (fun r => ∑ j, ric (G r) p j y * W r j) 0 r :=
      (hasDerivAt_const r 0).congr_of_eventuallyEq
        (eventually_of_mem (hJ.mem_nhds hr) fun r hr => congrFun (hWnull r hr) p)
    have h3 := h1.unique h2
    rw [Finset.sum_add_distrib,
      show ∑ j, ricRate (G r) p j y * W r j = 0 from congrFun hA p, zero_add] at h3
    exact h3
  -- the length of the projection
  set N : ℝ → ℝ := fun r => W r ⬝ᵥ (gram (G r) y *ᵥ v)
  have hGW : ∀ r ∈ J, gram (G r) y *ᵥ W r =
      gram (G r) y *ᵥ v - (2 / scal (G r) y) • (ricMatrix (G r) y *ᵥ v) := fun r _ => by
    simp only [W, mulVec_sub, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_gram_pos (hG.isMetricOn r) hy).ne'),
      Matrix.one_mul]
  have hsym : ∀ r ∈ J, ∀ a b : Fin 3 → ℝ,
      a ⬝ᵥ (ricMatrix (G r) y *ᵥ b) = (ricMatrix (G r) y *ᵥ a) ⬝ᵥ b := fun r hr a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_ricMatrix (hG.isMetricOn r) hy).eq]
  have hN : ∀ r ∈ J, ∀ u, ricMatrix (G r) y *ᵥ u = 0 →
      u ⬝ᵥ (gram (G r) y *ᵥ W r) = u ⬝ᵥ (gram (G r) y *ᵥ v) := fun r hr u hu => by
    rw [hGW r hr, dotProduct_sub, dotProduct_smul, hsym r hr, hu, zero_dotProduct, smul_zero,
      sub_zero]
  have hgram : ∀ r ∈ J, ∀ j k, HasDerivAt (fun r => gram (G r) y j k)
      (-2 * ric (G r) j k y) r := fun r hr j k =>
    (hG.hasDerivWithinAt r (hJI hr) y hy j k).hasDerivAt (hint r hr)
  have hN1 : ∀ r ∈ J, HasDerivAt N (D r ⬝ᵥ (gram (G r) y *ᵥ W r)) r := fun r hr => by
    rw [hN r hr (D r) (hDnull r hr)]
    have hGv : ∀ j, HasDerivAt (fun r => ∑ k, gram (G r) y j k * v k)
        (∑ k, -2 * ric (G r) j k y * v k) r := fun j =>
      HasDerivAt.fun_sum fun k _ => (hgram r hr j k).mul_const (v k)
    have h1 : HasDerivAt N (∑ j, (D r j * (∑ k, gram (G r) y j k * v k) +
        W r j * ∑ k, -2 * ric (G r) j k y * v k)) r :=
      HasDerivAt.fun_sum fun j _ => (hW' r hr j).mul (hGv j)
    refine h1.congr_deriv ?_
    have h2 : ∑ j, W r j * ∑ k, ric (G r) j k y * v k = 0 := by
      show W r ⬝ᵥ (ricMatrix (G r) y *ᵥ v) = 0
      rw [hsym r hr, hWnull r hr, zero_dotProduct]
    rw [Finset.sum_add_distrib]
    simp only [mul_assoc, ← Finset.mul_sum, mul_left_comm _ (-2 : ℝ)]
    rw [h2, mul_zero, add_zero]
    rfl
  have hN2 : ∀ r ∈ J, HasDerivAt N (2 * (D r ⬝ᵥ (gram (G r) y *ᵥ W r))) r := fun r hr => by
    have hGW' : ∀ j, HasDerivAt (fun r => ∑ k, gram (G r) y j k * W r k)
        (∑ k, (-2 * ric (G r) j k y * W r k + gram (G r) y j k * D r k)) r := fun j =>
      HasDerivAt.fun_sum fun k _ => (hgram r hr j k).mul (hW' r hr k)
    have h1 : HasDerivAt (fun r => W r ⬝ᵥ (gram (G r) y *ᵥ W r))
        (∑ j, (D r j * (∑ k, gram (G r) y j k * W r k) +
          W r j * ∑ k, (-2 * ric (G r) j k y * W r k + gram (G r) y j k * D r k))) r :=
      HasDerivAt.fun_sum fun j _ => (hW' r hr j).mul (hGW' j)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq
      (eventually_of_mem (hJ.mem_nhds hr) fun r hr => (hN r hr _ (hWnull r hr)).symm)
    have h2 : ∀ j, ∑ k, ric (G r) j k y * W r k = 0 := fun j => congrFun (hWnull r hr) j
    simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, h2, mul_zero, zero_add]
    rw [show ∑ j, W r j * ∑ k, gram (G r) y j k * D r k = D r ⬝ᵥ (gram (G r) y *ᵥ W r) by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
        rw [gram_symm (hG.isMetricOn r) y k j]; ring]
    exact (two_mul _).symm
  have hzero : ∀ r ∈ J, D r ⬝ᵥ (gram (G r) y *ᵥ W r) = 0 := fun r hr => by
    linarith [(hN1 r hr).unique (hN2 r hr)]
  have hNc : ∀ r ∈ J, N r = N s := fun r hr => hJ.is_const_of_deriv_eq_zero hJc
    (fun r hr => (hN1 r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => ((hN1 r hr).deriv).trans (hzero r hr)) hr hs
  have hWs : W s = v := by simp only [W, hv, mulVec_zero, smul_zero, sub_zero]
  have hD : ∀ r ∈ J, D r = 0 := fun r hr => by
    have hNpos : 0 < N r := by
      rw [hNc r hr]
      simpa [N, hWs] using (posDef_gram (hG.isMetricOn s) hy).dotProduct_mulVec_pos hv0
    have hW0 : W r ≠ 0 := fun h => by simp [N, h] at hNpos
    obtain ⟨c, hc⟩ := (ric_null_rigidity hG hIc hIn h0 (hint r hr) hy hW0 (hWnull r hr)).2.2
      (hR r hr) _ (hDnull r hr)
    have h := hzero r hr
    rw [hc, smul_dotProduct, hN r hr _ (hWnull r hr), smul_eq_mul] at h
    rw [hc, (mul_eq_zero.1 h).resolve_right hNpos.ne', zero_smul]
  have hW : W t = v := by
    rw [← hWs]
    exact funext fun j => hJ.is_const_of_deriv_eq_zero hJc
      (fun r hr => (hW' r hr j).differentiableAt.differentiableWithinAt)
      (fun r hr => ((hW' r hr j).deriv).trans (congrFun (hD r hr) j)) ht hs
  rw [← hW]
  exact hWnull t ht

/-- **The parallel field does not depend on time.**  Let `ξ` span, with unit length, the null
space at one time of an open interval of interior times with `R ≠ 0`.  At all of them it is null,
of length one, parallel, and of the same dual form. -/
theorem parallel_null_of_mem (hG : IsFlowOn G I U) (hIc : I.OrdConnected) (hIn : I.Nontrivial)
    (h0 : ∀ s ∈ I, ∀ z ∈ U, (ricMatrix (G s) z).PosSemidef) (hJ : IsOpen J) (hJc : IsPreconnected J)
    (hJI : J ⊆ I) (hnull : ∀ s ∈ J, ∀ z ∈ U, ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ricMatrix (G s) z *ᵥ v = 0)
    (hR : ∀ s ∈ J, ∀ z ∈ U, scal (G s) z ≠ 0) {V : Set (Space 3)} (hV : IsOpen V) (hVU : V ⊆ U)
    {ξ : Fin 3 → Space 3 → ℝ} (hξ : ∀ j, ContDiffOn ℝ ∞ (ξ j) V) (hs : s ∈ J)
    (hunit : ∀ z ∈ V, ∑ j, ∑ k, gram (G s) z j k * (ξ j z * ξ k z) = 1)
    (hker : ∀ z ∈ V, ∀ p, ∑ j, ric (G s) p j z * ξ j z = 0) (ht : t ∈ J) {z : Space 3}
    (hz : z ∈ V) :
    (∀ p, ∑ j, ric (G t) p j z * ξ j z = 0) ∧
      (∀ p, ∑ j, gram (G t) z p j * ξ j z = ∑ j, gram (G s) z p j * ξ j z) ∧
      ∀ i k, pd i (ξ k) z + ∑ j, gamma (G t) k i j z * ξ j z = 0 := by
  have hnullt : ∀ r ∈ J, ∀ x ∈ V, ∀ p, ∑ j, ric (G r) p j x * ξ j x = 0 := fun r hr x hx p =>
    congrFun (ric_null_of_null hG hIc hIn h0 hJ hJc hJI hnull (hVU hx) (fun q hq => hR q hq x (hVU hx))
      hs hr (v := fun j => ξ j x) (funext fun p => hker x hx p)) p
  have hdual : ∀ r ∈ J, ∀ x ∈ V, ∀ p,
      ∑ j, gram (G r) x p j * ξ j x = ∑ j, gram (G s) x p j * ξ j x := fun r hr x hx p => by
    have hd : ∀ q ∈ J, HasDerivAt (fun q => ∑ j, gram (G q) x p j * ξ j x) 0 q := fun q hq => by
      refine (HasDerivAt.fun_sum fun j _ => ((hG.hasDerivWithinAt q (hJI hq) x (hVU hx) p j).hasDerivAt
        (mem_of_superset (hJ.mem_nhds hq) hJI)).mul_const (ξ j x)).congr_deriv ?_
      simp only [mul_assoc, ← Finset.mul_sum, hnullt q hq x hx p, mul_zero]
    exact hJ.is_const_of_deriv_eq_zero hJc (fun q hq => (hd q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (hd q hq).deriv) hr hs
  refine ⟨hnullt t ht z hz, hdual t ht z hz, fun i k => ?_⟩
  -- near `z` it is the parallel unit field of the time `t` up to a sign
  obtain ⟨O, η, hO, hzO, hOU, hη, hp⟩ := exists_parallel_unit_field hG hIc hIn h0
    (mem_of_superset (hJ.mem_nhds ht) hJI) (hnull t ht) (hVU hz) (hR t ht z (hVU hz))
  set φ : Space 3 → ℝ := fun x => ∑ p, ∑ j, gram (G t) x p j * (η p x * ξ j x)
  have hrel : ∀ x ∈ O ∩ V, φ x * φ x = 1 ∧ ∀ j, ξ j x = φ x * η j x := fun x hx => by
    have hu0 : (fun j => η j x) ≠ 0 := fun h => by
      have := (hp x hx.1).1
      simp [fun j => show η j x = 0 from congrFun h j] at this
    obtain ⟨c, hc⟩ := (ric_null_rigidity hG hIc hIn h0 (mem_of_superset (hJ.mem_nhds ht) hJI)
      (hVU hx.2) hu0 (funext fun p => (hp x hx.1).2.1 p)).2.2 (hR t ht x (hVU hx.2))
      (fun j => ξ j x) (funext fun p => hnullt t ht x hx.2 p)
    have hc' : ∀ j, ξ j x = c * η j x := fun j => congrFun hc j
    have hφ : φ x = c := by
      rw [← mul_one c, ← (hp x hx.1).1, Finset.mul_sum]
      simp only [φ, hc', Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
    have h1 : ∑ p, ξ p x * ∑ j, gram (G t) x p j * ξ j x = 1 := by
      simp only [hdual t ht x hx.2, Finset.mul_sum]
      rw [← hunit x hx.2]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
    refine ⟨?_, hφ.symm ▸ hc'⟩
    rw [hφ, ← h1, ← mul_one (c * c), ← (hp x hx.1).1, Finset.mul_sum]
    simp only [hc', Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
  have hφs : ContDiffOn ℝ ∞ φ (O ∩ V) := ContDiffOn.sum fun p _ => ContDiffOn.sum fun j _ =>
    ((contDiffOn_gram (hG.isMetricOn t) p j).mono fun x hx => hVU hx.2).mul
      (((hη p).mono inter_subset_left).mul ((hξ j).mono inter_subset_right))
  have hsign : ∀ᶠ x in 𝓝 z, φ x = φ z := by
    filter_upwards [(hO.inter hV).mem_nhds ⟨hzO, hz⟩, Metric.tendsto_nhds.1
      ((hφs.continuousOn.continuousAt ((hO.inter hV).mem_nhds ⟨hzO, hz⟩))) 1 one_pos] with x hx hx'
    rw [Real.dist_eq, abs_lt] at hx'
    rcases mul_self_eq_one_iff.1 (hrel x hx).1 with h1 | h1 <;>
      rcases mul_self_eq_one_iff.1 (hrel z ⟨hzO, hz⟩).1 with h2 | h2 <;>
      simp only [h1, h2] at hx' ⊢ <;> norm_num at hx'
  have e : ∀ j, ξ j =ᶠ[𝓝 z] fun x => φ z * η j x := fun j => by
    filter_upwards [hsign, (hO.inter hV).mem_nhds ⟨hzO, hz⟩] with x hx hx'
    rw [(hrel x hx').2 j, hx]
  rw [pd_congr (e k), pd_const_mul (differentiableAt_of_contDiffOn hO (hη k) hzO),
    Finset.sum_congr rfl fun j _ => show gamma (G t) k i j z * ξ j z =
      φ z * (gamma (G t) k i j z * η j z) by rw [(e j).eq_of_nhds]; ring,
    ← Finset.mul_sum, ← mul_add, (hp z hzO).2.2 i k, mul_zero]

end Coord

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {I : Set ℝ}

/-- A condition that holds at the interior times up to `T` and is closed in time holds up to
`T`. -/
theorem IsRicciFlowOn.eq_of_continuousWithinAt (h : IsRicciFlowOn g I) {T s : ℝ}
    (hs : I ∈ 𝓝 s) (hsT : s < T) {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ r ∈ interior I ∩ Iio T, f r = c) {t : ℝ} (ht : t ∈ I) (htT : t ≤ T)
    (hc : ContinuousWithinAt f I t) : f t = c := by
  have hsI : s ∈ interior I := mem_interior_iff_mem_nhds.2 hs
  have hsub : openSegment ℝ s t ⊆ interior I ∩ Iio T := fun r hr => by
    refine ⟨h.ordConnected.convex.openSegment_interior_self_subset_interior hsI ht hr, ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hr
    simp only [smul_eq_mul, mem_Iio]
    have hT1 : a * T + b * T = T := by rw [← add_mul, hab, one_mul]
    linarith [mul_lt_mul_of_pos_left hsT ha, mul_le_mul_of_nonneg_left htT hb.le]
  have hmem : t ∈ closure (openSegment ℝ s t) := by
    rw [closure_openSegment]
    exact right_mem_segment ℝ s t
  have h1 : f t ∈ closure (f '' openSegment ℝ s t) :=
    (hc.mono (hsub.trans (inter_subset_left.trans interior_subset))).mem_closure_image hmem
  have h2 : f '' openSegment ℝ s t ⊆ {c} := by
    rintro _ ⟨r, hr, rfl⟩
    exact hf r (hsub hr)
  simpa using closure_mono h2 h1

/-- **The parallel null field serves all times.**  If a flow with `Ric ≥ 0` on a connected
three-manifold has a null vector at the time `T` and `R > 0` up to then, a field that at one
interior time `s < T` is, in a chart, of unit length and null is so at every time up to `T`, with
the same dual form, and is parallel there. -/
theorem IsRicciFlowOn.parallel_null_field_of_mem [PreconnectedSpace M] (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, ∀ (x : M) (v : TangentSpace (𝓡 3) x), 0 ≤ ricciTensor (g t) x v v)
    {T : ℝ} {z : M} (hT : T ∈ I) {w : TangentSpace (𝓡 3) z} (hw : w ≠ 0)
    (hwnull : ricciTensor (g T) z w w = 0)
    (hR : ∀ t ∈ I, t ≤ T → ∀ x, 0 < Global.scal (g t) x) {s : ℝ} (hs : I ∈ 𝓝 s) (hsT : s < T)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) {V : Set (Coord.Space 3)} (hV : IsOpen V)
    (hVe : V ⊆ e.target) {ξ : Fin 3 → Coord.Space 3 → ℝ} (hξ : ∀ j, ContDiffOn ℝ ∞ (ξ j) V)
    (hunit : ∀ y ∈ V, ∑ j, ∑ k, Coord.gram (chartMetric (g s).inner e) y j k * (ξ j y * ξ k y) = 1)
    (hker : ∀ y ∈ V, ∀ p, ∑ j, Coord.ric (chartMetric (g s).inner e) p j y * ξ j y = 0) {t : ℝ}
    (ht : t ∈ I) (htT : t ≤ T) {y : Coord.Space 3} (hy : y ∈ V) :
    (∑ j, ∑ k, Coord.gram (chartMetric (g t).inner e) y j k * (ξ j y * ξ k y) = 1) ∧
      (∀ p, ∑ j, Coord.ric (chartMetric (g t).inner e) p j y * ξ j y = 0) ∧
      (∀ p, ∑ j, Coord.gram (chartMetric (g t).inner e) y p j * ξ j y =
        ∑ j, Coord.gram (chartMetric (g s).inner e) y p j * ξ j y) ∧
      ∀ i k, Coord.pd i (ξ k) y +
        ∑ j, Coord.gamma (chartMetric (g t).inner e) k i j y * ξ j y = 0 := by
  have hG := h.isFlowOn_chart he
  have hyU := hVe hy
  have hint := fun r (hr : r ∈ interior I ∩ Iio T) =>
    Coord.parallel_null_of_mem hG h.ordConnected h.nontrivial
      (fun r hr y hy => h.posSemidef_ricMatrix h0 he hr hy) (isOpen_interior.inter isOpen_Iio)
      (h.ordConnected.convex.interior.inter (convex_Iio T)).isPreconnected
      (fun r hr => interior_subset hr.1)
      (fun r hr y hy => h.exists_null_ricMatrix h0 hT hw hwnull (interior_subset hr.1) hr.2 he hy)
      (fun r hr y hy => by
        have := hR r (interior_subset hr.1) (le_of_lt hr.2) (e.symm y)
        rw [Global.scal_eq (g r) he (e.map_target hy), e.right_inv hy] at this
        exact this.ne')
      hV hVe hξ ⟨mem_interior_iff_mem_nhds.2 hs, hsT⟩ hunit hker hr hy
  have hgram : ∀ j k, ContinuousWithinAt
      (fun r => Coord.gram (chartMetric (g r).inner e) y j k) I t := fun j k =>
    (hG.hasDerivWithinAt t ht y hyU j k).continuousWithinAt
  have hdual : ∀ p, ∑ j, Coord.gram (chartMetric (g t).inner e) y p j * ξ j y =
      ∑ j, Coord.gram (chartMetric (g s).inner e) y p j * ξ j y := fun p =>
    h.eq_of_continuousWithinAt hs hsT (fun r hr => (hint r hr).2.1 p) ht htT
      (tendsto_finsetSum _ fun j _ => (hgram p j).mul continuousWithinAt_const)
  refine ⟨?_, fun p => h.eq_of_continuousWithinAt hs hsT (fun r hr => (hint r hr).1 p) ht htT
    (tendsto_finsetSum _ fun j _ => ((hG.hasDerivWithinAt_ric h.ordConnected h.nontrivial
      ht hyU p j).continuousWithinAt).mul continuousWithinAt_const), hdual, fun i k =>
    h.eq_of_continuousWithinAt hs hsT (fun r hr => (hint r hr).2.2 i k) ht htT
      (continuousWithinAt_const.add (tendsto_finsetSum _ fun j _ =>
        (((hG.isMetricFamilyOn h.ordConnected h.nontrivial).hasDerivWithinAt_gamma ht
          (hG.hasDerivWithinAt t ht) hyU k i j).continuousWithinAt).mul continuousWithinAt_const))⟩
  rw [← hunit y hy]
  have e1 : ∀ r, ∑ j, ∑ k, Coord.gram (chartMetric (g r).inner e) y j k * (ξ j y * ξ k y) =
      ∑ j, ξ j y * ∑ k, Coord.gram (chartMetric (g r).inner e) y j k * ξ k y := fun r => by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [e1, hdual]

/-- A null vector of any time up to `T`, the last one included, is one of the earlier interior
times: the kernel is still a line there. -/
theorem IsRicciFlowOn.ric_null_of_le [PreconnectedSpace M] (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, ∀ (x : M) (v : TangentSpace (𝓡 3) x), 0 ≤ ricciTensor (g t) x v v)
    {T : ℝ} {z : M} (hT : T ∈ I) {w : TangentSpace (𝓡 3) z} (hw : w ≠ 0)
    (hwnull : ricciTensor (g T) z w w = 0)
    (hR : ∀ t ∈ I, t ≤ T → ∀ x, 0 < Global.scal (g t) x) {s : ℝ} (hs : I ∈ 𝓝 s) (hsT : s < T)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) {y : Coord.Space 3} (hy : y ∈ e.target) {t : ℝ}
    (ht : t ∈ I) (htT : t ≤ T) {v : Fin 3 → ℝ}
    (hv : Coord.ricMatrix (chartMetric (g t).inner e) y *ᵥ v = 0) :
    Coord.ricMatrix (chartMetric (g s).inner e) y *ᵥ v = 0 := by
  have hG := h.isFlowOn_chart he
  have hscal : ∀ r ∈ I, r ≤ T → 0 < Coord.scal (chartMetric (g r).inner e) y := fun r hr hrT => by
    have := hR r hr hrT (e.symm y)
    rwa [Global.scal_eq (g r) he (e.map_target hy), e.right_inv hy] at this
  have hnull := fun r (hr : r ∈ interior I ∩ Iio T) z hz =>
    h.exists_null_ricMatrix h0 hT hw hwnull (t := r) (interior_subset hr.1) hr.2 he (y := z) hz
  have hpsd : ∀ r ∈ I, ∀ z ∈ e.target,
      (Coord.ricMatrix (chartMetric (g r).inner e) z).PosSemidef :=
    fun r hr z hz => h.posSemidef_ricMatrix h0 he hr hz
  have hsJ : s ∈ interior I ∩ Iio T := ⟨mem_interior_iff_mem_nhds.2 hs, hsT⟩
  obtain ⟨u, hu0, hu⟩ := hnull s hsJ y hy
  -- the kernel of the time `s` is still null, and the identity for `Ric` passes to the limit
  have hut : Coord.ricMatrix (chartMetric (g t).inner e) y *ᵥ u = 0 := funext fun p => by
    refine h.eq_of_continuousWithinAt hs hsT
      (f := fun r => ∑ j, Coord.ric (chartMetric (g r).inner e) p j y * u j) (fun r hr => ?_) ht htT
      (tendsto_finsetSum _ fun j _ => ((hG.hasDerivWithinAt_ric h.ordConnected h.nontrivial ht hy
        p j).continuousWithinAt).mul continuousWithinAt_const)
    exact congrFun (Coord.ric_null_of_null hG h.ordConnected h.nontrivial hpsd
      (isOpen_interior.inter isOpen_Iio)
      (h.ordConnected.convex.interior.inter (convex_Iio T)).isPreconnected
      (fun r hr => interior_subset hr.1) hnull hy
      (fun r hr => (hscal r (interior_subset hr.1) (le_of_lt hr.2)).ne') hsJ hr hu) p
  have hid : ∀ a b, Coord.ricSq (chartMetric (g t).inner e) a b y -
      Coord.scal (chartMetric (g t).inner e) y / 2 * Coord.ric (chartMetric (g t).inner e) a b y = 0 := by
    intro a b
    refine h.eq_of_continuousWithinAt hs hsT (f := fun r => Coord.ricSq (chartMetric (g r).inner e) a b y -
      Coord.scal (chartMetric (g r).inner e) y / 2 * Coord.ric (chartMetric (g r).inner e) a b y)
      (fun r hr => ?_) ht htT ?_
    · obtain ⟨q, hq0, hq⟩ := hnull r hr y hy
      rw [Coord.ricSq_eq, congrFun (congrFun (Coord.ric_null_rigidity hG h.ordConnected h.nontrivial
        hpsd (mem_interior_iff_mem_nhds.1 hr.1) hy hq0 hq).2.1 a) b]
      exact sub_self _
    · have hc := fun i j =>
        (hG.hasDerivWithinAt_ric h.ordConnected h.nontrivial ht hy i j).continuousWithinAt
      simp only [Coord.ricSq]
      exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ =>
        (((hG.hasDerivWithinAt_ginv h.ordConnected h.nontrivial ht hy i l).continuousWithinAt).mul
          ((hc _ _).mul (hc _ _)))).sub
        (((hG.hasDerivWithinAt_scal h.ordConnected h.nontrivial ht hy).continuousWithinAt.div_const
          2).mul (hc a b))
  have hm := hG.isMetricOn t
  set G := Coord.gram (chartMetric (g t).inner e) y
  set S := Coord.ricMatrix (chartMetric (g t).inner e) y
  have hSGS : S * G⁻¹ * S = ((G⁻¹ * S).trace / 2) • S := Matrix.ext fun a b => by
    rw [← Coord.ricSq_eq, ← Coord.scal_eq_trace hm hy, Matrix.smul_apply, smul_eq_mul]
    exact sub_eq_zero.1 (hid a b)
  have hN : 2 * ((G⁻¹ * S) ^ 2).trace = (G⁻¹ * S).trace ^ 2 := by
    rw [sq, show G⁻¹ * S * (G⁻¹ * S) = G⁻¹ * (S * G⁻¹ * S) by simp only [Matrix.mul_assoc], hSGS,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  obtain ⟨c, rfl⟩ := (ThreeDim.null_eigen_rigidity (Coord.posDef_gram hm hy) (hpsd t ht y hy) hu0
    hut (by rw [hN, hSGS, sub_self]; simp [sub_mulVec, smul_mulVec, hut, S])).2
      (by rw [← Coord.scal_eq_trace hm hy]; exact (hscal t ht htT).ne') v hv
  rw [mulVec_smul, hu, smul_zero]

/-- **The field given at any time up to `T`.**  A field of unit length in the null space at a time
`t₀ ≤ T`, which may be the last one, is so at every time up to `T`, with the same dual form, and is
parallel. -/
theorem IsRicciFlowOn.parallel_null_field_of_le [PreconnectedSpace M] (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, ∀ (x : M) (v : TangentSpace (𝓡 3) x), 0 ≤ ricciTensor (g t) x v v)
    {T : ℝ} {z : M} (hT : T ∈ I) {w : TangentSpace (𝓡 3) z} (hw : w ≠ 0)
    (hwnull : ricciTensor (g T) z w w = 0)
    (hR : ∀ t ∈ I, t ≤ T → ∀ x, 0 < Global.scal (g t) x) {s : ℝ} (hs : I ∈ 𝓝 s) (hsT : s < T)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) {V : Set (Coord.Space 3)} (hV : IsOpen V)
    (hVe : V ⊆ e.target) {ξ : Fin 3 → Coord.Space 3 → ℝ} (hξ : ∀ j, ContDiffOn ℝ ∞ (ξ j) V)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (ht₀T : t₀ ≤ T)
    (hunit : ∀ y ∈ V, ∑ j, ∑ k, Coord.gram (chartMetric (g t₀).inner e) y j k * (ξ j y * ξ k y) = 1)
    (hker : ∀ y ∈ V, ∀ p, ∑ j, Coord.ric (chartMetric (g t₀).inner e) p j y * ξ j y = 0) {t : ℝ}
    (ht : t ∈ I) (htT : t ≤ T) {y : Coord.Space 3} (hy : y ∈ V) :
    (∑ j, ∑ k, Coord.gram (chartMetric (g t).inner e) y j k * (ξ j y * ξ k y) = 1) ∧
      (∀ p, ∑ j, Coord.ric (chartMetric (g t).inner e) p j y * ξ j y = 0) ∧
      (∀ p, ∑ j, Coord.gram (chartMetric (g t).inner e) y p j * ξ j y =
        ∑ j, Coord.gram (chartMetric (g t₀).inner e) y p j * ξ j y) ∧
      ∀ i k, Coord.pd i (ξ k) y +
        ∑ j, Coord.gamma (chartMetric (g t).inner e) k i j y * ξ j y = 0 := by
  have hG := h.isFlowOn_chart he
  -- the field is null at `s`, so it keeps its length
  have hkers : ∀ q ∈ V, ∀ p, ∑ j, Coord.ric (chartMetric (g s).inner e) p j q * ξ j q = 0 :=
    fun q hq p => congrFun (h.ric_null_of_le h0 hT hw hwnull hR hs hsT he (hVe hq) ht₀ ht₀T
      (v := fun j => ξ j q) (funext fun p => hker q hq p)) p
  have hlen : ∀ q ∈ V,
      ∑ j, ∑ k, Coord.gram (chartMetric (g s).inner e) q j k * (ξ j q * ξ k q) = 1 := fun q hq => by
    set J := interior I ∩ Iio T
    set f : ℝ → ℝ := fun r =>
      ∑ j, ∑ k, Coord.gram (chartMetric (g r).inner e) q j k * (ξ j q * ξ k q)
    have hd : ∀ r ∈ J, HasDerivAt f 0 r := fun r hr => by
      have hint := mem_interior_iff_mem_nhds.1 hr.1
      refine (HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ =>
        ((hG.hasDerivWithinAt r (interior_subset hr.1) q (hVe hq) j k).hasDerivAt hint).mul_const
          (ξ j q * ξ k q)).congr_deriv ?_
      refine Finset.sum_eq_zero fun j _ => ?_
      have := congrFun (Coord.ric_null_of_null hG h.ordConnected h.nontrivial
        (fun r hr y hy => h.posSemidef_ricMatrix h0 he hr hy) (isOpen_interior.inter isOpen_Iio)
        (h.ordConnected.convex.interior.inter (convex_Iio T)).isPreconnected
        (fun r hr => interior_subset hr.1)
        (fun r hr y hy => h.exists_null_ricMatrix h0 hT hw hwnull (interior_subset hr.1) hr.2 he hy)
        (hVe hq) (fun r hr => by
          have := hR r (interior_subset hr.1) (le_of_lt hr.2) (e.symm q)
          rw [Global.scal_eq (g r) he (e.map_target (hVe hq)), e.right_inv (hVe hq)] at this
          exact this.ne')
        ⟨mem_interior_iff_mem_nhds.2 hs, hsT⟩ hr (v := fun j => ξ j q) (funext fun p => hkers q hq p)) j
      simp only [mulVec, dotProduct, Coord.ricMatrix, Matrix.of_apply, Pi.zero_apply] at this
      rw [Finset.sum_congr rfl fun k _ => show -2 * Coord.ric (chartMetric (g r).inner e) j k q *
        (ξ j q * ξ k q) = -2 * ξ j q * (Coord.ric (chartMetric (g r).inner e) j k q * ξ k q) by ring,
        ← Finset.mul_sum, this, mul_zero]
    have hconst : ∀ r ∈ J, f r = f s := fun r hr =>
      (isOpen_interior.inter isOpen_Iio).is_const_of_deriv_eq_zero
        (h.ordConnected.convex.interior.inter (convex_Iio T)).isPreconnected
        (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => (hd r hr).deriv) hr ⟨mem_interior_iff_mem_nhds.2 hs, hsT⟩
    show f s = 1
    rw [← hunit q hq]
    exact (h.eq_of_continuousWithinAt hs hsT hconst ht₀ ht₀T (tendsto_finsetSum _ fun j _ =>
      tendsto_finsetSum _ fun k _ => ((hG.hasDerivWithinAt t₀ ht₀ q (hVe hq) j k).continuousWithinAt).mul
        continuousWithinAt_const)).symm
  have h1 := h.parallel_null_field_of_mem h0 hT hw hwnull hR hs hsT he hV hVe hξ hlen hkers ht htT hy
  have h2 := h.parallel_null_field_of_mem h0 hT hw hwnull hR hs hsT he hV hVe hξ hlen hkers ht₀ ht₀T hy
  exact ⟨h1.1, h1.2.1, fun p => (h1.2.2.1 p).trans (h2.2.2.1 p).symm, h1.2.2.2⟩

/-- **Null vectors do not depend on time.**  Under the same hypotheses a null vector at an interior
time before `T` is null at every time up to `T`. -/
theorem IsRicciFlowOn.ricciTensor_null_of_null [PreconnectedSpace M] (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, ∀ (x : M) (v : TangentSpace (𝓡 3) x), 0 ≤ ricciTensor (g t) x v v)
    {T : ℝ} {z : M} (hT : T ∈ I) {w : TangentSpace (𝓡 3) z} (hw : w ≠ 0)
    (hwnull : ricciTensor (g T) z w w = 0)
    (hR : ∀ t ∈ I, t ≤ T → ∀ x, 0 < Global.scal (g t) x) {s : ℝ} (hs : I ∈ 𝓝 s) (hsT : s < T)
    {x : M} {v : TangentSpace (𝓡 3) x} (hv : ricciTensor (g s) x v v = 0) {t : ℝ} (ht : t ∈ I)
    (htT : t ≤ T) : ricciTensor (g t) x v v = 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M := chart_mem_atlas _ _
  have hG := h.isFlowOn_chart he
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  have hy := e.map_source hx
  set u : Fin 3 → ℝ :=
    WithLp.ofLp (mfderiv (𝓡 3) (𝓡 3) e x v : EuclideanSpace ℝ (Fin 3))
  have hform : ∀ r, ricciTensor (g r) x v v =
      u ⬝ᵥ (Coord.ricMatrix (chartMetric (g r).inner e) (e x) *ᵥ u) := fun r =>
    ricciTensor_eq_dotProduct (g r) he hx v
  rw [hform] at hv ⊢
  refine h.eq_of_continuousWithinAt hs hsT
    (f := fun r => u ⬝ᵥ (Coord.ricMatrix (chartMetric (g r).inner e) (e x) *ᵥ u))
    (fun r hr => ?_) ht htT ?_
  · have hker := ((h.posSemidef_ricMatrix h0 he (mem_of_mem_nhds hs) hy).dotProduct_mulVec_zero_iff
      u).1 (by simpa using hv)
    rw [Coord.ric_null_of_null hG h.ordConnected h.nontrivial
      (fun r hr y hy => h.posSemidef_ricMatrix h0 he hr hy) (isOpen_interior.inter isOpen_Iio)
      (h.ordConnected.convex.interior.inter (convex_Iio T)).isPreconnected
      (fun r hr => interior_subset hr.1)
      (fun r hr y hy => h.exists_null_ricMatrix h0 hT hw hwnull (interior_subset hr.1) hr.2 he hy)
      hy (fun r hr => ?_) ⟨mem_interior_iff_mem_nhds.2 hs, hsT⟩ hr hker, dotProduct_zero]
    have := hR r (interior_subset hr.1) (le_of_lt hr.2) x
    rw [Global.scal_eq (g r) he hx] at this
    exact this.ne'
  · simp only [dotProduct, mulVec, Coord.ricMatrix, Matrix.of_apply]
    exact tendsto_finsetSum _ fun j _ => continuousWithinAt_const.mul
      (tendsto_finsetSum _ fun k _ => ((hG.hasDerivWithinAt_ric h.ordConnected
        h.nontrivial ht hy j k).continuousWithinAt).mul continuousWithinAt_const)

end Riemannian
