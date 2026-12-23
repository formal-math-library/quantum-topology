/-
Closeness of metrics on compact regions, in terms of partial derivatives.
-/
import Canon.Lemmas.Links3.Riemannian.CovariantNorm
import Canon.Lemmas.Links3.Riemannian.SelfCloseness
import Canon.Published3.Riemannian.CoordinateCloseness

/-!
# Closeness on compact sets

On a compact set a metric is close to another one in the `Cᵏ` topology exactly if the partial
derivatives of their difference up to the order `k` are small.

* `Published3.Riemannian.isWithinOn_self`: a metric is close to itself.
* `Published3.Riemannian.IsWithinOn.congr`: metrics that agree on an open set.
* `Published3.Riemannian.IsWithinOn.mono`: smaller regions, fewer derivatives, larger bounds.
* `Published3.Riemannian.exists_isWithinOn`,
  `Published3.Riemannian.exists_norm_iteratedFDeriv_le`: the two estimates.
-/

open scoped ContDiff Topology
open Riemannian (IsMetricOn)
open Finset (range mem_range)

set_option maxSynthPendingDepth 3

namespace Published3.Riemannian

open CovariantTensor

variable {n k : ℕ} {U K : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}

/-- A metric is close to itself. -/
theorem isWithinOn_self (hh : ∀ y ∈ K, ContDiffAt ℝ ∞ h y) {ε : ℝ} (hε : 0 < ε) :
    IsWithinOn h h K k ε := by
  have h0 : formDifference h h = fun _ _ => 0 := by
    funext I y
    rw [formDifference, sub_self]
    rfl
  refine ⟨hh, 0, ⟨le_rfl, hε⟩, fun y _ => ?_⟩
  simp [h0, iteratedCovariantDerivative_zero, tensorNormSq, tensorInner]

/-- The iterated covariant derivatives of a tensor field at a point depend only on the tensor field
near this point. -/
theorem iteratedCovariantDerivative_eventuallyEq {m : ℕ} {S S' : CovariantTensor n m}
    (hS : ∀ I, S I =ᶠ[𝓝 x] S' I) (j : ℕ) (J : Fin (m + j) → Fin n) :
    iteratedCovariantDerivative h S j J =ᶠ[𝓝 x] iteratedCovariantDerivative h S' j J := by
  induction j with
  | zero => exact hS J
  | succ j ih =>
    filter_upwards [Filter.eventually_all.2 fun I => (ih I).eventuallyEq_nhds] with y hy
    simp only [iteratedCovariantDerivative, covariantDerivative, (hy _).fderiv_eq, (hy _).eq_of_nhds]

/-- Closeness on an open set depends only on the metric on this set. -/
theorem IsWithinOn.congr {g g' : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {ε : ℝ}
    (H : IsWithinOn h g U k ε) (hU : IsOpen U) (hg : ∀ y ∈ U, g' y = g y) :
    IsWithinOn h g' U k ε := by
  have hg' (y) (hy : y ∈ U) : g' =ᶠ[𝓝 y] g := by
    filter_upwards [hU.mem_nhds hy] using hg
  obtain ⟨hs, δ, hδ, H⟩ := H
  refine ⟨fun y hy => (hs y hy).congr_of_eventuallyEq (hg' y hy), δ, hδ, fun y hy => ?_⟩
  have h1 (I) : formDifference h g' I =ᶠ[𝓝 y] formDifference h g I := by
    filter_upwards [hg' y hy] with z hz
    rw [formDifference, formDifference, hz]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (H y hy)
  simp only [tensorNormSq, tensorInner,
    (iteratedCovariantDerivative_eventuallyEq h1 j _).eq_of_nhds]

/-- Closeness on a smaller region, with fewer derivatives and a larger bound. -/
theorem IsWithinOn.mono {g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} {ε ε' : ℝ} {k' : ℕ} (H : IsWithinOn h g V k ε)
    (hh : IsMetricOn h U) (hKU : K ⊆ U) (hKV : K ⊆ V) (hk : k' ≤ k) (hε : ε ≤ ε') :
    IsWithinOn h g K k' ε' := by
  obtain ⟨hg, δ, hδ, H⟩ := H
  refine ⟨fun y hy => hg y (hKV hy), δ, ⟨hδ.1, hδ.2.trans_le hε⟩, fun y hy => ?_⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => ?_).trans
    (H y (hKV hy))
  exact tensorNormSq_nonneg (hh.symm y) (hh.pos y (hKU hy)) _

section Forms

variable {B : EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}

/-- The derivatives of the components of a bilinear form are at most those of the form. -/
theorem norm_iteratedFDeriv_apply_single_le (hB : ContDiffAt ℝ ∞ B x) (i : ℕ) (a b : Fin n) :
    ‖iteratedFDeriv ℝ i (fun y => B y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) x‖ ≤
      ‖iteratedFDeriv ℝ i B x‖ := by
  let L : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single a (1 : ℝ)))
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v => by
    simpa [L] using v.le_opNorm₂ (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
  exact (L.norm_iteratedFDeriv_comp_left hB (by exact_mod_cast le_top)).trans
    ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))

/-- The derivatives of a bilinear form are at most the sum of those of its components. -/
theorem norm_iteratedFDeriv_le_sum_single (hB : ContDiffAt ℝ ∞ B x) (i : ℕ) :
    ‖iteratedFDeriv ℝ i B x‖ ≤ ∑ a, ∑ b, ‖iteratedFDeriv ℝ i
      (fun y => B y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) x‖ := by
  let p (a : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj a
  have hp (a : Fin n) : ‖p a‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [p] using PiLp.norm_apply_le v a
  let L (a b : Fin n) :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ContinuousLinearMap.toSpanSingleton ℝ ((p a).smulRight (p b))
  have hL (a b : Fin n) : ‖L a b‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_toSpanSingleton, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_one₀ (hp a) (norm_nonneg _) (hp b)
  have hd (a b : Fin n) : ContDiffAt ℝ ∞
      (fun y => B y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) x :=
    (hB.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have h1 : B = fun y => ∑ a, ∑ b, (L a b ∘ fun y =>
      B y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) y := by
    funext y
    ext u v
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u,
      ← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp only [map_sum, sum_apply, L, p, Function.comp_apply]
    simp [ContinuousLinearMap.toSpanSingleton]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      ring)
  have h2 (a b : Fin n) : ContDiffAt ℝ i (L a b ∘ fun y =>
      B y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) x :=
    ((L a b).contDiff.contDiffAt.comp x (hd a b)).of_le (by exact_mod_cast le_top)
  rw [(congrArg (iteratedFDeriv ℝ i · x) h1).trans
    (iteratedFDeriv_fun_sum_apply fun a _ => ContDiffAt.sum fun b _ => h2 a b)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [iteratedFDeriv_fun_sum_apply fun b _ => h2 a b]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  exact ((L a b).norm_iteratedFDeriv_comp_left (hd a b) (by exact_mod_cast le_top)).trans
    ((mul_le_mul_of_nonneg_right (hL a b) (norm_nonneg _)).trans_eq (one_mul _))

/-- **Metrics whose partial derivatives are close** on a compact set are close on it. -/
theorem exists_isWithinOn (hh : IsMetricOn h U) (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ g, ContDiffOn ℝ ∞ g U →
      (∀ x ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => g y - h y) x‖ ≤ η) →
        IsWithinOn h g K k ε := by
  choose C hC0 hC using exists_sqrt_tensorNormSq_le hh hK hKU 2
  set D : ℝ := (∑ j ∈ range (k + 1), C j) * (Fintype.card (Fin 2 → Fin n) * (k + 1)) with hD
  have hD0 : 0 ≤ D := mul_nonneg (Finset.sum_nonneg fun j _ => hC0 j) (by positivity)
  refine ⟨ε / 2 / (D + 1), by positivity, fun g hg H => ?_⟩
  refine ⟨fun x hx => hg.contDiffAt (hh.isOpen.mem_nhds (hKU hx)), ε / 2,
    ⟨by positivity, half_lt_self hε⟩, fun x hx => ?_⟩
  have hd : ContDiffAt ℝ ∞ (fun y => g y - h y) x :=
    (hg.sub hh.contDiffOn).contDiffAt (hh.isOpen.mem_nhds (hKU hx))
  have h0 (j) : 0 ≤ tensorNormSq h (iteratedCovariantDerivative h (formDifference h g) j) x :=
    tensorNormSq_nonneg (hh.symm x) (hh.pos x (hKU hx)) _
  have h1 : tensorJetNorm k (formDifference h g) x ≤
      Fintype.card (Fin 2 → Fin n) * (k + 1) * (ε / 2 / (D + 1)) := by
    rw [mul_assoc, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun I _ => jetNorm_le fun i hi =>
      (norm_iteratedFDeriv_apply_single_le hd i _ _).trans (H x hx i hi)
  have h2 (j) (hj : j ∈ range (k + 1)) :
      √(tensorNormSq h (iteratedCovariantDerivative h (formDifference h g) j) x) ≤
        C j * (Fintype.card (Fin 2 → Fin n) * (k + 1) * (ε / 2 / (D + 1))) :=
    (hC j x hx _ fun I => ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).of_le
      (by exact_mod_cast le_top)).trans (mul_le_mul_of_nonneg_left
        ((tensorJetNorm_mono (Nat.lt_succ_iff.1 (mem_range.1 hj)) _).trans h1) (hC0 j))
  calc ∑ j ∈ range (k + 1),
        tensorNormSq h (iteratedCovariantDerivative h (formDifference h g) j) x
      = ∑ j ∈ range (k + 1),
        √(tensorNormSq h (iteratedCovariantDerivative h (formDifference h g) j) x) ^ 2 :=
        Finset.sum_congr rfl fun j _ => (Real.sq_sqrt (h0 j)).symm
    _ ≤ (∑ j ∈ range (k + 1),
        √(tensorNormSq h (iteratedCovariantDerivative h (formDifference h g) j) x)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _
    _ ≤ (ε / 2) ^ 2 := by
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
          ((Finset.sum_le_sum h2).trans ?_) 2
        rw [← Finset.sum_mul, ← mul_assoc, ← hD, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith

/-- **The partial derivatives of close metrics** are close on compact sets. -/
theorem exists_norm_iteratedFDeriv_le (hh : IsMetricOn h U) (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ)
    {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ g, IsWithinOn h g K k ε →
      ∀ x ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => g y - h y) x‖ ≤ η := by
  obtain ⟨C, hC0, hC⟩ := exists_tensorJetNorm_le hh hK hKU 2 k
  set D : ℝ := n * (n * (C * (k + 1))) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨η / (D + 1), by positivity, fun g ⟨hg, δ, hδ, H⟩ x hx j hj => ?_⟩
  have hd : ContDiffAt ℝ ∞ (fun y => g y - h y) x :=
    (hg x hx).sub (hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds (hKU hx)))
  have h1 (i) (hi : i ∈ range (k + 1)) :
      √(tensorNormSq h (iteratedCovariantDerivative h (formDifference h g) i) x) ≤ η / (D + 1) :=
    (Real.sqrt_le_left hδ.1).2 ((Finset.single_le_sum (f := fun i =>
      tensorNormSq h (iteratedCovariantDerivative h (formDifference h g) i) x)
      (fun i _ => tensorNormSq_nonneg (hh.symm x) (hh.pos x (hKU hx)) _) hi).trans (H x hx))
        |>.trans hδ.2.le
  have h2 : tensorJetNorm k (formDifference h g) x ≤ C * ((k + 1) * (η / (D + 1))) := by
    refine (hC x hx _ fun I => ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).of_le
      (by exact_mod_cast le_top)).trans (mul_le_mul_of_nonneg_left
        ((Finset.sum_le_card_nsmul _ _ _ h1).trans_eq ?_) hC0)
    simp
  refine (norm_iteratedFDeriv_le_sum_single hd j).trans ?_
  have h3 (a b : Fin n) : ‖iteratedFDeriv ℝ j (fun y => (g y - h y) (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1)) x‖ ≤ C * ((k + 1) * (η / (D + 1))) :=
    (norm_iteratedFDeriv_le_jetNorm hj).trans
      ((jetNorm_le_tensorJetNorm (formDifference h g) ![a, b]).trans h2)
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h3 a b).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (n : ℝ) * (n * (C * ((k + 1) * (η / (D + 1))))) = D * η / (D + 1) by rw [hD]; ring,
    div_le_iff₀ (by positivity)]
  nlinarith

end Forms

end Published3.Riemannian
