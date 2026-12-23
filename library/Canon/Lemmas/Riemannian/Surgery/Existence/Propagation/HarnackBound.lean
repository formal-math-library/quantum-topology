/-
What the trace Harnack inequality says on a limit of blow-ups.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.OfFlow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.VolumeRatio

/-!
# The backward bounds from the trace Harnack inequality

A limit of blow-ups is at first a flow on a finite interval `[a, b]` with non-negative curvature.
The trace Harnack inequality says that `(t - a) R` does not decrease, so `R` is at most
`K (b - a) / (t - a)` for a bound `K` at the last time. As the root of this is integrable,
distances at all times stay within a constant of those at the last time, and that is what lets the
flow be continued backwards.

* `Riemannian.scal_mul_sub_le`: the bound.
* `Riemannian.riemannianEDist_le_add_of_scal_mul_le`: the distances.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

section Harnack

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- Where `∂R + R / (t - a) ≥ 0`, the product `(t - a) R` does not decrease. -/
theorem scal_mul_sub_le {a b : ℝ} (hg : IsRicciFlowOn g (Icc a b)) {x : M}
    (hH : ∀ t ∈ Ioo a b, 0 ≤ Global.lap (g t) (Global.scal (g t)) x +
      2 * Global.ricNormSq (g t) x + Global.scal (g t) x / (t - a))
    {t : ℝ} (ht : t ∈ Icc a b) :
    Global.scal (g t) x * (t - a) ≤ Global.scal (g b) x * (b - a) := by
  have hd : ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => Global.scal (g u) x * (u - a))
      ((Global.lap (g u) (Global.scal (g u)) x + 2 * Global.ricNormSq (g u) x) * (u - a) +
        Global.scal (g u) x) (Icc a b) u := fun u hu =>
    ((hg.hasDerivWithinAt_scal hu x).fun_mul ((hasDerivWithinAt_id u _).sub_const a)).congr_deriv
      (by simp)
  have hmono : MonotoneOn (fun u => Global.scal (g u) x * (u - a)) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset) fun u hu => ?_
    rw [interior_Icc] at hu
    have hu0 : 0 < u - a := sub_pos.2 hu.1
    have h := mul_nonneg (hH u hu) hu0.le
    rwa [add_mul, div_mul_cancel₀ _ hu0.ne'] at h
  exact hmono ht (right_mem_Icc.2 (ht.1.trans ht.2)) ht.2

end Harnack

section Distance

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

open KappaSolutions in
/-- On `[s, u]` with `u - s ≤ s - a` and `(t - a) R ≤ K` distances grow backwards by a multiple of
`√(u - a) - √(s - a)`. -/
theorem riemannianEDist_le_add_of_doubling {a b : ℝ} (hg : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Ioc a b, IsComplete (g t))
    (hnn : ∀ t ∈ Ioc a b, HasNonnegSectionalCurvature (g t)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Ioc a b, ∀ x, Global.scal (g t) x * (t - a) ≤ K) {s u : ℝ} (hs : a < s)
    (hsu : s ≤ u) (hub : u ≤ b) (hdbl : u - s ≤ s - a) (x y : M) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨(g s).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 3) x y) ≤
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨(g u).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) x y) +
        ENNReal.ofReal (12 * (3 * √3 / 2 * K + 1) * (√(u - a) - √(s - a))) := by
  rcases hsu.eq_or_lt with rfl | hlt
  · exact le_add_right le_rfl
  have hsa : 0 < s - a := sub_pos.2 hs
  have hI : Icc s u ⊆ Ioc a b := fun t ht => ⟨hs.trans_le ht.1, ht.2.trans hub⟩
  set B := √3 * (K / (s - a))
  have hRm : ∀ t ∈ Icc s u, ∀ z, Global.derivSq (g t) 0 z ≤ B ^ 2 := fun t ht z => by
    have h1 : Global.scal (g t) z ≤ K / (s - a) := by
      rw [le_div_iff₀ hsa]
      refine le_trans ?_ (hK t (hI ht) z)
      exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) ((hnn t (hI ht)).scal_nonneg z)
    have h2 := ((hnn t (hI ht)).curvatureNorm_le z).trans
      (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 3))
    rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at h2
    calc Global.derivSq (g t) 0 z = √(Global.derivSq (g t) 0 z) ^ 2 :=
          (Real.sq_sqrt (Global.derivSq_nonneg _ _ _)).symm
      _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hK0 hsa.le)
  have h := (hg.mono ((Icc_subset_Icc hs.le hub)) ordConnected_Icc
    ⟨s, left_mem_Icc.2 hsu, u, right_mem_Icc.2 hsu, hlt.ne⟩).riemannianEDist_le_add (B := B ^ 2)
      (by norm_num) (fun t ht => hc t (hI ht)) hRm hsu (x := x) (y := y)
      (C := 3 / 2 * B) (r := √(s - a)) (by positivity) (Real.sqrt_pos.2 hsa) fun t ht z _ v => by
        refine (ricciTensor_le_mul_of_derivSq_le (g t) (hRm t ht z) v).trans_eq ?_
        rw [Real.sqrt_sq hB0]
        push_cast
        ring
  refine h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  -- the rate against the growth of the root
  set σ := √(s - a)
  set τ := √(u - a)
  have hσ : 0 < σ := Real.sqrt_pos.2 hsa
  have hσ2 : σ ^ 2 = s - a := Real.sq_sqrt hsa.le
  have hτ2 : τ ^ 2 = u - a := Real.sq_sqrt (by linarith)
  have hστ : σ ≤ τ := Real.sqrt_le_sqrt (by linarith)
  have hτσ : τ ≤ 2 * σ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by linarith)
  have hlhs : 2 * ((3 : ℕ) - 1 : ℝ) * (3 / 2 * B * σ + σ⁻¹) * (u - s) =
      4 * (3 * √3 / 2 * K + 1) * ((τ - σ) * ((τ + σ) / σ)) := by
    rw [show u - s = τ ^ 2 - σ ^ 2 by linarith]
    simp only [B, ← hσ2]
    push_cast
    field_simp
    ring
  rw [hlhs]
  have h3 : (τ + σ) / σ ≤ 3 := by rw [div_le_iff₀ hσ]; linarith
  calc 4 * (3 * √3 / 2 * K + 1) * ((τ - σ) * ((τ + σ) / σ))
      ≤ 4 * (3 * √3 / 2 * K + 1) * ((τ - σ) * 3) := by gcongr
    _ = _ := by ring

open KappaSolutions in
/-- **Distances back to the singular time.** Where `(t - a) R ≤ K` on a flow of complete metrics
of non-negative curvature, the distances at all times after `a` are within a constant, of the
order of `√(b - a)`, of those at the last time. -/
theorem riemannianEDist_le_add_of_scal_mul_le {a b : ℝ} (hg : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Ioc a b, IsComplete (g t))
    (hnn : ∀ t ∈ Ioc a b, HasNonnegSectionalCurvature (g t)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ Ioc a b, ∀ x, Global.scal (g t) x * (t - a) ≤ K) {t : ℝ} (ht : t ∈ Ioc a b)
    (x y : M) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨(g t).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 3) x y) ≤
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨(g b).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) x y) +
        ENNReal.ofReal (12 * (3 * √3 / 2 * K + 1) * √(b - a)) := by
  set c := 12 * (3 * √3 / 2 * K + 1)
  have hc0 : 0 ≤ c := by positivity
  suffices h : ∀ m : ℕ, ∀ s ∈ Ioc a b, b - a ≤ 2 ^ m * (s - a) →
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨(g s).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) x y) ≤
        (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
          ⟨(g b).toRiemannianMetric⟩
        Manifold.riemannianEDist (𝓡 3) x y) + ENNReal.ofReal (c * (√(b - a) - √(s - a))) by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((b - a) / (t - a)) (show (1 : ℝ) < 2 by norm_num)
    refine (h m t ht ((div_le_iff₀ (sub_pos.2 ht.1)).1 hm.le)).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc0)))
    linarith [Real.sqrt_nonneg (t - a)]
  intro m
  induction m with
  | zero =>
    intro s hs h
    obtain rfl : s = b := le_antisymm hs.2 (by simpa using h)
    simp
  | succ m ih =>
    intro s hs h
    have hsa : 0 < s - a := sub_pos.2 hs.1
    set u := min b (s + (s - a))
    have hsu : s ≤ u := le_min hs.2 (by linarith)
    have hu : u ∈ Ioc a b := ⟨hs.1.trans_le hsu, min_le_left _ _⟩
    have hum : b - a ≤ 2 ^ m * (u - a) := by
      rcases le_total b (s + (s - a)) with hb | hb
      · rw [show u = b from min_eq_left hb]
        exact le_mul_of_one_le_left (by linarith [hs.2]) (one_le_pow₀ (by norm_num))
      · rw [show u = s + (s - a) from min_eq_right hb]
        exact h.trans_eq (by ring)
    refine (riemannianEDist_le_add_of_doubling hg hc hnn hK0 hK hs.1 hsu hu.2
      (by linarith [min_le_right b (s + (s - a))]) x y).trans
        ((add_le_add (ih u hu hum) le_rfl).trans ?_)
    rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg hc0 (sub_nonneg.2 (Real.sqrt_le_sqrt
      (by linarith [hu.2])))) (mul_nonneg hc0 (sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith))))]
    exact add_le_add le_rfl (le_of_eq (congrArg ENNReal.ofReal (by ring)))

end Distance

end Riemannian
