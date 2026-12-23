/-
Barriers for the excess of the curvature inside an open set.
-/
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureBarrier
import Canon.Lemmas.SeibergWitten.LargeField.InteriorMean

/-!
# Barriers inside an open set

The excess of the curvature of a solution with a large perturbation may be large near the boundary
of the set where the equations hold.  An exponential function of a cut-off function is a barrier: it
is larger than the excess there and small inside.  Where it is small and `|α|` is close to one, the
excess is much smaller than its maximum.

## Main results

* `SeibergWitten.LargeField.exists_levelBarrier`: the exponential functions.
* `SeibergWitten.LargeField.exists_curvatureExcess_le_barrier_inside`: the bound of the excess.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

section Levels

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Single

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- **The maximum principle on a compact set** for the Laplacian of the metric. -/
theorem nonpos_of_metricLaplacian_pos {g : ℝ → Y → ℝ} (hg : IsSmoothFunctionFamily g)
    {A V : Set (ℝ × Y)} (hA : IsCompact A) (hV : IsOpen V) (hVA : V ⊆ A)
    (hb : ∀ p ∈ A, p ∉ V → g p.1 p.2 ≤ 0)
    (h : ∀ p ∈ V, 0 < g p.1 p.2 → 0 < metricLaplacian he g p.1 p.2) {p : ℝ × Y} (hp : p ∈ A) :
    g p.1 p.2 ≤ 0 := by
  obtain ⟨q, hq, hm⟩ := hA.exists_isMaxOn ⟨p, hp⟩ hg.continuous.continuousOn
  refine (hm hp).trans (not_lt.1 fun h0 => ?_)
  have hqV : q ∈ V := by_contra fun h1 => h0.not_ge (hb q hq h1)
  obtain ⟨h1, h2⟩ := pathLaplacian_nonpos he hg (Filter.eventually_of_mem (hV.mem_nhds hqV)
    fun x hx => hm (hVA hx))
  refine (h q hqV h0).not_ge ?_
  simpa [metricLaplacian, h2] using h1

end Single

variable [CompactSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  (hE : IsFrameFamily e) (hM : IsCompact M)

include hE hM in
/-- **Exponential barriers** for the Laplacian with a large multiple of the function. -/
theorem exists_levelBarrier {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    (hfc : HasCompactSupport fun p : ℝ × Y => f p.1 p.2) : ∃ δ, 0 < δ ∧ ∀ w ∈ M, ∀ r, 1 ≤ r →
      ∀ T c, 0 ≤ T → ∀ X : ℝ → Y → ℝ, (X = fun t y => T * Real.exp (-(δ * √r * (f t y - c)))) →
        IsSmoothFunctionFamily X ∧ ∀ t y, metricLaplacian (he w) X t y ≤ r / 4 * X t y := by
  obtain ⟨c, hc, hfb⟩ := exists_bound_of_hasCompactSupport he hE hM hf hfc
  set δ := 1 / (8 * (c + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδc : δ * c ≤ 1 / 8 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨δ, hδ0, fun w hw r hr T c' hT X hX => ?_⟩
  have hr0 : 0 < r := by linarith
  have hq : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hq1 : 1 ≤ √r := Real.one_le_sqrt.2 hr
  set φ : ℝ → ℝ := fun x => T * Real.exp (-(δ * √r * (x - c'))) with hφ
  have hφs : ContDiff ℝ ∞ φ := by fun_prop
  have hφ' (x : ℝ) : HasDerivAt φ (-(δ * √r) * φ x) x := by
    refine ((((hasDerivAt_id' x).sub_const c').const_mul (δ * √r)).fun_neg.exp.const_mul
      T).congr_deriv ?_
    simp only [φ]
    ring
  have hφ1 : deriv φ = fun x => -(δ * √r) * φ x := funext fun x => (hφ' x).deriv
  have hφ2 (x : ℝ) : deriv (deriv φ) x = δ ^ 2 * r * φ x := by
    rw [hφ1, ((hφ' x).const_mul _).deriv]
    linear_combination δ ^ 2 * φ x * hq
  rw [hX]
  refine ⟨hφs.contMDiff.comp hf, fun t y => ?_⟩
  have h0 : 0 ≤ φ (f t y) := by positivity
  change metricLaplacian (he w) (fun t y => φ (f t y)) t y ≤ r / 4 * φ (f t y)
  rw [metricLaplacian_comp (he w) hφs hf, hφ2, hφ1]
  obtain ⟨b1, b2⟩ := hfb w hw t y
  have h1 : ∑ i, pathDeriv (e w) i f t y ^ 2 ≤ 4 * c ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul _ (c ^ 2))
    exact sq_le_sq' (by linarith [(abs_le.1 (b1 i)).1]) (abs_le.1 (b1 i)).2
  have h2 : -(δ * √r) * metricLaplacian (he w) f t y ≤ r / 8 := by
    have h3 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le b2) (by positivity : 0 ≤ δ * √r)
    have h4 := mul_le_mul_of_nonneg_right hδc (Real.sqrt_nonneg r)
    have h5 : √r ≤ r := by nlinarith
    linarith
  have h3 : δ ^ 2 * r * ∑ i, pathDeriv (e w) i f t y ^ 2 ≤ r / 16 := by
    have h3 := pow_le_pow_left₀ (by positivity) hδc 2
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ ^ 2 * r)
    have h5 := mul_le_mul_of_nonneg_left h3 hr0.le
    linarith
  have h4 := mul_le_mul_of_nonneg_right (add_le_add h2 h3) h0
  have h5 := mul_nonneg hr0.le h0
  linarith

end Levels

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ}

/-- **The barrier for the excess.**  If the excess is at most `N` on a compact set `A`, and at most
`X` near its boundary, it is smaller where `|α|` is close to one and `X` is small. -/
theorem exists_curvatureExcess_le_barrier_inside (hE : IsFrameFamily e)
    (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
    (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
    (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1)
    (hb : IsSmoothFunctionFamily b) {l : ℝ} (hl : 0 ≤ l) : ∃ κ, 0 < κ ∧ ∀ w ∈ M, ∀ r, κ ≤ r →
    ∀ z N (X : ℝ → Y → ℝ) (A V : Set (ℝ × Y)), IsCompact A → IsOpen V → V ⊆ A → 0 ≤ N →
    IsSmoothFunctionFamily X → (∀ t y, 0 ≤ X t y) →
    (∀ t y, metricLaplacian (he w) X t y ≤ r / 4 * X t y) →
    (∀ p ∈ A, IsPathAt (he w) (u w) (v w) (b w) r z p.1 p.2) →
    (∀ p ∈ A, ‖(z p.1).2 p.2‖ ^ 2 ≤ 1 + l / r) →
    (∀ p ∈ A, r * ‖betaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2 ≤ l) →
    (∀ p ∈ A, curvatureExcess (he w) (u w) (v w) r z p.1 p.2 ≤ N) →
    (∀ p ∈ A, p ∉ V → curvatureExcess (he w) (u w) (v w) r z p.1 p.2 ≤ X p.1 p.2) →
    ∀ p ∈ A, curvatureExcess (he w) (u w) (v w) r z p.1 p.2 ≤
      3 * N * (1 - ‖alphaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2 + κ / r) + κ + X p.1 p.2 := by
  obtain ⟨C, hC, h⟩ := exists_le_metricLaplacian_curvatureExcess_family (he := he) hE hdir hn hM hv
    hv1 hb
  obtain ⟨K, hK, h'⟩ :=
    exists_abs_metricLaplacian_sub_le_family (he := he) hE hdir hn hM hv hv1 hb
  set c := 4 * (C + 4 * K + K ^ 2) + l
  refine ⟨c + 4 * C + 4 + 12 * l, by positivity,
    fun w hw r hr z N X A V hA hV hVA hN hX hX0 hX2 hz hφ hβ hwN hwX p hp => ?_⟩
  have hc : 0 ≤ c := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hzs := (hz p hp).smooth
  have hα := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_alphaPath (he := he w) (u := u w) (hdir w) (hv.contMDiff w) hzs)
  have hβs := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_betaPath (he := he w) (u := u w) (hdir w) (hv.contMDiff w) hzs)
  have hws : IsSmoothFunctionFamily (curvatureExcess (he w) (u w) (v w) r z) :=
    isSmoothFunctionFamily_curvatureExcess (hdir w) (hv.contMDiff w) hzs
  have hP (q : ℝ × Y) :=
    norm_sq_spinor_eq (he := he w) (u := u w) (z := z) (hn w) (hv1 w) q.1 q.2
  have f1 : IsSmoothFunctionFamily fun t y => ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 +
      ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 := hα.add hβs
  have f2 : IsSmoothFunctionFamily fun t y => 3 * N * (‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 +
      ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2) := f1.const_smul (3 * N)
  have f3 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => 3 * N * (1 + c / r) + (4 * C + 4) :=
    contMDiff_const
  have h1 : l / r ≤ c / r := by
    gcongr
    simp only [c]
    have : 0 ≤ 4 * (C + 4 * K + K ^ 2) := by positivity
    linarith
  have key := nonpos_of_metricLaplacian_pos (he w) (((hws.add f2).sub f3).sub hX) hA hV hVA
    (fun q hq hqV => ?_) (fun q hq h0 => ?_) hp
  · have h1 : c / r ≤ (c + 4 * C + 4 + 12 * l) / r := by
      gcongr
      linarith
    have h2 : 3 * N * (1 - (‖alphaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2 +
          ‖betaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2) + c / r) ≤
        3 * N * (1 - ‖alphaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2 +
          (c + 4 * C + 4 + 12 * l) / r) := by
      gcongr
      linarith [sq_nonneg ‖betaPath (he w) (u w) (v w) z p.1 p.2‖]
    linarith
  · have h2 := mul_le_mul_of_nonneg_left ((hφ q hq).trans (add_le_add le_rfl h1))
      (by positivity : 0 ≤ 3 * N)
    rw [hP] at h2
    linarith [hwX q hq hqV]
  · have hqA := hVA hq
    have h2 : c / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    have h3 : l / r ≤ 1 / 12 := by
      rw [div_le_iff₀ hr0]
      linarith
    have hN' := hφ q hqA
    have hβ' : ‖betaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2 ≤ l / r :=
      (le_div_iff₀' hr0).2 (hβ q hqA)
    rw [metricLaplacian_sub (he w) ((hws.add f2).sub f3) hX,
      metricLaplacian_sub (he w) (hws.add f2) f3, metricLaplacian_add (he w) hws f2,
      metricLaplacian_const_mul (he w) f1, metricLaplacian_add (he w) hα hβs, metricLaplacian_const,
      sub_zero]
    refine one_pos.trans_le (one_le_of_barrier hC.le hK hr1 (by linarith) hN (c := c)
      (by simp only [c]; linarith) (norm_nonneg ((z q.1).2 q.2)) ?_ (hP q) (by linarith)
      (by linarith) (h w hw r (by linarith) z q.1 q.2 (hz q hqA) (by linarith))
      (h' w hw r z q.1 q.2 (hz q hqA)).1 (h' w hw r z q.1 q.2 (hz q hqA)).2 (hX0 q.1 q.2)
      (hX2 q.1 q.2) ?_)
    · by_contra hm
      have h7 : 3 * N * (‖alphaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2 +
          ‖betaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2) ≤ 3 * N * (2 / 3) := by
        gcongr
        linarith
      have h8 : 0 ≤ 3 * N * (c / r) := by positivity
      linarith [hwN q hqA, hX0 q.1 q.2]
    · rw [hP]
      linarith

end SeibergWitten.LargeField
