/-
Cutoffs of balls along a Ricci flow from supports of the distance at single times.
-/
import Canon.Lemmas.Riemannian.Surgery.Shi.DistanceCutoff
import Canon.Lemmas.Riemannian.Surgery.Shi.DistanceTime

/-!
# Cutoffs of balls along a flow

* `Riemannian.Shi.exists_isBarrierCutoff_truncDist`: along a flow with `|Rm|² ≤ B` near the balls
  of radius `R` about `p`, upper supports of the distance from `p` at single times, with `|dφ|² ≤ L`
  and `Δφ ≤ L`, give a cutoff with barriers. In time the distance grows backwards at most
  exponentially, which is the time part of the barrier.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

namespace Riemannian

namespace Shi

/-- **Cutoffs of balls.** The profile of the cut distance from `p` is a cutoff with barriers, with
a constant that depends on `n`, the radii, the curvature bound and the bound `L` of the supports
alone. -/
theorem exists_isBarrierCutoff_truncDist (n : ℕ) (B : ℝ) {r₁ R L : ℝ} (hR : r₁ < R) (hR0 : 0 ≤ R)
    (hL : 0 ≤ L) :
    ∃ A, 0 ≤ A ∧ ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (a b : ℝ) (p : M) (K : Set M),
      IsRicciFlowOn g (Icc a b) → IsCompact K → (∀ t ∈ Icc a b, ball (g t) p R ⊆ K) →
      (∀ t ∈ Icc a b, ∀ x ∈ K, Global.derivSq (g t) 0 x ≤ B) →
      (∀ t ∈ Ioc a b, ∀ x, r₁ < truncDist (g t) p R x → truncDist (g t) p R x < R →
        ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
          IsOpen V ∧ Global.chartPt x ∈ V ∧ ContDiffOn ℝ ∞ φ V ∧
          φ (Global.chartPt x) = truncDist (g t) p R x ∧
          (∀ᶠ z in 𝓝 (Global.chartPt x),
            truncDist (g t) p R ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm z) ≤ φ z) ∧
          Coord.gradInner (Global.chartG (g t) x) φ φ (Global.chartPt x) ≤ L ∧
          Coord.lap (Global.chartG (g t) x) φ (Global.chartPt x) ≤ L) →
      IsBarrierCutoff g a b A (fun t x => distanceProfile r₁ R (truncDist (g t) p R x)) := by
  set κ : ℝ := n * √B
  have hκ : 0 ≤ κ := mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg B)
  obtain ⟨A, hA, hcut⟩ := exists_isBarrierCutoff_comp n hR (L := L + κ * R) (by positivity)
  refine ⟨A, hA, fun {M} _ _ _ g a b p K hg hK hball hB hsupp =>
    hcut g a b _ (continuousOn_truncDist hR0 hg hball hB)
      ⟨K, hK, fun t ht x hx => hball t ht (mem_ball_of_truncDist_lt (g t) p hR0 hx)⟩
      fun t ht x h₁ h₂ => ?_⟩
  obtain ⟨V, φ, hV, hy, hφs, hφy, hφle, hgrad, hlap⟩ := hsupp t ht x h₁ h₂
  set d := truncDist (g t) p R x
  set ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun r z => φ z + d * (Real.exp (κ * (t - r)) - 1) with hψ
  have hψt : ψ t = φ := funext fun z => by simp [hψ]
  refine ⟨V, ψ, -(κ * d), hV, hy, hψt ▸ hφs, (congrFun hψt _).trans hφy, ?_, ?_, ?_,
    hψt ▸ hgrad.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  · rw [hψt]
    exact hφle
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine (truncDist_le_exp_mul hg hball hB (Ioc_subset_Icc_self ht)
      ⟨hr.1, hr.2.trans ht.2⟩ x).trans_eq ?_
    rw [abs_of_nonpos (sub_nonpos.2 hr.2), hψ]
    simp only [hφy, neg_sub]
    ring
  · refine HasDerivAt.hasDerivWithinAt ?_
    refine ((((((hasDerivAt_id t).const_sub t).const_mul κ).exp).sub_const 1).const_mul d
      |>.const_add (φ (Global.chartPt x))).congr_deriv ?_
    simp
    ring
  · rw [hψt, sub_neg_eq_add]
    have := mul_le_mul_of_nonneg_left (truncDist_le (g t) p hR0 x) hκ
    linarith

end Shi

end Riemannian
