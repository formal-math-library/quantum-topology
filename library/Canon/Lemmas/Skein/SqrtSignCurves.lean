/-
Square roots along simple closed curves, and the sign of a vertical link over curves of a surface.
-/
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Topology.CircleDegree

/-!
# The sign of a vertical link over a system of curves

Along a simple closed curve, a function with values in the unit circle has a continuous square
root exactly when its degree along the curve is even.  For a function on a thickened surface
`F × ℝ` which does not depend on the height, the sign (`Skein.FramedLink.sqrtSign`) of a framed
link standing vertically over a system of disjoint simple closed curves of `F` is therefore the
product of the signs of the curves.

## Main results

* `SqrtSection.hasSqrtOn_range_iff_even_degree`: along a simple closed curve, a function with
  values in the unit circle has a continuous square root exactly when its degree along the curve
  is even.
* `Skein.FramedLink.sqrtSign_eq_prod_range`: the sign of a vertical link over a system of
  disjoint simple closed curves of a surface.
* `Skein.FramedLink.sqrtSign_one`: every framed link has sign `1` for the constant function `1`.
-/

open Set Function SqrtSection
open scoped Manifold ContDiff

noncomputable section

namespace SqrtSection

/-- **Square roots and degrees.**  Let `ψ` be a continuous map of a Hausdorff space to the unit
circle and `γ` a simple closed curve.  Along `γ` the function `ψ` has a continuous square root
exactly when the degree of `ψ ∘ γ` is even. -/
theorem hasSqrtOn_range_iff_even_degree {X : Type*} [TopologicalSpace X] [T2Space X]
    (ψ : C(X, Circle)) (γ : C(Circle, X)) (hγ : Injective γ) :
    HasSqrtOn (fun x => ((ψ x : Circle) : ℂ)) (range γ) ↔ Even (Circle.degree (ψ.comp γ)) := by
  rw [← image_univ, hasSqrtOn_image_iff (u := fun z : Circle => ((ψ (γ z) : Circle) : ℂ))
    γ.continuous.continuousOn hγ.injOn isCompact_univ fun _ _ => rfl]
  constructor
  · rintro ⟨s, hsc, hs2⟩
    have hsc' : Continuous s := continuousOn_univ.1 hsc
    have hs2' : ∀ z, s z ^ 2 = ((ψ (γ z) : Circle) : ℂ) := fun z => hs2 z (mem_univ z)
    have hn : ∀ z, ‖s z‖ = 1 := fun z => by
      have h := congrArg norm (hs2' z)
      rw [norm_pow, Circle.norm_coe] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
    let t : C(Circle, Circle) :=
      ⟨fun z => ⟨s z, mem_sphere_zero_iff_norm.2 (hn z)⟩, hsc'.subtype_mk _⟩
    have e : ψ.comp γ = ⟨fun z => t z ^ (1 : ℤ) * t z ^ (1 : ℤ),
        ((continuous_zpow 1).comp t.continuous).mul ((continuous_zpow 1).comp t.continuous)⟩ := by
      ext z
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, zpow_one, Circle.coe_mul, t]
      rw [← hs2' z, sq]
      rfl
    rw [e, Circle.degree_zpow_mul_zpow]
    exact ⟨Circle.degree t, by ring⟩
  · rintro ⟨m, hm⟩
    have h0 : Circle.degree ⟨fun z : Circle => (ψ.comp γ) z ^ (1 : ℤ) *
        (ContinuousMap.id Circle) z ^ (-(m + m)),
        ((continuous_zpow 1).comp (ψ.comp γ).continuous).mul
          ((continuous_zpow (-(m + m))).comp (ContinuousMap.id Circle).continuous)⟩ = 0 := by
      rw [Circle.degree_zpow_mul_zpow, Circle.degree_id, hm]
      ring
    obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h0
    refine ⟨fun z => ((z ^ m * Circle.exp (φ z / 2) : Circle) : ℂ), ?_, fun z _ => ?_⟩
    · have hc : Continuous fun z : Circle => z ^ m * Circle.exp (φ z / 2) :=
        (continuous_zpow m).mul (Circle.exp.continuous.comp (φ.continuous.div_const 2))
      exact (continuous_subtype_val.comp hc).continuousOn
    · have h1 := hφ z
      simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousMap.id_apply,
        zpow_one] at h1
      have h2 : Circle.exp (φ z / 2) * Circle.exp (φ z / 2) = Circle.exp (φ z) := by
        rw [← Circle.exp_add]
        congr 1
        ring
      have h3 : (z ^ m * Circle.exp (φ z / 2)) ^ 2 = ψ (γ z) := by
        rw [sq, mul_mul_mul_comm, h2, ← h1, ← zpow_add, ← mul_assoc, mul_comm _ (ψ (γ z)),
          mul_assoc, ← zpow_add]
        simp
      rw [← Circle.coe_pow, h3]

end SqrtSection

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]

/-- **The sign of a vertical link over a system of curves.**  For a function on a thickened
surface `F × ℝ` which does not depend on the height, the sign of a framed link whose underlying
set is the product of a system of disjoint simple closed curves of `F` with the segment of
heights `[-1, 1]` is the product of the signs of the curves. -/
theorem FramedLink.sqrtSign_eq_prod_range (u₀ : F → ℂ) {n : ℕ} {γ : Fin n → C(Circle, F)}
    (hdisj : Pairwise (onFun Disjoint fun i => range (γ i)))
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L : Set (F × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1) :
    L.sqrtSign (fun p => u₀ p.1) = ∏ i, pieceSign u₀ (range (γ i)) := by
  rw [L.sqrtSign_eq_prod (C := fun i => range (γ i) ×ˢ Icc (-1 : ℝ) 1)
    (fun i => (isConnected_range (γ i).continuous).prod (isConnected_Icc (by norm_num)))
    (fun i => ((isCompact_range (γ i).continuous).prod isCompact_Icc).isClosed)
    (fun i j hij => disjoint_left.2 fun p hp hp' => disjoint_left.1 (hdisj hij) hp.1 hp'.1)
    (by rw [hL, iUnion_prod_const])]
  exact Finset.prod_congr rfl fun i _ =>
    pieceSign_eq_of_iff (hasSqrtOn_prod_Icc_iff (by norm_num : (-1 : ℝ) ≤ 1))

/-- The sign of every framed link for the constant function `1` is `1`. -/
theorem FramedLink.sqrtSign_one {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (L : FramedLink I M) : L.sqrtSign (fun _ => (1 : ℂ)) = 1 := by
  unfold FramedLink.sqrtSign
  exact Finset.prod_eq_one fun i _ =>
    pieceSign_of_hasSqrtOn ⟨fun _ => 1, continuousOn_const, fun _ _ => by simp⟩

end Skein
