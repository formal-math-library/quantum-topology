/-
Formal forms killed by a family, with an equation, are bounded uniformly over any set of slices.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.Pairing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.RegularSingular
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Growth uniform over slices

Let each element `x` of a set expand the functions of a parameter into formal series, with
geometric bounds on the coefficients of each function uniform in `x`, and let forms `φ x` with
values in formal series be killed by one family of relations, modulo which finitely many tensors
span, and satisfy at these the equation of a regular singular point.  When each of their
coefficients at these tensors is bounded in `x`, the coefficients of their pairing with every
curve grow at most geometrically, uniformly in `x`, at a rate fixed by that of the functions.

## Main results

* `FarTopology.ConformalBlocks.exists_norm_coeff_le_of_slices`.
-/

noncomputable section

open scoped TensorProduct Topology BoundedContinuousFunction
open CFT LieAlgebra LieAlgebra.AffineLaurent Submodule

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FarTopology.ConformalBlocks.parameterCommRing

namespace FarTopology.ConformalBlocks

variable {P : Type*} {R : Subalgebra ℂ (P → ℂ)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {ρ : ∀ i, LevelModule hκ hκs ℓ (H i)} (hsm : ∀ i, IsSmoothModule (ρ i))
  {E : Set (seriesFamilies R ι)} {X : Type*} {σ : X → R →ₐ[ℂ] PowerSeries ℂ}
  {φ : X → (⨂[ℂ] i, H i) →ₗ[ℂ] PowerSeries ℂ}

/-- **Growth uniform over slices.** -/
theorem exists_norm_coeff_le_of_slices {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hσ : ∀ f : R, ∃ M, ∀ x k, ‖PowerSeries.coeff k (σ x f)‖ ≤ M * R₀ ^ k)
    (hkill : ∀ x, ∀ c ∈ E, ∀ y v,
      curvePairing (σ x) (φ x) (familyAction hsm y c (constCurve R v)) = 0)
    {u : Finset (⨂[ℂ] i, H i)}
    (hspan : relationCurves E hsm ⊔ span R (constCurve R '' (u : Set (⨂[ℂ] i, H i))) = ⊤)
    (hbd : ∀ v ∈ u, ∀ D, ∃ B, ∀ x, ‖PowerSeries.coeff D (φ x v)‖ ≤ B)
    (a : ℂ) (heq : ∀ v ∈ u, ∃ G, ∀ x,
      PowerSeries.mk (fun D => ((D : ℂ) + a) * PowerSeries.coeff D (φ x v)) =
        curvePairing (σ x) (φ x) G) :
    ∀ F : parameterCurves R (⨂[ℂ] i, H i), ∃ C, ∀ x D,
      ‖PowerSeries.coeff D (curvePairing (σ x) (φ x) F)‖ ≤ C * (4 * R₀ + 2) ^ D := by
  classical
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  choose! M hM using hσ
  have hM' : ∀ f x k, ‖PowerSeries.coeff k (σ x f)‖ ≤ |M f| * R₀ ^ k := fun f x k =>
    (hM f x k).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  -- every pairing is decided by the spanning tensors
  have hdec : ∀ F : parameterCurves R (⨂[ℂ] i, H i), ∃ b : u → R, ∀ x,
      curvePairing (σ x) (φ x) F = ∑ i : u, σ x (b i) * φ x i := by
    intro F
    obtain ⟨G, hG, G', hG', hsum⟩ := mem_sup.1 (hspan.ge (mem_top (x := F)))
    rw [show (u : Set (⨂[ℂ] i, H i)) = Set.range ((↑) : u → ⨂[ℂ] i, H i) from
      Subtype.range_coe.symm, ← Set.range_comp,
      Submodule.mem_span_range_iff_exists_fun] at hG'
    obtain ⟨b, rfl⟩ := hG'
    refine ⟨b, fun x => ?_⟩
    rw [← hsum, curvePairing_add, curvePairing_eq_zero_of_mem hsm _ (hkill x) hG, zero_add,
      curvePairing_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Function.comp_apply, curvePairing_smul, curvePairing_constCurve]
  choose b hb using hdec
  choose B hB using fun (i : u) D => hbd i.1 i.2 D
  choose G hG using fun i : u => heq i.1 i.2
  have hcoeff : ∀ F x D, PowerSeries.coeff D (curvePairing (σ x) (φ x) F) =
      ∑ k ∈ Finset.range (D + 1), ∑ j : u,
        PowerSeries.coeff k (σ x (b F j)) * PowerSeries.coeff (D - k) (φ x j) := fun F x D => by
    simp only [hb F x, map_sum, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_comm
  -- the equation in the bounded functions of the slices
  let c : ℕ → X →ᵇ (u → ℂ) := fun D =>
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun x i => PowerSeries.coeff D (φ x (i : ⨂[ℂ] i, H i))) (∑ i : u, |B i D|) fun x =>
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i =>
        ((hB i D x).trans (le_abs_self _)).trans
          (Finset.single_le_sum (f := fun i => |B i D|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ i))
  set MA := ∑ p : u × u, |M (b (G p.1) p.2)|
  have hMA : 0 ≤ MA := Finset.sum_nonneg fun p _ => abs_nonneg _
  have hrow : ∀ k x (w : X →ᵇ (u → ℂ)) (i : u),
      ‖∑ j : u, PowerSeries.coeff k (σ x (b (G i) j)) * w x j‖ ≤ MA * R₀ ^ k * ‖w‖ := by
    intro k x w i
    refine (norm_sum_le_of_le _ (n := fun j => |M (b (G i) j)| * R₀ ^ k * ‖w‖) fun j _ => ?_).trans
      ?_
    · rw [norm_mul]
      exact mul_le_mul (hM' _ x k) ((norm_le_pi_norm (w x) j).trans (w.norm_coe_le_norm x))
        (norm_nonneg _) (by positivity)
    · rw [← Finset.sum_mul, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (norm_nonneg w)
      simp only [MA, Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun i => ∑ j, |M (b (G i) j)|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  let A : ℕ → (X →ᵇ (u → ℂ)) →L[ℂ] (X →ᵇ (u → ℂ)) := fun k =>
    LinearMap.mkContinuous
      { toFun := fun w => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
          (fun x i => ∑ j : u, PowerSeries.coeff k (σ x (b (G i) j)) * w x j) (MA * R₀ ^ k * ‖w‖)
          fun x => (pi_norm_le_iff_of_nonneg
            (mul_nonneg (mul_nonneg hMA (by positivity)) (norm_nonneg w))).2 (hrow k x w)
        map_add' := fun w w' => by
          ext x i
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun z w => by
          ext x i
          simp [Finset.mul_sum, mul_left_comm] }
      (MA * R₀ ^ k) fun w =>
        (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg hMA (by positivity))
          (norm_nonneg w))).2 fun x => (pi_norm_le_iff_of_nonneg
            (mul_nonneg (mul_nonneg hMA (by positivity)) (norm_nonneg w))).2 (hrow k x w)
  have hrec : ∀ D : ℕ, ((D : ℂ) + a) • c D = ∑ k ∈ Finset.range (D + 1), A k (c (D - k)) := by
    intro D
    ext x i
    have h := congrArg (PowerSeries.coeff D) (hG i x)
    rw [PowerSeries.coeff_mk, hcoeff] at h
    simp [A, c]
    exact h
  obtain ⟨C, hC⟩ := exists_norm_le_pow_of_regularSingular (E := X →ᵇ (u → ℂ)) (A := A)
    (c := c) hR₀
    (fun k => LinearMap.mkContinuous_norm_le _ (mul_nonneg hMA (by positivity)) _) a hrec
  refine fun F => ⟨(∑ j : u, |M (b F j)|) * |C|, fun x D => ?_⟩
  set S := 2 * R₀ + 1
  have hRS : R₀ ≤ S := le_add_of_le_of_nonneg (le_mul_of_one_le_left hR₀ one_le_two) zero_le_one
  rw [show 4 * R₀ + 2 = 2 * S by ring]
  rw [hcoeff, Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  calc ‖∑ k ∈ Finset.range (D + 1),
        PowerSeries.coeff k (σ x (b F j)) * PowerSeries.coeff (D - k) (φ x j)‖
      ≤ ∑ k ∈ Finset.range (D + 1), |M (b F j)| * |C| * S ^ D :=
        norm_sum_le_of_le _ fun k hk => by
          have hq : ‖PowerSeries.coeff (D - k) (φ x j)‖ ≤ |C| * S ^ (D - k) :=
            ((norm_le_pi_norm (c (D - k) x) j).trans ((c (D - k)).norm_coe_le_norm x)).trans
              ((hC _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
          rw [norm_mul]
          refine (mul_le_mul ((hM' _ x k).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hR₀ hRS k) (abs_nonneg _))) hq (norm_nonneg _)
            (by positivity)).trans_eq ?_
          rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel'
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
    _ ≤ |M (b F j)| * |C| * (2 * S) ^ D := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, mul_left_comm]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        exact_mod_cast Nat.lt_two_pow_self

end FarTopology.ConformalBlocks
