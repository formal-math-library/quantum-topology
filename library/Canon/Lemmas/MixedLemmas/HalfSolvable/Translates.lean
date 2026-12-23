/-
Sums over the translates of a cochain of bounded height on an infinite cyclic covering.
-/
import Canon.Lemmas.Duality.Oriented.CupPairing
import Canon.Lemmas.SingularHomology.CyclicCoveringWang
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sums over the translates of a cochain

Let the integers act on `E` as the deck transformations of a covering and let `θ` be a height: a
function which the deck transformation `k` raises by `2 π k`.  A cochain of bounded height, for
instance one with compact support, has finitely many translates that do not vanish at a given
simplex, so every combination of its translates, finite or not, is a cochain.

## Main definitions

* `MixedLemmas.HalfSolvable.IsTurnHeight`: the deck transformations raise the height by full turns.
* `MixedLemmas.HalfSolvable.translateSum`: the combination of the translates.

## Main results

* `MixedLemmas.HalfSolvable.IsTurnHeight.exists_translateSum_eq`: on finitely many simplices the
  combination is a finite one.
* `MixedLemmas.HalfSolvable.IsTurnHeight.singularCoboundary_translateSum`: its coboundary.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E] {p : E → X}
  (hp : IsAddQuotientCoveringMap p ℤ) {n : ℕ}

/-- The deck transformation `k` raises the function `θ` by `k` full turns. -/
def IsTurnHeight (θ : C(E, ℝ)) : Prop := ∀ (k : ℤ) (e : E), θ (k +ᵥ e) = θ e + k * (2 * Real.pi)

/-- The combination with coefficients `c` of the translates of a cochain. -/
def translateSum (c : ℤ → ℚ) (α : singularCochain E ℚ n) : singularCochain E ℚ n :=
  fun σ => ∑ᶠ k, c k * α (singularSimplexMap n (deck hp k) σ)

/-- An additive functional on families of finite sequences is given by coefficients. -/
theorem exists_eq_sum_linearCombination {m : ℕ} (e : (Fin m → ℤ →₀ ℚ) →ₗ[ℤ] ℚ) :
    ∃ c : Fin m → ℤ → ℚ, ∀ x, e x = ∑ i, Finsupp.linearCombination ℚ (c i) (x i) := by
  refine ⟨fun i k => e (Pi.single i (Finsupp.single k 1)), fun x => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction x i using Finsupp.induction_linear with
  | zero => rw [Pi.single_zero, map_zero, map_zero]
  | add f g hf hg => rw [Pi.single_add, map_add, map_add, hf, hg]
  | single k a =>
    rw [Finsupp.linearCombination_single, ← map_rat_smul, ← Pi.single_smul, Finsupp.smul_single,
      smul_eq_mul, mul_one]

variable {θ : C(E, ℝ)} (hθ : IsTurnHeight θ)

include hθ in
/-- Only finitely many translates of a compact set meet a set of bounded height. -/
theorem IsTurnHeight.finite_setOf_vadd_mem {K L : Set E} (hK : Bornology.IsBounded (θ '' K))
    (hL : IsCompact L) : {k | ∃ e ∈ L, (k : ℤ) +ᵥ e ∈ K}.Finite := by
  obtain ⟨a, ha⟩ := hK.subset_closedBall 0
  obtain ⟨b, hb⟩ := (hL.image θ.continuous).isBounded.subset_closedBall 0
  refine (Set.finite_Icc (-⌈a + b⌉) ⌈a + b⌉).subset ?_
  rintro k ⟨e, he, hke⟩
  have h1 := ha (mem_image_of_mem θ hke)
  have h2 := hb (mem_image_of_mem θ he)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at h1 h2
  rw [hθ] at h1
  have h3 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h4 : abs (k : ℝ) ≤ a + b := by
    have h5 : abs ((k : ℝ) * (2 * Real.pi)) ≤ a + b := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)] at h5
    exact (le_mul_of_one_le_right (abs_nonneg _) h3).trans h5
  have h5 := abs_le.1 (h4.trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩

variable {α : singularCochain E ℚ n} {K : Set E}

include hθ in
/-- Only finitely many translates of a cochain of bounded height do not vanish at a simplex. -/
theorem IsTurnHeight.finite_setOf_ne_zero (hK : Bornology.IsBounded (θ '' K))
    (hα : IsVanishingOn α Kᶜ) (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    {k | α (singularSimplexMap n (deck hp k) σ) ≠ 0}.Finite := by
  refine (hθ.finite_setOf_vadd_mem hK
    (isCompact_range (SingularSimplex.toMap σ).continuous)).subset fun k hk => ?_
  by_contra hno
  exact hk (hα _ fun t ht => hno ⟨_, mem_range_self t, ht⟩)

include hθ in
/-- On finitely many simplices the combinations of translates of the cochains of given height are
finite ones. -/
theorem IsTurnHeight.exists_translateSum_eq (hK : Bornology.IsBounded (θ '' K))
    (s : Finset ((TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌)) :
    ∃ T : Finset ℤ, ∀ T', T ⊆ T' → ∀ α, IsVanishingOn α Kᶜ → ∀ (c : ℤ → ℚ), ∀ σ ∈ s,
      translateSum hp c α σ = ∑ k ∈ T', c k * α (singularSimplexMap n (deck hp k) σ) := by
  classical
  refine ⟨s.biUnion fun σ => (hθ.finite_setOf_vadd_mem hK
      (isCompact_range (SingularSimplex.toMap σ).continuous)).toFinset,
    fun T' hT' α hα c σ hσ => finsum_eq_sum_of_support_subset _ fun k hk => ?_⟩
  refine hT' (Finset.mem_biUnion.2 ⟨σ, hσ, (Finite.mem_toFinset _).2 ?_⟩)
  by_contra hno
  exact hk (mul_eq_zero_of_right _ (hα _ fun t ht => hno ⟨_, mem_range_self t, ht⟩))

include hθ in
/-- The coboundary of a combination of translates. -/
theorem IsTurnHeight.singularCoboundary_translateSum (hK : Bornology.IsBounded (θ '' K))
    (hα : IsVanishingOn α Kᶜ) (c : ℤ → ℚ) :
    singularCoboundary ℚ E ℚ n (translateSum hp c α) =
      translateSum hp c (singularCoboundary ℚ E ℚ n α) := by
  classical
  funext σ
  obtain ⟨T, hT⟩ := hθ.exists_translateSum_eq hp hK
    (Finset.univ.image fun i => (TopCat.toSSet.obj (TopCat.of E)).δ i σ)
  obtain ⟨T', hT'⟩ := hθ.exists_translateSum_eq hp hK {σ}
  rw [hT' (T ∪ T') Finset.subset_union_right _ (hα.singularCoboundary ℚ) c σ
    (Finset.mem_singleton_self σ), singularCoboundary_apply]
  simp only [singularCoboundary_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT (T ∪ T') Finset.subset_union_left _ hα c _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [δ_singularSimplexMap, mul_smul_comm]

include hθ in
/-- A combination of translates of a cocycle is a cocycle. -/
theorem IsTurnHeight.singularCoboundary_translateSum_eq_zero (hK : Bornology.IsBounded (θ '' K))
    (hα : IsVanishingOn α Kᶜ) (hd : singularCoboundary ℚ E ℚ n α = 0) (c : ℤ → ℚ) :
    singularCoboundary ℚ E ℚ n (translateSum hp c α) = 0 := by
  rw [hθ.singularCoboundary_translateSum hp hK hα, hd]
  exact funext fun σ => finsum_eq_zero_of_forall_eq_zero fun k => mul_zero _

end MixedLemmas.HalfSolvable
