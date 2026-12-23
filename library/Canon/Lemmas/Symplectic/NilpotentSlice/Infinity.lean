import Canon.Lemmas.Symplectic.NilpotentSlice.Homogeneity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# No fibrewise critical points near infinity

Let `D y v` be the derivative at `y` in direction `v` of a function on the slice whose derivative
along the Euler field is positive on a compact set `K` (for a homogeneous exhausting function, its
unit sphere). Then at points of `K` whose non-leading coefficients of the characteristic polynomial
are small, some slice direction tangent to the fibre, bounded entrywise, increases that function
at a rate bounded below. Rescaled to infinity, this bounds the fibrewise critical points over a
bounded set of configurations.
-/

open Matrix Finset Polynomial Filter Topology

namespace Symplectic.NilpotentSlice

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- A matrix whose non-leading coefficients of the characteristic polynomial vanish is
nilpotent. -/
theorem isNilpotent_of_coeff_charpoly_eq_zero {R κ : Type*} [CommRing R] [Fintype κ]
    [DecidableEq κ] (y : Matrix κ κ R) (h : ∀ i < Fintype.card κ, y.charpoly.coeff i = 0) :
    IsNilpotent y := by
  cases subsingleton_or_nontrivial R
  · exact ⟨1, Subsingleton.elim _ _⟩
  have hy : y.charpoly = X ^ Fintype.card κ := by
    refine (charpoly_monic y).eq_X_pow_iff_natDegree_le_natTrailingDegree.2 ?_ |>.trans ?_
    · exact le_natTrailingDegree (charpoly_monic y).ne_zero fun i hi =>
        h i (hi.trans_eq (charpoly_natDegree_eq_dim y))
    · rw [charpoly_natDegree_eq_dim]
  refine ⟨Fintype.card κ, ?_⟩
  simpa [hy] using Matrix.aeval_self_charpoly y

/-- On a compact set on which the Euler derivative is positive at nilpotent points, near the
nilpotent fibre there are bounded fibre directions along which the derivative is bounded below. -/
theorem exists_bound_tangent_derivative_pos
    (K : Set (Matrix (Fin m × ι) (Fin m × ι) 𝕜)) (hK : IsCompact K)
    (hKS : ∀ y ∈ K, ∀ (i j : Fin m) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0)
    (D : Matrix (Fin m × ι) (Fin m × ι) 𝕜 → Matrix (Fin m × ι) (Fin m × ι) 𝕜 → ℝ)
    (hD : Continuous (Function.uncurry D))
    (hpos : ∀ y ∈ K, IsNilpotent y → 0 < D y (Matrix.of fun p q : Fin m × ι =>
      if (q.1 : ℕ) = 0 then ((p.1 : ℕ) + 1 : 𝕜) * y p q else 0)) :
    ∃ ε > 0, ∃ M : ℝ, ∀ y ∈ K, (∀ i < Fintype.card (Fin m × ι), ‖y.charpoly.coeff i‖ < ε) →
      ∃ v : Matrix (Fin m × ι) (Fin m × ι) 𝕜,
        (∀ p (j : Fin m) b, (j : ℕ) ≠ 0 → v p (j, b) = 0) ∧ (∃ u, v = u * y - y * u) ∧
        (∀ p q, ‖v p q‖ ≤ M) ∧ ε ≤ D y v := by
  have hcoeff : ∀ i, Continuous fun y : Matrix (Fin m × ι) (Fin m × ι) 𝕜 => y.charpoly.coeff i := by
    intro i
    have h : ∀ y : Matrix (Fin m × ι) (Fin m × ι) 𝕜, y.charpoly.coeff i =
        MvPolynomial.eval (fun p => y p.1 p.2) ((charpoly.univ 𝕜 (Fin m × ι)).coeff i) :=
      fun y => (charpoly.univ_coeff_eval₂Hom (Fin m × ι) (RingHom.id 𝕜) (fun p => y p.1 p.2) i).symm
    simp only [h]
    exact (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)
  let P : Set (Matrix (Fin m × ι) (Fin m × ι) 𝕜) → Prop := fun s =>
    ∃ ε > 0, ∃ M : ℝ, ∀ y ∈ s, y ∈ K →
      (∀ i < Fintype.card (Fin m × ι), ‖y.charpoly.coeff i‖ < ε) →
      ∃ v : Matrix (Fin m × ι) (Fin m × ι) 𝕜,
        (∀ p (j : Fin m) b, (j : ℕ) ≠ 0 → v p (j, b) = 0) ∧ (∃ u, v = u * y - y * u) ∧
        (∀ p q, ‖v p q‖ ≤ M) ∧ ε ≤ D y v
  suffices P K by
    obtain ⟨ε, hε, M, h⟩ := this
    exact ⟨ε, hε, M, fun y hy => h y hy hy⟩
  refine hK.induction_on (p := P) ⟨1, one_pos, 0, fun _ h => absurd h (Set.notMem_empty _)⟩
    ?_ ?_ ?_
  · rintro s t hst ⟨ε, hε, M, h⟩
    exact ⟨ε, hε, M, fun y hy => h y (hst hy)⟩
  · rintro s t ⟨ε, hε, M, hs⟩ ⟨ε', hε', M', ht⟩
    refine ⟨min ε ε', lt_min hε hε', max M M', fun y hy hyK hc => ?_⟩
    rcases hy with hy | hy
    · obtain ⟨v, h1, h2, h3, h4⟩ :=
        hs y hy hyK fun i hi => (hc i hi).trans_le (min_le_left _ _)
      exact ⟨v, h1, h2, fun p q => (h3 p q).trans (le_max_left _ _), (min_le_left _ _).trans h4⟩
    · obtain ⟨v, h1, h2, h3, h4⟩ :=
        ht y hy hyK fun i hi => (hc i hi).trans_le (min_le_right _ _)
      exact ⟨v, h1, h2, fun p q => (h3 p q).trans (le_max_right _ _), (min_le_right _ _).trans h4⟩
  intro y₀ hy₀
  by_cases hnil : IsNilpotent y₀
  · obtain ⟨V, hV, hV₀, hVS⟩ := exists_continuous_tangent_field y₀ (hKS y₀ hy₀) hnil
    set c := D y₀ (V y₀) with hc
    have hcpos : 0 < c := by rw [hc, hV₀]; exact hpos y₀ hy₀ hnil
    let M : ℝ := ∑ p, ∑ q, (‖V y₀ p q‖ + 1)
    have h1 : ∀ᶠ y in 𝓝 y₀, c / 2 < D y (V y) :=
      ((hD.comp (continuous_id.prodMk hV)).tendsto y₀).eventually (lt_mem_nhds (half_lt_self hcpos))
    have h2 : ∀ᶠ y in 𝓝 y₀, ∀ p q, ‖V y p q‖ ≤ M := by
      refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
      have hle : ‖V y₀ p q‖ + 1 ≤ M :=
        (Finset.single_le_sum (f := fun q => ‖V y₀ p q‖ + 1) (fun _ _ => by positivity)
          (mem_univ q)).trans (Finset.single_le_sum
            (f := fun p => ∑ q, (‖V y₀ p q‖ + 1)) (fun _ _ => by positivity) (mem_univ p))
      exact (((hV.matrix_elem p q).norm.tendsto y₀).eventually
        (gt_mem_nhds (lt_add_one ‖V y₀ p q‖))).mono fun y hy => hy.le.trans hle
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (h1.and h2), c / 2, half_pos hcpos, M,
      fun y hy hyK _ => ⟨V y, (hVS y (hKS y hyK)).1, (hVS y (hKS y hyK)).2, hy.2, hy.1.le⟩⟩
  · obtain ⟨i, hi, hne⟩ : ∃ i < Fintype.card (Fin m × ι), y₀.charpoly.coeff i ≠ 0 := by
      by_contra h
      push Not at h
      exact hnil (isNilpotent_of_coeff_charpoly_eq_zero y₀ h)
    have hpos' : 0 < ‖y₀.charpoly.coeff i‖ := norm_pos_iff.2 hne
    exact ⟨_, mem_nhdsWithin_of_mem_nhds
      (((hcoeff i).norm.tendsto y₀).eventually (lt_mem_nhds (half_lt_self hpos'))),
      ‖y₀.charpoly.coeff i‖ / 2, half_pos hpos', 0,
      fun y hy _ hc => absurd (hc i hi) (not_lt.2 (le_of_lt hy))⟩

end Symplectic.NilpotentSlice
