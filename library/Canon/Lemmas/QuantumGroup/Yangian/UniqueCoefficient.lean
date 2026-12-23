import Canon.QuantumGroup.Yangian.Poles
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Difference equations with non-congruent zeros and poles

A difference equation `φ (u + 1) = A u * φ u` has the coefficient `A`.  A gauge transformation from
`A` to `A'` is a meromorphic function `G` with `G (u + 1) * A u = A' u * G u`, which takes solutions
of one equation to solutions of the other.  Two equations with the same connection matrix have one
that is `1` at infinity.  If the zeros and poles of the coefficients are non-congruent, then it has
no poles, so it is `1` and the coefficients are equal.

## Main results

* `Complex.eq_of_areNonCongruent`: uniqueness of the coefficient.

## See more

* S. Gautam, V. Toledano Laredo, *Yangians and quantum loop algebras*.
-/

open Filter Topology Set

/-- A meromorphic function without poles that has a limit at infinity is constant. -/
theorem Meromorphic.eventuallyEq_const_of_tendsto {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f : ℂ → F} (hf : Meromorphic f)
    (h : ∀ u, 0 ≤ meromorphicOrderAt f u) {c : F} (hc : Tendsto f (cocompact ℂ) (𝓝 c)) :
    f =ᶠ[codiscrete ℂ] fun _ => c := by
  have hf' : MeromorphicOn f univ := hf.meromorphicOn
  have hn (u : ℂ) := hf'.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ u)
  have hg : Differentiable ℂ (toMeromorphicNFOn f univ) := fun u =>
    ((meromorphicNFOn_toMeromorphicNFOn f univ
      (mem_univ u)).meromorphicOrderAt_nonneg_iff_analyticAt.1
        ((meromorphicOrderAt_congr (hn u)).symm ▸ h u)).differentiableAt
  refine (toMeromorphicNFOn_eqOn_codiscrete hf').trans (.of_eq
    (hg.eq_const_of_tendsto_cocompact ((closed_nhds_basis c).tendsto_right_iff.2 fun N hN => ?_)))
  obtain ⟨K, hK, hKN⟩ := mem_cocompact.1 (hc hN.1)
  filter_upwards [hK.compl_mem_cocompact] with u hu
  refine hN.2.mem_of_tendsto (b := 𝓝[≠] u)
    (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [hn u, mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hu)]
    with v hv hvK
  exact hv ▸ hKN hvK

namespace Complex

variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]

/-- **Uniqueness of the coefficient of a difference equation.**  Let `A` and `A'` be coefficients
with the inverses `B` and `B'`, and let `G` be a gauge transformation from `A` to `A'` that is `1`
at infinity.  If the poles of `B` and `A`, of `B'` and `A'`, of `B` and `B'` and of `A` and `A'` are
non-congruent, then `A` and `A'` are the same meromorphic function. -/
theorem eq_of_areNonCongruent {A B A' B' G : ℂ → E} (hA : Meromorphic A) (hB : Meromorphic B)
    (hA' : Meromorphic A') (hB' : Meromorphic B') (hG : Meromorphic G)
    (hAB : ∀ᶠ u in codiscrete ℂ, A u * B u = 1) (hAB' : ∀ᶠ u in codiscrete ℂ, B' u * A' u = 1)
    (h : ∀ᶠ u in codiscrete ℂ, G (u + 1) * A u = A' u * G u)
    (h1 : Tendsto G (cocompact ℂ) (𝓝 1))
    (hZP : AreNonCongruent {u | meromorphicOrderAt B u < 0} {u | meromorphicOrderAt A u < 0})
    (hZP' : AreNonCongruent {u | meromorphicOrderAt B' u < 0} {u | meromorphicOrderAt A' u < 0})
    (hZ : AreNonCongruent {u | meromorphicOrderAt B u < 0} {u | meromorphicOrderAt B' u < 0})
    (hP : AreNonCongruent {u | meromorphicOrderAt A u < 0} {u | meromorphicOrderAt A' u < 0}) :
    A =ᶠ[codiscrete ℂ] A' := by
  have hc {p : ℂ → Prop} : (∀ᶠ v in codiscrete ℂ, p v) ↔ ∀ u, ∀ᶠ v in 𝓝[≠] u, p v := by
    simp only [Filter.Eventually, mem_codiscrete, disjoint_principal_right, compl_compl]
  have up (u : ℂ) (h₁ : 0 ≤ meromorphicOrderAt A' u) (h₂ : 0 ≤ meromorphicOrderAt B u)
      (h₃ : 0 ≤ meromorphicOrderAt G u) : 0 ≤ meromorphicOrderAt G (u + 1) := by
    obtain ⟨a, ha⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hA' u) h₁
    obtain ⟨b, hb⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hB u) h₂
    obtain ⟨g, hg⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hG u) h₃
    rw [← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt,
      ← tendsto_nhds_iff_meromorphicOrderAt_nonneg
        (meromorphicAt_comp_add_const_iff_meromorphicAt.2 (hG _))]
    refine ⟨_, ((ha.mul hg).mul hb).congr' ?_⟩
    filter_upwards [hc.1 hAB u, hc.1 h u] with v h₄ h₅
    rw [Function.comp_apply, ← h₅, mul_assoc, h₄, mul_one]
  have down (u : ℂ) (h₁ : 0 ≤ meromorphicOrderAt B' u) (h₂ : 0 ≤ meromorphicOrderAt A u)
      (h₃ : 0 ≤ meromorphicOrderAt G (u + 1)) : 0 ≤ meromorphicOrderAt G u := by
    obtain ⟨a, ha⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hB' u) h₁
    obtain ⟨b, hb⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hA u) h₂
    rw [← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt] at h₃
    obtain ⟨g, hg⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
      (meromorphicAt_comp_add_const_iff_meromorphicAt.2 (hG _)) h₃
    rw [← tendsto_nhds_iff_meromorphicOrderAt_nonneg (hG u)]
    refine ⟨_, ((ha.mul (hg.mul hb))).congr' ?_⟩
    filter_upwards [hc.1 hAB' u, hc.1 h u] with v h₄ h₅
    rw [Function.comp_apply, h₅, ← mul_assoc, h₄, one_mul]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ u : ℂ, R < ‖u‖ → 0 ≤ meromorphicOrderAt G u := by
    obtain ⟨K, hK, hKG⟩ := mem_cocompact.1 (h1 (Metric.ball_mem_nhds 1 one_pos))
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨R, fun u hu => not_lt.1 fun hG => ?_⟩
    have h₁ : ∀ᶠ v in 𝓝[≠] u, G v ∈ (Metric.ball 1 1)ᶜ :=
      tendsto_cobounded_of_meromorphicOrderAt_neg hG
        (Bornology.isBounded_def.1 Metric.isBounded_ball)
    have h₂ : ∀ᶠ v in 𝓝[≠] u, v ∈ Kᶜ := mem_nhdsWithin_of_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds fun h => hu.not_ge (by simpa using hR h))
    obtain ⟨v, h₃, h₄⟩ := (h₁.and h₂).exists
    exact h₃ (hKG h₄)
  have hreg (p : ℂ) : 0 ≤ meromorphicOrderAt G p := by
    obtain ⟨k, hk⟩ := exists_nat_gt (R + ‖p‖)
    have hk' := norm_natCast k
    by_contra hp
    obtain ⟨n, hn⟩ : ∃ n : ℕ, p - (n + 1 : ℕ) ∈ {u | meromorphicOrderAt A' u < 0} ∪
        {u | meromorphicOrderAt B u < 0} := by
      by_contra! hno
      have hind (n : ℕ) (h : 0 ≤ meromorphicOrderAt G (p - n)) : 0 ≤ meromorphicOrderAt G p := by
        induction n with
        | zero => simpa using h
        | succ n ih =>
          have h₁ := hno n
          simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h₁
          have := up _ h₁.1 h₁.2 h
          exact ih (by convert this using 2; push_cast; ring)
      exact hp (hind k (hR _ (by linarith [norm_sub_norm_le (k : ℂ) p, norm_sub_rev (k : ℂ) p])))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, p + m ∈ {u | meromorphicOrderAt B' u < 0} ∪
        {u | meromorphicOrderAt A u < 0} := by
      by_contra! hno
      have hind (n : ℕ) (h : 0 ≤ meromorphicOrderAt G (p + n)) : 0 ≤ meromorphicOrderAt G p := by
        induction n with
        | zero => simpa using h
        | succ n ih =>
          have h₁ := hno n
          simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h₁
          exact ih (down _ h₁.1 h₁.2 (by convert h using 2; push_cast; ring))
      exact hp (hind k (hR _ (by
        linarith [norm_sub_norm_le (k : ℂ) (-p), norm_neg p,
          congrArg norm (sub_neg_eq_add (k : ℂ) p), congrArg norm (add_comm (k : ℂ) p)])))
    have h₁ : p + m - (p - (n + 1 : ℕ)) = (m + n + 1 : ℤ) := by push_cast; ring
    have h₂ : p - (n + 1 : ℕ) - (p + m) = (-(m + n + 1) : ℤ) := by push_cast; ring
    rcases hn with hn | hn <;> rcases hm with hm | hm
    · have := hZP' _ hm _ hn _ h₁; omega
    · have := hP _ hm _ hn _ h₁; omega
    · have := hZ _ hn _ hm _ h₂; omega
    · have := hZP _ hn _ hm _ h₂; omega
  have hG1 := hG.eventuallyEq_const_of_tendsto hreg h1
  refine hc.2 fun u => ?_
  have ht : Tendsto (· + 1) (𝓝[≠] u) (𝓝[≠] (u + 1)) :=
    (continuous_add_const 1).continuousWithinAt.tendsto_nhdsWithin fun v hv => by simpa using hv
  filter_upwards [hc.1 h u, hc.1 hG1 u, ht.eventually (hc.1 hG1 (u + 1))] with v h₁ h₂ h₃
  simpa [h₂, h₃] using h₁

end Complex
